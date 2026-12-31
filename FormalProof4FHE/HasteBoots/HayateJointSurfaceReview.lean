module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceCallLog

@[expose] public section
/-! Replay the two logged PCS arguments directly. The ordinary queries have already been paid for in the Rust evaluation. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateStatementWords (Key)
open HayateRustCalls (Value)
open HayatePayload (Stream)
open Wire (Bytes)
open ByteOracle.Xof.Deferred.Packed (Report Pair Suite wrong falseAcceptance)
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Submission (full full_limit)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 35000
set_option exponentiation.threshold 1024

variable {k : ℕ} {α S R : Type} {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {cfg : Suite l r} {a : Setup} {obj : Setup → Bool → Value α} {w : World}
    {pk : Key} {call : Pair cfg a w} {pre : List Bytes}
    {log : CallLog α} {claim : Circuit.Statement k} {page : Stream}
    {rot sw : Bytes} {p : Game.ReaderPair α}

namespace CallLog

def audit (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup)
    (pre : List Bytes) (log : CallLog α) : Program full (Option (Report full l r)) :=
  match log.openings with
  | [(f,xs),(s,ys)] =>
    match ArgumentsAt.decode obj a true cfg.version k l.r f,
      ArgumentsAt.decode obj a false cfg.version k r.r s with
    | some first, some second =>
      thenSome (Side.read a first xs) fun left =>
        thenSome (Side.read a second ys) (Submission.finish pre left)
    | _, _ => Program.done none
  | _ => Program.done none

def Indexed (log : CallLog α) (obj : Setup → Bool → Value α)
    (call : Pair cfg a w) (rot sw : Bytes) :=
  ∃ first second, log = pair first second call.left.calls call.right.calls ∧
    ArgumentsAt.decode obj a true cfg.version k l.r first = some (Side.beginAt call.left rot) ∧
    ArgumentsAt.decode obj a false cfg.version k r.r second = some (Side.beginAt call.right sw)

def reviewCost (call : Pair cfg a w) (pk : Key) :=
  (call.left.inputs.length + 65) + (call.right.inputs.length + 65 + (call.inputs pk).length)

namespace Indexed
variable (idx : log.Indexed obj call rot sw)
include idx

theorem charge_eq :
    log.charge = call.left.calls.length + call.right.calls.length + 2^31 := by
  obtain ⟨u,v,rfl,_,_⟩ := idx
  exact pair_charge ..

theorem replay (ok : call.Checked pk (shown full call []) claim page rot sw)
    (ran : (p.submit cfg obj a).Ran call rot sw) :
    (audit cfg obj a (call.prepare (pk := pk)) log).Gives w
      (some (Submission.actual full pk call)) (reviewCost call pk) := by
  obtain ⟨first,second,rfl,left,right⟩ := idx
  obtain ⟨rotDomain,swDomain⟩ := (Range.domains ok full_limit ran.first ran.second).mpr
    ⟨ran.left,ran.right⟩
  simp only [audit,pair,left,right,reviewCost]
  exact then_ok (Side.read_ok call.left ok.rotation rotDomain)
    (then_ok (Side.read_ok call.right ok.switching swDomain) (ran.captured ok full_limit))

theorem cost :
    7 + 2113565 + log.charge + reviewCost call pk = 7 + 2^31 + Submission.price call pk := by
  simp only [idx.charge_eq,reviewCost,Submission.price,Side.priceOf]
  omega

end Indexed

def prefixQueries (ctx : Contexts) (a : Setup) (pk : Key) (w : World) :=
  PublicRows.build a (Wire.Replay.Single.Xof.hash w) pk ctx.rotation ctx.switching

/-- Only this final-state observation is used to compile a verifier.
The original claim and its arithmetic witness can vary from run to run. -/
def Exposes (log : CallLog α) (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (ctx : Contexts) (a : Setup) (pk : Key) (w : World) :=
  ∃ report n, (audit cfg obj a (prefixQueries ctx a pk w) log).Gives w (some report) n ∧
    falseAcceptance cfg pk a w report ∧ 7 + 2113565 + log.charge + n ≤ 2^40

theorem Indexed.exposes (idx : log.Indexed obj call rot sw)
    (ok : call.Checked pk (shown full call []) claim page rot sw)
    (ran : (p.submit cfg obj a).Ran call rot sw) (bad : wrong claim)
    (room : 7 + 2^31 + Submission.price call pk ≤ 2^40) :
    log.Exposes cfg obj p.ctx a pk w := by
  have eq : prefixQueries p.ctx a pk w = call.prepare (pk := pk) := by
    change PublicRows.build a _ pk (p.submit cfg obj a).leftCtx (p.submit cfg obj a).rightCtx = _
    rw [ran.primary,ran.secondary]
    rfl
  refine ⟨_,_,?_,ran.exposed ok full_limit (le_trans (Nat.le_add_left _ _) room) bad,
    (idx.cost (pk := pk)).trans_le room⟩
  rw [eq]
  exact idx.replay ok ran

end CallLog

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
