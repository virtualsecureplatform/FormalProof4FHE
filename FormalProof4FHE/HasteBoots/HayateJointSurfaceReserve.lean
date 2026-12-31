module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceProvision

@[expose] public section
/-! Pay the setup queries out of the existing tally bound for two ordinary circuit segments. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls
open HayateRustRun (Run Effects)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface submitted)
open HayateRustRoles (singleGate keySlot mainSlot)
open HayateRustVerifiers (packet setup comparisons gates)
open HayateDesign (Setup)
open HayateLocations (Version)
open InputIndexedOracle (World)
open NativeRootMessage (Digest)
open Values (item elements)
open Notice.Headers (Session)
open HayateParentBytes (initialCount carryCount)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

variable {α S : Type} {v : Version} {k : ℕ} {i : Entry} {s : Surface} {b : Bool}
    {m : Model α} {fx : Effects α S} {c : Call α} {e : Trace α S} {u z : S}
    {h : Session v k} {a : Setup} {w : World} {pk : HayateStatementWords.Key}
open Wire (Bytes)
open HayatePayload (Stream)
open HayateRustTokens (Token)
open TranscriptFrame (lengthLimit)
open ByteOracle.Xof.Deferred.Packed (Suite Pair)
open ByteOracle.Xof.Deferred.Packed.Adaptive
variable {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k} {cfg : Suite l r}
    {L : ℕ} {D E : Type} {ctx : Contexts} {claim : Circuit.Statement k}
    {obj : Setup → Bool → Value α} {out : Emission α S} {view : S → HayateFlow.Cursor}
    {rot : Opening l.r} {sw : Opening r.r} {ts us : List Token} {xs ys : List Bytes}
    {header : Session cfg.version k} {doc : l.P} {doc' : r.P} {page : Stream}
variable {p : Drivers L α D E} {app : Bytes} {profile : Digest}
open HayateRustCausal (Language Causal)
open Observations (Action Answer Captured closing)
open HayateFlow (Cursor)
variable {q : Application α k} {vm : Machine α S} {y : Cursor} {log : Observations.Record α}
open Submission (full full_limit)
open Notice (RoleReader)
variable {n : ℕ} {f : Span α S} {o : Opening n}
    {goal : Circuit.Statement k → Prop} {task : Circuit.Replay.Spec (Vectors.index b) k goal}
variable {env : Interface α S} {vms : World → Machine α S}

/-- Leave room for the code tags, profile and four contexts inside the
same verifier budget as the key commitments and both openings. -/
def Funded (p : Game.ReaderPair α) (cfg : Suite l r) (obj : Setup → Bool → Value α)
    (pk : HayateStatementWords.Key) (a : Setup) (w : World) (claim : Circuit.Statement k) :=
  ∃ (page : Stream) (rotation switching : Bytes) (call : Pair cfg a w),
    call.Checked pk (shown full call []) claim page rotation switching ∧
    (p.submit cfg obj a).Ran call rotation switching ∧ 7 + Submission.price call pk ≤ 2^40

theorem Funded.accepts {p : Game.ReaderPair α} (ok : Funded p cfg obj pk a w claim) :
    (p.submit cfg obj a).accepts cfg pk a w claim := by
  obtain ⟨page,rot,sw,call,proof,ran,room⟩ := ok
  exact ⟨page,rot,sw,call,proof,ran,(Nat.le_add_left _ _).trans room⟩

namespace Interface
variable {allowed : Selection α S}
    (order : env.ordered pk a vms allowed) (chosen : allowed w e)
    (ok : Both cfg obj a w env.view (vms w).model (vms w).effects s c (vms w).start z e rot sw)
    (calls : env.Local obj a w (vms w))
    (one : History (vms w).model (vms w).effects (env.emit w) (vms w).start e.left.beforePCS ts xs)
    (two : History (vms w).model (vms w).effects (env.emit w) e.left.stop e.right.beforePCS us ys)
include order chosen ok calls one two

theorem ordered.funded (init : Initial cfg pk env.ctx a w (vms w).model s c)
    (cursor : Began (env.view (vms w).start) app profile)
    (read : ok.RegisteredCalls claim pk header page doc doc' ts xs us ys)
    (tally : Accounting.tally ts + Accounting.tally us ≤ 2^38) :
    Funded (env.replay pk a vms allowed) cfg obj pk a w claim := by
  have starts := order.start (doc := doc) chosen ok calls one two
  obtain ⟨left,right⟩ := ok.sized init calls.columns calls.adaptation calls.verifier claim
  have room := Accounting.budget ok calls.events one two read
    (left.bounds (b := true) (task := l) (d := doc) ok.first)
    (right.bounds (b := false) (task := r) (d := doc') ok.second) tally
  have proof := ok.checked calls.methods init cursor full_limit one two starts room read
  refine ⟨page,rot.bytes,sw.bytes,_,proof,ok.ran init read.key starts room,?_⟩
  have main := Accounting.count (b := true) (task := l) (one.trace calls.events).1
    read.rotation.draws ok.first.done ok.first.room
  have key := Accounting.count (b := false) (task := r) (two.trace calls.events).1
    read.switching.draws ok.second.done ok.second.room
  have estimate := Submission.estimate proof
  change _ ≤ 3*(xs.length + ys.length) + 19304748 at estimate
  exact (Nat.add_le_add_left estimate 7).trans (by omega)

end Interface

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
