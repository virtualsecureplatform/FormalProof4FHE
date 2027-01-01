module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixScan

@[expose] public section
/-! Reuse the completed review whenever the replay fits the verification allowance. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open Filter
open HayateWide (Reads)
open Wire (Bytes)
open ByteOracle (Address)
open InputIndexedOracle (World)
open ByteOracle.Xof (table)
open ByteOracle.Xof.Deferred.Packed (RawStream)
open ByteOracle.Xof.Deferred.Packed
open ByteOracle.Xof.Deferred.Packed.Adaptive
open Submission (full)
namespace Caller.Capped
open MachineCode.Queries (visited visited_bind visited_length)
variable {α T X Y : Type} {w : World} {n d L : ℕ} {x : X} {y : Y}
    {xs ys zs : List Bytes} {p : Program L X} {q : Program L (Option X)}
open ByteOracle (Outer)
open HayateCallList (effective)
open Audit (Flag Clear indices entries)
variable {i : Outer full} {ds other : List (Outer full)} {m k : ℕ}
    {l : Circuit.Replay.Rotation k} {r : Circuit.Replay.Key k}
    {log : CallLog α} {left right : ArgumentsAt α}
    {run : Program full (Option (CallLog α))}
open ByteOracle.Xof (response)
open HayateDesign (Setup)
open HayateRustCalls (Value)
open HayateStatementWords (Key)
variable {cfg : Suite l r} {a : Setup} {pk : Key} {ctx : Contexts}
    {obj : Setup → Bool → Value α} {pre : List Bytes}
def finish (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup)
    (pre : List Bytes) : Option (Option (CallLog α)) × List Bytes →
    Program full (Option (Report full l r))
  | (some (some log),ks) =>
      if log.charge ≤ cap then CallLog.screen cfg obj a pre log else recover l r ks
  | (_,ks) => recover l r ks

def process (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup)
    (pre : List Bytes) (run : Program full (Option (CallLog α))) :=
  (inspect run).bind (finish cfg obj a pre)

/-- The completed review pays for its evaluator path. An early flag
requires only the bounded reader, independent of the length of the tail. -/
def Review (cfg : Suite l r) (obj : Setup → Bool → Value α) (ctx : Contexts)
    (a : Setup) (pk : Key) (w : World) (log : CallLog α) :=
  (log.charge ≤ cap ∧ log.Reviewed cfg obj ctx a pk w) ∨
    ((∃ left right xs ys, log = CallLog.pair left right xs ys) ∧ early w log)

theorem affordable (small : log.charge ≤ cap) : log.within := by
  unfold CallLog.within
  unfold cap quota at small
  omega

theorem Review.normal (proof : Review cfg obj ctx a pk w log) (small : log.charge ≤ cap) :
    log.Reviewed cfg obj ctx a pk w := by
  rcases proof with h | ⟨⟨left,right,xs,ys,same⟩,bad⟩
  · exact h.2
  exact CallLog.flagged (affordable small) (early_flag same bad)

def Paid (cfg : Suite l r) (pk : Key) (a : Setup) (w : World) (d : ℕ)
    (p : Program full (Option (Report full l r))) :=
  ∃ report, (p.eval w d).result (table full w) = some report ∧
    After.exposed cfg pk a (table full w) report ∧
    7 + 2113565 + (p.eval w d).cost (table full w) ≤ 2^40

theorem completed (read : (run.eval w d).result (table full w) = some log)
    (room : (run.eval w d).cost (table full w) ≤ log.charge) (small : log.charge ≤ cap)
    {report : Report full l r}
    (got : ((CallLog.screen cfg obj a pre log).eval w d).result (table full w) = some report)
    (exposed : After.exposed cfg pk a (table full w) report)
    (cost : 7 + 2113565 + log.charge +
      ((CallLog.screen cfg obj a pre log).eval w d).cost (table full w) ≤ 2^40) :
    Paid cfg pk a w d (process cfg obj a pre run) := by
  have eq : finish cfg obj a pre (((inspect run).eval w d).result (table full w)) =
      CallLog.screen cfg obj a pre log := by
    rw [inspected,ite_eq_left (room.trans small),read,finish,ite_eq_left small]
  obtain ⟨result,charge⟩ := evaluated_bind (inspect run) eq
  refine ⟨report,result.trans got,exposed,?_⟩
  have le := (inspect_cost run w d).trans_le ((min_le_left ..).trans room)
  rw [Nat.add_assoc] at cost
  exact (Nat.add_le_add_left (charge.trans_le (Nat.add_le_add_right le _)) _).trans cost
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
