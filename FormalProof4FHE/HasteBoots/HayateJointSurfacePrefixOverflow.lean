module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixProcess

@[expose] public section
/-! Use only a bounded prefix to expose a retry, including when the final log is too large. -/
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
/-- A log above the allowance can still be handled even if the reader
uses fewer than the allowance of queries. Charge and cost are distinct. -/
theorem overflow (read : (run.eval w d).result (table full w) = some log)
    (large : ¬log.charge ≤ cap)
    (bad : ¬Clear w (indices ((requests run w d).take cap)))
    (cfg : Suite l r) (obj : Setup → Bool → Value α) (a : Setup) (pk : Key) (pre : List Bytes) :
    Paid cfg pk a w d (process cfg obj a pre run) := by
  have eq : finish cfg obj a pre (((inspect run).eval w d).result (table full w)) =
      recover l r ((requests run w d).take cap) := by
    rw [inspected,read]
    split
    · rw [finish,ite_eq_right large]
    rfl
  obtain ⟨result,charge⟩ := evaluated_bind (inspect run) eq
  obtain ⟨report,reported,exposed,cost⟩ := recover_flag bad cfg a pk d
  refine ⟨report,result.trans reported,exposed,?_⟩
  have head := (inspect_cost run w d).trans_le (min_le_right ..)
  have tail := cost.trans (List.length_take_le ..)
  have bound := charge.trans_le (Nat.add_le_add head tail)
  refine (Nat.add_le_add_left bound _).trans ?_
  unfold cap quota
  omega

theorem audited (h : Observed run w log) (ok : Review cfg obj ctx a pk w log) :
    ∀ᶠ d in atTop, Paid cfg pk a w d (process cfg obj a (CallLog.prefixQueries ctx a pk w) run) := by
  by_cases small : log.charge ≤ cap
  · obtain ⟨report,n,review,seen,size⟩ := ok.normal small
    filter_upwards [h,review] with d success pass
    exact completed success.1 success.2.1 small pass.1 seen
      ((Nat.add_le_add_left pass.2 _).trans size)
  rcases ok with ⟨enough,_⟩|⟨⟨left,right,xs,ys,same⟩,flag⟩
  · exact (small enough).elim
  filter_upwards [h] with d success
  have paid : (requests run w d).length ≤ log.charge := by
    rw [requests,visited_length]
    exact success.2.1
  have caught := seen_early same success.2.2 paid flag
  exact overflow success.1 small caught cfg obj a pk _
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
