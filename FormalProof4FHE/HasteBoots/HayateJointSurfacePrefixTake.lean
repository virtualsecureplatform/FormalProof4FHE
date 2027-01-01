module
public import FormalProof4FHE.HasteBoots.HayateJointSurfacePrefixLimit

@[expose] public section
/-! Retain every early exception after allowing for the two projected opening readers. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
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
/-- The difference in lengths bounds the number of interleaved
requests before *any* ordinary prefix, even with repeated addresses. -/
theorem take_sublist {A : Type} {as bs : List A} (sub : as.Sublist bs)
    (room : n + bs.length ≤ m + as.length) :
    (as.take n).Sublist (bs.take m) := by
  induction sub generalizing n m with
  | slnil => simp
  | cons a sub ih =>
    rw [List.length_cons] at room
    have le := sub.length_le
    cases m with
    | zero => omega
    | succ m =>
      rw [List.take_succ_cons]
      exact .cons a (ih (by omega))
  | cons_cons a sub ih =>
    simp only [List.length_cons] at room
    have le := sub.length_le
    cases n with
    | zero => simp
    | succ n =>
      cases m with
      | zero => omega
      | succ m =>
        rw [List.take_succ_cons,List.take_succ_cons]
        exact .cons_cons a (ih (by omega))

theorem indices_sublist (sub : xs.Sublist ys) : (indices xs).Sublist (indices ys) :=
  (sub.filter _).filterMap _

theorem flag_more (sub : ds.Sublist other) (flag : Flag (entries w ds) i) :
    Flag (entries w other) i := by
  have keep : entries w ds ⊆ entries w other := (sub.map _).subset
  obtain ⟨u,mem,bad⟩ := flag
  refine ⟨u,keep mem,?_⟩
  rcases bad with short|⟨j,v,seen,stop⟩
  · exact .inl short
  exact .inr ⟨j,v,keep seen,stop⟩

theorem clear_sub (ok : Clear w other) (sub : ds.Sublist other) : Clear w ds := by
  rintro ⟨i,flag⟩
  exact ok ⟨i,flag_more sub flag⟩

def early (w : World) (log : CallLog α) := ¬Clear w (indices ((listed log).take quota))

theorem seen_early (same : log = CallLog.pair left right xs ys)
    (sub : (listed log).Sublist zs) (room : zs.length ≤ log.charge)
    (bad : early w log) : ¬Clear w (indices (zs.take cap)) := by
  have pay : log.charge = (listed log).length + 2^31 := by
    rw [same,CallLog.pair_charge,listed_pair,List.length_append]
  intro clear
  apply bad
  exact clear_sub clear (indices_sublist (take_sublist sub (by unfold cap;omega)))

theorem early_flag (same : log = CallLog.pair left right xs ys) (bad : early w log) :
    ¬Clear w log.checkedDraws := by
  have eq : indices (listed log) = log.checkedDraws := by
    rw [same,CallLog.pair_draws,listed_pair]
    simp only [indices,effective,List.filter_append,List.filterMap_append]
  intro clear
  rw [←eq] at clear
  exact bad (clear_sub clear (indices_sublist (List.take_sublist ..)))
end Caller.Capped

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
