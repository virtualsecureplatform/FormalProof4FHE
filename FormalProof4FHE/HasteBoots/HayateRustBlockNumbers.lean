module
public import FormalProof4FHE.HasteBoots.HayateRustSource.Blocks

@[expose] public section
/-!
# Unique block positions in the release verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustBlockNumbers

open HayateRustSource HayateRustMir
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i n : Nat} {bb : Block} {bs : List Block}
/-- Check adjacent block numbers once, including gaps left by
    unreachable code, and derive the result of each lookup. -/
def ascending : Nat → List Block → Bool
  | _,[] => true
  | n,b :: bs => decide (n ≤ b.number) && ascending (b.number+1) bs

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 52000 in
theorem verified : (List.range count).all (fun i => ascending 0 (methods i).blocks) = true := by
  decide +kernel

set_option maxHeartbeats 24000000 in
set_option maxRecDepth 52000 in
theorem total : ((List.range count).map (fun i => (methods i).blocks.length)).sum = 9930 := by
  decide +kernel
theorem ordered (top : i < count) : ascending 0 (methods i).blocks = true :=
  List.all_eq_true.mp verified i (List.mem_range.mpr top)

theorem bound (ok : ascending n bs = true) (mem : bb ∈ bs) : n ≤ bb.number := by
  induction bs generalizing n with
  | nil => cases mem
  | cons x xs ih =>
    rw [ascending,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp mem with rfl|tail
    · exact ok.1
    exact Nat.le_trans ok.1 (Nat.le_of_lt (ih ok.2 tail))

theorem distinct (ok : ascending n bs = true) : (bs.map Block.number).Nodup := by
  induction bs generalizing n with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have next := (Bool.and_eq_true_iff.mp ok).2
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih next⟩
    intro mem
    obtain ⟨bb,inside,eq⟩ := List.mem_map.mp mem
    exact (Nat.ne_of_lt (bound next inside)) eq.symm
theorem selected (ok : ascending n bs = true) (mem : bb ∈ bs) :
    bs.find? (fun b => b.number == bb.number) = some bb := by
  induction bs generalizing n with
  | nil => cases mem
  | cons b bs ih =>
    have next := (Bool.and_eq_true_iff.mp ok).2
    rcases List.mem_cons.mp mem with rfl|tail
    · simp
    · have neq : b.number ≠ bb.number := Nat.ne_of_lt (bound next tail)
      simp [neq,ih next tail]

theorem lookup (top : i < count) (mem : bb ∈ (methods i).blocks) :
    (methods i).blocks.find? (fun b => b.number == bb.number) = some bb :=
  selected (ordered top) mem
end
end FormalProof4FHE.HasteBoots.HayateRustBlockNumbers
