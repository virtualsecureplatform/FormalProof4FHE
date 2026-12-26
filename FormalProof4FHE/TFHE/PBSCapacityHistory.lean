module
public import FormalProof4FHE.TFHE.PBSCapacityBound
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Capacity
open Double Triple.Dormant Fiber

variable {X Y : Type} [Fintype X]

open Classical in
/-- Number of original tables matching the entire observed prefix. -/
def tables (w : X) (fs : List (X → Y)) :=
  (Finset.univ.filter fun u => ∀ f ∈ fs, f u = f w).card

theorem tables_pos (w : X) (fs : List (X → Y)) : 1 ≤ tables w fs := by
  classical
  exact Finset.card_pos.mpr ⟨w,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ _ => rfl⟩⟩

theorem tables_le (w : X) (fs : List (X → Y)) (f : X → Y) :
    tables w (f::fs) ≤ tables w fs := by
  classical
  apply Finset.card_le_card
  intro u hu
  obtain ⟨h,he⟩ := Finset.mem_filter.mp hu
  exact Finset.mem_filter.mpr ⟨h,fun g hg => he g (List.mem_cons_of_mem f hg)⟩

/-- Count the steps at which the conditional mass of the realized
answer, given all previous answers, is at most 2^(-b). -/
def thin (b : ℕ) (w : X) : List (X → Y) → ℕ
  | [] => 0
  | f::fs => (if 2^b * tables w (f::fs) ≤ tables w fs then 1 else 0) + thin b w fs

theorem telescope (b : ℕ) (w : X) (fs : List (X → Y)) :
    2^(b * thin b w fs) * tables w fs ≤ Fintype.card X := by
  classical
  induction fs with
  | nil => simp [thin,tables]
  | cons f fs ih =>
    rw [thin]
    split
    next hh =>
      rw [Nat.mul_add,Nat.mul_one,Nat.add_comm b,pow_add,Nat.mul_assoc]
      exact (Nat.mul_le_mul_left _ hh).trans ih
    rw [Nat.zero_add]
    exact (Nat.mul_le_mul_left _ (tables_le w fs f)).trans ih

theorem cost (b : ℕ) (w : X) (fs : List (X → Y)) {k : ℕ}
    (hc : Fintype.card X ≤ 2^k) : b * thin b w fs ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.le_mul_of_pos_right _ (tables_pos w fs)).trans ((telescope b w fs).trans hc)

end Circuit.Capacity
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
