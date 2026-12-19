module
public import FormalProof4FHE.TFHE.PBSOverflowMass
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Overflow
open Triple.Dormant
variable {Y J : Type} [Fintype Y]

/-- Projecting a set forward by any function can only decrease
its size. In particular injectivity is never required. -/
theorem image (B : Y → Prop) (g : Y → Y) :
    (𝔼 y, flag (∃ z, B z ∧ g z = y)) ≤ 𝔼 z, flag (B z) := by
  classical
  rw [Fintype.expect_eq_sum_div_card,Fintype.expect_eq_sum_div_card]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine le_trans (b := ∑ y, ∑ z, if g z = y then flag (B z) else 0) ?_ ?_
  · refine Finset.sum_le_sum fun y _ => ?_
    have hh (z : Y) (hz : z ∈ Finset.univ) :
        0 ≤ if g z = y then flag (B z) else (0:ℝ) := by split <;> simp [flag_nonneg]
    by_cases h : ∃ z, B z ∧ g z = y
    · rw [flag_true h]
      obtain ⟨z,hz,he⟩ := h
      refine le_trans ?_ (Finset.single_le_sum hh (Finset.mem_univ z))
      rw [ite_eq_left he,flag_true hz]
    rw [flag_false h]
    exact Finset.sum_nonneg hh
  rw [Finset.sum_comm]
  simp

theorem union (L : Finset J) (B : J → Y → Prop) (g : J → Y → Y) :
    (𝔼 y, flag (∃ i ∈ L, ∃ z, B i z ∧ g i z = y)) ≤ ∑ i ∈ L, 𝔼 z, flag (B i z) := by
  refine le_trans (b := 𝔼 y, ∑ i ∈ L, flag (∃ z, B i z ∧ g i z = y)) ?_ ?_
  · refine Finset.expect_le_expect fun y _ => ?_
    by_cases h : ∃ i ∈ L, ∃ z, B i z ∧ g i z = y
    · rw [flag_true h]
      obtain ⟨i,hi,he⟩ := h
      refine le_trans ?_ (Finset.single_le_sum (fun j _ => flag_nonneg
        (∃ z, B j z ∧ g j z = y)) hi)
      rw [flag_true he]
    rw [flag_false h]
    exact Finset.sum_nonneg fun _ _ => flag_nonneg _
  rw [Finset.expect_sum_comm]
  exact Finset.sum_le_sum fun _ _ => image _ _
end Circuit.Overflow
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
