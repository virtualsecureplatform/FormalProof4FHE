module
public import FormalProof4FHE.TFHE.PBSPreciseWide
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Grouped
open Double Triple.Dormant Fiber Smooth Rectangle Exposure
variable {α β : Type} [Fintype α] [DecidableEq β]

theorem tally (A : Finset β) (x : β) :
    flag (x ∈ A) = ∑ b ∈ A, flag (x = b) := by
  classical
  by_cases h : x ∈ A
  · rw [Finset.sum_eq_single_of_mem x h,flag_true rfl,flag_true h]
    exact fun b _ hb => flag_false (Ne.symm hb)
  rw [flag_false h,Finset.sum_eq_zero fun b hb => flag_false (show x ≠ b from
    fun he => h (he.symm ▸ hb))]

theorem overlap (A : Finset β) (x y : β) :
    (∑ b ∈ A, flag (x = b) * flag (y = b)) ≤ flag (x = y) := by
  classical
  by_cases h : x ∈ A
  · rw [Finset.sum_eq_single_of_mem x h,flag_true rfl,one_mul]
    · exact (congrArg flag (propext eq_comm)).le
    exact fun b _ hb => by rw [flag_false (Ne.symm hb),zero_mul]
  rw [Finset.sum_eq_zero fun b hb => by rw [flag_false (show x ≠ b from
    fun he => h (he.symm ▸ hb)),zero_mul]]
  exact flag_nonneg _

/-- Test all target values at once. Even if different subsets
yield the same value, that value is counted only once. -/
theorem many (A : Finset β) (f : α → β) :
    (𝔼 u, flag (f u ∈ A))^2 ≤ (A.card:ℝ) * 𝔼 u, 𝔼 w, flag (f u = f w) := by
  simp only [tally,Finset.expect_sum_comm]
  have h := Finset.sum_mul_sq_le_sq_mul_sq A (fun _ => (1:ℝ)) (fun b => 𝔼 u, flag (f u = b))
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [sq,Finset.expect_mul,Finset.mul_expect,← Finset.expect_sum_comm]
  exact Finset.expect_le_expect fun u _ => Finset.expect_le_expect fun w _ => (overlap A (f w) (f u)).trans_eq
    (congrArg flag (propext eq_comm))
end Circuit.Grouped
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
