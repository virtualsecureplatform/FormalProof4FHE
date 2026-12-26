module
public import FormalProof4FHE.TFHE.PBSPriorityTimeline
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Priority
open Double Triple.Dormant Fiber
set_option exponentiation.threshold 8192

variable (k : ℕ)
def budget (g : ℕ) := 140/41 * toll k (g-1)

theorem toll_nonneg (g : ℕ) : 0 ≤ toll k g := Real.sqrt_nonneg _
theorem budget_nonneg (g : ℕ) : 0 ≤ budget k g :=
  mul_nonneg (by norm_num) (toll_nonneg _ _)

theorem toll_sq (m : ℕ) : toll k m ^ 2 = expense (spanSize k m) :=
  Real.sq_sqrt (expense_nonneg (by unfold spanSize;positivity))

theorem double_sq (m : ℕ) : toll k (m+1)^2 = 2 * toll k m ^ 2 := by
  rw [toll_sq,toll_sq,expense,expense,spanSize,spanSize,pow_succ]
  ring

theorem addition (m : ℕ) (hm : 1 ≤ m) :
    budget k m + toll k m ≤ budget k (m+1) := by
  have hx : toll k m ^ 2 = 2 * toll k (m-1)^2 := by
    convert double_sq k (m-1) using 2
    rw [Nat.sub_add_cancel hm]
  have he : 140 * toll k (m-1) ≤ 99 * toll k m := by
    apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (toll_nonneg k m))
    rw [mul_pow,mul_pow,hx]
    linarith only [sq_nonneg (toll k (m-1))]
  rw [budget,budget,Nat.add_sub_cancel]
  linarith

theorem budget_mono : Monotone (budget k) := by
  apply monotone_nat_of_le_succ
  intro m
  by_cases h : 1 ≤ m
  · exact (le_add_of_nonneg_right (toll_nonneg _ _)).trans (addition k m h)
  rw [show m = 0 by omega]
  exact le_rfl
end Circuit.Priority
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
