module
public import FormalProof4FHE.TFHE.PBSTiltBinary
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy
open Circuit

theorem suffix (u : ℝ) :
    (𝔼 y : TernaryKey, Real.exp (u * suffixDeviation y)) ≤ Real.exp (394*u^2/8) := by
  have h := suffix_mgf_key.mgf_le u
  rw [ProbabilityTheory.mgf,uniform,integral_smul_measure,integral_count,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,← div_eq_inv_mul] at h
  rw [Fintype.expect_eq_sum_div_card]
  exact h.trans_eq (by push_cast; congr 1; ring)

def quadratic : ℝ := α + 394*α^2/8
def linear : ℝ := β + 788*α/3
def offset : ℝ := linear / (2*quadratic)
def premium : ℝ := cap quadratic 630 (315+offset) - quadratic*offset^2

theorem charge_split (x : BinaryKey) (y : TernaryKey) :
    charge (secret (x,y)) =
      α*lowWeight x * suffixDeviation y + (α*(lowWeight x:ℝ)^2 + linear*lowWeight x) := by
  rw [charge,high_split]
  change α * lowWeight x * ((↑(lowWeight x + ternaryWeight y)):ℝ) + β * lowWeight x = _
  rw [Nat.cast_add,suffixDeviation,linear]
  ring

theorem suffix_mean (x : BinaryKey) :
    (𝔼 y : TernaryKey, Real.exp (charge (secret (x,y)))) ≤
      Real.exp (quadratic*(lowWeight x:ℝ)^2 + linear*lowWeight x) := by
  simp only [charge_split]
  rw [← show (𝔼 y, Real.exp (α * lowWeight x * suffixDeviation y)) * Real.exp (α*(lowWeight x:ℝ)^2 + linear*lowWeight x) = (𝔼 y, Real.exp (α*lowWeight x * suffixDeviation y + (α*(lowWeight x:ℝ)^2 + linear*lowWeight x))) by
    rw [Finset.expect_mul]; simp only [← Real.exp_add]]
  refine (mul_le_mul_of_nonneg_right (suffix (α * lowWeight x)) (by positivity)).trans_eq ?_
  rw [← Real.exp_add,quadratic]
  congr 1
  ring

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
