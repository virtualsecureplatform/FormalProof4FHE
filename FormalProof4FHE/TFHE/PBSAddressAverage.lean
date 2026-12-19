module
public import FormalProof4FHE.TFHE.PBSAddressRate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
def slack₁ : ℝ := 630*(5/128)^2/8
def slack₂ : ℝ := 394*(5/64)^2/8

theorem binary :
    (𝔼 x : BinaryKey, Real.exp (left x)) ≤ Real.exp slack₁ := by
  have h := low_mgf_key.mgf_le (5/128)
  rw [ProbabilityTheory.mgf,uniform,integral_smul_measure,integral_count,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,← div_eq_inv_mul] at h
  rw [Fintype.expect_eq_sum_div_card]
  refine h.trans_eq ?_
  unfold slack₁
  push_cast
  congr 1
  ring

theorem ternary :
    (𝔼 y : TernaryKey, Real.exp (right y)) ≤ Real.exp slack₂ :=
  Tilt.suffix (5/64)

def bill (d : ℕ) := 2 * Real.exp (base d + slack₁ + slack₂)

theorem average (d : ℕ) : (𝔼 k : Secret, price d k) ≤ bill d := by
  have he : (𝔼 x : BinaryKey, (1 + Real.exp (left x))) ≤ 2 * Real.exp slack₁ := by
    rw [Finset.expect_add_distrib,Fintype.expect_const,two_mul]
    exact add_le_add (Real.one_le_exp (by unfold slack₁;positivity)) binary
  rw [← Finset.univ_product_univ,Finset.expect_product]
  simp only [price,← Finset.mul_expect,← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul he ternary
      (Finset.expect_nonneg fun _ _ => (Real.exp_pos _).le) (by positivity))
    (Real.exp_pos (base d)).le).trans_eq ?_
  rw [bill,Real.exp_add,Real.exp_add]
  ring
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
