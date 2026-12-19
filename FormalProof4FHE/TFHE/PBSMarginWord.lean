module
public import FormalProof4FHE.TFHE.PBSTicketCount
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
def q : ℝ := 9/32

theorem centered (a : ℝ) :
    (𝔼 x, Real.exp (a * (powerOf x - 𝔼 y, powerOf y))) ≤ Real.exp (a^2/8) := by
  have hb : ∀ᵐ x ∂uniform Word, powerOf x ∈ Set.Icc (0:ℝ) 1 :=
    Filter.Eventually.of_forall fun x => Spectral.power_range x
  have h := (hasSubgaussianMGF_of_mem_Icc (measurable_of_countable powerOf).aemeasurable hb).mgf_le a
  rw [ProbabilityTheory.mgf,uniform,integral_smul_measure,integral_count,ENNReal.toReal_inv,
    ENNReal.toReal_natCast,smul_eq_mul,← div_eq_inv_mul] at h
  simp only [integral_smul_measure,integral_count,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,← div_eq_inv_mul] at h
  simp only [Fintype.expect_eq_sum_div_card]
  refine h.trans_eq ?_
  norm_num
  ring_nf

def cost : ℝ := q*(333334/1000000) + q^2/8

def term (z : ℤ) (x : Word) :=
  q * ((Fourier.signed ((x.val:ℤ) + z):ℝ)^2/2^62)

theorem mean (z : ℤ) :
    (𝔼 x, Real.exp (term z x)) ≤ Real.exp cost := by
  have he (x) : term z x = q * powerOf (addWord (z+2^31) x) := by
    have h := Spectral.translated z x
    unfold Spectral.term at h
    unfold term
    rw [show (Fourier.signed ((x.val:ℤ) + z):ℝ)^2/2^62 = _ from
      (div_left_inj' (show (32:ℝ) ≠ 0 by norm_num)).mp h]
  rw [Fintype.expect_equiv (addWord (z+2^31)) _ (fun x => Real.exp (q * powerOf x))
    (fun x => by rw [he])]
  let m := 𝔼 y, powerOf y
  have hx (x) : q*powerOf x = q*m + q*(powerOf x-m) := by ring
  simp only [hx,Real.exp_add,← Finset.mul_expect]
  refine (mul_le_mul_of_nonneg_left (centered q) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  exact add_le_add (mul_le_mul_of_nonneg_left Spectral.power_mean (by norm_num [q])) le_rfl
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
