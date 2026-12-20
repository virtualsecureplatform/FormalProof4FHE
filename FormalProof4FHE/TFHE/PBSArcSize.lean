module
public import FormalProof4FHE.TFHE.PBSArcMenu
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Arc
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open Quarter (gain scale)
open Rotor (C point)
variable {n : ℕ}
set_option exponentiation.threshold 26000

theorem number (n : ℕ) :
    ((choices n).card:ℝ) ≤ (2^2244)^4 * (75/32:ℝ)^n := by
  have he : ((choices n).card:ℝ) = ∑ _ ∈ choices n, (1:ℝ) := by simp
  rw [he]
  refine le_trans (b := (2^2244:ℝ)^4 * ∑ b ∈ choices n, (scale (tuple b))⁻¹^4) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [←mul_pow,←div_eq_mul_inv]
    exact one_le_pow₀ ((one_le_div (Quarter.scale_pos _)).mpr (Finset.mem_filter.mp hb).2.le)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans ?_ (total_fee n)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => pow_nonneg (inv_nonneg.mpr (Quarter.scale_pos _).le) _)

theorem card (hn : n ≤ 5517) : (menu n).card ≤ 2^15756 := by
  have hh : (menu n).card ≤ (choices n).card :=
    (Finset.card_filter_le _ _).trans Finset.card_image_le
  refine hh.trans ?_
  have hu := (number n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 75/32) hn)
      (by positivity))
  have he : ((choices n).card:ℝ) ≤ 2^15756 := hu.trans (by norm_num)
  exact_mod_cast he
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
