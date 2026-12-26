module
public import FormalProof4FHE.TFHE.PBSArcOutliers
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
open Letters (places)
open Rotor (rich times odd)
variable (q : Tuple n) (a : C) (v : Fin n → C)

def short (n : ℕ) := Finset.univ.filter fun v : Fin n → C => rest v ≤ 264

def spelling (x : C × (Fin n → C)) : Tuple n := fun j => point (x.1 * x.2 j)
def rare (n : ℕ) :=
  ((Finset.univ ×ˢ short n).image spelling).filter OctSum.repeated

theorem short_bound (n : ℕ) :
    ((short n).card:ℚ) ≤ 160^264 * (509/160:ℚ)^n := by
  rw [←total_cost]
  have he : ((short n).card:ℚ) = ∑ _ ∈ short n, (1:ℚ) := by simp
  rw [he]
  refine le_trans (b := (160:ℚ)^264 * ∑ v ∈ short n, (1/160:ℚ)^rest v) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [one_div,inv_pow,←div_eq_mul_inv,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hb).2
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity))
    (by positivity)

theorem cheap (hn : n ≤ 5517) : (rare n).card ≤ 2^11150 := by
  have he := (Finset.card_filter_le _ OctSum.repeated).trans
    (Finset.card_image_le (s := Finset.univ ×ˢ short n) (f := spelling))
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at he
  refine he.trans ?_
  have hg := (short_bound n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 509/160) hn)
      (by positivity))
  have hu : (32:ℚ) * (short n).card ≤ 2^11150 :=
    (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℚ) ≤ 32)).trans (by decide +kernel)
  exact_mod_cast hu
end Circuit.Arc
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
