module
public import FormalProof4FHE.TFHE.PBSLevelSixTail
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.LevelSix
open Double Triple.Dormant Transcript Harmonic
open scoped Classical
open MixedCount (C point useful count pool odd)
open TwoWeights (tuned)
open Letters (places)
variable {n : ℕ}
set_option exponentiation.threshold 26000

open Rotor (rich)
open Arc (spelling)
def signCost (b : Rotor.C) : ℚ := (1/112)^outside b

theorem sign_total : ∑ b, signCost b = (587/112:ℚ) := by decide +kernel

theorem total_cost (n : ℕ) :
    (∑ v : Fin n → Rotor.C, (1/112:ℚ)^rest v) = (587/112:ℚ)^n := by
  have he := Fintype.prod_sum (fun (_ : Fin n) => signCost)
  simp only [sign_total,Finset.prod_const,Finset.card_univ,Fintype.card_fin] at he
  simp only [rest,← Finset.prod_pow_eq_pow_sum]
  exact he.symm


def short (n : ℕ) := Finset.univ.filter fun v : Fin n → Rotor.C => rest v ≤ 250

def wide (n : ℕ) :=
  ((Finset.univ ×ˢ short n).image spelling).filter rich

theorem short_bound (n : ℕ) :
    ((short n).card:ℚ) ≤ 112^250 * (587/112:ℚ)^n := by
  rw [←total_cost]
  have he : ((short n).card:ℚ) = ∑ _ ∈ short n, (1:ℚ) := by simp
  rw [he]
  refine le_trans (b := (112:ℚ)^250 * ∑ v ∈ short n, (1/112:ℚ)^rest v) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    rw [one_div,inv_pow,←div_eq_mul_inv,one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (Finset.mem_filter.mp hb).2
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity))
    (by positivity)

theorem cheap (hn : n ≤ 5517) : (wide n).card ≤ 2^14892 := by
  have he := (Finset.card_filter_le _ rich).trans
    (Finset.card_image_le (s := Finset.univ ×ˢ short n) (f := spelling))
  rw [Finset.card_product,Finset.card_univ,Fintype.card_fin] at he
  refine he.trans ?_
  have hg := (short_bound n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 587/112) hn)
      (by positivity))
  have hu : (32:ℚ) * (short n).card ≤ 2^14892 :=
    (mul_le_mul_of_nonneg_left hg (by norm_num : (0:ℚ) ≤ 32)).trans (by decide +kernel)
  exact_mod_cast hu
end Circuit.LevelSix
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
