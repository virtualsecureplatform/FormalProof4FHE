module
public import FormalProof4FHE.TFHE.PBSRenewalLadder
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Renewal
open Triple.Dormant Energy
variable (rows : RowLaws stock) (t : Twiddles) (b : Fin 1 → Bool)
  (g : ℕ) {d : ℕ} {a q h : ℝ}

theorem saturation (hg : 2^40 ≤ g+1) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  refine (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans ?_
  rw [probReal_univ]
  rw [←mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
  exact_mod_cast hg

theorem all (hc : covers d a q) (hh : 0 ≤ h) (hb : 8357 + 2^39*h ≤ q)
    (he : running rows t b d (min g (2^40)) h) :
    (stockLaw rows 1).real (Set.ofPred (Tilt.failure b t d (chain (g+1)))) ≤
      (g+1:ℕ)*(1/2^40) := by
  by_cases hg : 2^40 ≤ g+1
  · exact saturation rows t b g hg
  have ht : g ≤ 2^40 := by omega
  rw [min_eq_left ht] at he
  refine certified rows t b g hc ((up_to rows t b d g h hh he).trans ?_)
  have hx : (g:ℝ) ≤ 2^40 := by exact_mod_cast ht
  have hn := Nat.cast_nonneg (α := ℝ) g
  linarith only [mul_le_mul_of_nonneg_left hb hn,
    mul_le_mul_of_nonneg_left hx (mul_nonneg hn hh)]
end Circuit.Renewal
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
