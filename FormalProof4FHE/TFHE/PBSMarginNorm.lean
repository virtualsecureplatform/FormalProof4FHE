module
public import FormalProof4FHE.TFHE.PBSMarginBlock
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
open Spectral (rms)

theorem magnitude (a : Row stock → Poly) (h : ∀ r j, |(a r j:ℝ)| ≤ 32) :
    size a ≤ 6291456 := by
  unfold size
  refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Row stock => (1024:ℝ)*1024) ?_).trans ?_
  · intro r _
    refine (Finset.sum_le_sum (g := fun _ : Index => (32:ℝ)^2) ?_).trans ?_
    · intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h _ _) _
    rw [Finset.sum_const,Finset.card_univ,show Fintype.card Index = 1024 from Fintype.card_fin _,nsmul_eq_mul]
    norm_num
  norm_num [Row,stock,tfhepp]

theorem paired (a b : Row stock → Poly) :
    Spectral.total a b ^ 2 ≤ (size a/1024)*(size b/1024) := by
  have hx := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun r => rms (a r)) (fun r => rms (b r))
  simp only [Spectral.square,←Finset.sum_div] at hx
  exact hx

theorem nonneg (a : Row stock → Poly) : 0 ≤ size a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem amplitude (a b : Row stock → Poly) (ha : size a ≤ 6291456)
    (hb : size b ≤ 2496 * 2^62) : Spectral.allowance a b < 9 := by
  have hp : Spectral.total a b ≤ 262900000000 := by
    apply le_of_sq_le_sq _ (by norm_num)
    refine (paired a b).trans ((mul_le_mul
      (div_le_div_of_nonneg_right ha (by norm_num : (0:ℝ) ≤ 1024))
      (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 1024))
      (div_nonneg (nonneg _) (by norm_num)) (by norm_num)).trans ?_)
    norm_num
  rw [Spectral.allowance]
  refine lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left hp Spectral.factor_bounds.1)
    (le_refl (1/2:ℝ))) ?_
  linarith only [Spectral.factor_bounds.2]
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
