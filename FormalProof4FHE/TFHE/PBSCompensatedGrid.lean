module
public import FormalProof4FHE.TFHE.PBSCompensatedSplit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Compensated
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Margin (size weight)
open Margin (weight_positive compensate weight_le unit_upper)
variable (u : Rate)
theorem grid {z : Row stock → Poly} {f : Block → Poly} {d : ℤ}
    (h : Punctured z f 8 d) (hd : 0 ≤ d) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 W, Real.exp ((maskUnit u*262144)*Primitive.score w (f W))) ≤
      Real.exp (weight w * (price (maskUnit u) 8 d + 1/2^50)) := by
  by_cases h₀ : w = 0
  · simp [h₀,Margin.weight,Primitive.score]
  refine (total u h w hw).trans (compensate _ _ (weight_positive _ h₀) ?_)
  have hx := mask_pos u
  unfold price
  norm_num
  positivity

theorem startup (w : Poly) (hw : ∀ j, |w j| ≤ 1) (d : ℝ) :
    weight w * (price (maskUnit u) 8 (d+64) + 1/2^50) ≤
      weight w * (price (maskUnit u) 8 d + 1/2^50) + 1/2 := by
  have h₁ := mul_le_mul_of_nonneg_left (weight_le w hw) (mask_pos u).le
  unfold price
  linarith only [h₁,unit_upper u]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
