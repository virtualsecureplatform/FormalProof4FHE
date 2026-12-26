module
public import FormalProof4FHE.TFHE.PBSMarginSplit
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
variable (u : Rate)

def maskCost := price (maskUnit u) 8 16 + 1/2^50

theorem positive : 0 < maskCost u := by
  have hx := mask_pos u
  unfold maskCost price
  norm_num
  positivity

def exponent (w : Poly) := weight w * maskCost u

theorem exponent_nonneg (w : Poly) : 0 ≤ exponent u w :=
  mul_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (positive u).le

theorem compensate (a x : ℝ) (h : 1 ≤ a) (hx : 0 ≤ x) :
    Real.exp (a*x) + 1/2^50 ≤ Real.exp (a*(x+1/2^50)) := by
  have ha : 0 ≤ a := zero_le_one.trans h
  have he := Real.one_le_exp (mul_nonneg ha hx)
  rw [mul_add,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos _).le)
  linarith only [mul_le_mul he h zero_le_one (Real.exp_pos _).le]

theorem grid {z : Row stock → Poly} {f : Block → Poly} {d : ℤ}
    (h : Punctured z f 8 d) (hd : 0 ≤ d) (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    (𝔼 W, Real.exp ((maskUnit u*262144)*Primitive.score w (f W))) ≤
      Real.exp (weight w * (price (maskUnit u) 8 d + 1/2^50)) := by
  by_cases h₀ : w = 0
  · simp [h₀,weight,Primitive.score]
  refine (total u h w hw).trans (compensate _ _ (weight_positive _ h₀) ?_)
  have hx := mask_pos u
  unfold price
  norm_num
  positivity

theorem startup (w : Poly) (hw : ∀ j, |w j| ≤ 1) :
    weight w * (price (maskUnit u) 8 80 + 1/2^50) ≤ exponent u w + 1/2 := by
  have h₁ := mul_le_mul_of_nonneg_left (weight_le w hw) (mask_pos u).le
  unfold exponent maskCost price
  linarith only [h₁,unit_upper u]
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
