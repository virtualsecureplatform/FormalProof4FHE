module
public import FormalProof4FHE.TFHE.PBSPairedComparison
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Paired
open Triple.Dormant Energy
theorem discriminant (p c r : ℝ) (hr : 0 ≤ r)
    (h : ∀ a : ℝ, 2*a*p ≤ c + a^2*r) :
    p^2 ≤ c*r := by
  rcases hr.eq_or_lt with e | hpos
  · subst r
    rw [mul_zero]
    by_cases hp : p = 0
    · simp [hp]
    have hx := h ((c+1)/(2*p))
    rw [mul_zero,add_zero, mul_comm (2:ℝ),mul_assoc,div_mul_cancel₀ _
      (mul_ne_zero (by norm_num) hp)] at hx
    linarith
  have hx := h (p/r)
  field_simp at hx
  linarith

theorem cube (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    27*(x*y*z) ≤ (x+y+z)^3 := by
  let s := x+y+z
  let t := x*y+y*z+z*x
  have hs : 0 ≤ s := by unfold s; positivity
  rcases hs.eq_or_lt with h | hp
  · unfold s at h
    have : x = 0 := by linarith
    rw [this,zero_mul,zero_mul,mul_zero]
    positivity
  apply le_of_mul_le_mul_left _ hp
  have ht : 0 ≤ t := by unfold t; positivity
  have h₁ : 3*t ≤ s^2 := by
    unfold s t
    nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (x-z)]
  have h₂ : 3*(x*y*z)*s ≤ t^2 := by
    unfold s t
    linarith only [sq_nonneg (x*y-y*z),sq_nonneg (y*z-z*x),sq_nonneg (z*x-x*y)]
  change s * _ ≤ s*s^3
  linarith only [h₂,pow_le_pow_left₀ (by positivity) h₁ 2]
end Circuit.Paired
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
