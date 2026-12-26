module
public import FormalProof4FHE.TFHE.PBSSchurCover
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Schur
open Double Triple.Dormant Fiber Smooth Rectangle
variable {α β : Type} [Fintype α] [Fintype β]

theorem both (P : α → α → Prop) (hp : ∀ x y, P x y → P y x)
    (u : α → ℝ) (hu : ∀ x, 0 < u x) :
    (𝔼 x, 𝔼 y, flag (P x y)) ≤ 𝔼 x, 𝔼 y, flag (P x y) * (u x / u y) := by
  let S := fun x y => flag (P x y) * (u x / u y)
  have he (x y) : 2 * flag (P x y) ≤ S x y + S y x := by
    by_cases h : P x y
    · unfold S
      rw [flag_true h,flag_true (hp _ _ h),mul_one,one_mul,one_mul]
      have hx := hu x
      have hy := hu y
      field_simp
      nlinarith [sq_nonneg (u x - u y)]
    rw [flag_false h,mul_zero]
    exact add_nonneg (mul_nonneg (flag_nonneg _) (div_nonneg (hu _).le (hu _).le))
      (mul_nonneg (flag_nonneg _) (div_nonneg (hu _).le (hu _).le))
  have hr : (𝔼 x, 𝔼 y, 2 * flag (P x y)) ≤ 𝔼 x, 𝔼 y, (S x y + S y x) :=
    Finset.expect_le_expect fun x _ => Finset.expect_le_expect fun y _ => he x y
  simp only [←Finset.mul_expect,Finset.expect_add_distrib] at hr
  rw [Finset.expect_comm (f := fun x y => S y x)] at hr
  change _ ≤ 𝔼 x, 𝔼 y, S x y
  linarith

/-- A finite weighted Schur test. The data may have repeated images.
Only a conditional sum in a uniform image space and the second
moment of the actual image density are required. -/
theorem bound [Nonempty β] (f : α → β) (h : α → ℝ) (hh : ∀ x, 0 < h x)
    (P : α → α → Prop) (hp : ∀ x y, P x y → P y x)
    (B : α → β → ℝ) (hb : ∀ x y, 0 ≤ B x y)
    (hs : ∀ x y, P x y → h y ≤ B x (f y))
    (q : ℝ) (hq : ∀ x, (𝔼 y, B x y) ≤ q * h x) :
    (𝔼 x, 𝔼 y, flag (P x y)) ≤ q * (𝔼 z, weight f z ^ 2) := by
  refine (both P hp _ (factor_pos f h hh)).trans ?_
  simp only [sq]
  rw [Smooth.change f (weight f),Finset.mul_expect]
  exact Finset.expect_le_expect fun x _ => side f h hh P B hb hs q hq x

end Circuit.Schur
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
