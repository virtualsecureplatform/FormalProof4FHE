module
public import FormalProof4FHE.TFHE.PBSSmoothAngle
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Smooth
open Double Triple.Dormant Fiber
variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

/-- Density of a finite image relative to the uniform law on its codomain. -/
def weight (f : α → β) (x : β) : ℝ := (Fintype.card β:ℝ) * 𝔼 a, flag (f a = x)

omit [Nonempty α] [Nonempty β] in
theorem weight_nonneg (f : α → β) (x : β) : 0 ≤ weight f x :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.expect_nonneg (fun _ _ => flag_nonneg _))

omit [Nonempty α] in
theorem change (f : α → β) (g : β → ℝ) : (𝔼 x, weight f x * g x) = 𝔼 a, g (f a) := by
  classical
  simp only [weight,mul_assoc,Finset.expect_mul]
  rw [← Finset.mul_expect,Finset.expect_comm,Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro a _
  rw [Fintype.expect_eq_sum_div_card,Finset.sum_eq_single (f a)]
  · rw [flag_true rfl,one_mul,mul_div_cancel₀]
    exact_mod_cast Fintype.card_ne_zero
  · exact fun x _ hn => by rw [flag_false (Ne.symm hn),zero_mul]
  · exact fun h => False.elim (h (Finset.mem_univ _))

omit [Nonempty α] in
theorem second_moment (f : α → β) :
    (𝔼 x, weight f x ^ 2) = (Fintype.card β:ℝ) * 𝔼 a, 𝔼 b, flag (f a = f b) := by
  simp only [sq]
  rw [Smooth.change,Finset.expect_comm,Finset.mul_expect]
  rfl

theorem cauchy (f g : α → ℝ) :
    (𝔼 a, f a * g a)^2 ≤ (𝔼 a, (f a)^2) * (𝔼 a, (g a)^2) := by
  simp only [Fintype.expect_eq_sum_div_card,div_pow,div_mul_div_comm,← sq]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (by positivity)

theorem square (f : α → ℝ) : (𝔼 a, f a)^2 ≤ 𝔼 a, f a ^ 2 := by
  simpa only [mul_one,one_pow,Fintype.expect_const] using cauchy f (fun _ => 1)
end Circuit.Smooth
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
