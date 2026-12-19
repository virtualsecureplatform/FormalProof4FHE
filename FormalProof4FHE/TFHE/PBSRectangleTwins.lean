module
public import FormalProof4FHE.TFHE.PBSRectangleTransfer
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Rectangle
open Double Triple.Dormant Fiber Smooth
variable {α β ρ : Type} [Fintype α] [Fintype β] [Fintype ρ]

theorem twice (P : β → Prop) (Q : β → β → Prop)
    (h : ∀ b c, P b → P c → Q b c) :
    (𝔼 b, flag (P b)) ^ 2 ≤ 𝔼 b, 𝔼 c, flag (Q b c) := by
  rw [sq,Finset.expect_mul]
  apply Finset.expect_le_expect
  intro b _
  rw [Finset.mul_expect]
  apply Finset.expect_le_expect
  intro c _
  by_cases hb : P b
  · rw [flag_true hb,one_mul]
    exact monoFlag (h b c hb)
  rw [flag_false hb,zero_mul]
  exact flag_nonneg _

theorem twins [Nonempty ρ] (P : ρ → β → Prop) (Q : ρ → β → β → Prop)
    (h : ∀ z b c, P z b → P z c → Q z b c) :
    (𝔼 z, 𝔼 b, flag (P z b)) ^ 2 ≤ 𝔼 z, 𝔼 b, 𝔼 c, flag (Q z b c) :=
  (Smooth.square _).trans (Finset.expect_le_expect fun z _ => twice _ _ (h z))

variable [Nonempty ρ] [Nonempty α] (f : α → Space) (g : β → Space)

theorem doubled (P : ρ → α → α → β → Prop)
    (h : ∀ z x x' y y', P z x x' y → P z x x' y' → rect (f x) (f x') (g y) (g y')) :
    (𝔼 z, 𝔼 x, 𝔼 x', 𝔼 y, flag (P z x x' y)) ^ 2 ≤ mass f g := by
  refine (Smooth.square _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro z _
  refine (Smooth.square _).trans (Finset.expect_le_expect ?_)
  intro x _
  exact twins (P z x) _ (h z x)

set_option exponentiation.threshold 2400 in
theorem half (P : ρ → α → α → β → Prop)
    (h : ∀ z x x' y y', P z x x' y → P z x x' y' → rect (f x) (f x') (g y) (g y')) :
    (𝔼 z, 𝔼 x, 𝔼 x', 𝔼 y, flag (P z x x' y)) ≤
      (norm2 f + norm2 g) * (1/2^649) := by
  have hp := norm_nonneg f
  have hq := norm_nonneg g
  apply le_of_sq_le_sq _ (by positivity)
  refine (doubled f g P h).trans ((mass_bound f g).trans ?_)
  have hb : norm2 f * norm2 g ≤ (norm2 f + norm2 g)^2 / 4 := by
    nlinarith [sq_nonneg (norm2 f - norm2 g)]
  refine (mul_le_mul_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 1/2^1296)).trans ?_
  rw [mul_pow,div_mul_eq_mul_div]
  exact le_of_eq (by ring)
end Circuit.Rectangle
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
