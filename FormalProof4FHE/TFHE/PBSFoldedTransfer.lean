module
public import FormalProof4FHE.TFHE.PBSFoldedWindow
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Folded
open Double Triple.Dormant Fiber Smooth
variable {α : Type} [Fintype α] (F : RingTape → α → Space)
  (event : RingTape → α → Prop) (possible : RingTape → Space → Prop)

theorem transfer_at (R : RingTape)
    (h : ∀ a, event R a → ∀ d, possible R (F R a + spread d)) :
    (𝔼 a, flag (event R a)) ≤ 𝔼 y, density (F R) y * flag (possible R y) := by
  rw [density,Smooth.change,← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le_expect
  intro a _
  apply Finset.le_expect Finset.univ_nonempty
  exact fun d _ => monoFlag fun hh => h a hh d

theorem transfer_sq (h : ∀ R a, event R a → ∀ d, possible R (F R a + spread d))
    {b : ℝ} (hb : ∀ R, (𝔼 y, flag (possible R y)) ≤ b) :
    (𝔼 R, 𝔼 a, flag (event R a)) ^ 2 ≤ (𝔼 R, norm2 (F R)) * b := by
  refine (Smooth.square _).trans ?_
  rw [Finset.expect_mul]
  apply Finset.expect_le_expect
  intro R _
  refine le_trans (pow_le_pow_left₀ (Finset.expect_nonneg (fun _ _ => flag_nonneg _))
    (transfer_at F event possible R (h R)) 2) ?_
  refine (Smooth.cauchy _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine le_trans ?_ (hb R)
  apply Finset.expect_le_expect
  intro y _
  unfold flag
  split <;> norm_num
end Circuit.Folded
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
