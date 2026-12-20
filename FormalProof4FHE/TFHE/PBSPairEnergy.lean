module
public import FormalProof4FHE.TFHE.PBSPairWindows
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Pair
open Double Triple.Dormant Transcript
open scoped Classical
variable {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

variable (f : α → β) (box : β → Smooth.Space → Prop)
open CellShift (blur density norm2 spread Noise)

/-- The square is taken separately for every possible signed word.
Bounding their sum costs the volume of a single window, even where the
windows overlap. -/
theorem capture (F : α → Smooth.Space)
    (hh : ∀ a d, box (f a) (F a + spread d)) :
    energy f ≤ 𝔼 w, density F w * Real.sqrt (score f box w) := by
  rw [density,Smooth.change,←Finset.univ_product_univ,Finset.expect_product,←diagonal]
  exact Finset.expect_le_expect fun a _ =>
    Finset.le_expect Finset.univ_nonempty fun d _ => covered f box a _ (hh a d)

theorem moment (F : α → Smooth.Space)
    (hh : ∀ a d, box (f a) (F a + spread d))
    {v : ℝ} (ht : 0 ≤ v) (hv : ∀ z, (𝔼 w, flag (box z w)) ≤ v) :
    energy f ≤ norm2 F * v := by
  have hsq := (pow_le_pow_left₀ (energy_nonneg f)
    (capture f box F hh) 2).trans ((Smooth.cauchy _ _).trans
      (mul_le_mul_of_nonneg_left (average f box hv) (CellShift.norm_nonneg F)))
  change energy f ^ 2 ≤ norm2 F * (energy f * v) at hsq
  rw [mul_left_comm,sq] at hsq
  rcases (energy_nonneg f).eq_or_lt with h|h
  · rw [←h]
    exact mul_nonneg (CellShift.norm_nonneg F) ht
  exact (mul_le_mul_iff_right₀ h).mp hsq
end Circuit.Pair
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
