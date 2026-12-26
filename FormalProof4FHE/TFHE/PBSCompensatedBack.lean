module
public import FormalProof4FHE.TFHE.PBSCompensatedStep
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
open Tilt (Forecast hold mass mass_nonneg trivial_step)
open Coupled (attempt)

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (w : Forecast)
  (g : Stored → ℝ) (b : ℝ)
/-- The next test can be chosen before integrating the error tape.
This statement is uniform in the actual row errors. -/
theorem backward (h : Coupled.stable s c) (hw : Works s t c lut w)
    (hg : ∀ z, 0 ≤ g z) {u : ℝ} (hu : admitted u)
    (ht : ∀ y, Test (attempt s t c lut y) b u g) (i : RoundIdx) :
    ∃ g' b' u', (∀ z, 0 ≤ g' z) ∧ admitted u' ∧ (∀ y, Test (attempt s t c lut y) b' u' g') ∧
      ∀ R y, (𝔼 U, hold s t c lut w (Function.update R i U) (i.val+1) g y) ≤
        hold s t c lut w R i.val g' y * Real.exp (w.price i + b - b') := by
  let P := attempt s t c lut
  have ha (y) : angle (P y).addr i = angle (P 0).addr i := by
    have he : (P y).addr.mask = (P 0).addr.mask := h y
    simp only [angle,he]
  by_cases hz : angle (P 0).addr i % 2048 = 0
  · refine ⟨g,b,u,hg,hu,ht,fun R y => ?_⟩
    let p := P y
    have hh : angle p.addr i % 2048 = 0 := by rw [ha];exact hz
    unfold hold
    dsimp only
    rw [← Finset.expect_mul,trivial_step p w R i hh (hw.zero i hz) g,add_sub_cancel_right,mul_assoc _ (Real.exp _) (Real.exp _),
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (mass_nonneg p w _ _) (hg _))
    linarith [p.fee_mono i.val,hw.cost i]
  let g' := fun old => Real.exp (w.term i old + u * surplus (P 0).addr i old)
  obtain ⟨u',hu',hg'⟩ := hw.test i u hu
  refine ⟨g',w.price i,u',fun _ => (Real.exp_pos _).le,hu',hg',fun R y => ?_⟩
  let p := P y
  have hr : angle p.addr i % 2048 ≠ 0 := by rw [ha];exact hz
  unfold hold
  dsimp only
  rw [← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_right (refresh_bound p w R i hr (ht y)) (Real.exp_pos _).le).trans_eq ?_
  unfold g'
  rw [show surplus p.addr i (p.state R i.val) = surplus (P 0).addr i (p.state R i.val) from
    fixed_surplus s t c lut h y i _]
  rw [mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add,
    mul_assoc _ (Real.exp (-(attempt s t c lut y).fee i.val)) (Real.exp _),← Real.exp_add]
  rw [show b + (p.fee (i.val+1) - p.fee i.val) + -(attempt s t c lut y).fee (i.val+1) =
    -p.fee i.val + (w.price i+b-w.price i) by ring]
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
