module
public import FormalProof4FHE.TFHE.PBSCoupledMove
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Coupled
open Triple.Dormant Energy

open scoped ENNReal
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
  (w : RoundIdx → Poly)
  (g : Stored → ℝ) (b : ℝ)
/-- The next test can be chosen before integrating the error tape.
This statement is uniform in the actual row errors. -/
theorem backward (h : stable s c) (hw : ∀ i j, |w i j| ≤ 1)
    (hg : ∀ z, 0 ≤ g z) (ht : ∀ y, (attempt s t c lut y).Test b g) (i : RoundIdx) :
    ∃ g' b', (∀ z, 0 ≤ g' z) ∧ (∀ y, (attempt s t c lut y).Test b' g') ∧
      ∀ R y, (𝔼 U, hold s t c lut w (Function.update R i U) (i.val+1) g y) ≤
        hold s t c lut w R i.val g' y * Real.exp (exponent (w i) + b - b') := by
  let P := attempt s t c lut
  have ha (y) : angle (P y).addr i = angle (P 0).addr i := by
    have he : (P y).addr.mask = (P 0).addr.mask := h y
    simp only [angle,he]
  by_cases hz : angle (P 0).addr i % 2048 = 0
  · refine ⟨g,b,hg,ht,fun R y => ?_⟩
    let p := P y
    have hh : angle p.addr i % 2048 = 0 := by rw [ha];exact hz
    unfold hold
    dsimp only
    rw [← Finset.expect_mul,p.trivial_step w R i hh g,add_sub_cancel_right,mul_assoc _ (Real.exp _) (Real.exp _),
      ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (p.weight_nonneg w _ _) (hg _))
    linarith [p.fee_mono i.val,exponent_nonneg (w i)]
  let g' := fun old => Real.exp ((P 0).valueAt w i old)
  refine ⟨g',exponent (w i),fun _ => (Real.exp_pos _).le,
    fixed_test s t c lut h w hw i,fun R y => ?_⟩
  let p := P y
  have hr : angle p.addr i % 2048 ≠ 0 := by rw [ha];exact hz
  have hv : g' (p.state R i.val) = Real.exp (p.valueAt w i (p.state R i.val)) := by
    have he : p.addr.mask = (P 0).addr.mask := h y
    simp only [g',Trial.valueAt,difference,he]
  unfold hold
  dsimp only
  rw [← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_right (p.refresh_bound w R i hr (ht y)) (Real.exp_pos _).le).trans_eq ?_
  rw [hv,mul_assoc _ (Real.exp _) (Real.exp _),← Real.exp_add,
    mul_assoc _ (Real.exp (-(attempt s t c lut y).fee i.val)) (Real.exp _),← Real.exp_add]
  rw [show b + (p.fee (i.val+1) - p.fee i.val) + -(attempt s t c lut y).fee (i.val+1) =
    -p.fee i.val + (exponent (w i)+b-exponent (w i)) by ring]
end Coupled
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
