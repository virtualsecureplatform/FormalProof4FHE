module
public import FormalProof4FHE.TFHE.PBSCompensatedUnit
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
variable (u : Rate)
variable (p : Trial)
theorem test_exp (w : RoundIdx → Poly) (hw : ∀ i j, |w i j| ≤ 1) (k : RoundIdx) :
    Test p (exponent u (w k)) (slope u (w k)) (fun old => Real.exp ((maskUnit u*262144)*p.valueAt w k old)) where
  cost := nonnegative u _
  budget i old := affine_nonneg u _ _ _ _
  initial := by rw [p.value_initial,mul_zero,Real.exp_zero]
  fresh i old h := by
    by_cases hr : angle p.addr k % 2048 = 0
    · have hz (u : Stored) : p.valueAt w k u = 0 := p.value_zero w k (by
        rw [diff_trivial _ _ _ hr]; rfl)
      simp only [hz,mul_zero,Real.exp_zero, Fintype.expect_const]
      exact Real.one_le_exp (affine_nonneg u _ _ _ _)
    refine (grid u (advance_fine p.t p.s p.x p.addr i k old h hr) (by unfold span; positivity)
      (w k) (hw k)).trans ?_
    exact Real.exp_le_exp.mpr (affine u _ _ _ _)
  coarse i old h := by
    by_cases hr : angle p.addr k % 2048 = 0
    · have hz (u : Stored) : p.valueAt w k u = 0 := p.value_zero w k (by
        rw [diff_trivial _ _ _ hr]; rfl)
      simp only [hz,mul_zero,Real.exp_zero, Fintype.expect_const]
      exact Real.one_le_exp (add_nonneg (affine_nonneg u _ _ _ _) (by norm_num))
    refine (grid u (coarse_fine p.t p.s p.x p.addr i k old h hr) (by unfold span; positivity) (w k) (hw k)).trans ?_
    rw [Real.exp_le_exp,Int.cast_add,Int.cast_ofNat]
    exact (startup u (w k) (hw k) _).trans (add_le_add (affine u _ _ _ _) le_rfl)


variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
open Coupled (attempt)

theorem fixed_test (h : Coupled.stable s c) (w : RoundIdx → Poly)
    (hw : ∀ i j, |w i j| ≤ 1) (i : RoundIdx) (y : Errors stock) :
    Test (attempt s t c lut y) (exponent u (w i)) (slope u (w i))
      (fun old => Real.exp ((maskUnit u*262144)*(attempt s t c lut 0).valueAt w i old)) := by
  have ha : (attempt s t c lut y).addr.mask = (attempt s t c lut 0).addr.mask := h y
  have he : (attempt s t c lut y).valueAt w i = (attempt s t c lut 0).valueAt w i := by
    funext old
    simp only [Trial.valueAt,difference,ha]
  rw [← he]
  exact test_exp u _ w hw i
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
