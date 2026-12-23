module
public import FormalProof4FHE.TFHE.PBSPreciseGrid
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
variable (p : Trial)
theorem test_exp (w : RoundIdx → Poly) (hw : ∀ i j, |w i j| ≤ 1) (k : RoundIdx) :
    p.Test (exponent (w k)) (fun old => Real.exp ((27/64)*p.valueAt w k old)) where
  cost := exponent_nonneg _
  start := by rw [p.value_initial,mul_zero,Real.exp_zero]
  fresh i old h := by
    by_cases hr : angle p.addr k % 2048 = 0
    · have hz (u : Stored) : p.valueAt w k u = 0 := p.value_zero w k (by
        rw [diff_trivial _ _ _ hr]; rfl)
      simp only [hz,mul_zero,Real.exp_zero, Fintype.expect_const]
      exact Real.one_le_exp (exponent_nonneg _)
    exact Precise.mgf (Precise.advance_fine p.t p.s p.x p.addr i k old h hr) (w k) (hw k)
  coarse i old h := by
    by_cases hr : angle p.addr k % 2048 = 0
    · have hz (u : Stored) : p.valueAt w k u = 0 := p.value_zero w k (by
        rw [diff_trivial _ _ _ hr]; rfl)
      simp only [hz,mul_zero,Real.exp_zero, Fintype.expect_const]
      exact Real.one_le_exp (add_nonneg (exponent_nonneg _) (by norm_num))
    exact Precise.coarse (advance_spreads p.t p.s p.x p.addr i k old h hr) (w k) (hw k)


variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
open Coupled (attempt)

theorem fixed_test (h : Coupled.stable s c) (w : RoundIdx → Poly)
    (hw : ∀ i j, |w i j| ≤ 1) (i : RoundIdx) (y : Errors stock) :
    (attempt s t c lut y).Test (exponent (w i))
      (fun old => Real.exp ((27/64)*(attempt s t c lut 0).valueAt w i old)) := by
  have ha : (attempt s t c lut y).addr.mask = (attempt s t c lut 0).addr.mask := h y
  have he : (attempt s t c lut y).valueAt w i = (attempt s t c lut 0).valueAt w i := by
    funext old
    simp only [Trial.valueAt,difference,ha]
  rw [← he]
  exact test_exp _ w hw i
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
