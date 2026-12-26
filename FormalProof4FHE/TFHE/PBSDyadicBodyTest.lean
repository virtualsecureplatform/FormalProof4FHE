module
public import FormalProof4FHE.TFHE.PBSDyadicBody
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
variable (q : Rate)
def readBody (p : Trial) (w : ℤ) (j : Index) (k : RoundIdx) (u : Stored) :=
  bodyUnit q*((w:ℝ) * roundingError (difference p.addr k u true j) 14)

theorem zero_body (p : Trial) (w : ℤ) (j : Index) (k : RoundIdx)
    (hr : angle p.addr k % 2048 = 0) (u : Stored) : readBody q p w j k u = 0 := by
  rw [readBody,diff_trivial _ _ _ hr]
  norm_num [roundingError,halfStep]

theorem body_mean (p : Trial) (ha : ActiveKey p.s) (w : ℤ) (hw : |w| ≤ 1) (j : Index)
    (k i : RoundIdx) (old : Stored) (hl : Live p.addr i old) :
    (𝔼 W, Real.exp (readBody q p w j k (p.step i old W))) ≤ Real.exp (|(w:ℝ)| * bodyCost q) := by
  by_cases hr : angle p.addr k % 2048 = 0
  · simp only [zero_body q p w j k hr,Real.exp_zero,Fintype.expect_const]
    exact Real.one_le_exp (mul_nonneg (abs_nonneg _) (body_positive q).le)
  exact body_grid q (Body.advance_spreads p.t p.s p.x p.addr i k old ha hl hr) w hw j

theorem body_test (p : Trial) (ha : ActiveKey p.s) (w : ℤ) (hw : |w| ≤ 1) (j : Index)
    (k : RoundIdx) :
    p.Test (|(w:ℝ)| * bodyCost q) (fun u => Real.exp (readBody q p w j k u)) where
  cost := mul_nonneg (abs_nonneg _) (body_positive q).le
  start := by simp [readBody,Tilt.BodyGrid.initial]
  fresh i old h := body_mean q p ha w hw j k i old (fine_live h)
  coarse i old h := (body_mean q p ha w hw j k i old h).trans
    (Real.exp_le_exp.mpr (le_add_of_nonneg_right (by norm_num)))

open Coupled (attempt)
variable (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)

theorem fixed_body (h : Coupled.stable s c) (ha : ActiveKey s) (w : ℤ) (hw : |w| ≤ 1)
    (j : Index) (i : RoundIdx) (y : Errors stock) :
    (attempt s t c lut y).Test (|(w:ℝ)| * bodyCost q)
      (fun u => Real.exp (readBody q (attempt s t c lut 0) w j i u)) := by
  have he : (attempt s t c lut y).addr.mask = (attempt s t c lut 0).addr.mask := h y
  have hv : readBody q (attempt s t c lut y) w j i = readBody q (attempt s t c lut 0) w j i := by
    funext u
    simp only [readBody,difference,he]
  rw [← hv]
  exact body_test q _ ha _ hw _ _
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
