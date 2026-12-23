module
public import FormalProof4FHE.TFHE.PBSDyadicRates
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Dyadic
open Triple.Dormant Energy
def cap (u : Rate) (d w x : ℤ) (y : Cell) :=
  if w = 0 then 0 else maskUnit u * (8*(Tilt.cell d (w*x) y).val - 8192 + (8+2*(d:ℝ)))

theorem cap_mgf (u : Rate) (d w x : ℤ) (hw : |w| ≤ 1) :
    (𝔼 y, Real.exp (cap u d w x y)) ≤
      Real.exp (|(w:ℝ)| * price (maskUnit u) 8 d) := by
  by_cases h : w = 0
  · simp [cap,h]
  have hw' : |(w:ℝ)| = 1 := by
    exact_mod_cast (show |w| = 1 by have := abs_pos.mpr h;omega)
  simp only [cap,ite_eq_right h,hw',one_mul]
  exact perm _ _ _ 11 (by norm_num) (Tilt.cell d (w*x))

theorem cap_le (u : Rate) (d w x v δ : ℤ) (hw : |w| ≤ 1) (hδ : |δ| ≤ d)
    (y : Cell) (hv : v ≡ x + 8 * (w * y.val) + δ [ZMOD 2^32]) :
    (maskUnit u*262144)*((w:ℝ) * roundingError v 14 / 262144) ≤ cap u d w x y := by
  unfold cap
  split
  · subst w;norm_num
  next hn =>
    have h := (Int.cast_le (R := ℝ)).mpr (Tilt.sawtooth d w x v δ hw hn hδ y hv)
    push_cast at h
    linarith only [mul_le_mul_of_nonneg_left h (mask_pos u).le]
end Circuit.Dyadic
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
