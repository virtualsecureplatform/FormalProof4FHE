module
public import FormalProof4FHE.TFHE.PBSTiltBlend
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

variable (p : Trial) (r : ℤ)

def maskWeight (i : RoundIdx) (j : Index) := r * p.weights i j

def bodyWeight (i : RoundIdx) := r * (-selector (p.s.key i) * sign (p.pos i))

def project : Forecast where
  term i u := blend ((27/64)*p.valueAt (maskWeight p r) i u)
    (readBody p (bodyWeight p r i) (position (p.pos i)) i u)
  price i := blend (exponent (maskWeight p r i)) (|(bodyWeight p r i : ℝ)| * (44/1000))

theorem mask_le (hr : |r| = 1) (i : RoundIdx) (j : Index) : |maskWeight p r i j| ≤ 1 := by
  rw [maskWeight,abs_mul,hr,one_mul]
  exact p.weights_le _ _

theorem body_abs (hr : |r| = 1) (i : RoundIdx) :
    |bodyWeight p r i| = |selector (p.s.key i)| := by
  rw [bodyWeight,abs_mul,hr,one_mul,abs_mul,abs_neg,abs_sign,mul_one]

theorem body_le (hr : |r| = 1) (i : RoundIdx) : |bodyWeight p r i| ≤ 1 := by
  rw [body_abs p r hr]
  cases p.s.key i <;> norm_num [selector]

open Coupled (attempt)

theorem works (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (hs : Coupled.stable s c) (ha : ActiveKey s) (hr : |r| = 1) :
    Works s t c lut (project (attempt s t c lut 0) r) where
  test i y := blend_test _ (fixed_test s t c lut hs _ (mask_le _ r hr) i y)
    (fixed_body s t c lut hs ha _ (body_le _ r hr i) _ i y)
  zero i h u := by
    let q := attempt s t c lut 0
    have hz : q.valueAt (maskWeight q r) i u = 0 := q.value_zero _ i (by
      rw [diff_trivial _ _ _ h];rfl)
    change (project q r).term i u = _
    simp only [project, hz,zero_body q _ _ i h,blend,mul_zero,add_zero]

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
