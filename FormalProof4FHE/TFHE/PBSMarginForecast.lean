module
public import FormalProof4FHE.TFHE.PBSMarginTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Margin
open Triple.Dormant Energy
open Circuit.Dyadic (Rate tilt maskUnit bodyUnit bodyCost mask_pos body_positive price)
open Spectral (powerOf)
open Circuit.Dyadic (readBody fixed_body)
open Tilt (Forecast Works maskWeight bodyWeight body_abs)
open Coupled (attempt)
variable (u : Rate) (p : Trial) (r : ℤ)

def project : Forecast where
  term i v := Tilt.blend ((maskUnit u*262144)*p.valueAt (maskWeight p r) i v)
    (readBody u p (bodyWeight p r i) (position (p.pos i)) i v)
  price i := Tilt.blend (exponent u (maskWeight p r i)) (|(bodyWeight p r i:ℝ)| * bodyCost u)

theorem scale (i : RoundIdx) (v : Stored) :
    (project u p r).term i v = (tilt u/6696) * (Tilt.project p r).term i v := by
  simp only [project,Tilt.project,Tilt.blend,readBody,Tilt.readBody,maskUnit,bodyUnit]
  ring

theorem works (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (hs : Coupled.stable s c) (ha : ActiveKey s) (hr : |r| = 1) :
    Works s t c lut (project u (attempt s t c lut 0) r) where
  test i y := Tilt.blend_test _ (fixed_test u s t c lut hs _ (Tilt.mask_le _ r hr) i y)
    (fixed_body u s t c lut hs ha _ (Tilt.body_le _ r hr i) _ i y)
  zero i h v := by rw [scale,(Tilt.works r s t c lut hs ha hr).zero i h,mul_zero]

theorem total_eq (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (hs : Coupled.stable s c) (y : Errors stock) (R : RingTape) :
    Tilt.total (attempt s t c lut y) (project u (attempt s t c lut 0) r) R stock.n =
      (tilt u*(r:ℝ)) * Direct.score (attempt s t c lut y) R := by
  let a := attempt s t c lut y
  let b := attempt s t c lut 0
  have he : Tilt.total a (project u b r) R stock.n =
      (tilt u/6696) * Tilt.total a (Tilt.project b r) R stock.n := by
    simp only [Tilt.total,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left,scale,Finset.mul_sum]
  rw [he,Tilt.project_total r R s t c lut hs y]
  ring
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
