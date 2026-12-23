module
public import FormalProof4FHE.TFHE.PBSPreciseTest
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Tilt (Forecast Works maskWeight bodyWeight body_abs)
open Coupled (attempt)
variable (p : Trial) (r : ℤ)

/-- Reprice the mask contribution. The measured sum, both signs,
the gadget digits and the body contribution are unchanged. -/
def project : Forecast where
  term := (Tilt.project p r).term
  price i := Tilt.blend (exponent (maskWeight p r i)) (|(bodyWeight p r i:ℝ)| * (44/1000))

theorem works (s : Setup stock) (t : Twiddles) (c : ℤ) (lut : LUT)
    (hs : Coupled.stable s c) (ha : ActiveKey s) (hr : |r| = 1) :
    Works s t c lut (project (attempt s t c lut 0) r) where
  test i y := Tilt.blend_test _ (fixed_test s t c lut hs _ (Tilt.mask_le _ r hr) i y)
    (Tilt.fixed_body s t c lut hs ha _ (Tilt.body_le _ r hr i) _ i y)
  zero := (Tilt.works r s t c lut hs ha hr).zero

def α : ℝ := (31/32)*unitPrice
def charge (s : Setup stock) := α * lowWeight s.key * highWeight s + Tilt.β * lowWeight s.key

theorem exponent_eq (hr : |r| = 1) (i : RoundIdx) :
    exponent (maskWeight p r i) = |(selector (p.s.key i):ℝ)| * (highWeight p.s:ℝ) *
      unitPrice := by
  have h := p.cost_eq i
  unfold Primitive.exponent at h
  have h' : |(r:ℝ)| = 1 := by exact_mod_cast hr
  simp only [exponent,unitPrice,maskWeight,Int.cast_mul,abs_mul,h',one_mul]
  linarith only [h]

theorem pay (hr : |r| = 1) : Tilt.budget (project p r) stock.n = charge p.s := by
  have h (i : RoundIdx) : |(bodyWeight p r i:ℝ)| = |(selector (p.s.key i):ℝ)| :=
    by exact_mod_cast body_abs p r hr i
  simp only [Tilt.budget,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left,
    project,Tilt.blend,h,exponent_eq _ _ hr,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,low_sum]
  unfold charge α Tilt.β
  ring
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
