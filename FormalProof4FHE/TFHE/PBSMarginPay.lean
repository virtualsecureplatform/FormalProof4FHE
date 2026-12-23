module
public import FormalProof4FHE.TFHE.PBSMarginForecast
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
open Tilt (maskWeight bodyWeight body_abs)
variable (u : Rate) (p : Trial) (r : ℤ)

def α := (31/32)*maskCost u
def β := (1/32)*bodyCost u
def fee (s : Setup stock) := α u * lowWeight s.key * highWeight s + β u * lowWeight s.key

theorem exponent_eq (hr : |r| = 1) (i : RoundIdx) :
    exponent u (maskWeight p r i) = |(selector (p.s.key i):ℝ)| * (highWeight p.s:ℝ) *
      maskCost u := by
  have h := p.cost_eq i
  unfold Primitive.exponent at h
  have h' : |(r:ℝ)| = 1 := by exact_mod_cast hr
  simp only [exponent,weight,maskWeight,Int.cast_mul,abs_mul,h',one_mul]
  linarith only [congrArg (fun t => t * maskCost u) h]

theorem pay (hr : |r| = 1) : Tilt.budget (project u p r) stock.n = fee u p.s := by
  have h (i : RoundIdx) : |(bodyWeight p r i:ℝ)| = |(selector (p.s.key i):ℝ)| :=
    by exact_mod_cast body_abs p r hr i
  simp only [Tilt.budget,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left,
    project,Tilt.blend,h,exponent_eq u _ _ hr,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,low_sum]
  unfold fee α β
  ring
end Circuit.Margin
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
