module
public import FormalProof4FHE.TFHE.PBSCompensatedTerminal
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
open Tilt (maskWeight bodyWeight body_abs)
variable (u : Pair) (p : Trial) (r : ℤ)

def α := fraction u*((31/32)*maskCost u.high)
def β := fraction u*((1/32)*bodyCost u.high)
def fee (s : Setup stock) := α u * lowWeight s.key * highWeight s + β u * lowWeight s.key

theorem exponent_eq (v : Rate) (hr : |r| = 1) (i : RoundIdx) :
    exponent v (maskWeight p r i) = |(selector (p.s.key i):ℝ)| * (highWeight p.s:ℝ) *
      maskCost v := by
  have h := p.cost_eq i
  unfold Primitive.exponent at h
  have h' : |(r:ℝ)| = 1 := by exact_mod_cast hr
  simp only [exponent,Margin.weight,maskWeight,Int.cast_mul,abs_mul,h',one_mul]
  linarith only [congrArg (fun t => t * maskCost v) h]

theorem pay (hr : |r| = 1) : Tilt.budget (project u p r) stock.n = fee u p.s := by
  have h (i : RoundIdx) : |(bodyWeight p r i:ℝ)| = |(selector (p.s.key i):ℝ)| :=
    by exact_mod_cast body_abs p r hr i
  simp only [Tilt.budget,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left,
    project,Tilt.blend,mul_add,h,exponent_eq _ _ u.high hr,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,low_sum]
  unfold fee α β
  ring
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
