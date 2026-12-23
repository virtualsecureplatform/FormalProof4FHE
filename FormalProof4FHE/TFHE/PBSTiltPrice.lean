module
public import FormalProof4FHE.TFHE.PBSTiltSigns
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

/-- The low key is the binary prefix of the high key. These rates are
charged on the actual shared weights, before any averaging. -/
def α : ℝ := (31/32)*(14525/100000000)
def β : ℝ := (1/32)*(44/1000)
def charge (s : Setup stock) := α * lowWeight s.key * highWeight s + β * lowWeight s.key

variable (p : Trial) (r : ℤ)

theorem exponent_eq (hr : |r| = 1) (i : RoundIdx) :
    exponent (maskWeight p r i) = |(selector (p.s.key i):ℝ)| * (highWeight p.s:ℝ) *
      (14525/100000000) := by
  have h := p.cost_eq i
  unfold Primitive.exponent at h
  have h' : |(r:ℝ)| = 1 := by exact_mod_cast hr
  simp only [exponent,maskWeight,Int.cast_mul,abs_mul,h',one_mul]
  linarith only [h]

theorem pay (hr : |r| = 1) : budget (project p r) stock.n = charge p.s := by
  have h (i : RoundIdx) : |(bodyWeight p r i:ℝ)| = |(selector (p.s.key i):ℝ)| :=
    by exact_mod_cast body_abs p r hr i
  simp only [budget,← Fin.sum_univ_eq_sum_range,Fin.isLt,dite_eq_left,
    project,blend,h,exponent_eq _ _ hr,Finset.sum_add_distrib,← Finset.mul_sum,
    ← Finset.sum_mul,low_sum]
  unfold charge α β
  ring

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
