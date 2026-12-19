module
public import FormalProof4FHE.TFHE.PBSMixedPrevious
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mixed
open Triple.Dormant Circuit.Interior
variable (q : Dyadic.Rate) (g p r : ℝ)

/-- Keep the affine log price of the address and the quadratic
rotation log price on the same binary prefix and ternary suffix. -/
def exponent (k : Secret) :=
  Dyadic.weighted q (secret k) g + p * lowDeviation k.1 + r * suffixDeviation k.2

def slope := Dyadic.linear q (g+r) + (p-r)
def constantPart := Dyadic.fixedCost (g+r) - p*315 - r*(788/3)
def offset := slope q g p r / (2 * Dyadic.quadratic q)
def premium :=
  Tilt.cap (Dyadic.quadratic q) 630 (315 + offset q g p r) -
    Dyadic.quadratic q * (offset q g p r)^2 + constantPart g p r

theorem split (x : BinaryKey) (y : TernaryKey) :
    exponent q g p r (x,y) =
      Dyadic.weighted q (secret (x,y)) (g+r) + ((p-r)*lowWeight x - p*315 - r*(788/3)) := by
  rw [exponent,Dyadic.split_weight,Dyadic.split_weight]
  simp only [lowDeviation,suffixDeviation]
  ring

theorem suffix (x : BinaryKey) :
    (𝔼 y : TernaryKey, Real.exp (exponent q g p r (x,y))) ≤
      Real.exp (Dyadic.quadratic q*(lowWeight x:ℝ)^2 + slope q g p r*lowWeight x + constantPart g p r) := by
  simp only [split,Real.exp_add,← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_right (Dyadic.suffix_mean q (g+r) x) (by positivity)).trans_eq ?_
  simp only [← Real.exp_add]
  congr 1
  unfold slope constantPart
  ring
end Circuit.Mixed
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
