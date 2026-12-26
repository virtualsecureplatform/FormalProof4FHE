module
public import FormalProof4FHE.TFHE.PBSCompensatedPay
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
open Tilt (suffix)
variable (u : Pair)

/-- The parameter g allows a further linear fee on the actual high
weight. In particular the same binary prefix contributes both to
the row count and to the high secret. -/
def weighted (s : Setup stock) (g : ℝ) := fee u s + g*highWeight s
def quadratic : ℝ := α u + 394*α u^2/8
def linear (g : ℝ) := β u + 788*α u/3 + g + 394*α u*g/4
def fixedCost (g : ℝ) := 788*g/3 + 394*g^2/8
def offset (g : ℝ) := linear u g / (2*quadratic u)
def premium (g : ℝ) := Tilt.cap (quadratic u) 630 (315+offset u g) - quadratic u*(offset u g)^2 + fixedCost g

variable (g : ℝ)
theorem split_weight (x : BinaryKey) (y : TernaryKey) :
    weighted u (secret (x,y)) g =
      (α u*lowWeight x + g)*suffixDeviation y +
      (α u*(lowWeight x:ℝ)^2 + (β u + 788*α u/3 + g)*lowWeight x + 788*g/3) := by
  rw [weighted,fee,high_split]
  change α u * lowWeight x * ((↑(lowWeight x + ternaryWeight y)):ℝ) + β u * lowWeight x +
    g * ((↑(lowWeight x + ternaryWeight y)):ℝ) = _
  rw [Nat.cast_add,suffixDeviation]
  ring

theorem suffix_mean (x : BinaryKey) :
    (𝔼 y : TernaryKey, Real.exp (weighted u (secret (x,y)) g)) ≤
      Real.exp (quadratic u*(lowWeight x:ℝ)^2 + linear u g*lowWeight x + fixedCost g) := by
  simp only [split_weight, Real.exp_add, ← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_right (suffix (α u * lowWeight x + g))
    (by positivity)).trans_eq ?_
  simp only [← Real.exp_add]
  congr 1
  rw [quadratic,linear,fixedCost]
  ring
end Circuit.Compensated
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
