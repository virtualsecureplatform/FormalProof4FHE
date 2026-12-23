module
public import FormalProof4FHE.TFHE.PBSPreciseForecast
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
open Tilt (suffix β)

/-- The parameter g allows a further linear charge on the actual high
weight. In particular the same binary prefix contributes both to
the row count and to the high secret. -/
def weighted (s : Setup stock) (g : ℝ) := charge s + g*highWeight s
def quadratic : ℝ := α + 394*α^2/8
def linear (g : ℝ) := β + 788*α/3 + g + 394*α*g/4
def fixedCost (g : ℝ) := 788*g/3 + 394*g^2/8
def offset (g : ℝ) := linear g / (2*quadratic)
def premium (g : ℝ) := Tilt.cap quadratic 630 (315+offset g) - quadratic*(offset g)^2 + fixedCost g

variable (g : ℝ)
theorem split_weight (x : BinaryKey) (y : TernaryKey) :
    weighted (secret (x,y)) g =
      (α*lowWeight x + g)*suffixDeviation y +
      (α*(lowWeight x:ℝ)^2 + (β + 788*α/3 + g)*lowWeight x + 788*g/3) := by
  rw [weighted,charge,high_split]
  change α * lowWeight x * ((↑(lowWeight x + ternaryWeight y)):ℝ) + β * lowWeight x +
    g * ((↑(lowWeight x + ternaryWeight y)):ℝ) = _
  rw [Nat.cast_add,suffixDeviation]
  ring

theorem suffix_mean (x : BinaryKey) :
    (𝔼 y : TernaryKey, Real.exp (weighted (secret (x,y)) g)) ≤
      Real.exp (quadratic*(lowWeight x:ℝ)^2 + linear g*lowWeight x + fixedCost g) := by
  simp only [split_weight, Real.exp_add, ← Finset.expect_mul]
  refine (mul_le_mul_of_nonneg_right (suffix (α * lowWeight x + g))
    (by positivity)).trans_eq ?_
  simp only [← Real.exp_add]
  congr 1
  rw [quadratic,linear,fixedCost]
  ring
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
