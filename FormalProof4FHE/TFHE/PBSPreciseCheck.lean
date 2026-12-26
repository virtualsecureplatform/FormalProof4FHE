module
public import FormalProof4FHE.TFHE.PBSPreciseGap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
def reserve (link : Bool) (m : ℕ) : ℚ :=
  1/2^630 + (m:ℚ) * (1/2^79) +
    if link then (m:ℚ) * (1/2^57) else ((2:ℚ)^m - 1)/2^637

def outputCost (d k : ℕ) : ℚ :=
  1/2^66 + 511*(2/Tilt.lower k (gap d - k*logTwoUpper) + 1/2^73)

/-- Total budget for all distinct gates, with one shared secret draw. -/
def check (link : Bool) (d k m : ℕ) (budget : ℚ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ (link → m ≤ 4933) ∧
    k*logTwoUpper ≤ gap d ∧ reserve link m + m * outputCost d k ≤ budget)

theorem billed (d k : ℕ) (h : k*logTwoUpper ≤ gap d) :
    total 36 d ≤ (outputCost d k:ℝ) := by
  unfold outputCost
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add]
  refine add_le_add (Mirror.address42.trans (by norm_num)) ?_
  rw [Rat.cast_ofNat,Rat.cast_div]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (lower_bound _ k _ (sub_nonneg.mpr h) rfl) (by norm_num)) (by norm_num)

theorem reserve_mono (f : Bool) : Monotone (reserve f) := by
  intro a b h
  cases f <;> simp only [reserve,Bool.false_eq_true,ite_false,ite_true] <;>
    gcongr
  norm_num

theorem total_nonneg (d : ℕ) : 0 ≤ total 36 d := by
  unfold total Address.bill bill
  positivity
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
