module
public import FormalProof4FHE.TFHE.PBSRMSJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
variable (q : Dyadic.Rate) (r : ℕ)

def outputCost (d k : ℕ) : ℚ :=
  1/2^66 + 511*(2/Tilt.lower k (gap q r d - k*logTwoUpper) + 1/2^r)

def withinBudget (d k m : ℕ) (b : ℚ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ r ≤ 222 ∧ m ≤ 4933 ∧
    k*logTwoUpper ≤ gap q r d ∧ 1/2^896 + (Precise.reserve true m + m * outputCost q r d k) ≤ b)

def perGate (d k b : ℕ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ r ≤ 222 ∧ k*logTwoUpper ≤ gap q r d ∧
    1/2^896 + (Precise.fee true 1 + outputCost q r d k) ≤ 1/2^b)

theorem billed (d k : ℕ) (h : k*logTwoUpper ≤ gap q r d) :
    total q r 36 d ≤ (outputCost q r d k:ℝ) := by
  unfold outputCost
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add]
  refine add_le_add (Mirror.address42.trans (by norm_num)) ?_
  rw [Rat.cast_ofNat,Rat.cast_div]
  refine mul_le_mul_of_nonneg_left (add_le_add
    (lower_bound q r _ k _ (sub_nonneg.mpr h) rfl) ?_) (by norm_num)
  push_cast
  exact le_rfl

theorem total_nonneg (d : ℕ) : 0 ≤ total q r 36 d := by
  unfold total Address.bill bill
  positivity
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
