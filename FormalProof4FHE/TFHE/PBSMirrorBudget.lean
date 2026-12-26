module
public import FormalProof4FHE.TFHE.PBSMirrorFixedCircuit
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Mirror
open Triple.Dormant
open Address (LowFields)
/-- The risk already spent on a shared key, primary inputs and lost
translations, before adding the local address and rotation bounds. -/
def reserve (link : Bool) (m : ℕ) : ℚ :=
  1/2^44 + 1/2^630 + (m:ℚ) * (1/2^79) +
    if link then (m:ℚ) * (1/2^57) else ((2:ℚ)^m - 1)/2^637

def outputCost (d k : ℕ) : ℚ :=
  1/2^107 + 511*(2/Tilt.lower k (Tilt.gap d - k*logTwoUpper) + 1/2^73)

/-- Rational whole-circuit check, with a budget of 2⁻ᵇ over all outputs. -/
def check (link : Bool) (d k m b : ℕ) : Bool :=
  decide (55 ≤ d ∧ d ≤ 256 ∧ (link → m ≤ 4933) ∧
    k*logTwoUpper ≤ Tilt.gap d ∧ reserve link m + m * outputCost d k ≤ 1/2^b)

theorem address55 : 2^23 * Address.bill 45 ≤ 1/2^107 :=
  (mul_le_mul_of_nonneg_left (Address.checked (d := 45) (b := 130) (by decide +kernel))
    (by positivity : (0:ℝ) ≤ 2^23)).trans (by norm_num)

theorem address42 : 2^23 * Address.bill 36 ≤ 1/2^66 :=
  (mul_le_mul_of_nonneg_left (Address.checked (d := 36) (b := 89) (by decide +kernel))
    (by positivity : (0:ℝ) ≤ 2^23)).trans (by norm_num)

theorem billed (d k : ℕ) (h : k*logTwoUpper ≤ Tilt.gap d) :
    total 45 d ≤ (outputCost d k:ℝ) := by
  unfold outputCost
  rw [Rat.cast_add,Rat.cast_mul,Rat.cast_add]
  refine add_le_add (address55.trans (by norm_num)) ?_
  rw [Rat.cast_ofNat,Rat.cast_div]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (Tilt.lower_bound _ k _ (sub_nonneg.mpr h) rfl) (by norm_num)) (by norm_num)

theorem reserve_mono (f : Bool) : Monotone (reserve f) := by
  intro a b h
  cases f <;> simp only [reserve,Bool.false_eq_true,ite_false,ite_true] <;>
    gcongr
  norm_num
end Circuit.Mirror
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
