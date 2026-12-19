module
public import FormalProof4FHE.TFHE.PBSAddressAverage
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Address
open Triple.Dormant
def gap (d : ℕ) : ℚ :=
  2560*(1/8 - (16+1/2)/65536 - 2/d) - addressProxy stock * 2560^2/2 -
  (316*5/256 + 788/3*5/64 + 630*(1624/100000) + 630*(5/128)^2/8 + 394*(5/64)^2/8)

def check (d b : ℕ) : Bool := decide (((b:ℚ) + 1) * logTwoUpper ≤ gap d)

theorem checked {d b : ℕ} (hc : check d b) : bill d ≤ 1/2^b := by
  have hl : Real.log 2 ≤ (logTwoUpper:ℝ) :=
    Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
  have ht := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true hc :
    ((b:ℚ)+1)*logTwoUpper ≤ gap d)
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one] at ht
  have he : (gap d:ℝ) = -(base d + slack₁ + slack₂) := by
    unfold gap base level charge slack₁ slack₂
    push_cast
    ring
  rw [he] at ht
  have hh := (mul_le_mul_of_nonneg_left hl (show 0 ≤ (b:ℝ)+1 by positivity)).trans ht
  rw [bill,le_div_iff₀ (by positivity)]
  conv_lhs =>
    lhs
    lhs
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [show (2:ℝ)^b = Real.exp (b*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)],
    ← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [hh]
end Circuit.Address
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
