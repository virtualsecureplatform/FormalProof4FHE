module
public import FormalProof4FHE.TFHE.PBSInteriorRisk
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Interior
open Triple.Dormant Energy
def check (d b : ℕ) : Bool :=
  decide (((b:ℚ)+1)*logTwoUpper ≤ Precise.gap d)

theorem mean_bound {d b : ℕ} (h : check d b) : mean d ≤ 1/2^b := by
  have ht := (Rat.cast_le (K := ℝ)).mpr (of_decide_eq_true h :
    ((b:ℚ)+1)*logTwoUpper ≤ Precise.gap d)
  rw [Rat.cast_mul,Rat.cast_add,Rat.cast_natCast,Rat.cast_one,Precise.exact_gap] at ht
  have hl : Real.log 2 ≤ (logTwoUpper:ℝ) :=
    Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
  have hh := (mul_le_mul_of_nonneg_left hl (show 0 ≤ (b:ℝ)+1 by positivity)).trans ht
  rw [mean,le_div_iff₀ (by positivity)]
  conv_lhs =>
    lhs
    lhs
    rw [← Real.exp_log (by norm_num : (0:ℝ) < 2)]
  rw [show (2:ℝ)^b = Real.exp (b*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)],
    ← Real.exp_add,← Real.exp_add,Real.exp_le_one_iff]
  linarith only [hh]

theorem numeric {d l b c : ℕ} (h : Address.check d b) (h' : check l c) :
    penalty d l ≤ (2^33*(1/2^b))*(1/2^c) + (1/2^b)*(1/2^73) := by
  unfold penalty
  refine add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left (Address.checked h)
    (by positivity)) (mean_bound h') (by unfold mean;positivity) (by positivity))
    (mul_le_mul_of_nonneg_right (Address.checked h) (by positivity))
end Circuit.Interior
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
