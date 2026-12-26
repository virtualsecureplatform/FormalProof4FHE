module
public import FormalProof4FHE.TFHE.PBSGreedyAdvance
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Greedy
open Double Triple.Dormant Transcript Harmonic
set_option exponentiation.threshold 18000

def allowance (m : ℕ) := Real.exp (12 * (7/8)^(5268-m)) * (5/2)^(m-5268)

theorem start : 1 ≤ allowance 0 := by
  rw [allowance,Nat.zero_sub,pow_zero,mul_one]
  exact Real.one_le_exp_iff.mpr (by positivity)

theorem growth (m : ℕ) : allowance m * charge m ≤ allowance (m+1) := by
  rcases lt_or_ge m 5268 with hm|hm
  · rw [allowance,allowance,Nat.sub_eq_zero_of_le hm.le,
      Nat.sub_eq_zero_of_le (show m+1 ≤ 5268 from hm),pow_zero,mul_one,mul_one]
    have hh : charge m ≤ Real.exp (3/2 * slack m) := by
      rw [charge,add_comm]
      exact Real.add_one_le_exp _
    refine le_trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le) ?_
    · rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      rw [slack,show 5268-m=5267-m+1 by omega,pow_succ,show 5268-(m+1)=5267-m by omega]
      exact le_of_eq (by ring)
  rw [allowance,allowance,Nat.sub_eq_zero_of_le hm,Nat.sub_eq_zero_of_le (by omega : 5268 ≤ m+1),
    show m+1-5268=m-5268+1 by omega,pow_succ,charge,slack,
    Nat.sub_eq_zero_of_le (by omega : 5267 ≤ m)]
  exact le_of_eq (by ring)

theorem late {n : ℕ} (h : 5325 ≤ n) :
    allowance n ≤ 2^18 * (5/2:ℝ)^(n-5268) := by
  rw [allowance,Nat.sub_eq_zero_of_le (by omega : 5268 ≤ n),pow_zero,mul_one]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show (2:ℝ)^18 = Real.exp ((18:ℕ)*Real.log 2) by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)]]
  exact Real.exp_le_exp.mpr (by push_cast;linarith only [Real.log_two_gt_d9])
end Circuit.Greedy
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
