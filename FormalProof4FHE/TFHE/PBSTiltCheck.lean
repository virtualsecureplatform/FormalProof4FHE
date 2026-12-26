module
public import FormalProof4FHE.TFHE.PBSTiltRate
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Tilt
open Triple.Dormant Energy

/-- Rational form of the secret average used in the rate checker. -/
def meanLog : ℚ :=
  let x : ℚ := (31/32)*(14525/100000000)
  let a := x+394*x^2/8
  let b := (1/32)*(44/1000) + 788*x/3
  let c := b/(2*a)
  a/(1-630*a/2)*((315+c)^2 + 630/4) - a*c^2

def gap (d : ℕ) : ℚ :=
  6696*Coupled.residual d - stock.bkSD^2 * 6696^2 * Fine.bound/2 - 1/2 - meanLog

def lower (k : ℕ) (u : ℚ) : ℚ :=
  2^k * (1+u+u^2/2+u^3/6+u^4/24+u^5/120)

/-- The two rates are in units of 2⁻⁵⁰. The first is for the signed
step-four test and the second is for unit translations. -/
def check (d k c f : ℕ) : Bool :=
  let u := gap d - k*logTwoUpper
  let r := 511*((2:ℚ) / lower k u + 9/2^63)
  decide (0 ≤ u ∧ 48/2^50 + r ≤ (c:ℚ)/2^50 ∧ 322/2^54 + r ≤ (f:ℚ)/2^50)

theorem exact_gap (d : ℕ) : (gap d:ℝ) = threshold d - premium := by
  have hp : (meanLog:ℝ) = premium := by
    norm_num [meanLog,premium,cap,scale,offset,quadratic,linear,α,β]
  unfold gap threshold
  push_cast
  rw [hp]

theorem series_le (x : ℝ) (hx : 0 ≤ x) :
    1+x+x^2/2+x^3/6+x^4/24+x^5/120 ≤ Real.exp x := by
  refine le_trans ?_ (Real.sum_le_exp_of_nonneg hx 6)
  norm_num [Finset.sum_range_succ,Nat.factorial]

theorem lower_bound (d k : ℕ) (u : ℚ) (hu : 0 ≤ u)
    (he : u = gap d - k*logTwoUpper) :
    2*Real.exp (premium - threshold d) ≤ (((2:ℚ)/lower k u):ℝ) := by
  have hx : 0 ≤ (u:ℝ) := by exact_mod_cast hu
  have hp : 0 < (lower k u:ℝ) := by unfold lower; push_cast; positivity
  have ht : (lower k u:ℝ) ≤ Real.exp (threshold d - premium) := by
    have hl : Real.log 2 ≤ (logTwoUpper:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
    have hu' : (u:ℝ) = threshold d - premium - k*(logTwoUpper:ℝ) := by
      rw [he,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,exact_gap]
    unfold lower
    push_cast
    refine (mul_le_mul_of_nonneg_left (series_le _ hx) (by positivity)).trans ?_
    rw [show (2:ℝ)^k = Real.exp (k*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)],← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)])
  rw [← neg_sub,Real.exp_neg,← div_eq_mul_inv,Rat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) hp ht

end Tilt
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
