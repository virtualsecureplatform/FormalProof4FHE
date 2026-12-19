module
public import FormalProof4FHE.TFHE.PBSPreciseJoint
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.Precise
open Triple.Dormant Energy
def meanLog : ℚ :=
  let x : ℚ := (31/32)*(119501/1000000000)
  let g : ℚ := 6696*630*13/2^32
  let a := x+394*x^2/8
  let b := (1/32)*(44/1000) + 788*x/3 + g + 394*x*g/4
  let c := b/(2*a)
  a/(1-630*a/2)*((315+c)^2 + 630/4) - a*c^2 + (788*g/3 + 394*g^2/8)

def gap (d : ℕ) : ℚ :=
  6696*(1/(d:ℚ) - (stock.n:ℚ)*13/2^32) - stock.bkSD^2 * 6696^2 * Fine.bound/2 - 1/2 - meanLog

theorem exact_gap (d : ℕ) : (gap d:ℝ) = threshold d - premium γ := by
  have hp : (meanLog:ℝ) = premium γ := by
    norm_num [meanLog,premium,Tilt.cap,Tilt.scale,offset,quadratic,linear,α,Tilt.β,unitPrice,
      fixedCost,γ,stock,tfhepp]
  unfold gap threshold
  push_cast
  rw [hp]

theorem lower_bound (d k : ℕ) (u : ℚ) (hu : 0 ≤ u)
    (he : u = gap d - k*logTwoUpper) :
    2*Real.exp (premium γ - threshold d) ≤ (((2:ℚ)/Tilt.lower k u):ℝ) := by
  have hx : 0 ≤ (u:ℝ) := by exact_mod_cast hu
  have hp : 0 < (Tilt.lower k u:ℝ) := by unfold Tilt.lower; push_cast; positivity
  have ht : (Tilt.lower k u:ℝ) ≤ Real.exp (threshold d - premium γ) := by
    have hl : Real.log 2 ≤ (logTwoUpper:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
    have hu' : (u:ℝ) = threshold d - premium γ - k*(logTwoUpper:ℝ) := by
      rw [he,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,exact_gap]
    unfold Tilt.lower
    push_cast
    refine (mul_le_mul_of_nonneg_left (Tilt.series_le _ hx) (by positivity)).trans ?_
    rw [show (2:ℝ)^k = Real.exp (k*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)],← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)])
  rw [← neg_sub,Real.exp_neg,← div_eq_mul_inv,Rat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) hp ht
end Circuit.Precise
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
