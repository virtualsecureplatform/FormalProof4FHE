module
public import FormalProof4FHE.TFHE.PBSDenseCost
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Dense
open Triple.Dormant Energy Tilt Circuit
def gap (d : ℕ) : ℚ :=
  6696*Coupled.residual d - stock.bkSD^2 * 6696^2 * Dense.bound/2 - 1/2 - meanLog


/-- Risk of either sign, with all 511 initial cells. -/
def check (d k n : ℕ) : Bool :=
  let u := gap d - k*logTwoUpper
  decide (0 ≤ u ∧ 511*((2:ℚ)/lower k u + 1/2^148) ≤ 1/2^n)

theorem exact_gap (d : ℕ) : (gap d:ℝ) = threshold d - premium := by
  have hp : (meanLog:ℝ) = premium := by
    norm_num [meanLog,premium,Tilt.cap,Tilt.scale,Tilt.offset,Tilt.quadratic,Tilt.linear,Tilt.α,Tilt.β]
  unfold gap threshold
  push_cast
  rw [hp]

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

theorem checked {d k n : ℕ} (h : check d k n) : bill d ≤ 1/2^n := by
  obtain ⟨hp,hq⟩ := of_decide_eq_true h
  have hh := lower_bound d k _ hp rfl
  unfold bill
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by norm_num : (0:ℝ) ≤ 511)) ?_
  rw [Rat.cast_ofNat]
  have ht := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at ht
  exact ht
end Dense
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
