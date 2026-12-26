module
public import FormalProof4FHE.TFHE.PBSRMSGap
@[expose] public section
namespace FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
open Words Words.Native Words.Fourier Words.Fourier.Stockham Projected Triple
open scoped BigOperators Fin.CommRing
noncomputable section
open MeasureTheory ProbabilityTheory
set_option synthInstance.maxSize 4096

namespace Circuit.RMS
open Triple.Dormant Circuit.Dyadic
variable (q : Dyadic.Rate) (n : ℕ)
theorem lower_bound (d k : ℕ) (u : ℚ) (hu : 0 ≤ u)
    (he : u = gap q n d - k*logTwoUpper) :
    2*Real.exp (Dyadic.premium q (γ q) - threshold q n d) ≤ (((2:ℚ)/Tilt.lower k u):ℝ) := by
  have hx : 0 ≤ (u:ℝ) := by exact_mod_cast hu
  have hp : 0 < (Tilt.lower k u:ℝ) := by unfold Tilt.lower; push_cast; positivity
  have ht : (Tilt.lower k u:ℝ) ≤ Real.exp (threshold q n d - Dyadic.premium q (γ q)) := by
    have hl : Real.log 2 ≤ (logTwoUpper:ℝ) := Real.log_two_lt_d9.le.trans (by norm_num [logTwoUpper])
    have hu' : (u:ℝ) = threshold q n d - Dyadic.premium q (γ q) - k*(logTwoUpper:ℝ) := by
      rw [he,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,exact_gap]
    unfold Tilt.lower
    push_cast
    refine (mul_le_mul_of_nonneg_left (Tilt.series_le _ hx) (by positivity)).trans ?_
    rw [show (2:ℝ)^k = Real.exp (k*Real.log 2) by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)],← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) k)])
  rw [← neg_sub,Real.exp_neg,← div_eq_mul_inv,Rat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) hp ht

def check (d k b : ℕ) : Bool :=
  let v := gap q n d - k*logTwoUpper
  decide (n ≤ 222 ∧ 0 ≤ v ∧ 511*((2:ℚ)/Tilt.lower k v + 1/2^n) ≤ 1/2^b)

theorem checked {d k b : ℕ} (h : check q n d k b) :
    bill q n d ≤ 1/2^b := by
  obtain ⟨_,hp,hq⟩ := of_decide_eq_true h
  have hh := lower_bound q n d k _ hp rfl
  unfold bill
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_left hh _) (by norm_num : (0:ℝ) ≤ 511)) ?_
  rw [Rat.cast_ofNat]
  have ht := (Rat.cast_le (K := ℝ)).mpr hq
  push_cast at ht
  exact ht
end Circuit.RMS
end
end FormalProof4FHE.TFHE.PBSCheck.Tail.Primitive.Gates.Renew.Direct.History
