module
public import FormalProof4FHE.HasteBoots.WhirHonestWorkSeed

@[expose] public section
/-! A polynomial bound for the first seed failure. The subtracted term
accounts for histories already removed on a previous observation. -/
namespace FormalProof4FHE.HasteBoots.WhirHonestWorkCurve
open InputIndexedOracle MeasureTheory
open WhirHonestWorkSeed (failure known cover)
noncomputable section

def curve (x d : ℝ) := x^2 - x^2 * (x-d)^2 / 4

theorem stepBound (x d p : ℝ) (hx : 0 ≤ x) (hd : 0 ≤ d) (le : x + d ≤ 101/100) (tiny : d ≤ 1/20)
    (hp : p ≤ curve x d) :
    p + (1-p) * (2*x*d + d^2) ≤ curve (x+d) d := by
  have low : x^2 / 2 ≤ curve x d := by
    have a : (x-d)^2 ≤ 2 := by nlinarith
    unfold curve
    nlinarith only [mul_le_mul_of_nonneg_left a (sq_nonneg x),sq_nonneg x]
  have prob : 2*x*d + d^2 ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ 101/100-x by linarith) hd]
  have paid := mul_le_mul_of_nonneg_right low (by positivity : 0 ≤ 2*x*d + d^2)
  have monotone := mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr prob)
  unfold curve at *
  linarith only [paid,monotone,show 0 ≤ x^2 * d^2 by positivity]

theorem linear (x d : ℝ) (hx : 0 ≤ x) (upper : x ≤ 101/100) (hd : 0 ≤ d) (small : d ≤ 1/20) :
    curve x d ≤ x * (4/5) := by
  have base : 0 ≤ x * (x-1)^2 * (x+2) := by positivity
  have extra : x * x^2 * d ≤ x * (11/10) * (1/20) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith : x^2 ≤ 11/10) hx) small hd (by positivity)
  unfold curve
  linarith only [base,extra,mul_le_mul_of_nonneg_left upper hx,hx,show 0 ≤ x^2 * d^2 by positivity]

variable {S A : Type} (step : S → OracleMachine.Command S A) (s : S)

private theorem prob (q : ℕ) (hi : q ≤ 2^128 + 2^120) :
    (law (failure step s q)).toReal ≤ curve (q / 2^128) (1 / 2^128) := by
  induction q with
  | zero => simp [WhirHonestWorkSeed.failure,curve]
  | succ q ih =>
    have le : (q : ℝ) / 2^128 + 1 / 2^128 ≤ 101/100 := by
      rw [← add_div,div_le_iff₀ (by positivity)]
      have : (q : ℝ) + 1 ≤ 2^128 + 2^120 := by exact_mod_cast hi
      linarith
    have a := stepBound _ _ _ (by positivity) (by positivity) le (by norm_num)
      (ih (Nat.le_of_succ_le hi))
    have h := ENNReal.toReal_mono (by finiteness) (WhirHonestWorkSeed.next step s q)
    have meas := (WhirHonestWorkSurvival.measurable step s q _ (known step s q)).compl
    rw [compl_compl] at meas
    rw [ENNReal.toReal_add (by finiteness) (by finiteness),ENNReal.toReal_mul,
      prob_compl_eq_one_sub meas,ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
      ENNReal.toReal_one,ENNReal.toReal_div,ENNReal.toReal_natCast,
      ENNReal.toReal_pow,ENNReal.toReal_ofNat] at h
    push_cast at h ⊢
    rw [add_div]
    refine h.trans (le_of_eq ?_ |>.trans a)
    ring

theorem bounded (q : ℕ) (hi : q ≤ 2^128 + 2^120) :
    law (WhirSeedPrefix.bad step s q 32) ≤ (q : ENNReal) / 2^128 * (4 / 5) := by
  refine (measure_mono (cover step s q)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul,ENNReal.toReal_div,ENNReal.toReal_natCast,ENNReal.toReal_pow,
    ENNReal.toReal_ofNat]
  refine (prob step s q hi).trans (linear _ _ (by positivity) ?_ (by positivity) (by norm_num))
  rw [div_le_iff₀ (by positivity)]
  have : (q : ℝ) ≤ 2^128 + 2^120 := by exact_mod_cast hi
  linarith

end
end FormalProof4FHE.HasteBoots.WhirHonestWorkCurve
