module
public import FormalProof4FHE.HasteBoots.HayateTape

@[expose] public section
/-!
# Exhaustion and exceptional outputs on a finite byte prefix
-/
namespace FormalProof4FHE.HasteBoots.HayateTape

open OracleSpec OracleComp MeasureTheory NativeFields BudgetedUniformSequence
open WhirNoPowQueries HayateFiatShamir
open scoped Classical ENNReal
noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 1024

def reject := RejectionSampling.reject (CanonicalByteSampler.accepted goldilocksModulus)

theorem reject_lt : reject < 1 :=
  RejectionSampling.reject_lt_one _ (CanonicalByteSampler.accepted_nonempty _ valid)

theorem difference : chance = 1 - reject := by
  simp only [chance, reject, CanonicalCoefficientVector.completion, CanonicalByteSampler.runPrefix_eq,
    RejectionSampling.success_probability, RejectionSampling.one_sub_reject]
  simp

theorem reject_le : reject.toReal ≤ 1 / (2:ℝ)^32 := by
  have h : 1 - reject = (goldilocksModulus : ℝ≥0∞) / ↑(2^64 : ℕ) := by
    rw [reject, RejectionSampling.one_sub_reject]
    simpa only [Finset.filter_true, Finset.card_univ, Fintype.card_fin,
      show CanonicalByteSampler.bits goldilocksModulus = 64 by decide +kernel] using
      CanonicalByteSampler.hit_fraction _ valid (fun _ => True)
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sub_of_le reject_lt.le ENNReal.one_ne_top, ENNReal.toReal_one,
    ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at he
  norm_num [goldilocksModulus] at he
  linarith

theorem recursive (f n : ℕ) : completion step (f+1) (n+1) =
    reject * completion step f (n+1) + chance * completion step f n := by
  have h : Pr{let v ← step}[v = none] = reject := by
    unfold step CanonicalCoefficientVector.scalar
    rw [prEvent_map]
    simp only [Option.map_eq_none_iff, CanonicalByteSampler.runPrefix_eq,
      RejectionSampling.suspended_probability, pow_one]
    rfl
  simp only [completion_eq_mass step chance (CanonicalCoefficientVector.scalar_law _ valid 1), h]
  rw [mass]

theorem recurrence (f n : ℕ) : (completion step (f+1) (n+1)).toReal =
    reject.toReal * (completion step f (n+1)).toReal +
      (1 - reject.toReal) * (completion step f n).toReal := by
  have finite (i : ℕ) := ne_of_lt ((completion_le_one step f i).trans_lt ENNReal.one_lt_top)
  have r := ne_of_lt (reject_lt.trans ENNReal.one_lt_top)
  have a := ne_of_lt (tsub_le_self.trans_lt ENNReal.one_lt_top : 1 - reject < ⊤)
  rw [recursive, difference, ENNReal.toReal_add (ENNReal.mul_ne_top r (finite _))
    (ENNReal.mul_ne_top a (finite _)), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_sub_of_le reject_lt.le ENNReal.one_ne_top, ENNReal.toReal_one]

/-- A uniform bound for arbitrary requested coefficient counts. -/
def excess (f n : ℕ) : ℝ := ((2:ℝ)^32)^n * (1 / (2:ℝ)^31)^f

theorem shortage (f n : ℕ) : 1 - (completion step f n).toReal ≤ excess f n := by
  induction f generalizing n with
  | zero =>
    have h : (1:ℝ) ≤ ((2:ℝ)^32)^n := one_le_pow₀ (by norm_num)
    simpa only [excess, pow_zero, mul_one] using
      (sub_le_self (1:ℝ) (ENNReal.toReal_nonneg (a := completion step 0 n))).trans h
  | succ f ih =>
    cases n with
    | zero =>
      rw [completion_eq_mass step chance (CanonicalCoefficientVector.scalar_law _ valid 1),
        mass, ENNReal.toReal_one, sub_self]
      unfold excess
      positivity
    | succ n =>
      have hr : reject.toReal ≤ 1 := reject_le.trans (by norm_num)
      rw [recurrence]
      calc
        _ = reject.toReal * (1 - (completion step f (n+1)).toReal) +
            (1 - reject.toReal) * (1 - (completion step f n).toReal) := by ring
        _ ≤ reject.toReal * excess f (n+1) + (1 - reject.toReal) * excess f n :=
          add_le_add (mul_le_mul_of_nonneg_left (ih _) ENNReal.toReal_nonneg)
            (mul_le_mul_of_nonneg_left (ih _) (by linarith))
        _ ≤ (1 / (2:ℝ)^32) * excess f (n+1) + 1 * excess f n :=
          add_le_add (mul_le_mul_of_nonneg_right reject_le (by unfold excess; positivity))
            (mul_le_mul_of_nonneg_right (sub_le_self _ ENNReal.toReal_nonneg)
              (by unfold excess; positivity))
        _ = _ := by unfold excess; rw [pow_succ, pow_succ]; ring

theorem excess_le {f n : ℕ} (room : 32 * n + 320 ≤ 31 * f) : excess f n ≤ 1 / (2:ℝ)^320 := by
  unfold excess
  rw [one_div, inv_pow, ← div_eq_mul_inv, ← pow_mul, ← pow_mul,
    div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
  exact pow_le_pow_right₀ (by norm_num) room

theorem complement {Y : Type} [Fintype Y] [Nonempty Y] (event : Y → Prop) :
    fraction (fun y => ¬event y) = 1 - fraction event := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) event
  rw [Finset.card_univ] at h
  have eq : ((Finset.univ.filter event).card : ℝ) +
      (Finset.univ.filter (fun y => ¬event y)).card = Fintype.card Y := by exact_mod_cast h
  simp only [fraction, rate]
  rw [eq_sub_iff_add_eq, ← add_div, add_comm, eq, div_self (by positivity)]

theorem suspended {f n : ℕ} {Y : Type} [Fintype Y] [Nonempty Y]
    (sample : RawNoPow f → Option Y)
    (law : ∀ event, fraction (fun v => (sample v).elim False event) =
      (completion step f n).toReal * fraction event) (event : Y → Prop) :
    fraction (fun v => (sample v).elim True event) ≤ excess f n + fraction event := by
  have h : (fun v => ¬ (sample v).elim True event) =
      (fun v => (sample v).elim False (fun z => ¬event z)) := by
    funext v
    cases sample v <;> simp
  have e := complement (fun v => (sample v).elim True event)
  rw [h, law, complement] at e
  have hc := ENNReal.toReal_mono ENNReal.one_ne_top (completion_le_one step f n)
  rw [ENNReal.toReal_one] at hc
  have hf : 0 ≤ fraction event := by unfold fraction rate; positivity
  nlinarith [shortage f n]

theorem risk {f : ℕ} (enough : 17 ≤ f) (event : HayateGoldSix.K → Prop) :
    fraction (fun v : RawNoPow f => (sextic v).elim True event) ≤
      1 / (2:ℝ)^320 + fraction event :=
  (suspended (@sextic f) (sextic_law f) event).trans (add_le_add_left (excess_le (by omega)) _)

end
end FormalProof4FHE.HasteBoots.HayateTape
