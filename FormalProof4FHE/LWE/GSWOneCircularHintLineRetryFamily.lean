import FormalProof4FHE.LWE.GSWOneCircularHintLineRetry
import FormalProof4FHE.LWE.GSWOneCircularHintGramTrials

/-! # From conditional fixed-pair success to one common scalar for the stored key -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Retry
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Product
open Blocks

variable {r : ℕ → ℕ} (f : ∀ k, ZMod (modulus k) → ℤ)
  (H : ∀ k, Search k (r k)) (L : ℕ → ℕ) (P : Polynomial ℕ)

noncomputable def favorable (k : ℕ) :=
  Pr[rich (narrow k) (passesAt f H L k) (first k) (second k) (P.eval k) |
    seed (dimension k) (narrow k)].toReal

theorem amplify (k : ℕ) :
    favorable f H L P k ≤
      2 * chance (baseAt f H L P) (slopeAt f H L P) L k := by
  refine (coverage (narrow k) (passesAt f H L k) (first k) (second k) (P.eval k)
    (by have := dimension_ge k; omega)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply ENNReal.toReal_mono probEvent_ne_top
  apply probEvent_mono
  intro x hx h
  exact sound f H L P k x.1 x.2 (Carry.error_bound (rows := size r P) k x hx) h

theorem circular_of_retry (Q R : Polynomial ℕ) (D : ∀ k, ViewObserver k)
    (hl : ∀ᶠ k in Filter.atTop, L k ≤ Q.eval k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((R.eval k:ℕ):ℝ) * favorable f H L P k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (IntervalCover.zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (Hint.gap (r := size r P) (I := Grid L)
        (Line.family (baseAt f H L P) (slopeAt f H L P) L) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (IntervalCover.noise k) (D k))) := by
  apply circular_of_line (baseAt f H L P) (slopeAt f H L P) L (R*2) Q D hl _ hz hc
  filter_upwards [hp] with k h
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (amplify f H L P k) (Nat.cast_nonneg _))

end FormalProof4FHE.LWE.GSWOneCircular.Hint.Line.Rank.Retry
