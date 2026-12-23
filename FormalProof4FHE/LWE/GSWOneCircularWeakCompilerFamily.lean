import FormalProof4FHE.LWE.GSWOneCircularWeakCompilerBound

/-! # Inverse-polynomial joint compilation success suffices for fresh GSW -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters Security StoredParity Reduction

abbrev Plan (k r : ℕ) := GSWTranscriptCompiler.Compiler (ZMod (modulus k))
  (dimension k) r (count k)

variable {r : ℕ → ℕ} (C : ∀ k, Plan k (r k)) (S : ∀ k, Candidate k)

noncomputable def probability (k : ℕ) :=
  rate (native k) (publicSamples k) (C k) (narrow k) (narrowPrecision k + weight k)

def challenge (k : ℕ) :=
  test (native k) (publicSamples k) (wideRadius k) (retries k) (verifier S k) (C k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (r k + count k) (narrow k))
    (challenge C S k)

noncomputable def chance (k : ℕ) :=
  success (fresh k) (native k) (publicSamples k) (S k)

theorem chance_nonneg (k : ℕ) : 0 ≤ chance S k :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem finite (k : ℕ) (hk : 2 ≤ k) :
    probability C k * chance S k ≤
      cost C S k + (1/2:ℝ)^k + (overhead (count k) k + overhead (count k) k) := by
  have hp : 0 ≤ probability C k := by
    unfold probability rate
    apply sub_nonneg.mpr
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probEvent_le_one
  have hr := real_le (fresh k) (native k) (publicSamples k) (wideRadius k) (S k) (fresh_bound k)
  refine (mul_le_mul_of_nonneg_left hr hp).trans ?_
  refine (upper (native k) (publicSamples k) (wideRadius k) (retries k) (verifier S k)
    (C k) (narrow k) (narrowPrecision k + weight k)).trans ?_
  refine add_le_add (add_le_add le_rfl ((false_positive (native k) (publicSamples k)
    (wideRadius k) (S k)).trans (margin k hk))) (add_le_add le_rfl ?_)
  unfold overhead loss
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)

def Sufficient (P : Polynomial ℕ) : Prop :=
  ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) * probability C k

theorem search (P : Polynomial ℕ) (hp : Sufficient C P)
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost C S k))) :
    negligible (fun k ↦ ENNReal.ofReal (chance S k)) := by
  have ht := negligible_ofReal_add (negligible_ofReal_add hc DiscreteGaussianTail.half_pow_negligible)
    (negligible_ofReal_add native_overhead_negligible native_overhead_negligible)
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul ht P)
  unfold Sufficient at hp
  filter_upwards [hp, Filter.eventually_ge_atTop 2] with k h hk
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (le_mul_of_one_le_left (chance_nonneg S k) h).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (finite C S k hk) (Nat.cast_nonneg _)

variable (D : ∀ k, ViewObserver k)

def candidate (j k : ℕ) : Candidate k :=
  solver (cutoff k) (native k) (publicSamples k) (D k) (Query.depth j k)

theorem circular (P : Polynomial ℕ) (hp : Sufficient C P)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (cost C (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) :=
  circular_of_search D hz fun j ↦ search C (candidate D j) P hp (hc j)

end FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
