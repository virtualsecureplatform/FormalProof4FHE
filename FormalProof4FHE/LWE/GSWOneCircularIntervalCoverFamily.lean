import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverSearch

/-! # Polynomial loss from compilation with a polynomial relative error -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity (Candidate)

variable {r : ℕ → ℕ} (C : ∀ k, Plan k (r k)) (S : ∀ k, Candidate k)

noncomputable def joint (k : ℕ) :=
  rate (native k) (publicSamples k) (C k) (narrow k) (slack k)

def observer (k : ℕ) : ViewObserver k :=
  StoredParity.validate (native k) (publicSamples k) (radiusAt k) (S k)

def reduction (k : ℕ) :=
  test (native k) (publicSamples k) (radiusAt k + slack k) (retries k) (observer S k) (C k)

noncomputable def binaryGap (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (r k + count k) (narrow k))
    (reduction C S k)

noncomputable def signed (k : ℕ) :=
  signedGap (native k) (publicSamples k) (radiusAt k) (retries k) (slack k)
    (observer S k) (C k) (narrow k)

theorem signed_finite (k : ℕ) (hk : Ready k) :
    joint C k * (recovery S k / 2) ≤
      signed C S k + (1/2:ℝ)^k + (overhead (count k) k + overhead (count k) k) := by
  have hp : 0 ≤ joint C k := by
    unfold joint rate
    apply sub_nonneg.mpr
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probEvent_le_one
  have hr := StoredParity.real_le (noise k) (native k) (publicSamples k) (radiusAt k) (S k)
    (fun x hx ↦ UniformInterval.sample_support_centered_bound _ _ _ _ hx)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hr (by norm_num : (0:ℝ) ≤ 2))
    hp).trans ?_
  refine (signed_upper (native k) (publicSamples k) (radiusAt k) (retries k) (slack k)
    (observer S k) (C k) (narrow k) (fits hk)).trans ?_
  refine add_le_add (add_le_add le_rfl ((StoredParity.false_positive (native k) (publicSamples k)
    (radiusAt k) (S k)).trans (validation hk))) ?_
  unfold overhead loss count
  rw [← mul_add, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith [show 0 ≤ ((narrowPrecision k + weight k:ℕ):ℝ) / (2 * wideRadius k + 1) by positivity,
    show 0 ≤ (1/2:ℝ)^(retries k) by positivity]

theorem finite (k : ℕ) (hk : Ready k) :
    joint C k * (recovery S k / 2) ≤
      binaryGap C S k + (1/2:ℝ)^k + (overhead (count k) k + overhead (count k) k) := by
  refine (signed_finite C S k hk).trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [binaryGap, advantage_eq_boolDistAdvantage]
  exact le_abs_self _

def Enough (P : Polynomial ℕ) : Prop :=
  ∀ᶠ k : ℕ in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) * joint C k

theorem search (P : Polynomial ℕ) (hp : Enough C P)
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap C S k))) :
    negligible (fun k ↦ ENNReal.ofReal (recovery S k)) := by
  have ht := negligible_ofReal_add (negligible_ofReal_add hc DiscreteGaussianTail.half_pow_negligible)
    (negligible_ofReal_add native_overhead_negligible native_overhead_negligible)
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul ht (2*P))
  unfold Enough at hp
  filter_upwards [hp, eventually_ready] with k h hk
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ recovery S k :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine (le_mul_of_one_le_left hn h).trans ?_
  convert mul_le_mul_of_nonneg_left (finite C S k hk) (show 0 ≤ 2*((P.eval k:ℕ):ℝ) by positivity)
    using 1
  ring

theorem circular (D : ∀ k, ViewObserver k) (P : Polynomial ℕ) (hp : Enough C P)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal (binaryGap C (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) :=
  of_search D hz fun j ↦ search C (candidate D j) P hp (hc j)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
