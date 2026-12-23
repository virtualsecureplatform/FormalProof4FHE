import FormalProof4FHE.LWE.GSWOneCircularPairBlockInterval
import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverReusable

/-! # Hidden pairs at polynomial relative precision with the reusable interval parameters -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block.Relative
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters Security IntervalCover
open StoredParity (Candidate)

variable {d l r : ℕ → ℕ} (u v : ∀ k, Fin (d k))
  (S : ∀ k, Solver (modulus k) (d k) (r k))
  (e : ∀ k, Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (A : ∀ k, Candidate k)

def test (k : ℕ) := trial (u k) (v k) (levelAt k) (S k) (e k) (native k)
  (publicSamples k) (radiusAt k + slack k) (retries k) (observer A k)

noncomputable def budget (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (samples d r k) (narrow k))
    (test u v S e A k)

noncomputable def chance (k : ℕ) :=
  (rate (narrow k) (u k) (v k) (levelAt k) (precision k) (S k)).toReal

noncomputable def miss (k : ℕ) :=
  Pr[fails (u k) (v k) (S k) (levelAt k) (precision k) |
    instanceDraw (d k) (r k) (narrow k)].toReal

theorem chance_eq (k : ℕ) : chance u v S k = 1 - miss u v S k := by
  have ht := congrArg ENNReal.toReal (probEvent_compl
    (instanceDraw (d k) (r k) (narrow k))
    (fails (u k) (v k) (S k) (levelAt k) (precision k)))
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top,
    probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  exact eq_sub_of_add_eq' ht

theorem bound (k : ℕ) (hk : Ready k) (hu : u k ≠ v k) :
    (chance u v S k)^((d k).choose 2) / 2 * recovery A k ≤
      budget u v S e A k + (1/2:ℝ)^k + overhead (count k) k := by
  have hq : 2 ∣ modulus k := by
    rw [modulus]
    exact dvd_pow_self _ (by simp [scale])
  have hr := StoredParity.real_le (noise k) (native k) (publicSamples k) (radiusAt k) (A k)
    (fun x hx ↦ UniformInterval.sample_support_centered_bound _ _ _ _ hx)
  refine (mul_le_mul_of_nonneg_left hr (div_nonneg
    (pow_nonneg ENNReal.toReal_nonneg _) (by norm_num))).trans ?_
  refine (widened (u k) (v k) (levelAt k) (precision k) (S k) (e k) (native k)
    (publicSamples k) (narrow k) (narrowPrecision k) (radiusAt k) (retries k)
    (observer A k) hq hu rfl (stretch hk) (narrow_support_bound k) (fits hk)).trans ?_
  refine add_le_add (add_le_add le_rfl ((StoredParity.false_positive (native k)
    (publicSamples k) (radiusAt k) (A k)).trans (validation hk))) ?_
  unfold overhead Reduction.loss
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _)

variable (D : ∀ k, ViewObserver k)

theorem logarithmic (hu : ∀ᶠ k in Filter.atTop, u k ≠ v k)
    (hp : ∀ᶠ k in Filter.atTop, 2 * (((d k).choose 2 : ℝ) + layers k) *
      miss u v S k ≤ layers k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (budget u v S e (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine of_search D hz fun j ↦ ?_
  let A := WeakCompiler.candidate D j
  have ht := negligible_ofReal_add (negligible_ofReal_add (hc j)
    DiscreteGaussianTail.half_pow_negligible) native_overhead_negligible
  let P : Polynomial ℕ := Polynomial.X + 1
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul ht (2*P))
  filter_upwards [hu, hp, eventually_ready] with k h he hk
  have hf : miss u v S k ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probEvent_le_one
  have hw : 1 ≤ ((P.eval k:ℕ):ℝ) * (chance u v S k)^((d k).choose 2) := by
    rw [chance_eq]
    exact threshold k _ (by have := hk.1; omega) _ ENNReal.toReal_nonneg hf he
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul, Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ recovery A k :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine (le_mul_of_one_le_left hn hw).trans ?_
  convert mul_le_mul_of_nonneg_left (bound u v S e A k hk h)
    (show 0 ≤ 2*((P.eval k:ℕ):ℝ) by positivity) using 1
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block.Relative
