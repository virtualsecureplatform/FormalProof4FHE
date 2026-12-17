import FormalProof4FHE.LWE.GSWOneCircularHintEquation

/-! # The exact-equation reduction for the original fresh stored key -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Hint
open IntervalCover GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Product

abbrev Index (k : ℕ) := Ticket (dimension k) (narrowPrecision k)

noncomputable def penalty : Polynomial ℕ :=
  let t := Polynomial.X + 1
  2 * ((2 * (2 * t^5 + 1 + t^4) + 1) * (2 * t^4 + 1))

theorem penalty_eval (k : ℕ) : penalty.eval k = 2 * Fintype.card (Index k) := by
  unfold Index Ticket
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  simp [penalty, narrowPrecision, dimension,
    RecursiveFeatureBootstrapParameters.dimension, RecursiveFeaturePublicKeyParameters.dimension,
    binaryDimension, scale]

variable {r : ℕ → ℕ} (l : ∀ k, Fin (r k)) (H : ∀ k, ℤ → Algorithm k (r k))

def plans (k : ℕ) (b : Index k) : Plan k (r k) :=
  compiler (native k) (publicSamples k) (levelAt k)
    (Pair.expand (first k) (second k) (run (l k) (narrowPrecision k) (H k) b))

noncomputable def failure (k : ℕ) :=
  Pr[fail (l k) (H k) (first k) (second k) (levelAt k) (precision k) |
    Pair.instanceDraw (dimension k) (r k) (narrow k)].toReal

theorem joint_mass (k : ℕ) (hk : Ready k) :
    1 ≤ mass (r := r) (I := Index) (plans l H) k + (dimension k:ℝ)^2 * failure l H k := by
  let F := fun b : Index k ↦ Pair.expand (first k) (second k)
    (run (l k) (narrowPrecision k) (H k) b)
  let B := fun b ↦ miss (native k) (publicSamples k) (levelAt k) (F b) (precision k)
  let S := tapes (narrow k) (dimension k) (r k) (count k)
  have hu : Pr[fun t ↦ ∃ b, ¬ B b t | S].toReal ≤ mass (r := r) (I := Index) (plans l H) k := by
    refine (union S B).trans (Finset.sum_le_sum fun b _ ↦ ?_)
    exact sub_le_sub_left (ENNReal.toReal_mono probEvent_ne_top
      (failure_le (native k) (publicSamples k) (levelAt k) (F b) (precision k)
        (narrowPrecision k) rfl (stretch hk) (narrow k) (narrow_support_bound k))) _
  have hf : Pr[fun t ↦ ∀ b, B b t | S].toReal ≤ (dimension k:ℝ)^2 * failure l H k := by
    have h := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) probEvent_ne_top)
      (all_miss (l k) (narrowPrecision k) (H k) (first k) (second k) (native k)
        (publicSamples k) (levelAt k) (precision k) (narrow k) (distinct k) (narrow_support_bound k))
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow] at h
    exact h
  have ht := congrArg ENNReal.toReal (probEvent_compl S (fun t ↦ ∀ b, B b t))
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top] at ht
  simp only [not_forall, probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  linarith only [ht,hu,hf]

theorem circular_of_equation (D : ∀ k, ViewObserver k)
    (hp : ∀ᶠ k in Filter.atTop, (dimension k:ℝ)^2 * failure l H k ≤ 1/2)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (gap (r := r) (I := Index) (plans l H) (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  refine Hint.circular (r := r) (I := Index) (plans l H) penalty D ?_ hz hc
  filter_upwards [hp, eventually_ready] with k hh hk
  rw [penalty_eval, Nat.cast_mul, Nat.cast_ofNat]
  have h : 1/2 ≤ mass (r := r) (I := Index) (plans l H) k := by
    linarith only [joint_mass l H k hk, hh]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (Fintype.card (Index k)))]

end FormalProof4FHE.LWE.GSWOneCircular.Hint
