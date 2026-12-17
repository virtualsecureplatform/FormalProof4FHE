import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverBudget

/-! # Reducing the fresh game to candidate success at the adjusted noise radius -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Flip.Original (size size_eq)
open StoredParity (Candidate)

variable (D : ∀ k, ViewObserver k)

def plain (k : ℕ) :=
  NoiseFlooding.reduction (noise k)
    (liftObserver (native k) (dimension k) (publicSamples k) (D k))

noncomputable def zeroGap (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (count k) (narrow k)) (plain D k)

noncomputable def bias (k : ℕ) :=
  |StoredParity.signedBias (cutoff k) (noise k) (native k) (publicSamples k) (D k)|

noncomputable def recovery (S : ∀ k, Candidate k) (k : ℕ) :=
  StoredParity.success (noise k) (native k) (publicSamples k) (S k)

theorem linear (k : ℕ) (hk : Ready k) :
    advantage (native k) (dimension k) (publicSamples k) (noise k) (D k) ≤
      (dimension k + 1:ℝ) * bias D k +
        (overhead (count k) k + (zeroGap D k + overhead (count k) k)) := by
  have ha := StoredParity.comparison (cutoff k) (native k) (publicSamples k) (D k)
    (radiusAt k) (retries k) (r := scale k ^ 2) (by simp [modulus]) (Overlap.room k hk.1)
  have hb := zero_narrow (dimension k) (narrow k) (radiusAt k) (retries k)
    (narrow_support_bound k) (liftObserver (native k) (dimension k) (publicSamples k) (D k))
  refine (sub_le_iff_le_add'.mp (abs_le.mp ha).2).trans (add_le_add le_rfl
    (add_le_add ?_ (hb.trans (add_le_add le_rfl ?_))))
  · unfold overhead loss
    have h : 2 ^ cutoff k ≤ narrowPrecision k + weight k := Nat.le_add_left _ _
    have hr := radius_ge hk
    gcongr
  · unfold overhead loss
    have hr := radius_ge hk
    have h := Nat.le_add_right (narrowPrecision k) (weight k)
    gcongr

theorem of_search
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroGap D k)))
    (hr : ∀ j, negligible (fun k ↦ ENNReal.ofReal (recovery (candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (noise k) (D k))) := by
  have hy : negligible (fun k ↦ ENNReal.ofReal (bias D k / 2)) := by
    refine Query.decay (d := dimension) (fun k ↦ le_rfl) _
      (fun j ↦ recovery (candidate D j)) (fun _ ↦ div_nonneg (abs_nonneg _) (by norm_num)) ?_ ?_ hr
    · intro j k
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · intro j k
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact StoredParity.search_bound (cutoff k) (noise k) (native k) (publicSamples k) (D k)
        (Query.depth j k)
  have ht : negligible (fun k ↦ ENNReal.ofReal ((dimension k + 1:ℝ) * bias D k)) := by
    refine negligible_of_le ?_ (negligible_polynomial_mul (negligible_ofReal_add hy hy) (size+1))
    intro k
    rw [Polynomial.eval_add, Polynomial.eval_one, size_eq, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_add, Nat.cast_one, add_halves]
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add ht
    (negligible_ofReal_add native_overhead_negligible
      (negligible_ofReal_add hz native_overhead_negligible)))
  filter_upwards [eventually_ready] with k hk
  exact ENNReal.ofReal_le_ofReal (linear D k hk)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
