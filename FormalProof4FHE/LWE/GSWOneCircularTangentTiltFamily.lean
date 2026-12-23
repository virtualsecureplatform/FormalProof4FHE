import FormalProof4FHE.LWE.GSWOneCircularTangentTilt

/-! # Localizing the original circular game to exceptional secrets -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Twin
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle Prediction

variable (D : ∀ k, ViewObserver k)
  {β : ℕ → Type} [∀ k, Fintype (β k)] [∀ k, SampleableType (β k)]
  (G : ∀ k, β k → Vec (modulus k) (dimension k))

noncomputable def batchCost (k : ℕ) :=
  LearningWithErrors.realAdvantage
    (binary (dimension k) ((dimension k).choose 2 + (dimension k).choose 2) (narrow k))
    (test (cutoff k) (High.observer Slot.full D k) (G k))

omit [∀ k, Fintype (β k)] in
theorem decay (P : Polynomial ℕ) (x : ℕ → ℝ) (hx : ∀ k, 0 ≤ x k)
    (hs : ∀ᶠ k in Filter.atTop, (x k)^2 ≤ ((P.eval k : ℕ) : ℝ) * (4 * batchCost D G k))
    (hc : negligible (fun k ↦ ENNReal.ofReal (batchCost D G k))) :
    negligible (fun k ↦ ENNReal.ofReal (x k)) := by
  refine SearchFiber.decay_of_square _ hx ?_
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul hc (P * 4))
  filter_upwards [hs] with k hk
  rw [Polynomial.eval_mul, show Polynomial.eval k (4 : Polynomial ℕ) = 4 by simp,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
  exact ENNReal.ofReal_le_ofReal hk

theorem weighted_decay (P : Polynomial ℕ) (w : ∀ k, β k → Bits (dimension k) → ℝ)
    (hp : ∀ᶠ k in Filter.atTop, density (w k) ≤ ((P.eval k : ℕ) : ℝ))
    (hc : negligible (fun k ↦ ENNReal.ofReal (batchCost D G k))) :
    negligible (fun k ↦ ENNReal.ofReal (weighted (narrow k) (cutoff k)
      (High.observer Slot.full D k) (G k) (w k))) := by
  refine decay D G P _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) ?_ hc
  filter_upwards [hp] with k hk
  exact (weighted_sq _ _ _ _ _).trans (mul_le_mul_of_nonneg_right hk
    (mul_nonneg (by norm_num) (advantage_nonneg _ _)))

noncomputable def remainder (P : Polynomial ℕ) (k : ℕ) :=
  𝔼 s, exceptional (narrow k) (cutoff k) (High.observer Slot.full D k) (G k) ((P.eval k : ℕ)) s

theorem circular_iff_exceptional (P : Polynomial ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (batchCost D G k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remainder D G P k|) := by
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  simp_rw [table_eq]
  apply Internal.Shuffle.transfer
  refine decay D G P _ (fun _ ↦ abs_nonneg _) (Filter.Eventually.of_forall fun k ↦ ?_) hc
  rw [sq_abs]
  exact exceptional_sq _ _ _ _ _ (Nat.cast_nonneg _)

noncomputable def tailBias (P : Polynomial ℕ) (k : ℕ) :=
  𝔼 s, if ((P.eval k : ℕ) : ℝ) *
      retention (narrow k) (cutoff k) (High.observer Slot.full D k) (G k) s < 4
    then |bias (narrow k) (cutoff k) (High.observer Slot.full D k) s 0| else 0

theorem circular_of_retention (P : Polynomial ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (batchCost D G k)))
    (ht : negligible (fun k ↦ ENNReal.ofReal (tailBias D G P k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff_exceptional D G P hz hc]
  refine negligible_of_le (fun k ↦ ENNReal.ofReal_le_ofReal ?_) ht
  unfold remainder tailBias
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  split
  · unfold exceptional
    split
    · exact le_rfl
    · rw [abs_zero]
      exact abs_nonneg _
  next h =>
    rw [show exceptional (narrow k) (cutoff k) (High.observer Slot.full D k) (G k)
      (P.eval k : ℕ) s = 0 from by
        by_contra hn
        exact h (rare _ _ _ _ _ (Nat.cast_nonneg _) _ hn), abs_zero]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Twin
