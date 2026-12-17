import FormalProof4FHE.LWE.GSWOneCircularSlotGap

/-! # Bounding the sum of squared late correlations with one LWE dimension -/

open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Slot
open High Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d h m t : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (hm : ∀ k, m k ≤ d k) (ht : ∀ k, t k ≤ m k)

def reduction (h : ℕ → ℕ) (p k : ℕ) :=
  solve (hm k) (ht k) (cutoff k) (h k) (digits k) (High.observer e D k) (Query.depth p k)

noncomputable def score (h : ℕ → ℕ) (p k : ℕ) :=
  RandomCheck.score (reduction e D hm ht h p k) (narrow k)

noncomputable def cost (h : ℕ → ℕ) (p k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (m k) ((d k).choose 2 + 1) (narrow k))
    (RandomCheck.test (reduction e D hm ht h p k) (narrowPrecision k))

noncomputable def rms (h : ℕ → ℕ) (k : ℕ) :=
  Real.sqrt (budget (hm k) (ht k) (cutoff k) (h k) (digits k) (High.observer e D k) (narrow k))

noncomputable def lateNorm (h t : ℕ → ℕ) (k : ℕ) :=
  Real.sqrt (mean (cutoff k) (h k) (digits k) (High.observer e D k) (narrow k) (t k))

noncomputable def residual (h t : ℕ → ℕ) (k : ℕ) :=
  earlyBias (cutoff k) (h k) (digits k) (High.observer e D k) (narrow k) (t k)

variable (hi : ∀ k, d k ≤ dimension k)
  (hv : ∀ p, negligible (fun k ↦ ENNReal.ofReal (cost e D hm ht h p k)))

include hv in
theorem score_negligible (p : ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (score e D hm ht h p k)) := by
  refine negligible_of_le ?_ (negligible_add Validation.accidental_negligible (hv p))
  intro k
  refine (RandomCheck.bound _ (narrowPrecision k) (narrow k) (narrow_support_bound k)).trans ?_
  apply add_le_add _ le_rfl
  unfold Validation.accidental
  exact le_mul_of_one_le_left' (le_add_self)

include hv hi in
theorem rms_negligible :
    negligible (fun k ↦ ENNReal.ofReal (rms e D hm ht h k)) := by
  have hr : negligible (fun k ↦ ENNReal.ofReal (rms e D hm ht h k / 2)) := by
    refine Query.decay hi _ (score e D hm ht h) (fun k ↦ div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      ?_ ?_ (score_negligible e D hm ht hv)
    · intro p k
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · intro p k
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), rms, Real.sq_sqrt]
      · exact bound _ _ _ _ _ _ _ _
      · exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg
            (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)))
  refine negligible_of_le ?_ (negligible_ofReal_add hr hr)
  intro k
  apply ENNReal.ofReal_le_ofReal
  linarith

variable (hh : ∀ k, h k ≤ d k) (P : Polynomial ℕ)
  (hp : ∀ k, 2^(m k - t k) ≤ P.eval k)

include hv hi hh hp in
theorem late_negligible :
    negligible (fun k ↦ ENNReal.ofReal (lateNorm e D h t k)) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul (rms_negligible e D hm ht hi hv)
    (P * factorPolynomial + 1))
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.sqrt_le_sqrt (mean_le (hm k) (ht k) (cutoff k) (h k) (digits k)
    (High.observer e D k) (narrow k))).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  let u := loss (m k) (t k) (h k) (digits k)
  have hu : u ≤ P.eval k * factorPolynomial.eval k :=
    Nat.mul_le_mul (hp k) (factor_bounds (h := h) k ((hh k).trans (hi k))).2
  refine le_trans (b := (u:ℝ) + 1) ?_ (add_le_add (Nat.cast_le.mpr hu) le_rfl)
  change Real.sqrt (u:ℝ) ≤ _
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg u : (0:ℝ) ≤ u), sq_nonneg (Real.sqrt (u:ℝ) - 1)]

include hv hi hh hp in
theorem circular_iff_early
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (suffixCost e D hh k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual e D h t k)) := by
  rw [circular_iff_digit e D hh lo hi hz hb]
  have hg := late_negligible e D hm ht hi hv hh P hp
  have hc (k : ℕ) : |digitBias e D h k - residual e D h t k| ≤ lateNorm e D h t k :=
    comparison _ _ _ _ _ _
  constructor
  · intro ha
    refine negligible_of_le ?_ (negligible_ofReal_add ha hg)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (hc k)).1]
  · intro ha
    refine negligible_of_le ?_ (negligible_ofReal_add ha hg)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (hc k)).2]

end FormalProof4FHE.LWE.GSWOneCircular.Slot
