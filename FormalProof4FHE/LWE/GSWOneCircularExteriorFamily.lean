import FormalProof4FHE.LWE.GSWOneCircularExteriorGap

/-! # Exterior-table tests and the residual for the original fresh GSW game -/

open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Exterior
open Prediction High Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d h m : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (hm : ∀ k, m k ≤ d k)
  (F : ∀ k, Bits (d k - m k) → Table (modulus k) (d k) →
    ProbComp (Table (modulus k) (d k)))

def reduction (h : ℕ → ℕ) (p k : ℕ) :=
  solve (hm k) (cutoff k) (High.observer e D k) (h k) (digits k) (F k) (Query.depth p k)

noncomputable def score (h : ℕ → ℕ) (p k : ℕ) :=
  RandomCheck.score (reduction e D hm F h p k) (narrow k)

noncomputable def cost (h : ℕ → ℕ) (p k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (m k) ((d k).choose 2 + 1) (narrow k))
    (RandomCheck.test (reduction e D hm F h p k) (narrowPrecision k))

noncomputable def rms (h : ℕ → ℕ) (k : ℕ) :=
  Real.sqrt (energy (hm k) (cutoff k) (narrow k) (High.observer e D k) (h k) (digits k) (F k))

variable (hi : ∀ k, d k ≤ dimension k)
  (hv : ∀ p, negligible (fun k ↦ ENNReal.ofReal (cost e D hm F h p k)))

include hv in
theorem score_negligible (p : ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (score e D hm F h p k)) := by
  refine negligible_of_le ?_ (negligible_add Validation.accidental_negligible (hv p))
  intro k
  refine (RandomCheck.bound _ (narrowPrecision k) (narrow k) (narrow_support_bound k)).trans ?_
  apply add_le_add _ le_rfl
  unfold Validation.accidental
  exact le_mul_of_one_le_left' (le_add_self)

include hv hi in
theorem rms_negligible :
    negligible (fun k ↦ ENNReal.ofReal (rms e D hm F h k)) := by
  have hh : negligible (fun k ↦ ENNReal.ofReal (rms e D hm F h k / 2)) := by
    refine Query.decay hi _ (score e D hm F h) (fun k ↦ div_nonneg (Real.sqrt_nonneg _) (by norm_num))
      ?_ ?_ (score_negligible e D hm F hv)
    · intro p k
      unfold score RandomCheck.score BoundedMoment.expectation
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    · intro p k
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), rms, Real.sq_sqrt (nonneg _ _ _ _ _ _ _)]
      exact bound _ _ _ _ _ _ _ _
  refine negligible_of_le ?_ (negligible_ofReal_add hh hh)
  intro k
  apply ENNReal.ofReal_le_ofReal
  linarith

variable (P : Polynomial ℕ)

noncomputable def residual (h : ℕ → ℕ) (k : ℕ) :=
  |signed (hm k) (cutoff k) (narrow k) (High.observer e D k) (h k) (digits k) (F k) (P.eval k)| / 2

include hv hi in
theorem difference_negligible :
    negligible (fun k ↦ ENNReal.ofReal |digitBias e D h k - residual e D hm F P h k|) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul (rms_negligible e D hm F hi hv) (P + 1))
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (compare (hm k) (cutoff k) (narrow k) (High.observer e D k)
    (h k) (digits k) (F k) (P.eval k)).trans ?_
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Polynomial.eval_add, Polynomial.eval_one,
    Nat.cast_add, Nat.cast_one]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hp := Real.sq_sqrt (Nat.cast_nonneg (P.eval k) : (0:ℝ) ≤ P.eval k)
  nlinarith [sq_nonneg (Real.sqrt (P.eval k : ℕ) - 1)]

include hv hi in
theorem circular_iff_exceptional (hh : ∀ k, h k ≤ d k)
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (suffixCost e D hh k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (residual e D hm F P h k)) := by
  rw [circular_iff_digit e D hh lo hi hz hb]
  have hg := difference_negligible e D hm F hi hv P
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht hg)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [neg_le_abs (digitBias e D h k - residual e D hm F P h k)]
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht hg)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [le_abs_self (digitBias e D h k - residual e D hm F P h k)]

end FormalProof4FHE.LWE.GSWOneCircular.Exterior
