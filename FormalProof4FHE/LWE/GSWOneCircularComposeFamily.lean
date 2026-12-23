import FormalProof4FHE.LWE.GSWOneCircularCompose

/-! # Full-dimensional endpoint reductions without per-row advice -/

open Filter
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Compose
open Color Oriented Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k) (r : ℕ → ℕ) [∀ k, NeZero (r k)]
  (L : ∀ k, List (Plan (dimension k)))

def challenge (k : ℕ) :=
  test (cutoff k) (High.observer Slot.full D k) (r k) (L k) Finset.univ

noncomputable def binaryGap (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) ((dimension k).choose 2)
    (narrow k)) (challenge D r L k)

theorem error (P : Polynomial ℕ) (hp : ∀ k, (scale (r k))^(L k).length ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D r L k))) :
    negligible (fun k ↦ ENNReal.ofReal
      |Core.tableGap Slot.full D k - abs (remaining D r L k)|) := by
  refine negligible_of_le ?_ (negligible_polynomial_mul hc P)
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (comparison (cutoff k) (narrow k) (High.observer Slot.full D k)
    (r k) (L k)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (advantage_nonneg _ _)
  exact_mod_cast hp k

theorem circular_iff_survivors (P : Polynomial ℕ)
    (hp : ∀ k, (scale (r k))^(L k).length ≤ P.eval k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D r L k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D r L k|) := by
  have he := error D r L P hp hc
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    apply ENNReal.ofReal_le_ofReal
    exact sub_le_iff_le_add'.mp (by rw [← neg_sub]; exact neg_le_abs _)
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht he)
    intro k
    exact ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (le_abs_self _))

def pairPlans (k : ℕ) := both (dimension k)

noncomputable def lossPolynomial (P : Polynomial ℕ) := (2 * (2 * (P + 1))^4 + 1)^2

theorem loss (P : Polynomial ℕ) (k : ℕ) :
    scale (colors P k) ^ (pairPlans k).length ≤ (lossPolynomial P).eval k := by
  rw [lossPolynomial, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one]
  exact Nat.pow_le_pow_left (Nat.succ_le_succ (Color.loss P k)) 2

theorem circular_iff_both (P : Polynomial ℕ)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (binaryGap D (colors P) pairPlans k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D (colors P) pairPlans k|) :=
  circular_iff_survivors D (colors P) pairPlans _ (loss P) hz hc

end FormalProof4FHE.LWE.GSWOneCircular.Compose
