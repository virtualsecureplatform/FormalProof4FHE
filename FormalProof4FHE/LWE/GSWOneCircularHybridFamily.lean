import FormalProof4FHE.LWE.GSWOneCircularAdjacent

/-! # The exact remaining distributional obligation under binary LWE -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Restriction
open Security GSWQuadraticPreimageParameters RecursiveQuadraticParameters

def half (k : ℕ) := scale k ^ 5

def halves (k : ℕ) : Fin (half k) ⊕ Fin (half k) ≃ Fin (dimension k) :=
  finSumFinEquiv.trans (finCongr (by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, half, two_mul]))

theorem wide_negligible {r : ℕ → ℕ}
    (A : ∀ k, BatchTranscript (ZMod (modulus k)) (r k) (count k) → ProbComp Bool)
    (h : negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (r k) (count k) (narrow k)) (NoiseFlooding.reduction (fresh k) (A k))))) :
    negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (r k) (count k) (fresh k)) (A k))) := by
  refine negligible_of_le ?_ (negligible_ofReal_add h native_overhead_negligible)
  intro k
  apply ENNReal.ofReal_le_ofReal
  refine (zero_narrow (r k) (narrow k) (wideRadius k) (retries k)
    (narrow_support_bound k) (A k)).trans (add_le_add le_rfl ?_)
  unfold overhead Reduction.loss
  gcongr
  exact Nat.le_add_right _ _

variable {d l : ℕ → ℕ} (e : ∀ k, Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

def blockObserver (k : ℕ) := reduce (e k) (native k) (publicSamples k) (D k)

noncomputable def blockCost (k : ℕ) := LearningWithErrors.realAdvantage
  (binary (d k) (count k) (narrow k))
  (NoiseFlooding.reduction (fresh k) (blockObserver e D k))

noncomputable def adjacentGap (k : ℕ) :=
  gap (e k) (native k) (publicSamples k) (fresh k) (D k)

theorem circular_iff_adjacent
    (hb : negligible (fun k ↦ ENNReal.ofReal (blockCost e D k)))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (adjacentGap e D k)) := by
  have h₁ := wide_negligible (r := d) (blockObserver e D) hb
  have h₂ := wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (D k)) hz
  constructor
  · intro ha
    refine negligible_of_le ?_ (negligible_ofReal_add ha (negligible_ofReal_add h₂ h₁))
    intro k
    exact ENNReal.ofReal_le_ofReal (gap_le (e k) _ _ _ (D k))
  · intro hg
    have hm : negligible (fun k ↦ ENNReal.ofReal
        (((count k + 1 : ℕ) : ℝ) * adjacentGap e D k)) := by
      simpa only [Polynomial.eval_add, Polynomial.eval_one, rowPolynomial_eval, count,
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
        negligible_polynomial_mul hg (rowPolynomial + 1)
    refine negligible_of_le ?_ (negligible_ofReal_add (negligible_ofReal_add hm h₁) h₂)
    intro k
    exact ENNReal.ofReal_le_ofReal (distributional_le (e k) _ _ _ (D k))

end FormalProof4FHE.LWE.GSWOneCircular.Restriction
