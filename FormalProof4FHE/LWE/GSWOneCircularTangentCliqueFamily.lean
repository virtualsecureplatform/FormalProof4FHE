import FormalProof4FHE.LWE.GSWOneCircularTangentCliqueMean

/-! # Full stored-key comparison using two central mismatch layers -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Recycle Prediction

variable (D : ∀ k, ViewObserver k)

def centers (k : ℕ) (g : Bits (dimension k)) : Vec (modulus k) (dimension k) :=
  guesses g

noncomputable def remaining (k : ℕ) :=
  -tail (scale k ^ 5) (response (narrow k) (cutoff k) (High.observer Slot.full D k))

theorem circular_iff_cliques
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : negligible (fun k ↦ ENNReal.ofReal (Twin.batchCost D centers k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |remaining D k|) := by
  rw [Core.circular_iff_block Slot.full D
    (Filter.Eventually.of_forall fun _ ↦ min_le_left _ _) Slot.same hz]
  simp_rw [table_eq]
  apply Internal.Shuffle.transfer
  let P : Polynomial ℕ := 2 * (2 * (Polynomial.X + 1)^5 + 1)^3
  refine Twin.decay D centers P _ (fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall fun k ↦ ?_) hc
  have hd : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have hp : 0 < scale k ^ 5 := by unfold scale; positivity
  have he : P.eval k = 2 * (dimension k + 1)^3 := by simp [P, hd, scale]
  rw [sq_abs, remaining, sub_neg_eq_add, Tangent.response,
    ← decompose _ _ _ _ (by omega), he]
  rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  exact blend_sq (narrow k) (cutoff k) (High.observer Slot.full D k) _ hp hd

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique
