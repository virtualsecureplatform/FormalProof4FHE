import FormalProof4FHE.LWE.GSWOneCircularReorderMatrix

/-! # Removing arbitrary subspaces of polynomial average dimension -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
open Prediction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Extrapolate

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)



abbrev Space (m : ℕ) := Submodule ℝ (EuclideanSpace ℝ (Equiv.Perm (Fin m)))

variable (U : ∀ k, Bits (dimension k) → Space (d k))

noncomputable def residualAt (k : ℕ) :=
  rest (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k)) (U k)

theorem circular_iff (P : Polynomial ℕ)
    (hp : ∀ k, (𝔼 s, (Module.finrank ℝ (U k s):ℝ)) ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |residualAt h D U k|) := by
  let x := fun k ↦ score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
    score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)
  change negligible (fun k ↦ ENNReal.ofReal |x k|) ↔ _
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_polynomial_mul (Summary.decay h D hc) (P+1))
  intro k
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Polynomial.eval_add,Polynomial.eval_one,Nat.cast_add,Nat.cast_one]
  apply ENNReal.ofReal_le_ofReal
  have hn : 0 ≤ Summary.spread h D k := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow]
  refine (comparison (fresh k) (native k) (publicSamples k) (D k)
    (Prefix.splitAt (h k)) (U k)).trans ?_
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (hp k).trans ?_
  nlinarith [Nat.cast_nonneg (α := ℝ) (P.eval k)]

noncomputable def spaces (k : ℕ) : Bits (dimension k) → Space (d k) :=
  spanRows (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))

theorem of_mean_rank (P : Polynomial ℕ)
    (hp : ∀ k, (𝔼 s, (Module.finrank ℝ (spaces h D k s):ℝ)) ≤ P.eval k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff h D (spaces h D) P hp hc]
  simp only [residualAt,spaces,no_rest,abs_zero,ENNReal.ofReal_zero]
  exact negligible_zero

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Diagonal
