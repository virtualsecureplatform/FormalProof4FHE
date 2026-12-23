import FormalProof4FHE.LWE.GSWOneCircularReorderInteraction

/-! # Only dependence on the surrounding order remains -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.PairOrder
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Extrapolate

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)


noncomputable def centered (k : ℕ) :=
  remainder (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))

theorem width_decay (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (averageWidth (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k)))) := by
  refine decay_of_bound h D hc _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) ?_
  exact fun k ↦ width_bound (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))

theorem circular_iff_centered (hd : ∀ k, 0 < d k)
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |centered h D k|) := by
  rw [circular_iff_step h D hd hc]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_polynomial_mul (width_decay h D hc)
    (2 * Flip.Original.size^2))
  intro k
  let _ : NeZero (d k) := ⟨(hd k).ne'⟩
  rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_ofNat,
    Flip.Original.size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul 2, Nat.cast_pow, Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  refine (comparison (fresh k) (native k) (publicSamples k) (D k) (Prefix.splitAt (h k))).trans ?_
  apply mul_le_mul_of_nonneg_right _ (Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _)
  gcongr
  exact h k

theorem circular_iff_centered_cubic
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost fits D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |centered fits D k|) :=
  circular_iff_centered fits D (fun k ↦ by unfold cubic; positivity) hc

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.PairOrder
