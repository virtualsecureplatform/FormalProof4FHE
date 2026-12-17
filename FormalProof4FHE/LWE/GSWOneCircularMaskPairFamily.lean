import FormalProof4FHE.LWE.GSWOneCircularMaskPairSum

/-! # One local mean-square condition per pair, with the same d-dimensional LWE test -/

open OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.PairRank
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

noncomputable def term (k : ℕ) (u : Triangle.Index (d k)) :=
  loss (e k) (native k) (publicSamples k) (fresh k) (D k) u

theorem all_pairs (hc : negligible (fun k ↦ ENNReal.ofReal (expense e D k)))
    (ht : negligible (fun k ↦ ENNReal.ofReal (∑ u, term e D k u))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  rw [circular_iff e D hc]
  refine negligible_of_le ?_ ht
  intro k
  rw [remaining, ← identity]
  exact ENNReal.ofReal_le_ofReal (bound (e k) (native k) (publicSamples k) (fresh k) (D k))

theorem of_each [∀ k, Nonempty (Triangle.Index (d k))]
    (hc : negligible (fun k ↦ ENNReal.ofReal (expense e D k)))
    (hp : ∀ u : ∀ k, Triangle.Index (d k),
      negligible (fun k ↦ ENNReal.ofReal ((term e D k (u k))^2))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  have h (k : ℕ) : ∃ u, ∀ v, term e D k v ≤ term e D k u := by
    obtain ⟨u,_,hu⟩ := Finset.exists_max_image Finset.univ (term e D k) Finset.univ_nonempty
    exact ⟨u, fun v ↦ hu v (Finset.mem_univ _)⟩
  choose u hu using h
  let P : Polynomial ℕ := (2 * (Polynomial.X + 1)^5)^2
  apply all_pairs e D hc
  refine negligible_of_le ?_ (negligible_polynomial_mul (Tangent.Joint.decay _ (hp u)) P)
  intro k
  have hd : d k ≤ dimension k := by
    have he := Fintype.card_congr (e k)
    simp only [Fintype.card_sum, Fintype.card_fin] at he
    omega
  have he : P.eval k = dimension k ^ 2 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  refine (ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun v _ ↦ hu k v)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.ofReal_natCast, he]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  change Fintype.card (Fin ((d k).choose 2)) ≤ _
  rw [Fintype.card_fin]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hd _)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.PairRank
