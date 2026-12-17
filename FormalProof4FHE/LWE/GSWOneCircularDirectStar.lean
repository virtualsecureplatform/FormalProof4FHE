import FormalProof4FHE.LWE.GSWOneCircularDirectBoundary

/-! # The remaining comparison adds one vertex to the mismatch clique -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
open Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def star {n : ℕ} (F : Groups n → ℝ) (j : ℕ) :=
  mean (fun T ↦ (∑ S ∈ T.powersetCard j, (F S - F T)) / ((j:ℝ)+1)) (j+1)

theorem star_eq {n : ℕ} (F : Groups n → ℝ) (j : ℕ) (hj : j < n) :
    star F j = mean F j - mean F (j+1) := by
  have hn : (0:ℝ) < n.choose j := by exact_mod_cast Nat.choose_pos hj.le
  have hn' : (0:ℝ) < n.choose (j+1) := by exact_mod_cast Nat.choose_pos hj
  have he (T : Groups n) :
      T.powersetCard j = (layer n j).filter (· ⊆ T) := by
    ext S
    simp [layer, and_comm]
  have hs : (∑ T ∈ layer n (j+1), ∑ S ∈ T.powersetCard j, F S) =
      (∑ S ∈ layer n j, F S) * ((n-j : ℕ) : ℝ) := by
    simp_rw [he, Finset.sum_filter]
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hh := (Finset.mem_powersetCard.mp hS).2
    rw [← Finset.sum_filter, Finset.sum_const, layer, Finset.card_filter_powersetCard_subset
      S _ (j+1) (Finset.subset_univ _) (by omega), hh, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel_left, Nat.choose_one_right, nsmul_eq_mul, mul_comm]
  have ht : (∑ T ∈ layer n (j+1), ∑ _S ∈ T.powersetCard j, F T) =
      (∑ T ∈ layer n (j+1), F T) * ((j:ℝ)+1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [Finset.sum_const, Finset.card_powersetCard, (Finset.mem_powersetCard.mp hT).2,
      Nat.choose_succ_self_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_comm]
  have hc : (n.choose (j+1):ℝ) * ((j:ℝ)+1) = (n.choose j:ℝ) * ((n-j:ℕ):ℝ) := by
    exact_mod_cast Nat.choose_succ_right_eq n j
  unfold star mean
  simp only [← Finset.sum_div, Finset.sum_sub_distrib, hs, ht]
  field_simp
  linear_combination -(∑ S ∈ layer n j, F S) * hc

variable (D : ∀ k, ViewObserver k)

noncomputable def stars (k : ℕ) :=
  ∑ j ∈ Finset.range (start k), star (response D k) j

theorem circular_iff_stars (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |stars D k|) := by
  have he (k : ℕ) : stars D k = initial D k := by
    refine Finset.sum_congr rfl fun j hj ↦ star_eq _ _ ?_
    have h := Interaction.fits k
    rw [Finset.mem_range, start] at hj
    omega
  simp_rw [he]
  exact circular_iff_initial D hc

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
