import FormalProof4FHE.LWE.GSWOneCircularReorderPool

/-! # The signed block average for the original fresh-key game -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Extrapolate BinaryGuessCheck
open Matrix Recycle Restriction GSWSelfKey GSWSampling Prediction GSWStoredSecurityView
  GSWMixedStoredView GSWQuadraticPreimage Direct.Complement

open Interaction

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem pool_stable {n m : ℕ} (u : ℕ) (f : Groups n → ℝ) (hm : m ≤ n) (b : ℝ)
    (h : ∀ e : Fin m ↪ Fin n, |f ∅ - inBlock u f (Finset.univ.map e)| ≤ b) :
    |f ∅ - pooled u m f| ≤ b := by
  have hn : (0:ℝ) < n.choose m := by exact_mod_cast Nat.choose_pos hm
  have he : f ∅ - pooled u m f =
      (∑ T ∈ layer n m, (f ∅ - inBlock u f T)) / (n.choose m : ℝ) := by
    rw [← pool_eq u f hm,mean,Finset.sum_sub_distrib,Finset.sum_const,Interaction.count,
      nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ hn.ne']
  rw [he,abs_div,abs_of_pos hn,div_le_iff₀ hn]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans (b := ∑ _T ∈ layer n m, b) (Finset.sum_le_sum fun T hT ↦ ?_)
    (by rw [Finset.sum_const,Interaction.count,nsmul_eq_mul,mul_comm])
  have hc := (Finset.mem_powersetCard.mp hT).2
  simpa only [Finset.map_orderEmbOfFin_univ] using h (T.orderEmbOfFin hc).toEmbedding

theorem average_block {α : Type} [Fintype α] {n : ℕ} (u : ℕ)
    (F : α → Groups n → ℝ) (T : Groups n) :
    inBlock u (fun S ↦ 𝔼 s, F s S) T = 𝔼 s, inBlock u (F s) T := by
  have hc (U : Groups n) : Interaction.coeff (fun S ↦ 𝔼 s, F s S) U =
      𝔼 s, Interaction.coeff (F s) U := by
    rw [← one_mul (Interaction.coeff _ U)]
    refine Internal.Shuffle.unique _ (fun A ↦ 𝔼 s, Interaction.coeff (F s) A) _ ?_ _
    intro S
    rw [one_mul]
    simp only [Finset.expect_mul,← Finset.expect_sum_comm]
    exact Finset.expect_congr rfl fun s _ ↦ Interaction.expand (F s) S
  simp only [inBlock,hc,Finset.expect_mul,Finset.expect_sum_comm]

noncomputable def responseTable (k : ℕ) (D : ViewObserver k) (y : Bits (dimension k))
    (S : Groups (dimension k)) := 𝔼 s, table k D y s S

theorem uniform_pool (P : Polynomial ℕ) (hl : Hard cubic) :
    ∃ ε : ℕ → ℝ, negligible (fun k ↦ ENNReal.ofReal (ε k)) ∧
      ∀ k u, 2 ≤ u → u ≤ k+1 → ∀ (D : ViewObserver k), Within P k D →
      ∀ y : Bits (dimension k), |responseTable k D y ∅ -
        pooled u (spanSize k u) (responseTable k D y)| ≤ ε k := by
  obtain ⟨b,hb,h⟩ := every_window P hl
  refine ⟨b,hb,?_⟩
  intro k u hu ht D hd y
  have hm : spanSize k u ≤ dimension k := by
    rw [full_span]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht _)
  refine pool_stable _ _ hm _ fun e ↦ ?_
  unfold responseTable
  rw [average_block u (fun s S ↦ table k D y s S),← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  simp_rw [on_image]
  exact h k u hu ht e D hd y

theorem response_eq (D : ∀ k, ViewObserver k) (k : ℕ) (y : Bits (dimension k)) :
    advantage (native k) (dimension k) (publicSamples k) (fresh k) (D k) =
      |responseTable k (D k) y ∅| := by
  have h (s : Bits (dimension k)) : Interaction.replace ∅ s y = s := by
    funext i
    simp [Interaction.replace]
  simp only [responseTable,table,h]
  change _ = |𝔼 s, matched D k s|
  rw [← signed_matched]
  rfl

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
