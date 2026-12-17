import FormalProof4FHE.LWE.GSWOneCircularDirectFace

/-! # From a random free set to an exact mismatch count -/

open scoped BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
open Interaction

variable {n : ℕ} (F : Groups n → ℝ)

theorem intersection (S : Groups n) :
    Grid.thin F S = (∑ U ∈ S.powerset, F U) / (2:ℝ)^S.card := by
  have he : (∑ T : Groups n, F (S ∩ T)) =
      ∑ x ∈ S.powerset ×ˢ Sᶜ.powerset, F x.1 := by
    apply Finset.sum_bij' (fun T _ ↦ (S ∩ T, T \ S)) (fun x _ ↦ x.1 ∪ x.2)
    · intro T _
      simp only [Finset.mem_product, Finset.mem_powerset]
      constructor <;> intro i hi <;> simp_all
    · intros; exact Finset.mem_univ _
    · intro T _
      ext i; simp; tauto
    · intro x hx
      simp only [Finset.mem_product, Finset.mem_powerset] at hx
      apply Prod.ext <;> ext i
      all_goals
        have h₁ : i ∈ x.1 → i ∈ S := fun h ↦ hx.1 h
        have h₂ : i ∈ x.2 → i ∉ S := fun h ↦ Finset.mem_compl.mp (hx.2 h)
        simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
        tauto
    · intros; rfl
  have hs : S.card ≤ n := by simpa using Finset.card_le_univ S
  rw [Grid.thin, Fintype.expect_eq_sum_div_card, he, Finset.sum_product, Fintype.card_finset,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  simp only [Finset.sum_const, Finset.card_powerset, Finset.card_compl, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum]
  rw [div_eq_div_iff (by positivity) (by positivity), mul_right_comm, ← pow_add,
    Nat.sub_add_cancel hs, mul_comm]

theorem layer_lower (hf : ∀ U, 0 ≤ F U) (j t : ℕ) (ht : t ≤ n) :
    (t.choose j : ℝ) * mean F j ≤ 2^t * mean (Grid.thin F) t := by
  let G := fun S : Groups n ↦ ∑ U ∈ layer n j, F U * monomialAt U S
  have hs (S : Groups n) (hS : S ∈ layer n t) : G S ≤ 2^t * Grid.thin F S := by
    rw [intersection, (Finset.mem_powersetCard.mp hS).2, mul_div_cancel₀ _ (by positivity)]
    simp only [G, monomialAt, mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro U hu
      exact Finset.mem_powerset.mpr (Finset.mem_filter.mp hu).2
    · exact fun U _ _ ↦ hf U
  have he : mean G t = (t.choose j : ℝ) * mean F j := by
    unfold mean G
    rw [Finset.sum_comm, Finset.sum_div, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun U hu ↦ ?_
    rw [← Finset.mul_sum, mul_div_assoc]
    change F U * mean (monomialAt U) t = _
    rw [monomial_mean U t ht, (Finset.mem_powersetCard.mp hu).2]
    ring
  rw [← he, mean, mean, ← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum hs) (by positivity)

theorem central (hf : ∀ U, 0 ≤ F U) (t : ℕ) (ht : t ≤ n) :
    mean F (t/2) ≤ ((t:ℝ)+1) * mean (Grid.thin F) t := by
  have hc : (0:ℝ) < t.choose (t/2) := by exact_mod_cast Nat.choose_pos (Nat.div_le_self _ _)
  have hm : 0 ≤ mean (Grid.thin F) t :=
    div_nonneg (Finset.sum_nonneg fun S _ ↦ Finset.expect_nonneg fun _ _ ↦ hf _) (by positivity)
  apply le_of_mul_le_mul_left _ hc
  refine (layer_lower F hf (t/2) t ht).trans ?_
  rw [← mul_assoc, mul_comm (↑(t.choose (t/2)) : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Clique.middle_count t) hm

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Square
