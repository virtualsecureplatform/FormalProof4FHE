import FormalProof4FHE.LWE.GSWOneCircularComplementFamily

/-! # A random permutation of the secret has only n+1 possible orbit laws -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder
open Prediction

variable {n : ℕ}

def template (j : Fin (n+1)) : Bits n := fun i ↦ decide (i.val < j.val)

theorem orbit (s : Bits n) :
    ∃ (j : Fin (n+1)) (σ : Equiv.Perm (Fin n)), s = template j ∘ σ := by
  let p := fun i ↦ s i = true
  let j : Fin (n+1) := ⟨Fintype.card {i // p i}, Nat.lt_succ_of_le (by
    simpa using Fintype.card_subtype_le p)⟩
  let q := fun i : Fin n ↦ i.val < j.val
  have he : Fintype.card {i // p i} = Fintype.card {i // q i} := by
    rw [Fintype.card_subtype q, Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt_succ j.isLt)]
  let e := Fintype.equivOfCardEq he
  let f : {i // ¬ p i} ≃ {i // ¬ q i} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl,he])
  refine ⟨j,Equiv.subtypeCongr e f,?_⟩
  funext i
  by_cases h : p i
  · have hq : q (Equiv.subtypeCongr e f i) := by
      simpa [Equiv.subtypeCongr,h] using (e ⟨i,h⟩).property
    exact (show s i = true from h).trans (decide_eq_true hq).symm
  · have hq : ¬q (Equiv.subtypeCongr e f i) := by
      simpa [Equiv.subtypeCongr,h] using (f ⟨i,h⟩).property
    exact (Bool.eq_false_iff.mpr h).trans (decide_eq_false hq).symm

theorem orbit_bound (s : Bits n) (g : Bits n → ℝ) (hg : ∀ y, 0 ≤ g y) :
    (𝔼 π : Equiv.Perm (Fin n), g (s ∘ π)) ≤
      ((n:ℝ)+1) * 𝔼 j : Fin (n+1), 𝔼 π : Equiv.Perm (Fin n), g (template j ∘ π) := by
  obtain ⟨j,σ,hs⟩ := orbit s
  let F := fun i : Fin (n+1) ↦ 𝔼 π : Equiv.Perm (Fin n), g (template i ∘ π)
  have he : (𝔼 π : Equiv.Perm (Fin n), g (s ∘ π)) = F j := by
    refine Fintype.expect_equiv (Equiv.mulLeft σ) _ _ fun π ↦ ?_
    rw [hs]
    rfl
  rw [he]
  change F j ≤ ((n:ℝ)+1) * 𝔼 i, F i
  rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin,Nat.cast_add,Nat.cast_one,
    mul_div_cancel₀ _ (by positivity)]
  exact Finset.single_le_sum (f := F) (fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ hg _)
    (Finset.mem_univ j)

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder
