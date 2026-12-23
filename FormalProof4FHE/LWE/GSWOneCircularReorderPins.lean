import FormalProof4FHE.LWE.GSWOneCircularReorderBlockFamily

/-! # Shuffling a block while fixing two specified source labels -/

open scoped BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.PairOrder

variable {d : ℕ}
local notation "P" => Equiv.Perm (Fin d)

def pin (i : Fin d) (ρ : P) : P := Equiv.swap i (ρ i) * ρ

def keep (i j : Fin d) (ρ : P) := pin j (pin i ρ)

theorem right (i j : Fin d) (ρ : P) : keep i j ρ j = j := by
  simp [keep,pin]

theorem left (i j : Fin d) (ρ : P) : keep i j ρ i = i := by
  by_cases h : i = j
  · subst j
    exact right _ _ _
  have hi : pin i ρ i = i := by simp [pin]
  have hn : i ≠ pin i ρ j := fun he ↦ h ((pin i ρ).injective (hi.trans he))
  change Equiv.swap j (pin i ρ j) (pin i ρ i) = i
  rw [hi]
  exact Equiv.swap_apply_of_ne_of_ne h hn

theorem pin_bound (i : Fin d) (F : P → ℝ) (h : ∀ π, 0 ≤ F π) :
    (𝔼 ρ, F (pin i ρ)) ≤ (d:ℝ) * 𝔼 ρ, F ρ := by
  have he (j : Fin d) : (𝔼 ρ : P, F (Equiv.swap i j * ρ)) = 𝔼 ρ, F ρ :=
    Fintype.expect_equiv (Equiv.mulLeft (Equiv.swap i j)) _ _ fun _ ↦ rfl
  calc
    _ ≤ 𝔼 ρ : P, ∑ j : Fin d, F (Equiv.swap i j * ρ) :=
      Finset.expect_le_expect fun ρ _ ↦ Finset.single_le_sum
        (f := fun j ↦ F (Equiv.swap i j * ρ)) (fun _ _ ↦ h _) (Finset.mem_univ (ρ i))
    _ = _ := by rw [Finset.expect_sum_comm]; simp [he]

theorem keep_bound (i j : Fin d) (σ : P) (F : P → ℝ) (h : ∀ π, 0 ≤ F π) :
    (𝔼 ρ, F (keep i j ρ * σ)) ≤ (d:ℝ)^2 * 𝔼 ρ, F ρ := by
  refine (pin_bound i (fun ρ ↦ F (pin j ρ * σ)) (fun _ ↦ h _)).trans ?_
  rw [sq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (pin_bound j (fun ρ ↦ F (ρ * σ)) (fun _ ↦ h _)).trans_eq ?_
  congr 1
  exact Fintype.expect_equiv (Equiv.mulRight σ) _ _ fun _ ↦ rfl

theorem commute (i j : Fin d) (ρ : P) :
    keep i j ρ * Equiv.swap i j = Equiv.swap i j * keep i j ρ := by
  ext x
  simp only [Equiv.Perm.mul_apply]
  have hi : keep i j ρ x = i ↔ x = i := (keep i j ρ).injective.eq_iff' (left i j ρ)
  have hj : keep i j ρ x = j ↔ x = j := (keep i j ρ).injective.eq_iff' (right i j ρ)
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [hi,hj]
  split_ifs <;> simp [left,right]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.PairOrder
