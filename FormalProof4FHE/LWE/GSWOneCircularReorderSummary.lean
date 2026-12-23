import FormalProof4FHE.LWE.GSWOneCircularReorderInteractionFamily

/-! # Conditioning the hidden block shuffle on any finite summary -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Summary
open Prediction
variable {n d : ℕ} (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
local notation "P" => Equiv.Perm (Fin d)
variable {C : Type} [DecidableEq C] (label : Bits n → C)

def move (π : P) : Equiv.Perm (Bits n) :=
  Equiv.arrowCongr (extend e π).symm (Equiv.refl Bool)

theorem action (ρ π : P) (s : Bits n) :
    move e π (move e ρ s) = move e (ρ * π) s := by
  change (s ∘ extend e ρ) ∘ extend e π = s ∘ extend e (ρ * π)
  funext i
  obtain ⟨u,rfl⟩ := e.surjective i
  cases u <;> simp [extend]

noncomputable def freq (s : Bits n) (c : C) :=
  𝔼 π : P, if label (move e π s) = c then (1:ℝ) else 0

theorem invariant (ρ : P) (s : Bits n) (c : C) :
    freq e label (move e ρ s) c = freq e label s c := by
  refine Fintype.expect_equiv (Equiv.mulLeft ρ) _ _ fun π ↦ ?_
  rw [action]
  rfl

theorem pos (s : Bits n) : 0 < freq e label s (label s) := by
  have he : move e 1 s = s := by
    change s ∘ extend e 1 = s
    rw [extend_one]
    rfl
  rw [freq,Fintype.expect_eq_sum_div_card]
  refine div_pos (Finset.sum_pos' (fun i _ ↦ by split <;> norm_num) ?_) (by positivity)
  exact ⟨1,Finset.mem_univ _,by simp [he]⟩

noncomputable def weight (s : Bits n) (π : P) :=
  (if label (move e π s) = label s then (1:ℝ) else 0) * (freq e label s (label s))⁻¹

theorem normalized (s : Bits n) : (𝔼 π, weight e label s π) = 1 := by
  unfold weight
  rw [← Finset.expect_mul]
  exact mul_inv_cancel₀ (pos e label s).ne'

theorem second (s : Bits n) :
    (𝔼 π, (weight e label s π)^2) = (freq e label s (label s))⁻¹ := by
  conv_rhs => rw [← one_mul (freq e label s (label s))⁻¹,← normalized e label s,
    Finset.expect_mul]
  refine Finset.expect_congr rfl fun π _ ↦ ?_
  unfold weight
  split <;> simp [sq]

variable [Fintype C]

theorem local_bound (s : Bits n) :
    (𝔼 π, (freq e label s (label (move e π s)))⁻¹) ≤ (Fintype.card C:ℝ) := by
  have hi (π : P) : (freq e label s (label (move e π s)))⁻¹ =
      ∑ c : C, (if label (move e π s) = c then (1:ℝ) else 0) * (freq e label s c)⁻¹ := by
    simp
  simp_rw [hi]
  rw [Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _ : C, (1:ℝ) := by
      refine Finset.sum_le_sum fun c _ ↦ ?_
      rw [← Finset.expect_mul]
      change freq e label s c * (freq e label s c)⁻¹ ≤ 1
      by_cases h : freq e label s c = 0
      · simp [h]
      exact (mul_inv_cancel₀ h).le
    _ = _ := by simp

theorem cost :
    (𝔼 s, 𝔼 π, (weight e label s π)^2) ≤ (Fintype.card C:ℝ) := by
  simp_rw [second]
  let f := fun s ↦ (freq e label s (label s))⁻¹
  have h (π : P) : (𝔼 s, f (move e π s)) = 𝔼 s, f s :=
    Fintype.expect_equiv (move e π) _ _ fun _ ↦ rfl
  change (𝔼 s, f s) ≤ _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := P)) (𝔼 s, f s)]
  refine le_trans (Finset.expect_le_expect fun π _ ↦ (h π).ge) ?_
  rw [Finset.expect_comm]
  refine Finset.expect_le Finset.univ_nonempty fun s _ ↦ ?_
  simp only [f,invariant]
  exact local_bound e label s

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder.Block.Summary
