import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationPair
import FormalProof4FHE.LWE.GSWOneCircularReorderPins

/-! # Bounding a function on permutations from swaps outside a list of protected labels -/

open scoped BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open Tangent.Clique.Direct.Reorder.Block.PairOrder (pin pin_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
variable {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)

def protect : List (Fin n) → G → G
  | [], σ => σ
  | i :: u, σ => protect u (pin i σ)

theorem pin_preserves (σ : G) (i j : Fin n) (h : σ j = j) : pin i σ j = j := by
  by_cases e : j = i
  · subst j
    simp [pin]
  have b : j ≠ σ i := fun a ↦ e (σ.injective (h.trans a))
  rw [pin,Equiv.Perm.mul_apply,h,Equiv.swap_apply_of_ne_of_ne e b]

theorem protected_label (u : List (Fin n)) (σ : G) (j : Fin n) (h : j ∈ u ∨ σ j = j) :
    protect u σ j = j := by
  induction u generalizing σ with
  | nil => simpa [protect] using h
  | cons i u ih =>
    rw [protect]
    apply ih
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|a
      · right; simp [pin]
      exact Or.inl a
    exact Or.inr (pin_preserves _ _ _ h)

theorem protected_mean (u : List (Fin n)) (F : G → ℝ) (h : ∀ σ, 0 ≤ F σ) :
    (𝔼 σ, F (protect u σ)) ≤ (n:ℝ)^u.length * 𝔼 σ, F σ := by
  induction u with
  | nil => simp [protect]
  | cons i u ih =>
    simp only [protect,List.length_cons,pow_succ',mul_assoc]
    exact (pin_bound i (fun σ ↦ F (protect u σ)) (fun _ ↦ h _)).trans
      (mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _))

theorem path_preserves (σ : G) (j : Fin n) (h : σ j = j) (m : ℕ) :
    path σ m j = j := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [path]
    split
    · exact pin_preserves _ _ _ ih
    exact ih

noncomputable def massAbs (F : G → ℝ) := 𝔼 σ, |F σ|
noncomputable def deltaAt (F : G → ℝ) (i j : Fin n) (σ : G) :=
  F (Equiv.swap i j * σ) - F σ

theorem outside (F : G → ℝ) (u : List (Fin n)) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i j, i ∉ u → j ∉ u → i ≠ j → ∀ σ, |deltaAt F i j σ| ≤ b) (σ : G) :
    |F σ| ≤ (n:ℝ)*b + (n:ℝ)^u.length * massAbs F := by
  have step (ρ : G) : |F σ - F (protect u ρ * σ)| ≤ (n:ℝ)*b := by
    let π := protect u ρ
    have hp (j : Fin n) (hj : j ∈ u) (m : ℕ) : path π m j = j :=
      path_preserves π j (protected_label u ρ j (.inl hj)) m
    have he := Tangent.Clique.Direct.Reorder.Swap.telescope (fun τ ↦ F (τ * σ)) π
    rw [one_mul] at he
    rw [← he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have aux (i : Fin n) :
        |F (Equiv.swap i (path π i.val i) * path π i.val * σ) - F (path π i.val * σ)| ≤ b := by
      let τ := path π i.val
      by_cases e : i = τ i
      · have hz : Equiv.swap i (path π i.val i) = (1 : G) := by
          rw [← show i = path π i.val i from e,Equiv.swap_self]; rfl
        rw [hz,one_mul,sub_self,abs_zero]
        exact hb
      have hi : i ∉ u := fun a ↦ e (hp i a _).symm
      have hj : τ i ∉ u := fun a ↦ e (τ.injective (hp (τ i) a i.val).symm)
      rw [mul_assoc]
      exact h i (τ i) hi hj e _
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ aux i)
  have a (ρ : G) : |F σ| ≤ (n:ℝ)*b + |F (protect u ρ * σ)| :=
    (abs_sub_abs_le_abs_sub _ _).trans (step ρ) |> sub_le_iff_le_add.mp
  have ha := Finset.le_expect Finset.univ_nonempty (fun ρ _ ↦ a ρ)
  rw [Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty] at ha
  refine ha.trans (add_le_add le_rfl ?_)
  refine (protected_mean u (fun τ ↦ |F (τ * σ)|) (fun _ ↦ abs_nonneg _)).trans_eq ?_
  exact congrArg ((n:ℝ)^u.length * ·)
    (Fintype.expect_equiv (Equiv.mulRight σ) _ (fun τ ↦ |F τ|) fun _ ↦ rfl)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
