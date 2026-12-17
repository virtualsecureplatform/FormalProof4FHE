import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationMixedGame

/-! # Exact cancellation for sums of functions of boundedly many inverse images -/

open scoped BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open Tangent.Clique.Direct.Reorder.Block.PairOrder (pin pin_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
variable {n : ℕ}
local notation "G" => Equiv.Perm (Fin n)

def Reads (S : Finset (Fin n)) (F : G → ℝ) : Prop :=
  ∀ σ τ : G, (∀ i ∈ S, σ⁻¹ i = τ⁻¹ i) → F σ = F τ

theorem mixed_zero (r : ℕ) (u : List (Fin n)) : Mixed r u (fun _ ↦ 0) 0 := by
  simpa using mixed_of_pointwise r u (fun _ ↦ 0) 0 (by simp)

theorem reads_cancel (r : ℕ) (u : List (Fin n)) (S : Finset (Fin n)) (F : G → ℝ)
    (h : Reads S F) (hs : (S \ u.toFinset).card < r) : Mixed r u F 0 := by
  induction r generalizing u S F with
  | zero => omega
  | succ r ih =>
    rw [Mixed]
    intro i j hi hj hij
    by_cases a : i ∈ S ∨ j ∈ S
    · apply ih _ (insert i (insert j S))
      · intro σ τ he
        unfold deltaAt
        have hf := h σ τ (fun x hx ↦ he x (by simp [hx]))
        rw [hf]
        apply congrArg (· - F τ)
        apply h
        intro x hx
        simp only [mul_inv_rev,show (Equiv.swap i j)⁻¹ = Equiv.swap i j from rfl,Equiv.Perm.mul_apply]
        apply he
        rw [Equiv.swap_apply_def]
        split_ifs <;> simp [hx]
      · have lt : (insert i (insert j S) \ (i :: j :: u).toFinset) ⊂ S \ u.toFinset := by
          constructor
          · intro x hx
            simp at hx ⊢
            grind
          intro inc
          rcases a with a|a
          · have := inc (show i ∈ S \ u.toFinset by simp [a,hi])
            simp at this
          have := inc (show j ∈ S \ u.toFinset by simp [a,hj])
          simp at this
        have := Finset.card_lt_card lt
        omega
    have he : deltaAt F i j = fun _ ↦ 0 := by
      funext σ
      apply sub_eq_zero.mpr
      apply h
      intro x hx
      have xi : x ≠ i := by rintro rfl; exact a (.inl hx)
      have xj : x ≠ j := by rintro rfl; exact a (.inr hx)
      rw [mul_inv_rev,show (Equiv.swap i j)⁻¹ = Equiv.swap i j from rfl,Equiv.Perm.mul_apply,
        Equiv.swap_apply_of_ne_of_ne xi xj]
    rw [he]
    exact mixed_zero _ _

theorem mixed_sum {ι : Type*} (s : Finset ι) (r : ℕ) (u : List (Fin n)) (F : ι → G → ℝ)
    (h : ∀ x ∈ s, Mixed r u (F x) 0) :
    Mixed r u (fun σ ↦ ∑ x ∈ s, F x σ) 0 := by
  induction r generalizing u F with
  | zero =>
    rw [Mixed]
    intro σ
    have he (x) (hx : x ∈ s) : F x σ = 0 := abs_nonpos_iff.mp (h x hx σ)
    rw [Finset.sum_eq_zero he,abs_zero]
  | succ r ih =>
    rw [Mixed]
    intro i j hi hj hij
    have e : deltaAt (fun σ ↦ ∑ x ∈ s, F x σ) i j = fun σ ↦ ∑ x ∈ s, deltaAt (F x) i j σ := by
      funext σ
      simp only [deltaAt,Finset.sum_sub_distrib]
    rw [e]
    exact ih _ (fun x ↦ deltaAt (F x) i j) (fun x hx ↦ h x hx i j hi hj hij)

def LocalSum (r : ℕ) (F : G → ℝ) : Prop :=
  ∃ (m : ℕ) (f : Fin m → G → ℝ) (s : Fin m → Finset (Fin n)),
    (∀ x, Reads (s x) (f x) ∧ (s x).card ≤ r) ∧ F = fun σ ↦ ∑ x, f x σ

theorem local_cancel (r : ℕ) (F : G → ℝ) (h : LocalSum r F) :
    Mixed (r+1) [] F 0 := by
  obtain ⟨m,f,s,hf,rfl⟩ := h
  apply mixed_sum
  intro x _
  apply reads_cancel _ _ (s x) _ (hf x).1
  simpa using Nat.lt_succ_of_le (hf x).2

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
