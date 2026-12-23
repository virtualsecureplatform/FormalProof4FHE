import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShearMix

/-! # Greedy coverage from a mean absolute deviation estimate -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}


variable {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]

noncomputable def flag (P : Prop) : ℝ := if P then 1 else 0

theorem choose_large (f : α → ℝ) : ∃ x, (𝔼 y, f y) ≤ f x := by
  obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨x,?_⟩
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := α)) (f x)]
  exact Finset.expect_le_expect hx

variable (H : β → α → Prop)

omit [Nonempty α] in
theorem choose_hit (p err : ℝ)
    (h : (𝔼 x, |p - (𝔼 z, flag (H z x))|) ≤ err) (U : α → Prop) :
    ∃ z, p * (𝔼 x, flag (U x)) ≤
      (𝔼 x, flag (U x)) - (𝔼 x, flag (U x ∧ ¬H z x)) + err := by
  obtain ⟨z,hz⟩ := choose_large (fun z ↦ 𝔼 x, flag (U x ∧ H z x))
  rw [Finset.expect_comm] at hz
  refine ⟨z,?_⟩
  have he : (𝔼 x, flag (U x)) - (𝔼 x, flag (U x ∧ ¬H z x)) =
      𝔼 x, flag (U x ∧ H z x) := by
    rw [← Finset.expect_sub_distrib]
    apply Finset.expect_congr rfl
    intro x _
    by_cases hx : U x <;> by_cases hh : H z x <;> simp [flag,hx,hh]
  rw [he,Finset.mul_expect]
  refine le_trans ?_ (add_le_add hz h)
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  by_cases hx : U x
  · simp only [hx,true_and,show flag True = 1 by simp [flag],mul_one]
    linarith only [le_abs_self (p - 𝔼 z, flag (H z x))]
  simp [hx,flag]

noncomputable def listMiss (z : Fin n → β) := 𝔼 x, flag (∀ i, ¬H (z i) x)

theorem greedy_hits (p err : ℝ) (hp : 0 ≤ p)
    (h : (𝔼 x, |p - (𝔼 z, flag (H z x))|) ≤ err) (n : ℕ) :
    ∃ z : Fin n → β, (1 + n*p) * listMiss H z ≤ 1 + n*err := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,?_⟩
    simp [listMiss,flag]
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨v,hv⟩ := choose_hit H p err h (fun x ↦ ∀ i, ¬H (z i) x)
    let w : Fin (n+1) → β := Fin.cons v z
    have he : listMiss H w = 𝔼 x, flag ((∀ i, ¬H (z i) x) ∧ ¬H v x) := by
      unfold listMiss
      apply Finset.expect_congr rfl
      intro x _
      simp [w,Fin.forall_fin_succ,and_comm]
    have hm : listMiss H w ≤ listMiss H z := by
      rw [he]
      apply Finset.expect_le_expect
      intro x _
      simp only [flag]
      split <;> split <;> norm_num
      grind
    rw [← he] at hv
    change p * listMiss H z ≤ listMiss H z - listMiss H w + err at hv
    refine ⟨w,?_⟩
    rw [Nat.cast_succ]
    linarith only [hz,hv,mul_le_mul_of_nonneg_left hm
      (show 0 ≤ ((n:ℝ)+1)*p by positivity)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
