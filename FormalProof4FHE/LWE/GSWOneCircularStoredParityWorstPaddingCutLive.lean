import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutQuestions

/-! # Surviving assignments can be extended and are locally realizable -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n : ℕ}

variable {d : ℕ} (Q : Questions k n) (F : System k → Bool) (X : System k)

def liveAnswer (p : AnswerSlots n d) :=
  ¬Excluded k (questionCases k Q F d) X (slotIndex n d (some p))

theorem live_split {p a b : AnswerSlots n d} (hp : liveAnswer k Q F X p)
    (h : ∀ Y₁ t, F (labelInput k t Y₁) = true → answers k Q p Y₁ t →
      answers k Q a Y₁ t ∨ answers k Q b Y₁ t) :
    liveAnswer k Q F X a ∨ liveAnswer k Q F X b := by
  by_contra! hn
  unfold liveAnswer at hn
  push Not at hn
  apply hp
  refine .branch ?_ hn.1 hn.2
  simpa only [caseSplit,questionCases,Equiv.symm_apply_apply,slotHolds] using h

theorem live_witness {p : AnswerSlots n d} (hp : liveAnswer k Q F X p) :
    ∃ Y₁ t, F (labelInput k t Y₁) = true ∧ answers k Q p Y₁ t := by
  by_contra! hn
  have he : Excluded k (questionCases k Q F d) X (slotIndex n d none) := by
    apply Excluded.seed
    simp [questionCases,slotSeed]
  apply hp
  refine .branch ?_ he he
  simp only [caseSplit,questionCases,Equiv.symm_apply_apply,slotHolds]
  exact fun Y₁ t ht ha ↦ (hn Y₁ t ht ha).elim

theorem live_visible {p : AnswerSlots n d} (hp : liveAnswer k Q F X p)
    (j : Fin (d+1)) (i : Fin n) (v : Bool) (hi' : Q.visible i) (he : p j = some (i,v)) :
    Q.read i X = v := by
  let a : AnswerSlots n d := fun _ ↦ some (i,v)
  have ha : liveAnswer k Q F X a := by
    apply or_self_iff.mp
    apply live_split k Q F X hp
    intro Y₁ t _ ht
    left
    intro _ i' v' h
    simp only [a,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ht j _ _ he
  by_contra hn
  apply ha
  apply Excluded.seed
  simp [questionCases,slotSeed,a,hi',hn]

theorem live_extend {p : AnswerSlots n d} (hp : liveAnswer k Q F X p)
    (j : Fin (d+1)) (i : Fin n) :
    ∃ v, liveAnswer k Q F X (Function.update p j (some (i,v))) := by
  suffices liveAnswer k Q F X (Function.update p j (some (i,false))) ∨
      liveAnswer k Q F X (Function.update p j (some (i,true))) from
    this.elim (fun h ↦ ⟨false,h⟩) (fun h ↦ ⟨true,h⟩)
  apply live_split k Q F X hp
  intro Y₁ t _ ht
  have ha : answers k Q (Function.update p j (some (i,Q.ask i Y₁ t))) Y₁ t := by
    intro r u v he
    by_cases hr : r = j
    · subst r
      simp at he
      obtain ⟨rfl,rfl⟩ := he
      rfl
    rw [Function.update_of_ne hr] at he
    exact ht r u v he
  cases hv : Q.ask i Y₁ t
  · exact .inl (hv ▸ ha)
  exact .inr (hv ▸ ha)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
