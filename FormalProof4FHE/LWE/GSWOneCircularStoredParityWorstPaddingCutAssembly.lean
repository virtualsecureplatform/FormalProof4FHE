import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrategyGap

/-! # Assembling local witnesses over overlapping sets of public bits -/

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

def fitsCase (p : AnswerSlots n d) (Y₁ : System k) (t : Secret k) :=
  F (labelInput k t Y₁) = true ∧ answers k Q p Y₁ t

def readsLike (U : Set (Fin n)) (Y₁ : System k) :=
  ∀ i ∈ U, Q.read i Y₁ = Q.read i X

/-- A proof tree may depend on the sample. At a join the pieces only have
to splice when they agree on the overlap. -/
inductive Assembly (d : ℕ) : AnswerSlots n d → Set (Fin n) → Prop
  | leaf {p : AnswerSlots n d} {U : Set (Fin n)} (h : ∀ i ∈ U, Q.visible i ∧ ∃ j v, p j = some (i,v)) : Assembly d p U
  | forced {p : AnswerSlots n d} {U : Set (Fin n)}
      (h : ∀ i ∈ U, Q.visible i ∧ ∀ Y₁ t Y₂ u, fitsCase k Q F p Y₁ t →
        fitsCase k Q F p Y₂ u → Q.read i Y₁ = Q.read i Y₂) : Assembly d p U
  | conflict {p : AnswerSlots n d} (U : Set (Fin n)) (i : Fin n) (vi : Q.visible i)
      (h : ∀ Y₁ t, fitsCase k Q F p Y₁ t → Q.read i Y₁ ≠ Q.read i X) : Assembly d p U
  | split {p a b : AnswerSlots n d} {U} (hs : ∀ Y₁ t, fitsCase k Q F p Y₁ t →
        answers k Q a Y₁ t ∨ answers k Q b Y₁ t)
      (ha : Assembly d a U) (hb : Assembly d b U)
      (back : ∀ Y₁ t, F (labelInput k t Y₁) = true → readsLike k Q X U Y₁ →
        answers k Q a Y₁ t ∨ answers k Q b Y₁ t → answers k Q p Y₁ t) :
      Assembly d p U
  | join {p a b : AnswerSlots n d} {U U'} (hs : ∀ Y₁ t, fitsCase k Q F p Y₁ t →
        answers k Q a Y₁ t ∧ answers k Q b Y₁ t)
      (ha : Assembly d a U) (hb : Assembly d b U')
      (splice : ∀ Y₁ t Y₂ u, fitsCase k Q F a Y₁ t → fitsCase k Q F b Y₂ u →
        (∀ i ∈ U ∩ U', Q.read i Y₁ = Q.read i Y₂) →
        ∃ Y₃ v, fitsCase k Q F p Y₃ v ∧ readsLike k Q Y₁ U Y₃ ∧ readsLike k Q Y₂ U' Y₃) :
      Assembly d p (U ∪ U')

theorem assembled {U : Set (Fin n)} (h : Assembly k Q F X d (fun _ ↦ none) U)
    (hl : localStrategy k Q F X d) :
    ∃ Y₁ t, F (labelInput k t Y₁) = true ∧ readsLike k Q X U Y₁ := by
  obtain ⟨A,h₀,hw,hv,_,hs⟩ := hl
  suffices ∀ p U', Assembly k Q F X d p U' → p ∈ A →
      ∃ Y₁ t, fitsCase k Q F p Y₁ t ∧ readsLike k Q X U' Y₁ by
    obtain ⟨Y₁,t,ht,hr⟩ := this _ _ h h₀
    exact ⟨Y₁,t,ht.1,hr⟩
  intro p U' ht
  induction ht with
  | leaf he =>
    intro hp
    obtain ⟨Y₁,t,ht,hy⟩ := hw _ hp
    refine ⟨Y₁,t,⟨ht,hy⟩,?_⟩
    intro i hi'
    obtain ⟨vi,j,v,hj⟩ := he i hi'
    exact (Q.correct i vi Y₁ t).symm.trans
      ((hy j i v hj).trans (hv _ hp j i v vi hj).symm)
  | forced he =>
    rename_i p U₁
    intro hp
    obtain ⟨Y₁,t,ht,hy⟩ := hw _ hp
    refine ⟨Y₁,t,⟨ht,hy⟩,?_⟩
    intro i hi'
    obtain ⟨vi,hc⟩ := he i hi'
    let a : AnswerSlots n d := fun _ ↦ some (i,Q.read i Y₁)
    have ha : a ∈ A := by
      apply or_self_iff.mp
      apply hs _ hp
      intro Y₂ u hu hr
      left
      intro _ j v hj
      simp only [a,Option.some.injEq,Prod.mk.injEq] at hj
      obtain ⟨rfl,rfl⟩ := hj
      exact (Q.correct _ vi _ _).trans (hc _ _ _ _ ⟨hu,hr⟩ ⟨ht,hy⟩)
    exact (hv a ha 0 i _ vi rfl).symm
  | conflict U₁ i vi he =>
    intro hp
    let a : AnswerSlots n d := fun _ ↦ some (i,!Q.read i X)
    have ha : a ∈ A := by
      apply or_self_iff.mp
      apply hs _ hp
      intro Y₂ u hu hr
      left
      intro _ j v hj
      simp only [a,Option.some.injEq,Prod.mk.injEq] at hj
      obtain ⟨rfl,rfl⟩ := hj
      rw [Q.correct _ vi _ _]
      have hh := he _ _ ⟨hu,hr⟩
      revert hh
      cases Q.read i Y₂ <;> cases Q.read i X <;> simp
    have hv' := hv a ha 0 i _ vi rfl
    cases hx : Q.read i X <;> simp [hx] at hv'
  | split he _ _ back ih₁ ih₂ =>
    intro hp
    rcases hs _ hp _ _ (fun Y₁ t ht hy ↦ he Y₁ t ⟨ht,hy⟩) with ha|hb
    · obtain ⟨Y₁,t,⟨ht,hy⟩,hr⟩ := ih₁ ha
      exact ⟨Y₁,t,⟨ht,back _ _ ht hr (.inl hy)⟩,hr⟩
    obtain ⟨Y₁,t,⟨ht,hy⟩,hr⟩ := ih₂ hb
    exact ⟨Y₁,t,⟨ht,back _ _ ht hr (.inr hy)⟩,hr⟩
  | join he _ _ splice ih₁ ih₂ =>
    intro hp
    obtain ⟨Y₁,t,ht,hr⟩ := ih₁ (or_self_iff.mp
      (hs _ hp _ _ (fun Y₁ t ht hy ↦ .inl (he Y₁ t ⟨ht,hy⟩).1)))
    obtain ⟨Y₂,u,hu,hr'⟩ := ih₂ (or_self_iff.mp
      (hs _ hp _ _ (fun Y₂ u ht hy ↦ .inl (he Y₂ u ⟨ht,hy⟩).2)))
    obtain ⟨Y₃,v,hv',h₁,h₂⟩ := splice Y₁ t Y₂ u ht hu
      (fun i hi' ↦ (hr i hi'.1).trans (hr' i hi'.2).symm)
    refine ⟨Y₃,v,hv',?_⟩
    rintro i (hi'|hi')
    · exact (h₁ i hi').trans (hr i hi')
    exact (h₂ i hi').trans (hr' i hi')

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
