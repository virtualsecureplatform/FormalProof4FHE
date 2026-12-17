import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPrefixLower

/-! # Keeping a translation restriction in a permanent slot -/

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


variable (Q : Questions k n) (u : Centers k m) (p : Fin m → Bool)

noncomputable def prefixQuestions : Questions k (n+1) where
  ask := Fin.cases (fun _ t ↦ decide (p = t ∘ u)) Q.ask
  visible := Fin.cases False Q.visible
  read := Fin.cases (fun _ ↦ false) Q.read
  correct := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using Q.correct i
  input := by
    intro i
    cases i using Fin.cases with
    | zero => simp
    | succ i => simpa using Q.input i

def reserveSlot (a : AnswerSlots n d) : AnswerSlots (n+1) (d+1) :=
  Fin.cases (some (0,true)) (fun j ↦ (a j).map (fun z ↦ (z.1.succ,z.2)))

theorem reserved_iff (a : AnswerSlots n d) (X : System k) (t : Secret k) :
    answers k (prefixQuestions k Q u p) (reserveSlot a) X t ↔
      p = t ∘ u ∧ answers k Q a X t := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · have he := h 0 0 true (by simp [reserveSlot])
      simpa [prefixQuestions] using he
    intro j i v hv
    have he := h j.succ i.succ v (by simp [reserveSlot,hv])
    simpa [prefixQuestions] using he
  rintro ⟨he,ha⟩ j i v hj
  cases j using Fin.cases with
  | zero =>
    simp [reserveSlot] at hj
    obtain ⟨rfl,rfl⟩ := hj
    simp [prefixQuestions,he]
  | succ j =>
    cases h : a j with
    | none => simp [reserveSlot,h] at hj
    | some z =>
      obtain ⟨l,b⟩ := z
      simp [reserveSlot,h] at hj
      obtain ⟨rfl,rfl⟩ := hj
      simpa [prefixQuestions] using ha j _ _ h

def prefixStrategy (F : System k → Bool) (X : System k) (d : ℕ) :=
  ∃ A : Set (AnswerSlots n d), (fun _ ↦ none) ∈ A ∧
    (∀ a ∈ A, ∃ Y₁ t, F (labelInput k t Y₁) = true ∧ p = t ∘ u ∧ answers k Q a Y₁ t) ∧
    (∀ a ∈ A, ∀ j i v, Q.visible i → a j = some (i,v) → Q.read i X = v) ∧
    (∀ a ∈ A, ∀ j i, ∃ v, Function.update a j (some (i,v)) ∈ A) ∧
    (∀ a ∈ A, ∀ b c, (∀ Y₁ t, F (labelInput k t Y₁) = true → p = t ∘ u →
      answers k Q a Y₁ t → answers k Q b Y₁ t ∨ answers k Q c Y₁ t) → b ∈ A ∨ c ∈ A)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
