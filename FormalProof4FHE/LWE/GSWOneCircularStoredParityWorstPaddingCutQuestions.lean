import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCaseCircuit

/-! # Local consistency of arbitrary questions about an accepted translation -/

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

/-- Any Boolean observable on the public system and hidden cut may be asked.
Visible questions must read a single public input wire. -/
structure Questions (n : ℕ) where
  ask : Fin n → System k → Secret k → Bool
  visible : Fin n → Prop
  read : Fin n → System k → Bool
  correct : ∀ i, visible i → ∀ X t, ask i X t = read i X
  input : ∀ i, visible i → read i ∈ systemWires k

abbrev AnswerSlots (n d : ℕ) := Fin (d+1) → Option (Fin n × Bool)

variable {d : ℕ} (Q : Questions k n)

def answers (p : AnswerSlots n d) (X : System k) (t : Secret k) :=
  ∀ j i v, p j = some (i,v) → Q.ask i X t = v

def slotCount (n d : ℕ) := (n*2+1)^(d+1)+1

noncomputable def slotIndex (n d : ℕ) : Option (AnswerSlots n d) ≃ Fin (slotCount n d) :=
  Fintype.equivFinOfCardEq (by simp [AnswerSlots,slotCount])

noncomputable def slotSeed (p : Option (AnswerSlots n d)) (X : System k) :=
  match p with
  | none => true
  | some a => match a 0 with
    | none => false
    | some (i,v) => if Q.visible i then decide (Q.read i X ≠ v) else false

theorem seed_gates (p : Option (AnswerSlots n d)) :
    Builds (systemWires k) {slotSeed k Q p} 1 := by
  rw [show slotSeed k Q p = (fun X ↦ slotSeed k Q p X) from rfl]
  cases p with
  | none => exact (Builds.constant _ true).budget (Nat.zero_le _)
  | some p =>
    cases hp : p 0 with
    | none => simpa [slotSeed,hp] using! (Builds.constant (systemWires k) false).budget (Nat.zero_le 1)
    | some z =>
      obtain ⟨i,v⟩ := z
      by_cases hv : Q.visible i
      · simpa [slotSeed,hp,hv] using!
          Builds.gate (Q.input i hv) (Q.input i hv) (fun a _ ↦ decide (a ≠ v))
      simpa [slotSeed,hp,hv] using! (Builds.constant (systemWires k) false).budget (Nat.zero_le 1)

def slotHolds (p : Option (AnswerSlots n d)) (X : System k) (t : Secret k) :=
  match p with
  | none => False
  | some a => answers k Q a X t

theorem seed_safe (p : Option (AnswerSlots n d)) (X : System k) (t : Secret k)
    (h : slotHolds k Q p X t) : slotSeed k Q p X = false := by
  cases p with
  | none => exact False.elim h
  | some p =>
    change answers k Q p X t at h
    cases hp : p 0 with
    | none => simp [slotSeed,hp]
    | some z =>
      obtain ⟨i,v⟩ := z
      by_cases hv : Q.visible i
      · simp [slotSeed,hp,hv,← Q.correct i hv X t,h 0 i v hp]
      simp [slotSeed,hp,hv]

noncomputable def questionCases (F : System k → Bool) (d : ℕ) :
    CutCases k F (slotCount n d) where
  root := slotIndex n d (some (fun _ ↦ none))
  holds i := slotHolds k Q ((slotIndex n d).symm i)
  start i := slotSeed k Q ((slotIndex n d).symm i)
  publicStart _ := seed_gates k Q _
  total := by intros; simp [slotHolds,answers]
  safe := fun _ X t _ h ↦ seed_safe k Q _ X t h

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
