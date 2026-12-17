import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSupportFamily

/-! # Case splits on translated accepting inputs -/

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

/-- Cases can mention the hidden translation. Only the initial exclusions
are evaluated on the public input. -/
structure CutCases (F : System k → Bool) (n : ℕ) where
  root : Fin n
  holds : Fin n → System k → Secret k → Prop
  start : Fin n → System k → Bool
  publicStart : ∀ i, Builds (systemWires k) {start i} 1
  total : ∀ X t, F (labelInput k t X) = true → holds root X t
  safe : ∀ i X t, F (labelInput k t X) = true → holds i X t → start i X = false

variable {F : System k → Bool} (C : CutCases k F n)

def caseSplit (i j r : Fin n) :=
  ∀ X t, F (labelInput k t X) = true → C.holds i X t → C.holds j X t ∨ C.holds r X t

inductive Excluded (X : System k) : Fin n → Prop
  | seed {i} (h : C.start i X = true) : Excluded X i
  | branch {i j r} (hs : caseSplit k C i j r) (hj : Excluded X j) (hr : Excluded X r) :
      Excluded X i

theorem exclusion_sound (X : System k) (t : Secret k) (ht : F (labelInput k t X) = true)
    {i : Fin n} (h : Excluded k C X i) : ¬C.holds i X t := by
  induction h with
  | seed h =>
    intro hx
    rw [C.safe _ X t ht hx] at h
    contradiction
  | branch hs _ _ ih₁ ih₂ =>
    exact fun hx ↦ (hs X t ht hx).elim ih₁ ih₂

noncomputable def casePass (u : Fin n → System k → Bool) (i : Fin n) (X : System k) :=
  decide (∃ z : Fin n × Fin n,
    caseSplit k C i z.1 z.2 ∧ u z.1 X = true ∧ u z.2 X = true)

noncomputable def caseRound : ℕ → Fin n → System k → Bool
  | 0 => C.start
  | d+1 => casePass k C (caseRound d)

noncomputable def removedCases (d : ℕ) (X : System k) :=
  Finset.univ.filter (fun i ↦ caseRound k C d i X = true)

theorem removed_step (d : ℕ) (X : System k) (i : Fin n) :
    i ∈ removedCases k C (d+1) X ↔ ∃ j r, caseSplit k C i j r ∧
      j ∈ removedCases k C d X ∧ r ∈ removedCases k C d X := by
  simp [removedCases,caseRound,casePass]

theorem removed_mono (d : ℕ) (X : System k) :
    removedCases k C d X ⊆ removedCases k C (d+1) X :=
  fun i h ↦ (removed_step k C d X i).mpr ⟨i,i,fun _ _ _ hx ↦ .inl hx,h,h⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
