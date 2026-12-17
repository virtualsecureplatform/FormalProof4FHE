import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenSplit

/-! # Eliminating all rows of a binary linear map -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

namespace Eigen
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "K₂" => ZMod 2
local notation "Vec" => I → K₂
local notation "Op" => (I → K₂) →ₗ[K₂] (I → K₂)
local notation "Cols" => I → I → K₂
local notation "State" => (I → I → K₂) × (I → I → K₂)

variable (M : (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2))

def sweep (S : State) (L : List (I × I)) :=
  L.foldl (fun A p ↦ clear M A p.1 p.2) S

noncomputable def indices (I : Type) [Fintype I] := (Finset.univ : Finset I).toList

noncomputable def schedule (I : Type) [Fintype I] :=
  (indices I).flatMap (fun i ↦ (indices I).map (fun j ↦ (i,j)))

omit [DecidableEq I] in
theorem indices_mem (i : I) : i ∈ indices I := by simp [indices]

omit [Fintype I] in
theorem sweep_preserves (S : State) (i : I) (L : List (I × I))
    (h : ∀ j, M (S.1 j) i = 0) : ∀ j, M ((sweep M S L).1 j) i = 0 := by
  induction L generalizing S with
  | nil => exact h
  | cons p L ih =>
    apply ih (clear M S p.1 p.2)
    intro j
    have hp : M (pivot M S p.1 p.2) i = 0 := by unfold pivot; split <;> simp [h]
    simp [clear,h,hp]

omit [Fintype I] in
theorem sweep_row (S : State) (i : I) (L : List I)
    (h : ∀ j, j ∉ L → M (S.1 j) i = 0) :
    ∀ j, M ((sweep M S (L.map (fun l ↦ (i,l)))).1 j) i = 0 := by
  induction L generalizing S with
  | nil => exact fun j ↦ h j (by simp)
  | cons l L ih =>
    change ∀ j, M ((sweep M (clear M S i l) (L.map (fun t ↦ (i,t)))).1 j) i = 0
    by_cases hl : M (S.1 l) i = 0
    · have he : clear M S i l = S := by simp [clear,pivot,hl]
      rw [he]
      apply ih
      intro j hj
      by_cases hjl : j = l
      · exact hjl.symm ▸ hl
      exact h j (by simp [hjl,hj])
    apply sweep_preserves
    intro j
    simp [clear,pivot,unit_bit _ hl]

theorem sweep_zero (S : State) : ∀ j, M ((sweep M S (schedule I)).1 j) = 0 := by
  intro j
  funext i
  have hi := indices_mem i
  obtain ⟨A,B,he⟩ := List.append_of_mem hi
  unfold schedule
  rw [he,List.flatMap_append,List.flatMap_cons]
  simp only [sweep,List.foldl_append]
  apply sweep_preserves M _ i
  apply sweep_row
  exact fun l hl ↦ (hl (he ▸ indices_mem l)).elim

omit [Fintype I] in
theorem sweep_live (S : State) (L : List (I × I)) (j : I)
    (hl : S.1 j = 0) (hr : S.2 j = 0) :
    (sweep M S L).1 j = 0 ∧ (sweep M S L).2 j = 0 := by
  induction L generalizing S with
  | nil => exact ⟨hl,hr⟩
  | cons p L ih =>
    apply ih (clear M S p.1 p.2)
    · simp [clear,hl]
    by_cases h : j = p.2
    · subst j
      simp [clear,pivot,hl,hr]
    simp [clear,h,hr]

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
