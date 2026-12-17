import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenSweep

/-! # Zero and one eigenspaces survive in disjoint column slots -/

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

omit [Fintype I] in
theorem sweep_apart (S : State) (L : List (I × I)) (h : apart S) :
    apart (sweep M S L) := by
  induction L generalizing S with
  | nil => exact h
  | cons p L ih => exact ih _ (clear_apart M S p.1 p.2 h)

theorem sweep_left (S : State) (L : List (I × I)) (c x : Vec)
    (h : combineCols S.1 c = x) (hx : M x = 0) :
    combineCols (sweep M S L).1 c = x := by
  induction L generalizing S with
  | nil => exact h
  | cons p L ih =>
    apply ih (clear M S p.1 p.2)
    rw [left_update,h,hx]
    simp

theorem sweep_right (S : State) (L : List (I × I)) (c d : Vec) (hs : apart S) :
    ∃ d', M (combineCols (sweep M S L).1 c) + combineCols (sweep M S L).2 d' =
      M (combineCols S.1 c) + combineCols S.2 d := by
  induction L generalizing S d with
  | nil => exact ⟨d,rfl⟩
  | cons p L ih =>
    obtain ⟨e,he⟩ := right_update M S p.1 p.2 hs d (M (combineCols S.1 c) p.1)
    obtain ⟨f,hf⟩ := ih _ e (clear_apart M S p.1 p.2 hs)
    refine ⟨f,hf.trans ?_⟩
    rw [left_update,map_sub,map_smul,he]
    abel

noncomputable def divideCols (B : Cols) := sweep M (B,0) (schedule I)

def side (S : State) (b : Bool) := if b then S.2 else S.1

theorem divide_apart (B : Cols) : apart (divideCols M B) :=
  sweep_apart M _ _ (fun _ ↦ Or.inr rfl)

theorem divide_covers (B : Cols) (x : Vec) (b : Bool) (h : covers B x)
    (he : M x = if b then x else 0) : covers (side (divideCols M B) b) x := by
  obtain ⟨c,hc⟩ := h
  cases b with
  | false => exact ⟨c,sweep_left M (B,0) _ c x hc he⟩
  | true =>
    obtain ⟨d,hd⟩ := sweep_right M (B,0) (schedule I) c 0 (fun _ ↦ Or.inr rfl)
    have hz : M (combineCols (sweep M (B,0) (schedule I)).1 c) = 0 := by
      simp only [combineCols,map_sum,map_smul,sweep_zero,smul_zero,Finset.sum_const_zero]
    have hz' : combineCols (0 : Cols) (0 : Vec) = 0 := by simp [combineCols]
    change M x = x at he
    simp only [hz,zero_add,hc,hz',add_zero,he] at hd
    exact ⟨d,hd⟩

theorem surviving (B : Cols) (j : I) (b : Bool)
    (h : side (divideCols M B) b j ≠ 0) :
    B j ≠ 0 ∧ decide ((divideCols M B).2 j ≠ 0) = b := by
  constructor
  · intro hz
    obtain ⟨hl,hr⟩ := sweep_live M (B,0) (schedule I) j hz rfl
    exact h (by cases b <;> [exact hl; exact hr])
  cases b
  · exact decide_eq_false (not_not.mpr ((divide_apart M B j).resolve_left h))
  exact decide_eq_true h

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
