import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCarryStrategy

/-! # Computing a generalized inverse of a binary matrix -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding

namespace Eigen
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
variable {I : Type} [Fintype I] [DecidableEq I]
local notation "K₂" => ZMod 2
variable {J : Type} [Fintype J] [DecidableEq J]
local notation "Forward" => Matrix I J K₂
local notation "Reverse" => Matrix J I K₂

def defect (A : Forward) (U : Reverse) := A - A * U * A

def repair (A : Forward) (U : Reverse) (i : I) (j : J) : Reverse :=
  U + defect A U i j • vecMulVec (fun l ↦ (1 - U * A : Matrix J J K₂) l j) ((1 - A * U : Matrix I I K₂) i)

theorem defect_step (A : Forward) (U : Reverse) (i : I) (j : J) (r : I) (l : J) :
    defect A (repair A U i j) r l =
      defect A U r l - defect A U i j * (defect A U r j * defect A U i l) := by
  have h₁ : A *ᵥ (fun t ↦ (1 - U * A : Matrix J J K₂) t j) = fun t ↦ defect A U t j := by
    have h : A * (1 - U * A : Matrix J J K₂) = defect A U := by
      rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc]; rfl
    exact congrArg (fun M : Forward ↦ fun t ↦ M t j) h
  have h₂ : ((1 - A * U : Matrix I I K₂) i) ᵥ* A = defect A U i := by
    have h : (1 - A * U : Matrix I I K₂) * A = defect A U := by
      rw [Matrix.sub_mul,Matrix.one_mul]; rfl
    exact congrArg (fun M : Forward ↦ M i) h
  rw [defect,repair,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_vecMulVec,h₁,
    Matrix.add_mul,Matrix.smul_mul,Matrix.vecMulVec_mul,h₂,← sub_sub]
  rfl

def eliminate (A : Forward) (U : Reverse) (L : List (I × J)) :=
  L.foldl (fun V p ↦ repair A V p.1 p.2) U

theorem defect_preserved (A : Forward) (U : Reverse) (i : I) (L : List (I × J))
    (h : ∀ j, defect A U i j = 0) :
    ∀ j, defect A (eliminate A U L) i j = 0 := by
  induction L generalizing U with
  | nil => exact h
  | cons p L ih =>
    apply ih (repair A U p.1 p.2)
    intro j
    simp [defect_step,h]

theorem defect_row (A : Forward) (U : Reverse) (i : I) (L : List J)
    (h : ∀ j, j ∉ L → defect A U i j = 0) :
    ∀ j, defect A (eliminate A U (L.map (fun l ↦ (i,l)))) i j = 0 := by
  induction L generalizing U with
  | nil => exact fun j ↦ h j (by simp)
  | cons l L ih =>
    change ∀ j, defect A (eliminate A (repair A U i l) (L.map (fun t ↦ (i,t)))) i j = 0
    by_cases hl : defect A U i l = 0
    · have he : repair A U i l = U := by simp [repair,hl]
      rw [he]
      apply ih
      intro j hj
      by_cases hjl : j = l
      · exact hjl.symm ▸ hl
      exact h j (by simp [hjl,hj])
    apply defect_preserved
    intro j
    simp [defect_step,unit_bit _ hl]

noncomputable def steps (I J : Type) [Fintype I] [Fintype J] :=
  (indices I).flatMap fun i ↦ (indices J).map (fun j ↦ (i,j))

noncomputable def inverseFor (A : Forward) := eliminate A 0 (steps I J)

theorem inner_inverse (A : Forward) : A * inverseFor A * A = A := by
  symm
  apply sub_eq_zero.mp
  ext i j
  change defect A (eliminate A 0 (steps I J)) i j = 0
  obtain ⟨L,R,h⟩ := List.append_of_mem (indices_mem i)
  unfold steps
  rw [h,List.flatMap_append,List.flatMap_cons]
  simp only [eliminate,List.foldl_append]
  apply defect_preserved A _ i
  apply defect_row
  exact fun l hl ↦ (hl (indices_mem l)).elim

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
