import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenSweepGates

/-! # Polynomial circuits for all common binary eigenvalue patterns -/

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

variable {X : Type} {S : Signals X} {a b : ℕ}
local notation "n₀" => Fintype.card I
local notation "Mat" => Matrix I I K₂

def branchCost (n : ℕ) := n*(1+1)+1

omit [DecidableEq I] in
theorem nonzero_build {v : X → Vec} (hv : ∀ i, Bit S (fun x ↦ v x i) 0) :
    Builds S {fun x ↦ decide (v x ≠ 0)} (branchCost n₀) := by
  have ht (i : I) : Builds S {fun x ↦ decide (v x i = 0)} 1 := by
    have he (x : X) : decide (v x i = 0) = !(flag (v x i)) := by simp [flag]
    simp only [he]
    exact combine (hv i) (Builds.constant S false) (fun u _ ↦ !u)
  have hu := IntervalCover.Circuit.Gates.Validation.every (fun i x ↦ v x i = 0) ht
  have he (x : X) : decide (v x ≠ 0) = !(decide (∀ i, v x i = 0)) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    simp [funext_iff]
  simp only [he]
  exact combine hu (Builds.constant S false) (fun u _ ↦ !u)

omit [DecidableEq I] in
theorem schedule_size : (schedule I).length = n₀*n₀ := by
  have aux (L : List I) : (L.flatMap fun i ↦ (indices I).map (fun j ↦ (i,j))).length =
      L.length * n₀ := by
    induction L with
    | nil => simp
    | cons i t ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
      simp [indices,add_comm]
  rw [schedule,aux]
  simp [indices]

def chooseCost (n : ℕ) := (branchCost n+1+(branchCost n+1)+1)
def stepCost (n : ℕ) := n*n*sweepCost n + (n*n*chooseCost n + branchCost n)

variable {J : Type} [DecidableEq J]

theorem trace_build (A : X → J → Mat) (j : I) (o : J) (L : List J) {B : X → Cols}
    (ha : ∀ i, MatrixReady S (fun x ↦ A x i)) (hb : ColsReady S B) :
    Builds S {fun x ↦ traceBit (fun i ↦ (A x i).mulVecLin) j o L (B x)}
      (L.length * stepCost n₀) := by
  induction L generalizing S B with
  | nil => simpa [traceBit] using Builds.constant S false
  | cons i L ih =>
    let D := fun x ↦ divideCols (A x i).mulVecLin (B x)
    let c := fun x ↦ branch (fun t ↦ (A x t).mulVecLin) (B x) j i
    have hinit : Ready S (fun x ↦ (B x,0)) := ⟨hb,fun _ _ ↦ bit_const S 0⟩
    rw [List.length_cons,Nat.succ_mul,add_comm,stepCost,add_assoc,← schedule_size (I := I)]
    apply sweep_build (schedule I) (ha i) hinit
    intro U hu hr
    change Ready U D at hr
    have hc : Builds U {c} (branchCost n₀) := nonzero_build (hr.2 j)
    by_cases he : i = o
    · simp only [traceBit,ite_eq_left he]
      exact hc.budget (by omega)
    simp only [traceBit,ite_eq_right he]
    let B' := fun x ↦ side (D x) (c x)
    let f := fun t : I × I ↦ fun x ↦ flag (B' x t.1 t.2)
    let V := U ∪ Set.range f
    have hv : U ⊆ V := Set.subset_union_left
    have hf (t : I × I) : Builds U {f t} (chooseCost n₀) := by
      simp only [f,B',side,ite_apply]
      exact bit_if hc (hr.2 t.1 t.2) (hr.1 t.1 t.2)
    have hz : ColsReady V B' := fun l r ↦
      Builds.wires (Set.singleton_subset_iff.mpr (Or.inr ⟨(l,r),rfl⟩))
    have hm := ih (fun t l r ↦ bit_more (hu.trans hv) (ha t l r)) hz
    have hh := save_bank hf hm
    rw [Fintype.card_prod] at hh
    exact hh.budget (by rw [schedule_size]; unfold stepCost; omega)

theorem enumerate_build [Fintype J] (A : X → J → Mat) (j : I) (o : J)
    (ha : ∀ i, MatrixReady S (fun x ↦ A x i)) :
    Builds S {fun x ↦ enumerate (fun i ↦ (A x i).mulVecLin) j o}
      (Fintype.card J * stepCost n₀) := by
  have h := trace_build A j o (indices J) (B := fun _ ↦ units I) ha
    (fun l r ↦ bit_const S (units I l r))
  simpa only [enumerate,indices,Finset.length_toList,Finset.card_univ] using h

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
