import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenBits

/-! # A polynomial gate bound for one full elimination sweep -/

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

def clearCost (n : ℕ) := n*2+(n*2+1)+2 + (n*(n*2+1+1+1)+1)

def Ready (S : Signals X) (B : X → State) :=
  ColsReady S (fun x ↦ (B x).1) ∧ ColsReady S (fun x ↦ (B x).2)

theorem clear_bit {A : X → Mat} {B : X → State} (ha : MatrixReady S A) (hb : Ready S B)
    (i j l r : I) (t : Bool) :
    Bit S (fun x ↦ side (clear (A x).mulVecLin (B x) i j) t l r) (clearCost n₀) := by
  have hv (o : I) : Bit S (fun x ↦ (A x).mulVecLin ((B x).1 o) i) (n₀*2) :=
    mat_vec ha (hb.1 o) i
  have hp (o : I) : Bit S (fun x ↦ pivot (A x).mulVecLin (B x) i j o) (n₀*2+1) := by
    simp only [pivot,ite_apply,Pi.zero_apply]
    exact bit_op (hv j) (hb.1 j o) (fun u v ↦ if u = 0 then 0 else v)
  cases t
  · simp only [side,Bool.false_eq_true,ite_false,clear,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    exact Builds.budget (bit_op (hb.1 l r) (bit_op (hv l) (hp r) (· * ·)) (· - ·))
      (by unfold clearCost; omega)
  · by_cases he : l = j
    · simp only [side,ite_true,clear,he,Pi.add_apply]
      exact Builds.budget (bit_op (hb.2 j r) (mat_vec ha hp r) (· + ·))
        (by unfold clearCost; simp only [zero_add]; omega)
    simp only [side,ite_true,clear,ite_eq_right he,add_zero]
    exact Builds.budget (hb.2 l r) (Nat.zero_le _)

def sweepCost (n : ℕ) := 2*(n*n)*clearCost n

theorem sweep_build {A : X → Mat} {B : X → State} {T : Signals X}
    (L : List (I × I)) (ha : MatrixReady S A) (hb : Ready S B)
    (ht : ∀ U : Signals X, S ⊆ U →
      Ready U (fun x ↦ sweep (A x).mulVecLin (B x) L) → Builds U T b) :
    Builds S T (L.length * sweepCost n₀ + b) := by
  induction L generalizing S B with
  | nil => simpa using ht S Set.Subset.rfl hb
  | cons p L ih =>
    let B' := fun x ↦ clear (A x).mulVecLin (B x) p.1 p.2
    let f := fun t : Bool × I × I ↦ fun x ↦ flag (side (B' x) t.1 t.2.1 t.2.2)
    let U := S ∪ Set.range f
    have hu : S ⊆ U := Set.subset_union_left
    have hr : Ready U B' :=
      ⟨fun l r ↦ Builds.wires (Set.singleton_subset_iff.mpr (Or.inr ⟨(false,l,r),rfl⟩)),
       fun l r ↦ Builds.wires (Set.singleton_subset_iff.mpr (Or.inr ⟨(true,l,r),rfl⟩))⟩
    have hv := ih (fun u v ↦ bit_more hu (ha u v)) hr
      (fun V hv hh ↦ ht V (hu.trans hv) hh)
    have hw := save_bank (f := f) (a := clearCost n₀)
      (fun t ↦ clear_bit ha hb p.1 p.2 t.2.1 t.2.2 t.1) hv
    simp only [Fintype.card_prod,Fintype.card_bool] at hw
    rw [List.length_cons,Nat.succ_mul,add_comm _ (sweepCost _),add_assoc]
    exact hw

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
