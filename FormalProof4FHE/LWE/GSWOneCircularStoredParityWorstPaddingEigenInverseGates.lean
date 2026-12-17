import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenInverse

/-! # Gate bounds for a binary generalized inverse -/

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

variable {X : Type} {S : Signals X} {a b : ℕ}
local notation "r₁" => Fintype.card I
local notation "c₁" => Fintype.card J

def Entries (S : Signals X) (A : X → Forward) (a : ℕ) :=
  ∀ i j, Bit S (fun x ↦ A x i j) a

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem entries_more {A : X → Forward} (ha : Entries S A a) {T : Signals X} (h : S ⊆ T) :
    Entries T A a := by
  intro i j
  simpa only [zero_add,Bit] using Builds.series (Builds.wires h) (ha i j)

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem entries_mul {L : Type} {A : X → Forward} {B : X → Matrix J L K₂}
    (ha : Entries S A a) (hb : Entries S B b) :
    Entries S (fun x ↦ A x * B x) (c₁*(a+b+1+1)) := by
  intro i j
  simpa only [Matrix.mul_apply,Finset.card_univ] using!
    bit_sum _ (fun l ↦ bit_op (ha i l) (hb l j) (· * ·)) Finset.univ

def repairCost (r c : ℕ) :=
  let u := (0+r*(0+0+1+1)+1) + (0+c*(0+0+1+1)+1) + 1
  let v := 0+r*(c*(0+0+1+1)+0+1+1)+1
  0+(v+u+1)+1

theorem repair_entries {A : X → Forward} {U : X → Reverse}
    (ha : Entries S A 0) (hu : Entries S U 0) (i : I) (j : J) :
    Entries S (fun x ↦ repair (A x) (U x) i j) (repairCost r₁ c₁) := by
  intro l r
  have hf := bit_op (ha i j) (entries_mul (entries_mul ha hu) ha i j) (· - ·)
  have hl := bit_op (bit_const S ((1 : Matrix J J K₂) l j)) (entries_mul hu ha l j) (· - ·)
  have hr := bit_op (bit_const S ((1 : Matrix I I K₂) i r)) (entries_mul ha hu i r) (· - ·)
  exact bit_op (hu l r) (bit_op hf (bit_op hl hr (· * ·)) (· * ·)) (· + ·)

def invCost (r c : ℕ) := c*r*repairCost r c

theorem eliminate_entries {A : X → Forward} {U : X → Reverse}
    (ha : Entries S A 0) (hu : Entries S U 0) (L : List (I × J)) :
    Entries S (fun x ↦ eliminate (A x) (U x) L) (L.length * invCost r₁ c₁) := by
  induction L generalizing S U with
  | nil => simpa [eliminate] using hu
  | cons p L ih =>
    let B := fun x ↦ repair (A x) (U x) p.1 p.2
    let f := fun t : J × I ↦ fun x ↦ flag (B x t.1 t.2)
    let T := S ∪ Set.range f
    have ht : S ⊆ T := Set.subset_union_left
    have hb : Entries T B 0 :=
      fun l r ↦ Builds.wires (Set.singleton_subset_iff.mpr (Or.inr ⟨(l,r),rfl⟩))
    intro l r
    have hv := save_bank (f := f) (a := repairCost r₁ c₁)
      (fun t ↦ repair_entries ha hu p.1 p.2 t.1 t.2) (ih (entries_more ha ht) hb l r)
    rw [Fintype.card_prod] at hv
    rw [List.length_cons,Nat.succ_mul,add_comm]
    exact hv

omit [DecidableEq I] [DecidableEq J] in
theorem steps_length : (steps I J).length = r₁*c₁ := by
  have aux (L : List I) : (L.flatMap fun i ↦ (indices J).map (fun j ↦ (i,j))).length =
      L.length * c₁ := by
    induction L with
    | nil => simp
    | cons i t ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul]
      simp [indices,add_comm]
  rw [steps,aux]
  simp [indices]

theorem inverse_entries {A : X → Forward} (ha : Entries S A a) :
    Entries S (fun x ↦ inverseFor (A x)) (r₁*c₁*a + r₁*c₁*invCost r₁ c₁) := by
  let f := fun t : I × J ↦ fun x ↦ flag (A x t.1 t.2)
  have ht : Entries (S ∪ Set.range f) A 0 :=
    fun l r ↦ Builds.wires (Set.singleton_subset_iff.mpr (Or.inr ⟨(l,r),rfl⟩))
  have hu := eliminate_entries (U := fun _ ↦ 0) ht (fun _ _ ↦ bit_const _ 0) (steps I J)
  rw [steps_length] at hu
  intro l r
  have hv := save_bank (f := f) (a := a) (fun t ↦ ha t.1 t.2) (hu l r)
  rw [Fintype.card_prod] at hv
  exact hv

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
