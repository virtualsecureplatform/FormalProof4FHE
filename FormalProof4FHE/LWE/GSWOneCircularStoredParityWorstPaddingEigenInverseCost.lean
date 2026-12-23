import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenInverseKernel

/-! # Gate accounting for the reconstructed affine equations -/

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

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
theorem entries_vec {A : X → Forward} {v : X → J → K₂}
    (ha : Entries S A a) (hv : ∀ l, Bit S (fun x ↦ v x l) b) (i : I) :
    Bit S (fun x ↦ (A x *ᵥ v x) i) (c₁*(a+b+1+1)) := by
  simpa only [Matrix.mulVec,dotProduct,Finset.card_univ] using!
    bit_sum _ (fun j ↦ bit_op (ha i j) (hv j) (· * ·)) Finset.univ

def solveCost (r c a : ℕ) :=
  let u := r*c*a+r*c*invCost r c
  let v := r*(u+a+1+1)
  v+c*((0+v+1)+0+1+1)+1

theorem solve_build {L : Type} {A : X → Forward} {B : X → Matrix I L K₂} {v : X → I → K₂}
    (ha : Entries S A a) (hb : Entries S B a) (hv : ∀ i, Bit S (fun x ↦ v x i) a)
    (d : J → K₂) :
    Entries S (fun x ↦ inverseFor (A x) * B x) (solveCost r₁ c₁ a) ∧
    ∀ j, Bit S (fun x ↦ (inverseFor (A x) *ᵥ v x + remainderMap (A x) *ᵥ d) j)
      (solveCost r₁ c₁ a) := by
  have hu := inverse_entries ha
  have hp := entries_mul hu ha
  let u := r₁*c₁*a+r₁*c₁*invCost r₁ c₁
  have hr : Entries S (fun x ↦ remainderMap (A x)) (0+r₁*(u+a+1+1)+1) :=
    fun i j ↦ bit_op (bit_const S ((1 : Matrix J J K₂) i j)) (hp i j) (· - ·)
  constructor
  · exact fun j l ↦ Builds.budget (entries_mul hu hb j l) (by dsimp [solveCost]; omega)
  intro j
  exact bit_op (entries_vec hu hv j)
    (entries_vec (v := fun _ ↦ d) hr (fun i ↦ bit_const S (d i)) j) (· + ·)

theorem solve_mono {r c a r' c' a' : ℕ} (hr : r ≤ r') (hc : c ≤ c') (ha : a ≤ a') :
    solveCost r c a ≤ solveCost r' c' a' := by
  unfold solveCost invCost repairCost
  dsimp only
  gcongr

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
