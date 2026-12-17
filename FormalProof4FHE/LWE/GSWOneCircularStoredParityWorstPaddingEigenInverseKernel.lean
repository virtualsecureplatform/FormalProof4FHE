import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingEigenInverseGates

/-! # Guessing only the unresolved coordinates of a binary linear system -/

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

noncomputable def remainderMap (A : Forward) := (1 - inverseFor A * A : Matrix J J K₂)

theorem remainder_annihilated (A : Forward) : A * remainderMap A = 0 := by
  rw [remainderMap,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,inner_inverse,sub_self]

noncomputable def unresolved (A : Forward) := (remainderMap A).mulVecLin.toAddMonoidHom

noncomputable def ambiguity (A : Forward) := rangeSize (unresolved A)

theorem unresolved_value (A : Forward) (v : J → K₂) :
    unresolved A v = v - inverseFor A *ᵥ (A *ᵥ v) := by
  change (1 - inverseFor A * A : Matrix J J K₂) *ᵥ v = _
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]

theorem unresolved_range (A : Forward) (v : J → K₂) :
    v ∈ (unresolved A).range ↔ A *ᵥ v = 0 := by
  constructor
  · rintro ⟨w,rfl⟩
    change A *ᵥ (remainderMap A *ᵥ w) = _
    rw [Matrix.mulVec_mulVec,remainder_annihilated,Matrix.zero_mulVec]
  intro h
  exact ⟨v,by rw [unresolved_value,h,Matrix.mulVec_zero,sub_zero]⟩

theorem range_nat {G : Type} [AddCommGroup G] [Fintype G] (u : G →+ G) :
    rangeSize u = Nat.card u.range := Nat.card_eq_fintype_card.symm

theorem ambiguity_eq (A : Forward) :
    ambiguity A = Fintype.card {v : J → K₂ // A *ᵥ v = 0} := by
  let e : (unresolved A).range ≃ {v : J → K₂ // A *ᵥ v = 0} :=
    Equiv.subtypeEquivRight (fun v ↦ unresolved_range A v)
  rw [ambiguity,range_nat, Nat.card_congr e,Nat.card_eq_fintype_card]

theorem solve_affine {L : Type} [Fintype L] (A : Forward) (B : Matrix I L K₂)
    (p d : J → K₂) (s : L → K₂) (v : I → K₂)
    (hv : v = A *ᵥ p + B *ᵥ s) (hd : unresolved A p = unresolved A d) :
    inverseFor A *ᵥ v + remainderMap A *ᵥ d = p + (inverseFor A * B) *ᵥ s := by
  change inverseFor A *ᵥ v + unresolved A d = _
  rw [← hd,unresolved_value,hv,Matrix.mulVec_add,← Matrix.mulVec_mulVec]
  abel

end Eigen

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
