import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPublicRelationLiftedOrientationTwoOrders

/-! # One public matching and independent coins on its edges -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine.Rigidity.Public.Rows.Projection (depth)
open Correction.Affine (Secret)
open Sum (inl inr)
variable (k : ℕ)
local notation "N" => dimension k
local notation "d" => depth k
local notation "w" => scale k ^ 3
local notation "H" => depth k * scale k ^ 3
local notation "Z" => Bits (H)
local notation "A" => Bits (depth k)
local notation "B" => Bits (H - depth k)

open GSWMixedStoredView Tangent
local notation "pp" => publicSamples k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "g" => native k
local notation "save" => storeTranscript (native k) (n := N) (p := pp)
local notation "C" => GSWQuadraticPreimageGSW.columns (native k) N
local notation "L" => TFHE.Gadget.Base.Parameters.levels (native k)

open Tangent.Clique.Direct.Reorder (template orbit_bound)
open Tangent.Clique.Direct.Reorder.Swap (path)
open Tangent.Clique.Direct.Complement (mark zero_score real_score)
local notation "Perm" => Equiv.Perm (Fin (dimension k))
variable (D : ViewObserver k)

open Tangent.Clique.Direct.Flip.Original (size size_eq)
open Filter

def flipSides (c : Z) : Fin (H) ⊕ Fin (H) → Fin (H) ⊕ Fin (H)
  | inl i => if c i then inr i else inl i
  | inr i => if c i then inl i else inr i

theorem involutive (c : Z) : Function.Involutive (flipSides k c) := by
  rintro (i|i) <;> cases h : c i <;> simp [flipSides,h]

def parallelSwap (c : Z) : Perm :=
  (sides k).symm.trans ((involutive k c).toPerm.trans (sides k))

theorem on_left (c : Z) (i : Fin (H)) :
    parallelSwap k c (sides k (inl i)) = sides k (if c i then inr i else inl i) := by
  simp [parallelSwap,Function.Involutive.toPerm,flipSides]

theorem on_right (c : Z) (i : Fin (H)) :
    parallelSwap k c (sides k (inr i)) = sides k (if c i then inl i else inr i) := by
  simp [parallelSwap,Function.Involutive.toPerm,flipSides]

def changeCoin (x y : Z) : Equiv.Perm (Bits (H)) where
  toFun c i := c i ^^ (x i ^^ y i)
  invFun c i := c i ^^ (x i ^^ y i)
  left_inv c := by funext i; simp
  right_inv c := by funext i; simp

theorem packed_swap (z x c : Z) : pack k z x ∘ parallelSwap k c =
    pack k z (fun i ↦ x i ^^ (c i && z i)) := by
  funext j
  obtain ⟨i,rfl⟩ := (sides k).surjective j
  rcases i with i|i <;> rw [Function.comp_apply]
  · rw [on_left]
    cases hc : c i <;> simp [hc,pack,Restriction.join,Bool.xor_comm]
  rw [on_right]
  cases hc : c i <;> simp [hc,pack,Restriction.join]
  cases x i <;> cases z i <;> rfl

theorem unchanged (z : Z) (hz : ready k z) (b : B) (a a' : A) (i : Fin (H))
    (hi : z i = false) : orient k z b a i = orient k z b a' i := by
  obtain ⟨l,rfl⟩ := (order k z).surjective i
  cases l with
  | inl j => rw [order_left,opposite k z hz] at hi; contradiction
  | inr j => simp [orient,Restriction.join]

theorem coin_law (z : Z) (hz : ready k z) (b : B) (a a' : A) (c : Z) :
    key k z b a ∘ parallelSwap k c =
      key k z b a' ∘ parallelSwap k (changeCoin k (orient k z b a) (orient k z b a') c) := by
  rw [key,key,packed_swap,packed_swap]
  congr 1
  funext i
  cases he : z i
  · simpa using unchanged k z hz b a a' i he
  simp only [changeCoin,Equiv.coe_fn_mk,Bool.and_true]
  cases orient k z b a i <;> cases orient k z b a' i <;> cases c i <;> rfl

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.PublicRelation.Lifted.Orientation
