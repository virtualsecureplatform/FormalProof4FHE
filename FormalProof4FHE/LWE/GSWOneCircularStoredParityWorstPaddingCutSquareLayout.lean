import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMotionNecessity

/-! # Splitting the helper coordinates into two marked blocks -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
open Disclosure.Selective.Counts (radixSize)
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "w" => (width k - cutoff k)
local notation "ww" => (w+w)
local notation "r₀" => publicSamples k
local notation "Tbl" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "mag" => LatticeCrypto.centeredRepr
open TFHE.NoiseBounds
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

variable {l : ℕ}
local notation "n" => dimension l
local notation "R" => ZMod (modulus l)
local notation "raw" => batch (modulus l) (dimension l) (count l) (width l)
local notation "draw" => Pair.instanceDraw (dimension l) (count l) (narrow l)
local notation "vec" => Recycle.Vec (modulus l) (dimension l)
local notation "Tape" => Recycle.Coins (count l) (count l)
local notation "Room" => LayoutFit k l (publicSamples k)
local notation "Err" => Fin (count l) → R
local notation "TrialRow" => Batch l → Equation k
local notation "E₀" => Fintype.card (Edge k)


local notation "Family" => T → Trial k l
local notation "Offset" => Secret l → Batch l → T
local notation "starts" m:arg q:arg => Fin (m*q) → T
local notation "wReal" => ((w:ℕ):ℝ)


local notation "Active" => {j : Edge k // live k l j}
local notation "Vec" => Fin (dimension l) → T
local notation "Plans" => (Fin (dimension l) → T) → Trial k l
open Rounded
open Rounded.Adaptive (left right)

def sideDim (t : ℕ) := scale t ^ 5 - 1

local notation "d" => sideDim l
local notation "Side" => Option (Fin (sideDim l))
local notation "Place" => Option (Fin (sideDim l)) ⊕ Option (Fin (sideDim l))
local notation "SideKey" => Option (Fin (sideDim l)) → Bool
local notation "SubKey" => Fin (sideDim l) → Bool
local notation "BlockRows" => Option (Fin (sideDim l)) → Fin (count l) → R
local notation "SubRows" => Matrix (Fin (sideDim l)) (Fin (count l)) R
local notation "Packet" => (BlockRows) × (Err)
local notation "Sub" => BatchTranscript R (sideDim l) (count l)
local notation "pins" => batch (modulus l) (sideDim l) (count l) (width l)
local notation "thin" => ProbComp.sampleIID (count l) (narrow l)

theorem side_size (l : ℕ) : dimension l = 2*(sideDim l+1) := by
  have hh : 0 < scale l ^ 5 := by unfold scale; positivity
  rw [dim_formula,sideDim,Nat.sub_add_cancel hh,scale]

structure Layout (i : Active) where
  place : (Place) ≃ Fin n
  first : place (.inl none) = left k l i
  second : place (.inr none) = right k l i

theorem layout (i : Active) : Nonempty (Layout k i) := by
  have he : Fintype.card (Place) = Fintype.card (Fin n) := by
    simp only [Fintype.card_sum,Fintype.card_option,Fintype.card_fin,side_size l,two_mul]
  let p := Fintype.equivOfCardEq he
  have hn : p (.inl none) ≠ p (.inr none) := p.injective.ne (by simp)
  obtain ⟨ha,hb⟩ := Pair.move_apply _ _ _ _ hn (Motion.ordered k i).symm
  exact ⟨p.trans (Pair.move _ _ _ _),ha,hb⟩

variable {k : ℕ} {i : {j : Edge k // live k l j}}

def join (L : Layout k i) {α : Type} : ((Side → α) × (Side → α)) ≃ (Fin n → α) where
  toFun x a := Sum.elim x.1 x.2 (L.place.symm a)
  invFun y := (fun j ↦ y (L.place (.inl j)),fun j ↦ y (L.place (.inr j)))
  left_inv x := by simp
  right_inv y := by
    funext a
    obtain ⟨b,rfl⟩ := L.place.surjective a
    cases b <;> simp

theorem joined (L : Layout k i) {α : Type} (x y : Side → α) (j : Place) :
    join L (x,y) (L.place j) = Sum.elim x y j := by simp [join]

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Dual.Interpolation.Rectangle

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
