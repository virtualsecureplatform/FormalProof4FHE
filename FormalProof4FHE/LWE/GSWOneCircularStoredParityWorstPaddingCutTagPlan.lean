import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTagBit

/-! # Complementary masks from unrestricted equation outputs -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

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

local notation "Rows" => (Fin (dimension l) → T) → Batch l → Equation k

def pad (x : Vec) (i : Fin N) : T := if hi : i.val < n then x ⟨i.val,hi⟩ else 0

def mask (o : Fin n) (F : Rows) (x : Vec) (Y : Batch l) (i : Fin N) : T :=
  if mark Y.2 then -pad k x i - (F x (mirror o Y)).1 i else (F x Y).1 i

def build (o : Fin n) (F : Rows) (x : Vec) : Trial k l where
  accept Y := different Y.2 (mirror o Y).2
  answer Y := (mask k o F x Y,(F x Y).2)

theorem restrict (h : Room) (o : Fin n) (F : Rows) (x : Vec) (A : Pad l) (b c : Err) :
    part k h ((build k o F x).answer (pair o A b c)) =
      if mark b then -x - part k h (F x (pair o A c b)) else part k h (F x (pair o A b c)) := by
  funext i
  simp only [part,build,mask,reverse,show (pair o A b c).2 = b from rfl]
  have he : pad k x (Fin.castLE h.cols i) = x i := by
    unfold pad
    rw [dite_eq_left (show (Fin.castLE h.cols i).val < n from i.isLt)]
    rfl
  rw [he]
  cases mark b <;> rfl

theorem split_masks (h : Room) (o : Fin n) (F : Rows) :
    complementary k h o (build k o F) := by
  intro A b c x ha _ i _
  change different b (mirror o (pair o A b c)).2 = true at ha
  rw [reverse] at ha
  change (mark b ^^ mark c) = true at ha
  rw [restrict,restrict]
  cases hb : mark b <;> cases hc : mark c <;> simp [hb,hc] at ha ⊢

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
