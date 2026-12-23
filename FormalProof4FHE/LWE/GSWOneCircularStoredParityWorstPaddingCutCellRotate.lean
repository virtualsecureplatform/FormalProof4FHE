import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCellSecurity

/-! # Rotating the low digits within each rounding interval -/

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
namespace Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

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

local notation "r" => radius l
local notation "U" => ZMod (radius l * radius l)
local notation "Seed" => Fin (count l) → U
attribute [local instance] Rounded.base

def trim (hl : 1 ≤ l) (x : R) : R := ((Rounded.low hl x).val : R)

theorem reduce (hl : 1 ≤ l) (x : U) : Rounded.low hl (x.val : R) = x := by
  rw [map_natCast,ZMod.natCast_zmod_val]

def rotate (hl : 1 ≤ l) (d : U) (x : R) : R :=
  x - trim hl (x+r) + trim hl (x+r+(d.val:R))

def fill (x : R) (u : U) : R :=
  ((label x * (r*r) : ℕ) : R) - r + u.val

theorem rotate_eq (hl : 1 ≤ l) (d : U) (x : R) :
    rotate hl d x = fill x (Rounded.low hl (x+r) + d) := by
  unfold rotate trim fill label
  rw [map_add _ (x+_),reduce,low_val]
  have he := congrArg (fun u : ℕ ↦ (u:R)) (Nat.mod_add_div (x+(r:R)).val (r*r))
  simp only [Nat.cast_add,ZMod.natCast_zmod_val] at he
  rw [Nat.mul_comm ( _ / _)]
  linear_combination -he

theorem inverse (hl : 1 ≤ l) (d : U) (x : R) :
    rotate hl (-d) (rotate hl d x) = x := by
  have he : Rounded.low hl (rotate hl d x + r) = Rounded.low hl (x+r) + d := by
    unfold rotate trim
    simp only [map_add,map_sub,reduce]
    abel
  rw [rotate,trim,trim,map_add _ (rotate hl d x + _),reduce,he,add_neg_cancel_right]
  unfold rotate trim
  rw [map_add _ (x + _),reduce]
  abel

def spin (hl : 1 ≤ l) (d : Seed) : (Err) ≃ (Err) where
  toFun b j := rotate hl (d j) (b j)
  invFun b j := rotate hl (-(d j)) (b j)
  left_inv b := funext (fun _ ↦ inverse hl _ _)
  right_inv b := funext (fun j ↦ by simpa using inverse hl (-(d j)) (b j))

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
