import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTagDensity

/-! # The remaining scalar prediction error for an arbitrary mask generator -/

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


local notation "r" => radius l
local notation "U" => ZMod (radius l * radius l)
local notation "Seed" => Fin (count l) → U
attribute [local instance] Rounded.base


def target (h : Room) (o : Fin n) (F : Rows) (A : Pad l) (b c : Err) (x : Vec) :=
  if mark b then -x - part k h (F x (pair o A c b)) else part k h (F x (pair o A b c))

def mistake (h : Room) (o : Fin n) (F : Rows) (s : Secret l) (A : Pad l)
    (b c : Err) (x : Vec) :=
  different b c = true ∧
    ¬ (mag ((F x (pair o A b c)).2 - dotProduct (binaryEmbed s)
      (target k h o F A b c x))).natAbs ≤ rootFactor k

noncomputable def rate (h : Room) (o : Fin n) (F : Rows) :=
  𝔼 s, 𝔼 A : Pad l, 𝔼 d : Seed, 𝔼 c, 𝔼 x,
    flag (mistake k h o F (clear o s) A
      (fun j ↦ fill ((binaryEmbed (clear o s) ᵥ* A) j) (d j)) c x)

theorem rate_eq (h : Room) (o : Fin n) (F : Rows) :
    averageError k h o (build k o F) = rate k h o F := by
  simp only [averageError,mean,miss,accepts_both,restrict,rate,mistake,target]
  rfl

end Mini.Remix.Roll.Wet.Public.Slope.Sharing.Dummy.Cell.Tag

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
