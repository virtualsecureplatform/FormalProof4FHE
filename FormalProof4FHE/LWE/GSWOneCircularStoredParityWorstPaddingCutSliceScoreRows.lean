import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateMatching

/-! # Affine slices of the high rows at a binary secret -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate

variable (k : ℕ)

variable {n m d : ℕ}

open Disclosure.Selective.Counts (radixSize)
open TFHE.NoiseBounds
local notation "T" => ZMod (radixSize k * radixSize k)
local notation "NoiseT" => Edge k → T
local notation "N" => dimension k
local notation "E₀" => Fintype.card (Edge k)

local notation "Z" => ZMod (radixSize k)

local notation "D" => radixSize k

open Restriction Extrapolate
open Tangent.Clique.Direct.MaskCell.Block (Dimension.expand Dimension.prep)
open ProbeSpan (Order disclose)
local notation "M₀" => count k
local notation "Q₀" => modulus k
local notation "extBits" => Prediction.Bits (N-d)

open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable {q : ℕ} [NeZero q]

variable {u : ℕ} [NeZero u]
local notation "PairMasks" => ShortMasks k u × ShortMasks k D
local notation "PairRows" => ShortRows k u × ShortRows k D

local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D
local notation "Src" => carryWires k (carryMod k) (lowLength k) (upperLength k)


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Edge k → Z

namespace SliceScore


def row (s : Secret k) (c : Vec) (B : High) : Rows :=
  fun r ↦ (B r, dotProduct (binaryEmbed s) (B r) + c r)

def offset (t : Secret k) (X : Rows) : Vec :=
  fun r ↦ (X r).2 - dotProduct (binaryEmbed t) (X r).1

theorem offset_self (s : Secret k) (c : Vec) (B : High) :
    offset k s (row k s c B) = c := by
  funext r
  simp [offset,row]

def coordinates (s : Secret k) : ((Vec) × (High)) ≃ (Rows) where
  toFun p := row k s p.1 p.2
  invFun X := (offset k s X,fun r ↦ (X r).1)
  left_inv p := Prod.ext (offset_self k s p.1 p.2) rfl
  right_inv X := by funext r; simp [row,offset]

noncomputable def sliceMean (f : (Rows) → ℝ) (s : Secret k) (c : Vec) :=
  𝔼 B : High, f (row k s c B)

theorem disintegrate (f : (Rows) → ℝ) (s : Secret k) :
    (𝔼 c, sliceMean k f s c) = 𝔼 X, f X := by
  unfold sliceMean
  rw [← Finset.expect_product',Finset.univ_product_univ]
  exact Fintype.expect_equiv (coordinates k s) _ _ (fun _ ↦ rfl)

theorem offset_uniform (s : Secret k) (g : (Vec) → ℝ) :
    (𝔼 X, g (offset k s X)) = 𝔼 c, g c := by
  rw [← disintegrate k _ s]
  simp only [sliceMean,offset_self,Finset.expect_const Finset.univ_nonempty]

def column (i : Fin N) (w : Vec) : High := fun r ↦ Pi.single i (w r)

theorem offset_column (s t : Secret k) (c : Vec) (B : High) (i : Fin N) (w : Vec) :
    offset k t (row k s c (B + column k i w)) =
      offset k t (row k s c B) + (if s i then w else 0) - (if t i then w else 0) := by
  funext r
  cases hs : s i <;> cases ht : t i <;>
    simp [offset,row,column,dotProduct_add,dotProduct_single,binaryEmbed,hs,ht] <;> abel

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
