import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricCoins

/-! # Affine encoding with identical offset laws at all four inputs -/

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




namespace Geometric

open Quarter (clique)
local notation "Rows" => ShortRows k D
local notation "w₀" => (width k - cutoff k)
local notation "Vertices" => Finset (Fin N)
local notation "Edges" => Finset (Edge k)
local notation "Random" => Coin w₀
local notation "Tape" => Edge k → Random
local notation "Offset" => Edge k → Z

def offset (z : Random) : Z := power k w₀ z.2 - 1

def slope (z : Random) (b : Bool) : Z :=
  if b then power k w₀ z.2 else 1 - power k w₀ z.2

def flip (n : ℕ) (z : Coin n) : Coin n := (!z.1,z.2)

def adjust (a b : Bool) (z : Random) :=
  if a = b then z else spin w₀ (if a then z else flip w₀ z)

theorem adjust_inj (a b : Bool) : Function.Injective (adjust k a b) := by
  have hf : Function.Involutive (flip w₀) := by intro z; simp [flip]
  intro x y h
  unfold adjust at h
  split at h
  · exact h
  have ht := inj _ h
  split at ht
  · exact ht
  exact hf.injective ht

theorem spin_power (z : Random) : power k w₀ (spin w₀ z).2 =
    if z.1 then 2 * power k w₀ z.2 else 1 := by
  have h : (1 : Z) * 2^w₀ = 0 := by
    have he : ((2 ^ w₀ : ℕ) : Z) = 0 := ZMod.natCast_self _
    simpa only [Nat.cast_pow,Nat.cast_ofNat,one_mul] using he
  simpa using rotate k w₀ z 1 h

theorem corner (a b : Bool) (z : Random) :
    Quarter.bit k a * Quarter.bit k b + offset k (adjust k a b z) =
      offset k z + Quarter.bit k a * slope k z z.1 + Quarter.bit k b * slope k z (!z.1) := by
  obtain ⟨c,x⟩ := z
  cases a <;> cases b <;> cases c <;>
    simp [Quarter.bit,adjust,offset,slope,spin_power,flip] <;> ring

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
