import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricAverage

/-! # A one-row convolution with all other offsets averaged -/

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

variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

theorem add_row (S : Edges) (j : Edge k) (hj : j ∉ S) :
    rate k f d b (insert j S) 0 =
      𝔼 z, rate k f d b S (Pi.single j (offset k z)) := by
  unfold rate
  rw [← slope_resample (fun r ↦ value k f d b (noise k (insert j S) 0 r)) j,
    Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro z _
  apply Finset.expect_congr rfl
  intro r _
  apply congrArg
  funext i
  by_cases hi' : i = j
  · subst i
    simp [noise,hj]
  simp [noise,hi']

theorem unit_interval (S : Edges) (c : Offset) :
    0 ≤ rate k f d b S c ∧ rate k f d b S c ≤ 1 := by
  constructor
  · exact Finset.expect_nonneg fun _ _ ↦ positive k f d b _
  unfold rate value
  apply Finset.expect_le Finset.univ_nonempty
  intro r _
  apply Finset.expect_le Finset.univ_nonempty
  intro A _
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  unfold flag
  split <;> norm_num

theorem empty :
    rate k f d b ∅ 0 = 1 - genuineReject k f d b := by
  have hh (r : Tape) : noise k ∅ 0 r = 0 := by funext j; simp [noise]
  simp only [rate,hh,origin,Finset.expect_const Finset.univ_nonempty]

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
