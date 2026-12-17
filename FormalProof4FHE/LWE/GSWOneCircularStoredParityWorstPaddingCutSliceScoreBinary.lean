import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreEnergy

/-! # A real score for Boolean predicates with a uniform conditional second moment bound -/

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

local notation "Profile" => Secret k → (Vec) → ℝ


noncomputable def bitValue (f : (Rows) → Bool) (X : Rows) := flag (f X = true)

theorem bit_second (f : (Rows) → Bool) :
    (𝔼 X, (bitValue k f X)^2) = 𝔼 X, bitValue k f X := by
  apply Finset.expect_congr rfl
  intro X _
  cases h : f X <;> simp [bitValue,flag]

theorem bit_energy (f : (Rows) → Bool) : energy k (deviations k (bitValue k f)) ≤ 1/4 := by
  have h := bessel k (bitValue k f)
  rw [bit_second] at h
  nlinarith only [h,sq_nonneg ((𝔼 X, bitValue k f X) - 1/2)]

theorem bit_conditional (f : (Rows) → Bool) (s : Secret k) (c : Vec) :
    sliceMean k (fun X ↦ (score k (bitValue k f) X)^2) s c ≤ 5/4 := by
  refine (score_conditional k (bitValue k f) s c).trans ?_
  let z := c + productBit k s
  have h0 : 0 ≤ sliceMean k (bitValue k f) s z := by
    apply Finset.expect_nonneg
    intro B _
    unfold bitValue flag
    split <;> norm_num
  have h1 : sliceMean k (bitValue k f) s z ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro B _
    unfold bitValue flag
    split <;> norm_num
  have hx := pow_le_pow_left₀ h0 h1 2
  exact (add_le_add hx (bit_energy k f)).trans (by norm_num)

noncomputable def publicScore (f : (PairRows) → Bool) (X : PairRows) :=
  score k (bitValue k (fun Y ↦ f (X.1,Y))) X.2

theorem public_uniform (f : (PairRows) → Bool) :
    (𝔼 X, (publicScore k f X)^2) ≤ density f := by
  unfold density
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product]
  apply Finset.expect_le_expect
  intro h _
  exact (score_square k (bitValue k (fun Y ↦ f (h,Y)))).trans
    (bit_second k (fun Y ↦ f (h,Y))).le

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
