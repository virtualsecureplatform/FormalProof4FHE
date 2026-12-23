import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutGeometricTable

/-! # Independent additive offsets on the unmodified pair transcript -/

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

noncomputable def value (f : (PairRows) → Bool) (d b : ℕ) (h : Offset) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    flag (f (upperTranslate k (coarseView k d A s (integerBox k b x)) h) = true)

noncomputable def rate (f : (PairRows) → Bool) (d b : ℕ) (S : Edges) (h : Offset) :=
  𝔼 r, value k f d b (noise k S h r)

theorem law (U : Vertices) (S : Edges) (hs : clique k U ⊆ S) (f : (PairRows) → Bool) (d b : ℕ) (h : Offset) :
    rate k f d b S h =
      𝔼 r : Tape, outerCoarse k U (fun t _ ↦ table k U S h r t) (fun _ ↦ f) d b := by
  unfold rate value outerCoarse
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  symm
  apply Fintype.expect_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (inject k s)))
  intro r
  simp only [Equiv.ofBijective_apply,affine k U S hs h r]


theorem origin (f : (PairRows) → Bool) (d b : ℕ) :
    value k f d b 0 = 1 - genuineReject k f d b := by
  rw [← yes_eq]
  have hh (X : PairRows) : upperTranslate k X 0 = X := by simp [upperTranslate]
  simp only [value,hh,genuineYes]

theorem positive (f : (PairRows) → Bool) (d b : ℕ) (h : Offset) :
    0 ≤ value k f d b h := by
  unfold value
  apply Finset.expect_nonneg
  intro A _
  apply Finset.expect_nonneg
  intro s _
  apply Finset.expect_nonneg
  intro x _
  unfold flag
  split <;> norm_num

end Geometric

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
