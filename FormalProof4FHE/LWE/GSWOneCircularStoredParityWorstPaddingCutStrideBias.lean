import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideMask

/-! # An exact identity for parity prediction on the reduced view -/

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


noncomputable def strideBias (j : Edge k) (w : Fin N → ℕ) (g : (PairRows) → Bool)
    (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    weightSign k w s * flag (g
      (trimmed k (pairEnds k j) s (coarseView k d A s (integerBox k b x))) = true)

def strideTest (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool) (a z : Z) :=
  f ∘ changeUpper k (fun _ ↦ strideTable k j w a z)

noncomputable def strideDiff (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (d b : ℕ) (a z : Z) :=
  strideBias k j w (strideTest k j w f a z) d b -
    strideBias k j w (strideTest k j w f a z ∘ slide k (Pi.single j 1)) d b

theorem stride_diff_eq (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (d b : ℕ) (a z : Z) :
    strideDiff k j w f d b a z =
      𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
        strideRead k j w f s
          (trimmed k (pairEnds k j) s (coarseView k d A s (integerBox k b x))) a z := by
  simp only [strideDiff,strideBias,← Finset.expect_sub_distrib]
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_lhs => rw [Finset.expect_comm]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  apply Fintype.expect_equiv (planShift k (fun _ ↦ strideTable k j w a z) s (integerBox k b x))
  intro A
  simp only [strideRead,trim_sim,trim_commute]
  simp only [unitDifference,mul_sub,strideTest,Function.comp_apply]

theorem stride_identity (j : Edge k) (w : Fin N → ℕ) (f : (PairRows) → Bool)
    (d b r : ℕ) :
    strideComponent k j f d b r =
      𝔼 t : Z, (strideDiff k j w f d b (2^r) (2*2^r*t) -
        strideDiff k j w f d b (2^r) (2*2^r*t+2^r)) := by
  simp only [strideComponent,stride_diff_eq,← Finset.expect_sub_distrib]
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro A _
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro s _
  conv_rhs => rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro x _
  exact stride_point k j w f s _ _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
