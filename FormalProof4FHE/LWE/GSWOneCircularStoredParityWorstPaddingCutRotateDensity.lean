import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateIterate

/-! # The genuine acceptance probability as the mean of a signed score -/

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
local notation "Scores" => (PairRows) → ℝ


noncomputable def rotatedTest (f : (PairRows) → Bool) : Scores :=
  rotateAll k (fun X ↦ flag (f X = true))

noncomputable def baseMean (F : Scores) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    F (deletePair k s (coarseView k d A s (integerBox k b x)))

theorem rotated_uniform (f : (PairRows) → Bool) :
    (𝔼 X, rotatedTest k f X) = density f :=
  rotate_list_uniform k Finset.univ.toList (fun X ↦ flag (f X = true))

theorem rotated_square (f : (PairRows) → Bool) :
    (𝔼 X, (rotatedTest k f X)^2) = density f := by
  unfold rotatedTest rotateAll
  rw [rotate_list_square]
  apply Finset.expect_congr rfl
  intro X _
  cases h : f X <;> simp [flag]

theorem base_rotated (f : (PairRows) → Bool) (d b : ℕ) :
    baseMean k (rotatedTest k f) d b =
      𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
        flag (f (coarseView k d A s (integerBox k b x)) = true) := by
  unfold baseMean
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset (PairMasks)))]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset (PairMasks)))]
  apply Finset.expect_congr rfl
  intro x _
  exact rotate_exact k d s (integerBox k b x) (fun X ↦ flag (f X = true))

theorem rotated_reject (f : (PairRows) → Bool) (d b : ℕ) :
    genuineReject k f d b + baseMean k (rotatedTest k f) d b = 1 := by
  rw [base_rotated]
  have h (t : Bool) : flag (t = false) + flag (t = true) = 1 := by
    cases t <;> simp [flag]
  simp only [genuineReject,← Finset.expect_add_distrib,h,
    Finset.expect_const Finset.univ_nonempty]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
