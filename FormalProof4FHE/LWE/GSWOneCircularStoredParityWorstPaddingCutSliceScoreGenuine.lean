import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreBinary

/-! # Mean on affine samples and acceptance on genuine two-view samples -/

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


theorem public_exact (d : ℕ) (s : Secret k) (e : Edge k → ℤ) (f : (PairRows) → Bool) :
    (𝔼 A : PairMasks, publicScore k f (deletePair k s (coarseView k d A s e))) =
      𝔼 A : PairMasks, flag (f (coarseView k d A s e) = true) := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product]
  apply Finset.expect_congr rfl
  intro A _
  simp only [delete_frame]
  simp only [coarse_frame]
  let h := (carryView k (A,0) s e).1
  exact score_slice k (bitValue k (fun Y ↦ f (h,Y))) s (coarseBase k d A s)

theorem public_second (d : ℕ) (s : Secret k) (e : Edge k → ℤ) (f : (PairRows) → Bool) :
    (𝔼 A : PairMasks, (publicScore k f (deletePair k s (coarseView k d A s e)))^2) ≤ 5/4 := by
  rw [← Finset.univ_product_univ,Finset.expect_product]
  apply Finset.expect_le Finset.univ_nonempty
  intro A _
  simp only [delete_frame]
  let h := (carryView k (A,0) s e).1
  exact bit_conditional k (fun Y ↦ f (h,Y)) s (coarseBase k d A s)

theorem public_reject (f : (PairRows) → Bool) (d b : ℕ) :
    genuineReject k f d b + baseMean k (publicScore k f) d b = 1 := by
  refine Eq.trans ?_ (rotated_reject k f d b)
  rw [base_rotated]
  refine congrArg (genuineReject k f d b + ·) ?_
  unfold baseMean
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset (PairMasks)))]
  apply Finset.expect_congr rfl
  intro s _
  rw [Finset.expect_comm,Finset.expect_comm (s := (Finset.univ : Finset (PairMasks)))]
  apply Finset.expect_congr rfl
  intro x _
  exact public_exact k d s (integerBox k b x) f

theorem base_second (f : (PairRows) → Bool) (d b : ℕ) :
    baseMean k (fun X ↦ (publicScore k f X)^2) d b ≤ 5/4 := by
  unfold baseMean
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro s _
  rw [Finset.expect_comm]
  apply Finset.expect_le Finset.univ_nonempty
  intro x _
  exact public_second k d s (integerBox k b x) f

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
