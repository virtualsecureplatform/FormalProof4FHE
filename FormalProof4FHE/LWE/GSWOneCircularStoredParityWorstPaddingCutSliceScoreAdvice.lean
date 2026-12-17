import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreList

/-! # Residual estimate with only compatible candidates -/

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


noncomputable def adviceMean (U : Finset (Fin N)) (F : Secret k → (PairRows) → ℝ) (d b : ℕ) :=
  𝔼 A : PairMasks, 𝔼 s : Secret k, 𝔼 x : Edge k → Fin (2*b+1),
    F (maskOff k U s) (deletePair k s (coarseView k d A s (integerBox k b x)))

omit [NeZero u] in
theorem advice_frame (U : Finset (Fin N)) (h : ShortRows k u) (s : Secret k) (c : Vec)
    (f : (PairRows) → Bool) :
    (𝔼 B : High, (shortScore k U (maskOff k U s) f (frame k h s c B) - 1)^2) ≤
      (𝔼 B : High, flag (f (frame k h s (c + productBit k s) B) = false)) +
      4 * (𝔼 w : Vec, 𝔼 B : High, flag (f (respond k (constantPlan k w) s
        (frame k h s c B)) = true)) := by
  have ht (p : Bool) : flag (p = false) = 1 - flag (p = true) := by
    cases p <;> simp [flag]
  rw [uniform_response]
  simp only [ht,Finset.expect_sub_distrib,Finset.expect_const Finset.univ_nonempty]
  exact list_residual k _ (fun Y ↦ f (h,Y)) s (mem_completions k U s) c

theorem advice_masks (U : Finset (Fin N)) (d : ℕ) (s : Secret k) (e : Edge k → ℤ) (f : (PairRows) → Bool) :
    (𝔼 A : PairMasks, (shortScore k U (maskOff k U s) f (deletePair k s (coarseView k d A s e)) - 1)^2) ≤
      (𝔼 A : PairMasks, flag (f (coarseView k d A s e) = false)) +
      4 * (𝔼 A : PairMasks, 𝔼 w : Vec, flag (f (respond k (constantPlan k w) s
        (deletePair k s (coarseView k d A s e))) = true)) := by
  rw [← Finset.univ_product_univ,Finset.expect_product,Finset.expect_product,
    Finset.expect_product,Finset.mul_expect,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  rw [Finset.expect_comm (s := (Finset.univ : Finset (High)))]
  simp only [delete_frame]
  simp only [coarse_frame]
  exact advice_frame k U (carryView k (A,0) s e).1 s (coarseBase k d A s) f

theorem advice_residual (U : Finset (Fin N)) (f : (PairRows) → Bool) (d b : ℕ) :
    adviceMean k U (fun e X ↦ (shortScore k U e f X - 1)^2) d b ≤
      genuineReject k f d b + 4 * (𝔼 w : Vec, affineAccept k (constantPlan k w) f d b) := by
  unfold adviceMean genuineReject affineAccept
  simp_rw [Finset.expect_comm (Finset.univ : Finset (Vec)) (Finset.univ : Finset (PairMasks)),
    Finset.expect_comm (Finset.univ : Finset (Vec)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (Vec)) (Finset.univ : Finset (Edge k → Fin (2*b+1)))]
  simp_rw [Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Secret k)),
    Finset.expect_comm (Finset.univ : Finset (PairMasks)) (Finset.univ : Finset (Edge k → Fin (2*b+1)))]
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro x _
  exact advice_masks k U d s (integerBox k b x) f

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
