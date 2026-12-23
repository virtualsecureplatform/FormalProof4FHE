import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreThreshold

/-! # Charging the wrong-candidate energy to a random affine response -/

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


def constantPlan (w : Vec) : LowPlan k u := fun _ r ↦ (0,w r)

omit [NeZero u] in
theorem add_frame (h : ShortRows k u) (s : Secret k) (c w : Vec) (B : High) :
    respond k (constantPlan k w) s (frame k h s c B) = frame k h s (w+c) B := by
  apply Prod.ext
  · rfl
  funext r
  simp [respond,constantPlan,planValue,frame,add_assoc,add_comm,add_left_comm]

omit [NeZero u] in
theorem uniform_response (h : ShortRows k u) (s : Secret k) (c : Vec)
    (f : (PairRows) → Bool) :
    (𝔼 w : Vec, 𝔼 B : High, flag (f (respond k (constantPlan k w) s
      (frame k h s c B)) = true)) =
      𝔼 X, bitValue k (fun Y ↦ f (h,Y)) X := by
  simp only [add_frame]
  let F := bitValue k (fun Y ↦ f (h,Y))
  exact (Rotation.shifted_mean (sliceMean k F s) c).trans (disintegrate k F s)

theorem bit_residual (f : (Rows) → Bool) (s : Secret k) (c : Vec) :
    sliceMean k (fun X ↦ (score k (bitValue k f) X - 1)^2) s c ≤
      (1 - sliceMean k (bitValue k f) s (c + productBit k s)) + (𝔼 X, bitValue k f X) := by
  let F := bitValue k f
  have he : energy k (deviations k F) ≤ 𝔼 X, F X := by
    have h := bessel k F
    rw [bit_second] at h
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h
  let p := sliceMean k F s (c + productBit k s)
  have h0 : 0 ≤ p := by
    apply Finset.expect_nonneg
    intro B _
    unfold F bitValue flag
    split <;> norm_num
  have h1 : p ≤ 1 := by
    apply Finset.expect_le Finset.univ_nonempty
    intro B _
    unfold F bitValue flag
    split <;> norm_num
  have hs := score_conditional k F s c
  have hm := score_slice k F s c
  have hp : p^2 ≤ p := by nlinarith
  unfold sliceMean at hs hm ⊢
  simp only [sub_sq,mul_one,one_pow,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty]
  unfold p sliceMean at hp
  unfold F at hp he hs hm
  linarith only [hs,hm,he,hp]

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
