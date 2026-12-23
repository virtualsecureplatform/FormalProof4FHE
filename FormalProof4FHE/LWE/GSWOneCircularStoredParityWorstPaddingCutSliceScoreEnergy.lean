import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreAverage

/-! # Shifting each candidate profile preserves its contribution to the second moment -/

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


noncomputable def shifted (f : (Rows) → ℝ) (t : Secret k) (c : Vec) :=
  deviations k f t (c + productBit k t)

theorem shifted_centered (f : (Rows) → ℝ) : Centered k (shifted k f) := by
  intro t
  exact (Rotation.shifted_mean (deviations k f t) (productBit k t)).trans
    (deviations_centered k f t)

theorem shifted_energy (f : (Rows) → ℝ) :
    energy k (shifted k f) = energy k (deviations k f) := by
  apply Finset.sum_congr rfl
  intro t _
  exact Rotation.shifted_mean (fun w ↦ (deviations k f t w)^2) (productBit k t)

noncomputable def score (f : (Rows) → ℝ) (X : Rows) :=
  (𝔼 V, f V) + total k (shifted k f) X

theorem score_slice (f : (Rows) → ℝ) (s : Secret k) (c : Vec) :
    sliceMean k (score k f) s c = sliceMean k f s (c + productBit k s) := by
  have ht := slice_total k _ (shifted_centered k f) s c
  unfold sliceMean at ht
  simp only [sliceMean,score,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,ht]
  unfold shifted deviations sliceMean
  ring

theorem score_square (f : (Rows) → ℝ) :
    (𝔼 X, (score k f X)^2) ≤ 𝔼 X, (f X)^2 := by
  simp only [score,add_sq,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty,total_zero k _ (shifted_centered k f),
    total_square k _ (shifted_centered k f),shifted_energy,mul_zero,add_zero]
  exact bessel k f

theorem score_conditional (f : (Rows) → ℝ) (s : Secret k) (c : Vec) :
    sliceMean k (fun X ↦ (score k f X)^2) s c ≤
      (sliceMean k f s (c + productBit k s))^2 + energy k (deviations k f) := by
  have ht := slice_total k _ (shifted_centered k f) s c
  have hu := slice_square_le k _ (shifted_centered k f) s c
  rw [shifted_energy] at hu
  have he : sliceMean k f s (c + productBit k s) =
      (𝔼 X, f X) + shifted k f s c := by unfold shifted deviations; ring
  rw [he]
  unfold sliceMean at *
  simp only [score,add_sq,Finset.expect_add_distrib,← Finset.mul_expect,
    Finset.expect_const Finset.univ_nonempty,ht]
  linarith only [hu]

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
