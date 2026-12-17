import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreMoment

/-! # Bessel bound for all binary affine slice means -/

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


noncomputable def deviations (f : (Rows) → ℝ) (t : Secret k) (w : Vec) :=
  sliceMean k f t w - (𝔼 X, f X)

theorem deviations_centered (f : (Rows) → ℝ) : Centered k (deviations k f) := by
  intro t
  simp only [deviations,Finset.expect_sub_distrib,disintegrate,
    Finset.expect_const Finset.univ_nonempty,sub_self]

theorem component_inner (f : (Rows) → ℝ) (t : Secret k) :
    (𝔼 X, (f X - (𝔼 V, f V)) * deviations k f t (offset k t X)) =
      𝔼 w, (deviations k f t w)^2 := by
  rw [← disintegrate k _ t]
  apply Finset.expect_congr rfl
  intro w _
  simp only [sliceMean,offset_self,← Finset.expect_mul,Finset.expect_sub_distrib,
    Finset.expect_const Finset.univ_nonempty,pow_two]
  rfl

theorem profile_inner (f : (Rows) → ℝ) :
    (𝔼 X, (f X - (𝔼 V, f V)) * total k (deviations k f) X) =
      energy k (deviations k f) := by
  simp only [total,Finset.mul_sum,Finset.expect_sum_comm,component_inner,energy]

theorem bessel (f : (Rows) → ℝ) :
    (𝔼 X, f X)^2 + energy k (deviations k f) ≤ 𝔼 X, (f X)^2 := by
  have h : 0 ≤ 𝔼 X, (f X - (𝔼 V, f V) - total k (deviations k f) X)^2 :=
    Finset.expect_nonneg fun _ _ ↦ sq_nonneg _
  simp only [sub_sq,mul_assoc,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ← Finset.mul_expect,← Finset.expect_mul,Finset.expect_const Finset.univ_nonempty,
    profile_inner,total_square k _ (deviations_centered k f)] at h
  linarith only [h]

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
