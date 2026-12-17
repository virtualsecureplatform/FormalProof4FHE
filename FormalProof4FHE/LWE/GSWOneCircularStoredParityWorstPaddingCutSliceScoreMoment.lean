import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreOrthogonal

/-! # Uniform and conditional second moments for a sum of profiles -/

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


noncomputable def energy (G : Profile) := ∑ t : Secret k, 𝔼 w, (G t w)^2

theorem total_zero (G : Profile) (hg : Centered k G) :
    (𝔼 X, total k G X) = 0 := by
  let s : Secret k := fun _ ↦ false
  rw [← disintegrate k _ s]
  simp only [slice_total k G hg,hg s]

theorem total_square (G : Profile) (hg : Centered k G) :
    (𝔼 X, (total k G X)^2) = energy k G := by
  let s : Secret k := fun _ ↦ false
  rw [← disintegrate k _ s]
  simp only [slice_diagonal k G hg,Finset.expect_sum_comm,energy]
  apply Finset.sum_congr rfl
  intro t _
  exact (disintegrate k (fun X ↦ (G t (offset k t X))^2) s).trans
    (offset_uniform k t (fun w ↦ (G t w)^2))

theorem slice_square_le (G : Profile) (hg : Centered k G) (s : Secret k) (c : Vec) :
    sliceMean k (fun X ↦ (total k G X)^2) s c ≤ (G s c)^2 + energy k G := by
  rw [slice_diagonal k G hg]
  let V := fun t ↦ 𝔼 w, (G t w)^2
  have ht : (G s c)^2 + energy k G =
      ∑ t : Secret k, ((if t = s then (G s c)^2 else 0) + V t) := by
    rw [Finset.sum_add_distrib]
    simp [energy,V]
  rw [ht]
  apply Finset.sum_le_sum
  intro t _
  by_cases h : t = s
  · subst t
    simp only [offset_self,Finset.expect_const Finset.univ_nonempty,ite_true]
    exact le_add_of_nonneg_right (Finset.expect_nonneg fun _ _ ↦ sq_nonneg _)
  rw [ite_eq_right h,zero_add]
  exact (wrong_uniform k s t c (Ne.symm h) (fun w ↦ (G t w)^2)).le

theorem slice_variance (G : Profile) (hg : Centered k G) (s : Secret k) (c : Vec) :
    sliceMean k (fun X ↦ (total k G X - G s c)^2) s c ≤ energy k G := by
  have ht := slice_total k G hg s c
  have hu := slice_square_le k G hg s c
  unfold sliceMean at *
  simp only [sub_sq,Finset.expect_add_distrib,Finset.expect_sub_distrib,
    ← Finset.expect_mul,← Finset.mul_expect,Finset.expect_const Finset.univ_nonempty,ht]
  linarith

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
