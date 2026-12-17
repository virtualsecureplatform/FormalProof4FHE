import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreAdvice

/-! # Threshold prediction with exterior bits as advice -/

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


noncomputable def shortLabel (U : Finset (Fin N)) (e : Secret k)
    (f : (PairRows) → Bool) (X : PairRows) := decide (1/2 ≤ shortScore k U e f X)

noncomputable def uniformError (U : Finset (Fin N)) (f : (PairRows) → Bool)
    (g : Secret k → (PairRows) → Bool) :=
  𝔼 s : Secret k, 𝔼 X, flag (g (maskOff k U s) X ≠ shortLabel k U (maskOff k U s) f X)

noncomputable def adviceError (U : Finset (Fin N)) (f : (PairRows) → Bool)
    (g : Secret k → (PairRows) → Bool) (d b : ℕ) :=
  adviceMean k U (fun e X ↦ flag (g e X ≠ shortLabel k U e f X)) d b

theorem advice_uniform (U : Finset (Fin N)) (f : (PairRows) → Bool)
    (g : Secret k → (PairRows) → Bool) :
    outerDensity k U g ≤ uniformError k U f g + 4*density f := by
  unfold outerDensity uniformError
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (4*density f),
    ← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro s _
  let e := maskOff k U s
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (short_uniform k U e f)
    (by norm_num : (0:ℝ) ≤ 4)))
  unfold density
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun X _ ↦ compare_zero (g e X) (shortScore k U e f X)

theorem advice_base (U : Finset (Fin N)) (f : (PairRows) → Bool)
    (g : Secret k → (PairRows) → Bool) (d b : ℕ) :
    1 ≤ outerCoarse k U (fun _ _ ↦ 0) g d b + adviceError k U f g d b +
      4 * adviceMean k U (fun e X ↦ (shortScore k U e f X - 1)^2) d b := by
  have hz (s : Secret k) (X : PairRows) : respond k (fun _ ↦ 0) s X = X := by
    simp [respond,planValue]
  have h : adviceMean k (u := u) U (fun _ _ ↦ 1) d b ≤
      adviceMean k U (fun e X ↦ flag (g e X = true) + flag (g e X ≠ shortLabel k U e f X) +
        4 * (shortScore k U e f X - 1)^2) d b := by
    apply Finset.expect_le_expect
    intro A _
    apply Finset.expect_le_expect
    intro s _
    exact Finset.expect_le_expect fun _ _ ↦ compare_one _ _
  simpa only [adviceMean,adviceError,outerCoarse,hz,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_add_distrib,← Finset.mul_expect] using h

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
