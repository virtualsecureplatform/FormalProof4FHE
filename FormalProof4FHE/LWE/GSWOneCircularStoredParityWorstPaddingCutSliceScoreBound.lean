import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreGenuine

/-! # Distributional errors for a coarse threshold on the public score -/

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


noncomputable def falseAlarm (f g : (PairRows) → Bool) :=
  𝔼 X, flag (g X = true ∧ publicScore k f X < 1/32)

noncomputable def missed (f g : (PairRows) → Bool) (d b : ℕ) :=
  baseMean k (fun X ↦ flag (g X = false ∧ 1/16 < publicScore k f X)) d b

private theorem small_indicator (p : Bool) (x : ℝ) :
    flag (p = true) ≤ 1024*x^2 + flag (p = true ∧ x < 1/32) := by
  cases p
  · simp [flag]; positivity
  by_cases h : x < 1/32
  · simp [flag,h,-one_div]; positivity
  simp [flag,h,-one_div]
  nlinarith [le_of_not_gt h]

theorem uniform_alarm (f g : (PairRows) → Bool) :
    density g ≤ 1024 * density f + falseAlarm k f g := by
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (public_uniform k f)
    (by norm_num : (0:ℝ) ≤ 1024)) le_rfl)
  unfold falseAlarm density
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun X _ ↦ small_indicator (g X) (publicScore k f X)

private theorem large_indicator (p : Bool) (x : ℝ) :
    1 ≤ flag (p = true) + flag (p = false ∧ 1/16 < x) +
      (3/4)*(x^2 - (5/2)*x + 25/16) := by
  have hs := sq_nonneg (x - 5/4)
  cases p
  · by_cases h : 1/16 < x
    · simp [flag,h,-one_div]; linarith
    simp [flag,h,-one_div]
    nlinarith [le_of_not_gt h]
  simp [flag]
  linarith

private theorem miss_arithmetic {a b c x y : ℝ}
    (hh : 1 ≤ a + b + (3/4)*(c - 5/2*x + 25/16))
    (hc : c ≤ 5/4) (hy : y + x = 1) :
    49/64 ≤ a + b + (15/8)*y := by linarith

theorem base_missed (f g : (PairRows) → Bool) (d b : ℕ) :
    49/64 ≤ affineAccept k (fun _ ↦ 0) g d b + missed k f g d b +
      (15/8) * genuineReject k f d b := by
  rw [← base_indicator]
  apply miss_arithmetic _ (base_second k f d b) (public_reject k f d b)
  have h := base_bound k _ _ d b (fun X ↦ large_indicator (g X) (publicScore k f X))
  simpa only [missed,baseMean,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.mul_expect] using h

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
