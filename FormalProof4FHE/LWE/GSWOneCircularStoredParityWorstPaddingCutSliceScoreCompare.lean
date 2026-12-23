import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreResidual

/-! # Transferring small squared error through binary LWE -/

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


theorem residual_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        baseMean i (fun X ↦ (publicScore i f X - 1)^2) (coarseUnit i) (rootRadius i) ≤
          genuineReject i f (coarseUnit i) (rootRadius i) + (density f + ε i) := by
  obtain ⟨ε,hε,hs⟩ := affine_pseudorandom hl 0 J
  refine ⟨ε,hε,hs.mono ?_⟩
  intro i hi f hf
  refine (base_residual i f _ _).trans (add_le_add le_rfl ?_)
  apply Finset.expect_le Finset.univ_nonempty
  intro w _
  have hp := hi (constantPlan i w) f (by
    rw [Polynomial.eval_zero]
    exact flat_plan i _ _ (fun r ↦ (0,w r))) hf
  exact sub_le_iff_le_add'.mp (abs_le.mp hp).2

noncomputable def label (f : (PairRows) → Bool) (X : PairRows) :=
  decide (1/2 ≤ publicScore k f X)

noncomputable def lossOnUniform (f g : (PairRows) → Bool) :=
  𝔼 X, flag (g X ≠ label k f X)

noncomputable def lossOnBase (f g : (PairRows) → Bool) (d b : ℕ) :=
  baseMean k (fun X ↦ flag (g X ≠ label k f X)) d b

theorem compare_zero (p : Bool) (x : ℝ) :
    flag (p = true) ≤ flag (p ≠ decide (1/2 ≤ x)) + 4*x^2 := by
  by_cases h : 1/2 ≤ x
  · rw [decide_eq_true h]
    cases p <;> simp [flag] <;> nlinarith
  rw [decide_eq_false h]
  cases p <;> simp [flag] <;> nlinarith

theorem compare_one (p : Bool) (x : ℝ) :
    1 ≤ flag (p = true) + flag (p ≠ decide (1/2 ≤ x)) + 4*(x-1)^2 := by
  by_cases h : 1/2 ≤ x
  · rw [decide_eq_true h]
    cases p <;> simp [flag] <;> nlinarith [sq_nonneg (x-1)]
  rw [decide_eq_false h]
  cases p <;> simp [flag] <;> nlinarith [le_of_not_ge h,sq_nonneg (x-1)]

theorem compare_uniform (f g : (PairRows) → Bool) :
    density g ≤ lossOnUniform k f g + 4 * density f := by
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (public_uniform k f)
    (by norm_num : (0:ℝ) ≤ 4)))
  unfold density lossOnUniform
  rw [Finset.mul_expect,← Finset.expect_add_distrib]
  exact Finset.expect_le_expect fun X _ ↦ compare_zero (g X) (publicScore k f X)

theorem compare_base (f g : (PairRows) → Bool) (d b : ℕ) :
    1 ≤ affineAccept k (fun _ ↦ 0) g d b + lossOnBase k f g d b +
      4 * baseMean k (fun X ↦ (publicScore k f X - 1)^2) d b := by
  rw [← base_indicator]
  have h := base_bound k _ _ d b (fun X ↦ compare_one (g X) (publicScore k f X))
  simpa only [baseMean,lossOnBase,label,Finset.expect_const Finset.univ_nonempty,
    Finset.expect_add_distrib,← Finset.mul_expect] using h

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
