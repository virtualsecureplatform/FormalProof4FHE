import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScorePrediction

/-! # Weak prediction of one public label suffices for fresh circular security -/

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


def WeakPrediction : Prop :=
  ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ((R.eval i : ℕ):ℝ) * densityLoss i f < 1 →
      ∃ g, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (K.eval i) ∧
        1 ≤ ((R.eval i : ℕ):ℝ) * predictionGap i f g

private theorem transfer_gap {a r t e : ℝ} (hr : 0 ≤ r) (he : 2*r*e < 1)
    (ht : t ≤ 8*a + e) (hp : 1 ≤ r*t) : 1 ≤ 16*r*a := by
  linarith only [he,hp,mul_le_mul_of_nonneg_left ht hr]

attribute [local irreducible] densityLoss predictionGap genuineReject density in
theorem circular_of_weak_prediction (hl : Hard dimension) (h : WeakPrediction) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨K,R,hR⟩ := h J
  obtain ⟨ε,hε,hg⟩ := gap_bound hl J K
  refine ⟨16*R,?_⟩
  filter_upwards [hR,hg,eventually_small (scaled (2*R) hε)] with i hi hi' he
  intro f hf
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  rw [← densityLoss]
  by_cases ha : ((R.eval i : ℕ):ℝ) * densityLoss i f < 1
  · obtain ⟨g,hg',hp⟩ := hi f hf ha
    exact transfer_gap (Nat.cast_nonneg _) he (hi' f g hf hg') hp
  linarith only [le_of_not_gt ha]

theorem prediction_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        ((R.eval i : ℕ):ℝ) * densityLoss i f < 1 ∧
        ∀ g, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (K.eval i) →
          ((R.eval i : ℕ):ℝ) * predictionGap i f g < 1 := by
  have hh : ¬WeakPrediction := fun h ↦ hn (circular_of_weak_prediction hl h)
  unfold WeakPrediction at hh
  push Not at hh
  exact hh

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
