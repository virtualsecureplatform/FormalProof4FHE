import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSliceScoreDisclose

/-! # Weak prediction using a sublinear number of hidden secret bits -/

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

def AdvicePrediction : Prop :=
  ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ((R.eval i : ℕ):ℝ) * densityLoss i f < 1 →
      ∃ (U : Finset (Fin (dimension i))) (g : Secret i → ShortRows i (carryMod i) ×
          ShortRows i (radixSize i) → Bool), U.card = hiddenSize i ∧
        (∀ e, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g e} (K.eval i)) ∧
        1 ≤ ((R.eval i : ℕ):ℝ) * adviceGap i U f g

private theorem advice_transfer {a r t e : ℝ} (hr : 0 ≤ r) (he : 2*r*e < 1)
    (ht : t ≤ 20*a + e) (hp : 1 ≤ r*t) : 1 ≤ 40*r*a := by
  linarith only [he,hp,mul_le_mul_of_nonneg_left ht hr]

attribute [local irreducible] densityLoss adviceGap genuineReject density in
theorem circular_of_advice_prediction (hl : Hard dimension) (h : AdvicePrediction) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨K,R,hR⟩ := h J
  obtain ⟨ε,hε,hg⟩ := advice_bound hl J K
  refine ⟨40*R,?_⟩
  filter_upwards [hR,hg,eventually_small (scaled (2*R) hε)] with i hi hi' he
  intro f hf
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  rw [← densityLoss]
  by_cases ha : ((R.eval i : ℕ):ℝ) * densityLoss i f < 1
  · obtain ⟨U,g,hu,hg',hp⟩ := hi f hf ha
    exact advice_transfer (Nat.cast_nonneg _) he (hi' U f g hu hf hg') hp
  linarith only [le_of_not_gt ha]

theorem advice_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        ((R.eval i : ℕ):ℝ) * densityLoss i f < 1 ∧
        ∀ (U : Finset (Fin (dimension i))) (g : Secret i → ShortRows i (carryMod i) ×
            ShortRows i (radixSize i) → Bool), U.card = hiddenSize i →
          (∀ e, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g e} (K.eval i)) →
          ((R.eval i : ℕ):ℝ) * adviceGap i U f g < 1 := by
  have hh : ¬AdvicePrediction := fun h ↦ hn (circular_of_advice_prediction hl h)
  unfold AdvicePrediction at hh
  push Not at hh
  exact hh

end SliceScore

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
