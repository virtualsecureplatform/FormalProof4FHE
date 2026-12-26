import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutBlurBound

/-! # Necessary sensitivity to every hidden block in the original two-view game -/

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
local notation "Vec" => Fin m → Z

namespace Blur


def Resilience :=
  ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ((R.eval i : ℕ):ℝ) * SliceScore.densityLoss i f < 1 →
      ∃ U : Finset (Fin (dimension i)), U.card = hiddenSize i ∧ 1 ≤ ((R.eval i : ℕ):ℝ) * smoothed i U f

private theorem transfer {r x y t e : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x)
    (ht : t ≤ 2*(y+e)) (he : 4*r*e < 1) (hp : 1 ≤ r*t) :
    1 ≤ 4*r*(x+y) := by
  linarith only [mul_le_mul_of_nonneg_left ht hr,he,hp,mul_nonneg hr hx]

attribute [local irreducible] SliceScore.densityLoss smoothed genuineReject density

theorem circular_of_resilience (hl : Hard dimension) (h : Resilience) : Circular := by
  apply circular_of_weak_density hl
  intro J
  obtain ⟨R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := smooth_bound hl J
  refine ⟨4*R,?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (4*R) hε)] with i hi hi' he
  intro f hf
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  by_cases ha : ((R.eval i : ℕ):ℝ) * SliceScore.densityLoss i f < 1
  · obtain ⟨U,hu,hp⟩ := hi f hf ha
    refine transfer (Nat.cast_nonneg _) ?_ (hi' U f hu hf) he hp
    unfold genuineReject
    apply Finset.expect_nonneg
    intro A _
    apply Finset.expect_nonneg
    intro s _
    apply Finset.expect_nonneg
    intro x _
    unfold flag
    split <;> norm_num
  rw [← SliceScore.densityLoss]
  linarith only [le_of_not_gt ha]

theorem sensitivity (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        ((R.eval i : ℕ):ℝ) * SliceScore.densityLoss i f < 1 ∧
        ∀ U : Finset (Fin (dimension i)), U.card = hiddenSize i →
          ((R.eval i : ℕ):ℝ) * smoothed i U f < 1 := by
  have h : ¬Resilience := fun hr ↦ hn (circular_of_resilience hl hr)
  unfold Resilience at h
  push Not at h
  exact h

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
