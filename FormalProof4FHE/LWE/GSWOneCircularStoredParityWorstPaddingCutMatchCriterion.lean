import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMatchLower

/-! # From unavoidable batch errors to the original circular game -/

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


def MatchingHard (B : Polynomial ℕ) :=
  ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
    ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
      ∃ U : Finset (Fin (dimension i)), U.card = hiddenSize i ∧
        1 ≤ ((R.eval i : ℕ):ℝ) * errors i (canonical i U) f (B.eval i)

theorem density_of_matching (hl : Hard dimension) (B : Polynomial ℕ)
    (h : MatchingHard B) : WeakDensity := by
  intro J
  obtain ⟨R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := wrong_upper hl J
  refine ⟨2*R*B*B,?_⟩
  filter_upwards [hR,hs,eventually_small (scaled (2*R*B*B) hε)] with i hi ht he
  intro f hf
  obtain ⟨U,hu,hp⟩ := hi f hf
  have hw := ht _ (canonical i U) f hu hf
  have hh := hp.trans (mul_le_mul_of_nonneg_left
    ((errors_upper i _ _ _).trans (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) hw) (sq_nonneg _))) (Nat.cast_nonneg _))
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Nat.cast_mul,Nat.cast_ofNat] at he ⊢
  linarith only [hh,he]

theorem circular_of_matching (hl : Hard dimension) (B : Polynomial ℕ)
    (h : MatchingHard B) : Circular :=
  circular_of_weak_density hl (density_of_matching hl B h)

theorem matching_obstruction (hl : Hard dimension) (hn : ¬Circular) (B : Polynomial ℕ) :
    ∃ J : Polynomial ℕ, ∀ R : Polynomial ℕ, ∃ᶠ i in atTop,
      ∃ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
        ∀ U : Finset (Fin (dimension i)), U.card = hiddenSize i →
          ((R.eval i : ℕ):ℝ) * errors i (canonical i U) f (B.eval i) < 1 := by
  have h : ¬MatchingHard B := fun hm ↦ hn (circular_of_matching hl B hm)
  unfold MatchingHard at h
  push Not at h
  exact h

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
