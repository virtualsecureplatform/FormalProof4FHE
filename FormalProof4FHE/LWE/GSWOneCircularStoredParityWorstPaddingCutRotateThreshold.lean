import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutRotateDetector

/-! # A gapped threshold test and one-sided tail control suffice -/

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
local notation "Scores" => (PairRows) → ℝ


def ScoreThreshold (f g : (Tr) → Bool) :=
  ∀ X, (g X = true → 1/4 ≤ rotatedTest k f X) ∧
    (3/8 < rotatedTest k f X → g X = true)

noncomputable def positiveTail (f : (Tr) → Bool) (C : ℕ) :=
  baseMean k (fun X ↦ max (rotatedTest k f X - (C:ℝ)) 0) (coarseUnit k) (rootRadius k)

theorem threshold_density (f g : (Tr) → Bool) (hg : ScoreThreshold k f g) :
    density g ≤ 16 * density f := by
  rw [← rotated_square k f,Finset.mul_expect]
  apply Finset.expect_le_expect
  intro X _
  by_cases h : g X = true
  · rw [show flag (g X = true) = 1 by simp [flag,h]]
    nlinarith only [(hg X).1 h]
  rw [show flag (g X = true) = 0 by simp [flag,h]]
  positivity

theorem threshold_detector (f g : (Tr) → Bool) (C : ℕ)
    (hg : ScoreThreshold k f g) (ht : positiveTail k f C ≤ 1/8) :
    ScoreDetector k f g C := by
  refine ⟨threshold_density k f g hg,?_⟩
  have h (X : Tr) : rotatedTest k f X ≤
      3/8 + (C:ℝ) * flag (g X = true) + max (rotatedTest k f X - C) 0 := by
    by_cases hh : g X = true
    · rw [show flag (g X = true) = 1 by simp [flag,hh]]
      linarith only [le_max_left (rotatedTest k f X - C) (0:ℝ)]
    rw [show flag (g X = true) = 0 by simp [flag,hh]]
    have hl := le_of_not_gt (fun hp ↦ hh ((hg X).2 hp))
    linarith only [hl,le_max_right (rotatedTest k f X - C) (0:ℝ)]
  refine (base_bound k _ _ (coarseUnit k) (rootRadius k) h).trans ?_
  have he (x y : ℝ) (hy : y ≤ 1/8) : 3/8 + x + y ≤ 1/2 + x := by linarith
  simp only [baseMean,Finset.expect_add_distrib,Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect]
  exact he _ _ ht

theorem circular_of_rotation_threshold (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) →
        positiveTail i f (R.eval i) ≤ 1/8 ∧
          ∃ g, Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (K.eval i) ∧
            ScoreThreshold i f g) : Circular := by
  apply circular_of_score_detector hl
  intro J
  obtain ⟨K,R,hR⟩ := h J
  refine ⟨K,R,hR.mono ?_⟩
  intro i hi f hf
  obtain ⟨ht,g,hg,hs⟩ := hi f hf
  exact ⟨g,hg,threshold_detector i f g _ hs ht⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
