import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotSuffix

/-! # Security from the remaining shifts internal to one small block -/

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



namespace Pivot

local notation "Ranking" => Edge k ≃ Fin (Fintype.card (Edge k))
variable (j : Edge k) (π : Edge k ≃ Fin (Fintype.card (Edge k)))


attribute [local irreducible] trimGap tailScore visible

theorem tail_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ (l : Edge i)
      (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) ∧
      ∀ (U : Finset (Fin (dimension i))) (σ : Edge i ≃ Fin (Fintype.card (Edge i))),
        Amplify.dim i ≤ U.card → LastBlock i σ U →
        stepTolerance i / 8 <
          tailScore i l σ g (coarseUnit i) (rootRadius i) (internalEdges i U).card := by
  obtain ⟨J,hJ⟩ := pair_obstruction hl hn
  obtain ⟨ε,hε,h⟩ := prefix_bound hl J
  refine ⟨J,(hJ.and_eventually (h.and (outer_small hε))).mono ?_⟩
  rintro i ⟨⟨l,g,hg,hh⟩,hi',he⟩
  refine ⟨l,g,hg,fun U σ hu ho ↦ ?_⟩
  rw [tail_eq _ _ _ _ _ _ _ (Finset.card_le_univ _)]
  have hb := (abs_le.mp (hi' l σ g U _ hu (avoids i l σ U ho) hg)).2
  have hm : outerMargin i ≤ stepTolerance i / 16 := by
    unfold outerMargin
    have hp : (1:ℝ) ≤ upperLength i := by
      exact_mod_cast (show 1 ≤ upperLength i by unfold upperLength; omega)
    exact div_le_div_of_nonneg_left (by unfold stepTolerance; positivity)
      (by norm_num) (by linarith)
  linarith only [hb,he,hh,hm,show 0 ≤ stepTolerance i by unfold stepTolerance; positivity]

def TailStable : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ (l : Edge i)
    (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
    Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
    ∃ (U : Finset (Fin (dimension i))) (σ : Edge i ≃ Fin (Fintype.card (Edge i))),
      Amplify.dim i ≤ U.card ∧ LastBlock i σ U ∧
      tailScore i l σ g (coarseUnit i) (rootRadius i) (internalEdges i U).card ≤
        stepTolerance i / 8

theorem circular_of_tail (hl : Hard dimension) (hs : TailStable) : Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := tail_obstruction hl hn
  obtain ⟨i,⟨l,g,hg,hh⟩,hi'⟩ := (hJ.and_eventually (hs J)).exists
  obtain ⟨U,σ,hu,ho,ht⟩ := hi' l g hg
  exact (hh U σ hu ho).not_ge ht

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
