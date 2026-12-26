import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutIndexConsequences

/-! # Counting coordinates stable under small resamplings -/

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

variable {ℓ : ℕ}
local notation "ww" => ((width k - cutoff k)+(width k - cutoff k))
local notation "R" => ZMod (modulus ℓ)
local notation "M" => (count ℓ + count ℓ)
local notation "Big" => BatchTranscript R N M
local notation "Pads" => Masks (modulus ℓ) N M
local notation "Err" => Fin M → R
local notation "Places" => Edge k ↪ Fin M


local notation "Tr" => ShortRows k (carryMod k) × ShortRows k D

/-- Outside the parity support, the coordinate never causes a large drop
when added to a smaller resampling disjoint from the parity support. -/
def stableAt (j : Edge k) (v : Secret k) (g : (Tr) → Bool) (a : Fin N) : Prop :=
  v a = false ∧ ∀ S : Finset (Fin N), S.card < hiddenSize k → a ∉ S → outerProbe k S v →
    copyHit k j S v g (coarseUnit k) (rootRadius k) -
      copyHit k j (insert a S) v g (coarseUnit k) (rootRadius k) ≤ vertexMargin k

noncomputable def stableSet (j : Edge k) (v : Secret k) (g : (Tr) → Bool) :=
  Finset.univ.filter (stableAt k j v g)

attribute [local irreducible] strideHit copyHit

theorem few_stable (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ j : Edge i, ∀ v : Secret i, (∃ a, v a = true) →
      ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) ∧
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) ∧
        (stableSet i j v g).card < hiddenSize i := by
  obtain ⟨J,hJ⟩ := sub_vertex_obstruction hl hn
  refine ⟨J,hJ.mono ?_⟩
  rintro i ⟨j,hj⟩
  refine ⟨j,fun v hv ↦ ?_⟩
  obtain ⟨g,hg,ht,hs⟩ := hj v
  refine ⟨g,hg,ht,?_⟩
  by_contra! h
  obtain ⟨U,hu,hc⟩ := Finset.exists_subset_card_eq h
  have hall (a) (ha : a ∈ U) : stableAt i j v g a :=
    (Finset.mem_filter.mp (hu ha)).2
  obtain ⟨S,a,ha,hS,he⟩ := hs U hc.ge ⟨hv,fun b hb ↦ (hall b hb).1⟩
  have hcard := Finset.card_le_card hS
  rw [Finset.card_insert_of_notMem ha,hc] at hcard
  exact he.not_ge ((hall a (hS (Finset.mem_insert_self _ _))).2 S hcard ha
    ⟨hv,fun b hb ↦ (hall b (hS (Finset.mem_insert_of_mem hb))).1⟩)

theorem circular_of_enough_stable (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ j : Edge i, ∃ v : Secret i,
      (∃ a, v a = true) ∧
      ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) →
        hiddenSize i ≤ (stableSet i j v g).card) : Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := few_stable hl hn
  obtain ⟨i,⟨j,hj⟩,hi'⟩ := (hJ.and_eventually (h J)).exists
  obtain ⟨v,hv,hs⟩ := hi' j
  obtain ⟨g,hg,ht,he⟩ := hj v hv
  exact he.not_ge (hs g hg ht)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
