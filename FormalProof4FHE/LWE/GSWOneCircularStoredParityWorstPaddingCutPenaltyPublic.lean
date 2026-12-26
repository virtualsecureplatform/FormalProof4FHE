import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltyDifference

/-! # A public one-unit test on a graph with one product removed -/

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


local notation "Table" => ShortRows k D
local notation "Edges" => Finset (Edge k)

omit [NeZero u] in
theorem fixed_public (L : Edges) (Y : Table) (l : Edge k) (s : Secret k) (X : PairRows) :
    fixedView k L Y l s X true =
      upperTranslate k (fixedView k L Y l s X false) (Pi.single l 1) := by
  apply Prod.ext
  · rfl
  funext r
  apply Prod.ext
  · rfl
  by_cases h : r = l
  · subst r
    simp [fixedView,mixedView,upperTranslate,mixedEntry,entryValue]
  simp [fixedView,mixedView,upperTranslate,mixedEntry,h,Pi.single_eq_of_ne]

theorem critical_matching (j : Edge k) (L : Edges) (Y : Table) (v : Secret k)
    (g : (Tr) → Bool) (hc : CriticalGraph k j v g L Y)
    (m : ℕ) (U : Finset (Fin N)) (hv : outerProbe k U v)
    (hu : hiddenSize k + 2*m ≤ U.card) :
    ∃ B ⊆ L, B.card = m + 1 ∧ (∀ l ∈ B, insidePair k U l) ∧
      (∀ l ∈ B, ∀ r ∈ B, l ≠ r → separateEdges k l r) ∧
      ∀ l ∈ B, 2 * edgePrice k ≤ fixedGap k L Y v g l false ∨
        fixedGap k L Y v g l true ≤ -(2 * edgePrice k) := by
  obtain ⟨B,hB,hc',hi,hd⟩ := covered_matching k L v hc.2.1 m U hv hu
  exact ⟨B,hB,hc',hi,hd,fun l hl ↦ fixed_large k L Y v g hc.2.2.2.1 l (hB hl)⟩

attribute [local irreducible] strideHit mixedHit fixedGap

theorem circular_of_fixed_gap (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ j : Edge i, ∃ v : Secret i,
      ∀ (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (L : Finset (Edge i)) (Y : ShortRows i (radixSize i)),
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) →
        L ⊆ freeEdges i j → coversParity i L v →
        1/2 + outerMargin i < mixedHit i L Y v g →
        ∃ l ∈ L, fixedGap i L Y v g l false < 2 * edgePrice i ∧
          -(2 * edgePrice i) < fixedGap i L Y v g l true) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := critical_obstruction hl hn
  obtain ⟨i,⟨j,hj⟩,hi⟩ := (hJ.and_eventually (h J)).exists
  obtain ⟨v,hv⟩ := hi j
  obtain ⟨g,hg,ht,L,Y,hL,hc,hh,hd,_⟩ := hj v
  obtain ⟨l,hl',a,b⟩ := hv g L Y hg ht hL hc hh
  exact (fixed_large i L Y v g hd l hl').elim a.not_ge b.not_ge

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
