import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPenaltyCorner

/-! # A necessary condition with one context for every retained pair -/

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

def CriticalGraph (j : Edge k) (v : Secret k) (g : (Tr) → Bool) (L : Edges) (Y : Table) :=
  L ⊆ freeEdges k j ∧ coversParity k L v ∧ 1/2 + outerMargin k < mixedHit k L Y v g ∧
    charges k L Y v g ∧ ∀ l ∈ L, ∀ a b : Bool,
      edgePrice k ≤ mixedHit k L Y v g - cornerHit k L Y v g l a b

attribute [local irreducible] strideHit mixedHit

theorem critical_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ j : Edge i, ∀ v : Secret i,
      ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) ∧
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) ∧
        ∃ L Y, CriticalGraph i j v g L Y := by
  obtain ⟨J,hJ⟩ := copy_obstruction_of_bound hl (sub_outer hl) hn
  refine ⟨J,(hJ.and_eventually (mixed_bound hl J)).mono ?_⟩
  rintro i ⟨⟨j,hj⟩,hi⟩
  refine ⟨j,fun v ↦ ?_⟩
  obtain ⟨g,hg,ht,_⟩ := hj v
  obtain ⟨L,Y,hL,hh,hc⟩ := select_graph i j v g ht
  exact ⟨g,hg,ht,L,Y,hL,covers_of_high i hi L Y v g hg hh,hh,hc,corner_drop i L Y v g hc⟩

theorem circular_of_one_corner (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ j : Edge i, ∃ v : Secret i,
      ∀ (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (L : Finset (Edge i)) (Y : ShortRows i (radixSize i)),
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) →
        L ⊆ freeEdges i j → coversParity i L v →
        1/2 + outerMargin i < mixedHit i L Y v g →
        ∃ l ∈ L, ∃ a b : Bool,
          mixedHit i L Y v g - cornerHit i L Y v g l a b < edgePrice i) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := critical_obstruction hl hn
  obtain ⟨i,⟨j,hj⟩,hi⟩ := (hJ.and_eventually (h J)).exists
  obtain ⟨v,hv⟩ := hi j
  obtain ⟨g,hg,ht,L,Y,hL,hc,hh,_,hd⟩ := hj v
  obtain ⟨l,hl',a,b,ha⟩ := hv g L Y hg ht hL hc hh
  exact ha.not_ge (hd l hl' a b)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
