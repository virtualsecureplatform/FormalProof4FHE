import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterCopy

/-! # A necessary loss on every admissible block of resampled products -/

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


def copySensitive (j : Edge k) (v : Secret k) (g : (Tr) → Bool) (n : ℕ) :=
  ∀ U : Finset (Fin N), U.card = n → outerProbe k U v →
    outerMargin k < strideHit k j (bitWeights k v) g (coarseUnit k) (rootRadius k) -
      copyHit k j U v g (coarseUnit k) (rootRadius k)

attribute [local irreducible] strideHit copyHit strideSuccess

theorem copy_obstruction_of_bound {dim : ℕ → ℕ} (hfull : Hard dimension)
    (hl : OuterBound dim) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ j : Edge i, ∀ v : Secret i,
      ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) ∧
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) ∧
        copySensitive i j v g (dim i) := by
  obtain ⟨J,hJ⟩ := stride_obstruction hfull hn
  obtain ⟨ε,hε,he⟩ := copy_secure_of_bound hl (strideBudget J)
  refine ⟨strideBudget J, (hJ.and_eventually
    (he.and ((outer_small hε).and (eventually_ge_atTop 1)))).mono ?_⟩
  rintro i ⟨⟨j,f,hf,r,_,hr⟩,hi',hm,hk⟩
  refine ⟨j,fun v ↦ ?_⟩
  have hex : ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i))
        {g} ((strideBudget J).eval i) ∧
      strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) := by
    by_contra! h
    exact (hr (bitWeights i v)).not_ge (stride_upper i hk j _ J f hf _ _ r _ h)
  obtain ⟨g,hg,ht⟩ := hex
  refine ⟨g,hg,ht,?_⟩
  intro U hu hv
  have hh := hi' j U v g hu hv hg
  have hd : strideThreshold i = 1/2 + 2*outerMargin i := by
    unfold strideThreshold outerMargin
    ring
  linarith only [hd,hm,hh,ht]

theorem copy_obstruction {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ j : Edge i, ∀ v : Secret i,
      ∃ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) ∧
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) ∧
        copySensitive i j v g (dim i) :=
  copy_obstruction_of_bound (Tangent.Clique.Direct.MaskCell.Block.Dimension.raise_dimension hfit hl)
    (outer_bound hl) hn

theorem circular_of_copy_stability {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim)
    (h : ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ j : Edge i, ∃ v : Secret i,
      ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        strideThreshold i < strideHit i j (bitWeights i v) g (coarseUnit i) (rootRadius i) →
        ¬copySensitive i j v g (dim i)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := copy_obstruction hfit hl hn
  obtain ⟨i,⟨j,hj⟩,hi'⟩ := (hJ.and_eventually (h J)).exists
  obtain ⟨v,hv⟩ := hi' j
  obtain ⟨g,hg,ht,hs⟩ := hj v
  exact hv g hg ht hs

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
