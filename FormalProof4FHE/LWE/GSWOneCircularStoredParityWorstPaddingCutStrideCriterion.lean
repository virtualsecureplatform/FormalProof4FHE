import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideGates

/-! # One hard parity suffices for unrestricted fresh circular security -/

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


noncomputable def strideThreshold (i : ℕ) : ℝ :=
  1/2 + stepTolerance i / (8 * upperLength i)

def OneParityHard : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ j : Edge i,
    ∃ w : Fin (dimension i) → ℕ,
      ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        strideHit i j w g (coarseUnit i) (rootRadius i) ≤ strideThreshold i

attribute [local irreducible] trimGap strideSuccess strideComponent strideHit

theorem stride_all (hk : 1 ≤ k) (j : Edge k) (f : (PairRows) → Bool) (d b : ℕ)
    (hg : stepTolerance k / 4 < trimGap k (pairEnds k j) j f d b) :
    ∃ r < upperLength k, ∀ w : Fin N → ℕ,
      strideThreshold k < strideSuccess k j w f d b r := by
  obtain ⟨r,hr,hh⟩ := strideComponent_large k hk j f d b hg
  refine ⟨r,hr,fun w ↦ ?_⟩
  rw [strideThreshold,stride_success_eq,add_lt_add_iff_left]
  have hp : 0 < upperLength k := by unfold upperLength; positivity
  rw [div_lt_iff₀ (by positivity)]
  linarith only [hh]

theorem pair_stable_of_one_parity (h : OneParityHard) : PairStable := by
  intro J
  filter_upwards [h (strideBudget J),eventually_ge_atTop 1] with i hi' hk
  intro j f hf
  obtain ⟨w,hw⟩ := hi' j
  by_contra! hn
  obtain ⟨r,_,hr⟩ := stride_all i hk j f _ _ hn
  exact (hr w).not_ge (stride_upper i hk j w J f hf _ _ r _ hw)

theorem circular_of_one_parity (hl : Hard dimension) (h : OneParityHard) : Circular :=
  circular_of_pair_stable hl (pair_stable_of_one_parity h)

theorem stride_obstruction (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∃ᶠ i in atTop, ∃ (j : Edge i)
      (f : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
      Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {f} (J.eval i) ∧
      ∃ r < upperLength i, ∀ w : Fin (dimension i) → ℕ,
        strideThreshold i < strideSuccess i j w f (coarseUnit i) (rootRadius i) r := by
  obtain ⟨J,hJ⟩ := pair_obstruction hl hn
  refine ⟨J,(hJ.and_eventually (eventually_ge_atTop 1)).mono ?_⟩
  rintro i ⟨⟨j,f,hf,hh⟩,hk⟩
  exact ⟨j,f,hf,stride_all i hk j f _ _ hh⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
