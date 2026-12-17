import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutAmplifySize

/-! # Uniform bounds for all offsets on graphs with a large independent set -/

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


local notation "Tape" => Edge k → Z
variable (f : ShortRows k u × ShortRows k (radixSize k) → Bool) (d b : ℕ)

theorem graph_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (U : Finset (Fin (dimension i))) (L : Edge i → Bool)
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
        Amplify.dim i ≤ U.card → avoidsInside i U L →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        ∀ z : Edge i → ZMod (radixSize i),
          |accept i g (coarseUnit i) (rootRadius i) L z - density g| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := outer_coarse_upper_of_bound (Amplify.amplified hl) 0 (J+1)
  refine ⟨ε,hε,h.mono ?_⟩
  intro i hi' U L g hu ha hg z
  obtain ⟨S,hs,hc⟩ := Finset.exists_subset_card_eq hu
  have ht : avoidsInside i S L := by
    intro l he
    exact (ha l he).imp (fun hn hm ↦ hn (hs hm)) (fun hn hm ↦ hn (hs hm))
  have hb (G : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
      (hh : Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {G} ((J+1).eval i)) :
      accept i G (coarseUnit i) (rootRadius i) L z ≤ density G + ε i := by
    rw [accept_eq i G _ _ S L ht]
    simpa only [outerDensity,Finset.expect_const Finset.univ_nonempty] using
      hi' S (fun t _ ↦ translated i S L z t) (fun _ ↦ G) hc
        (by rw [Polynomial.eval_zero]; exact fun _ ↦ flat_plan i _ _ _) (fun _ ↦ hh)
  have hp := hb g (hg.budget (by rw [Polynomial.eval_add]; exact Nat.le_add_right _ _))
  have hn := hb (fun X ↦ !(g X)) (by
    rw [Polynomial.eval_add,Polynomial.eval_one]
    exact combine hg (Builds.constant _ false) (fun x _ ↦ !x))
  rw [abs_le]
  constructor
  · linarith only [hn,accept_not i g (coarseUnit i) (rootRadius i) L z,density_not g]
  linarith only [hp]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
