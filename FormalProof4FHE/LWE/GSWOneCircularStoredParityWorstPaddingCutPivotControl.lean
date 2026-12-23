import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotPrefix

/-! # Native binary LWE controls all prefixes with a large independent set -/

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


theorem prefix_bound (hl : Hard dimension) (J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (l : Edge i) (σ : Edge i ≃ Fin (Fintype.card (Edge i)))
        (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool)
        (U : Finset (Fin (dimension i))) (r : ℕ),
        Amplify.dim i ≤ U.card → avoidsInside i U (keep i l σ r) →
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        |visible i l σ g (coarseUnit i) (rootRadius i) r| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := graph_bound hl J
  refine ⟨_,negligible_ofReal_add hε hε,h.mono ?_⟩
  intro i hi' l σ g U r hu ha hg
  rw [prefix_mean]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty ?_)
  intro z _
  have hb := hi' U _ g hu ha hg
  exact (abs_sub_le _ (density g) _).trans (add_le_add (hb _) (by rw [abs_sub_comm]; exact hb _))

theorem earlier (U : Finset (Fin N)) {r m : ℕ} (hr : r ≤ m)
    (h : avoidsInside k U (keep k j π m)) : avoidsInside k U (keep k j π r) := by
  intro l hl
  simp only [keep,decide_eq_true_eq] at hl
  exact h l (decide_eq_true ⟨hl.1.trans_le hr,hl.2⟩)

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
