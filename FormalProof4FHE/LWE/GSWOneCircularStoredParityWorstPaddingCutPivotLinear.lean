import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPivotScale

/-! # A linear bound on the number of remaining public comparisons -/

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


def LinearControl : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ (l : Edge i)
    (g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool),
    Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
    ∃ (U : Finset (Fin (dimension i))) (σ : Edge i ≃ Fin (Fintype.card (Edge i))),
      U.card = Amplify.dim i ∧ LastBlock i σ U ∧
      ∀ r : Fin (Fintype.card (Edge i)), insidePair i U (σ.symm r) →
        score i l σ g (coarseUnit i) (rootRadius i) r ≤
          stepTolerance i / (8 * ((2*9^5 : ℕ) * (dimension i : ℝ)))

theorem linear_positions (hk : 9 ≤ k) (U : Finset (Fin N)) (hu : U.card = Amplify.dim k) :
    (internalEdges k U).card ≤ 2*9^5*N :=
  (few k U).trans (by rw [hu]; exact Amplify.linear k hk)

theorem circular_of_linear (hl : Hard dimension) (hs : LinearControl) : Circular := by
  apply circular_of_tail hl
  intro J
  filter_upwards [hs J,eventually_ge_atTop 9] with i hi' hk
  intro l g hg
  obtain ⟨U,σ,hu,ho,hh⟩ := hi' l g hg
  refine ⟨U,σ,hu.ge,ho,(tail_bound i l σ g _ _ U ho _ hh).trans ?_⟩
  have hp : 0 < dimension i := by rw [dim_formula]; positivity
  have hm : ((internalEdges i U).card : ℝ) ≤ ((2*9^5:ℕ):ℝ) * dimension i := by
    exact_mod_cast linear_positions i hk U hu
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hm
    (show 0 ≤ stepTolerance i by unfold stepTolerance; positivity)]

end Pivot

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
