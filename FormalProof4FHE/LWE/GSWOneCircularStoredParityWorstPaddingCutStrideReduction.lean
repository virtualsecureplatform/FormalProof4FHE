import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutStrideBound

/-! # Reduction to random parity after erasing the high part of a row -/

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


private theorem stride_jensen {α : Type} [Fintype α] [Nonempty α] (g : α → ℝ) :
    (𝔼 x, g x)^2 ≤ 𝔼 x, (g x)^2 := by
  simpa using Finset.expect_mul_sq_le_sq_mul_sq Finset.univ (fun _ : α ↦ (1:ℝ)) g

theorem stride_energy_lower (j : Edge k) (f : (PairRows) → Bool) (d b r : ℕ) :
    strideComponent k j f d b r ^ 2 ≤ strideEnergy k j f d b r := by
  rw [← stride_coeff_mean,stride_energy_eq]
  unfold withTrim
  refine (stride_jensen _).trans (Finset.expect_le_expect fun A _ ↦ ?_)
  refine (stride_jensen _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  exact stride_jensen _

noncomputable def prefixThreshold (i : ℕ) : ℝ :=
  1/2 + (stepTolerance i / (2 * upperLength i))^2 / 8

attribute [local irreducible] trimGap strideComponent erasedHit prefixHit

theorem erased_large (hk : 1 ≤ k) (j : Edge k) (f : (PairRows) → Bool) (d b : ℕ)
    (hg : stepTolerance k / 4 < trimGap k (pairEnds k j) j f d b) :
    ∃ r < upperLength k, prefixThreshold k < erasedHit k j f d b r := by
  obtain ⟨r,hr,hh⟩ := strideComponent_large k hk j f d b hg
  refine ⟨r,hr,?_⟩
  rw [prefixThreshold,erased_hit_eq,add_lt_add_iff_left]
  have hp : 0 < upperLength k := by omega
  have ht : stepTolerance k / (2 * upperLength k) < strideComponent k j f d b r := by
    rw [div_lt_iff₀ (by positivity)]
    linarith only [hh]
  exact div_lt_div_of_pos_right ((pow_lt_pow_left₀ ht
    (by unfold stepTolerance; positivity) (by decide : 2 ≠ 0)).trans_le
      (stride_energy_lower k j f d b r)) (by norm_num)

def PrefixParityHard : Prop :=
  ∀ J : Polynomial ℕ, ∀ᶠ i in atTop, ∀ (j : Edge i) (r : ℕ), r < upperLength i →
    ∃ P : Secret i → Secret i → ℝ, (𝔼 v, 𝔼 w, P v w) ≤ prefixThreshold i ∧
      ∀ v w, ∀ g : ShortRows i (carryMod i) × ShortRows i (radixSize i) → Bool,
        Builds (carryWires i (carryMod i) (lowLength i) (upperLength i)) {g} (J.eval i) →
        prefixHit i j (coarseUnit i) (rootRadius i) r v w g ≤ P v w

theorem pair_stable_of_prefix (h : PrefixParityHard) : PairStable := by
  intro J
  filter_upwards [h (agreementBudget J),eventually_ge_atTop 1] with i hi' hk
  intro j f hf
  by_contra! hn
  obtain ⟨r,hr,hh⟩ := erased_large i hk j f _ _ hn
  obtain ⟨P,hP,hg⟩ := hi' j r hr
  exact hh.not_ge ((prefix_upper i hk j f J hf _ _ r P hg).trans hP)

theorem circular_of_prefix_parity (hl : Hard dimension) (h : PrefixParityHard) : Circular :=
  circular_of_pair_stable hl (pair_stable_of_prefix h)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
