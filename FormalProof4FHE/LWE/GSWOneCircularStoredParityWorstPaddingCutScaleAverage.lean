import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScaleRoot

/-! # A fixed weighted-equation lower bound sufficient for fresh circular security -/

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

theorem root_decoder_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) ∧
        weightRisk i g (rootCoefficient i) (rootRadius i) ≤ ε i := by
  obtain ⟨J,P,ε,hε,h⟩ := exponential_of_failure hl hn
  refine ⟨dilationCost+J,ε,hε,?_⟩
  apply (h.and_eventually ((root_room P).and (eventually_ge_atTop 4))).mono
  rintro i ⟨hi',hr,hk⟩
  exact rescale_decoder i (by omega) _ _ _ _ (by unfold rootFactor; positivity)
    (root_product i hk) hr J _ hi'

noncomputable def rootLoss (g : System k → Secret k) :=
  expectation ($ᵗ Secret k) (fun s ↦ 𝔼 A, expectation (boxLaw k (rootRadius k)) (fun x ↦
    flag (g (amplitudeRows k Finset.univ A s (unpackBox k x) (rootCoefficient k)) ≠ s)))

theorem root_loss_bound (g : System k → Secret k) :
    rootLoss k g ≤ weightRisk k g (rootCoefficient k) (rootRadius k) := by
  unfold rootLoss
  rw [← expectation_const ($ᵗ Secret k) (weightRisk k g (rootCoefficient k) (rootRadius k))]
  apply Span.mono_E
  intro s
  apply Finset.expect_le_expect
  intro A _
  let P := decodesWeight k g (rootCoefficient k) (rootRadius k) A
  refine le_trans ?_ (expectation_const (boxLaw k (rootRadius k)) (if P then (0:ℝ) else 1)).le
  unfold expectation
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support (boxLaw k (rootRadius k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    by_cases h : P
    · have he := h s _ (unpack_in_box k _ _ hx)
      simp [flag,h,he]
    simp [flag,h]
    split <;> norm_num
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem circular_of_root_loss (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) →
        1 ≤ ((R.eval i : ℕ):ℝ) * rootLoss i g) :
    Circular := by
  by_contra hn
  obtain ⟨J,ε,hε,hs⟩ := root_decoder_of_failure hl hn
  obtain ⟨R,hR⟩ := h J
  obtain ⟨i,⟨g,hg,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  exact he.not_ge ((ht g hg).trans (mul_le_mul_of_nonneg_left
    ((root_loss_bound i g).trans hr) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
