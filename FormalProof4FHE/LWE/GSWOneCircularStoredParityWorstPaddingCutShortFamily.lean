import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutShortGates

/-! # Recovery from shorter words at an explicit power of two -/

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

theorem quotient_decoder (hk : 1 ≤ k) (l t u b r : ℕ) (hl : q = 2^l) (ht : 0 < t)
    (hq : t*q = D*D) (hu : t*u = D) (hr : t*(b+N) ≤ r) (J : Polynomial ℕ) (ε : ℝ)
    (h : simultaneousEquations k (J.eval k) r ε) :
    ∃ g : ShortRows k q → Secret k,
      (∀ o, Builds (quotientWires k q l) {fun X ↦ g X o} ((dilationCost+J).eval k)) ∧
      quotientRisk k g u b ≤ ε := by
  obtain ⟨f,hf,hb,_⟩ := h
  obtain ⟨C,hc⟩ := rescale_risk k hk t u b r ht hu hr f
  refine ⟨f ∘ rescaleRows k t C ∘ extendRows k,fun o ↦ ?_,
    (short_risk k t u b hq C f).trans (hc.trans hb)⟩
  have he := extend_gates k l hl ((Nat.le_mul_of_pos_left q ht).trans hq.le)
  have hg := (rescale_gates k hk t C).series ((hf o).subst (rescaleRows k t C))
  simpa only [pull,Set.image_singleton,Polynomial.eval_add,zero_add,Function.comp_def]
    using! he.series (hg.subst (extendRows k (q := q)))

def quotientWidth (i : ℕ) := 3*i + 4 + 2*Nat.sqrt i
abbrev quotientMod (i : ℕ) : ℕ := 2^(quotientWidth i)

theorem quotient_factor (hk : 4 ≤ k) : rootFactor k * quotientMod k = D*D := by
  have he : quotientMod k = rootCoefficient k * D := by
    unfold quotientMod quotientWidth rootCoefficient
    rw [show D = 2^(2*(k+1)) by
      unfold Disclosure.Selective.Counts.radixSize
      rw [Disclosure.Selective.Counts.high_width k (by omega)]
      rfl,← pow_add]
    congr 1
    omega
  rw [he,← mul_assoc,root_product k hk]

theorem quotient_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ g : ShortRows i (quotientMod i) → Secret i,
        (∀ o, Builds (quotientWires i (quotientMod i) (quotientWidth i))
          {fun X ↦ g X o} (J.eval i)) ∧
        quotientRisk i g (rootCoefficient i) (rootRadius i) ≤ ε i := by
  obtain ⟨J,P,ε,hε,h⟩ := exponential_of_failure hl hn
  refine ⟨dilationCost+J,ε,hε,?_⟩
  apply (h.and_eventually ((root_room P).and (eventually_ge_atTop 4))).mono
  rintro i ⟨hi',hr,hk⟩
  exact quotient_decoder i (by omega) _ _ _ _ _ rfl (by unfold rootFactor; positivity)
    (quotient_factor i hk) (root_product i hk) hr J _ hi'

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
