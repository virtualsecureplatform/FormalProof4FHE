import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCompleteTransfer

/-! # Simultaneous recovery at the reduced modulus -/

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


local notation "High" => ShortMasks k D
local notation "Rows" => ShortRows k D
local notation "Vec" => Fin m → Z

namespace Blur

theorem complete_decoder (hk : 1 ≤ k) (l t u b r : ℕ) (hl : q = 2^l) (ht : 0 < t)
    (hq : t*q = D*D) (hu : t*u = D) (hr : t*(b+N) ≤ r) (J : Polynomial ℕ) (ε : ℝ)
    (hd : u ∣ q) (h : simultaneousEquations k (J.eval k) r ε) :
    ∃ g : ShortRows k q → Secret k,
      (∀ o, Builds (quotientWires k q l) {fun X ↦ g X o} ((dilationCost+J).eval k)) ∧
      ∃ p, completeRisk k g p hd b ≤ ε := by
  obtain ⟨f,hf,_,p,hb⟩ := h
  obtain ⟨C,hc⟩ := complete_transfer k hk t b r ht hu hq hd hr f p
  refine ⟨f ∘ rescaleRows k t C ∘ extendRows k,fun o ↦ ?_,
    p,hc.trans hb⟩
  have he := extend_gates k l hl ((Nat.le_mul_of_pos_left q ht).trans hq.le)
  have hg := (rescale_gates k hk t C).series ((hf o).subst (rescaleRows k t C))
  simpa only [pull,Set.image_singleton,Polynomial.eval_add,zero_add,Function.comp_def]
    using! he.series (hg.subst (extendRows k (q := q)))


theorem split_modulus (hk : 1 ≤ k) : quotientMod k = carryMod k * D := by
  have hr : D = 2^(upperLength k) := by
    unfold Disclosure.Selective.Counts.radixSize
    rw [Disclosure.Selective.Counts.high_width k hk]
    rfl
  unfold quotientMod carryMod
  rw [hr,← pow_add]
  unfold quotientWidth lowLength upperLength
  congr 1
  omega

theorem complete_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ g : ShortRows i (quotientMod i) → Secret i,
        (∀ o, Builds (quotientWires i (quotientMod i) (quotientWidth i))
          {fun X ↦ g X o} (J.eval i)) ∧
        ∃ (p : Picks i) (hd : carryMod i ∣ quotientMod i), completeRisk i g p hd (rootRadius i) ≤ ε i := by
  obtain ⟨J,P,ε,hε,h⟩ := exponential_of_failure hl hn
  refine ⟨dilationCost+J,ε,hε,?_⟩
  apply (h.and_eventually ((root_room P).and (eventually_ge_atTop 4))).mono
  rintro i ⟨hi',hr,hk⟩
  have hd : carryMod i ∣ quotientMod i := ⟨_,split_modulus i (by omega)⟩
  obtain ⟨g,hg,p,hp⟩ := complete_decoder i (by omega) _ _ _ _ _ rfl (by unfold rootFactor; positivity)
    (quotient_factor i hk) (root_product i hk) hr J _ hd hi'
  exact ⟨g,hg,p,hd,hp⟩

end Blur

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
