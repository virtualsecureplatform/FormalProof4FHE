import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingProbeRate

/-! # Consequences for predicting responses from the ordinary batch -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey Prediction BoundedMoment GSWSampling GSWStoredSecurityView GSWMixedStoredView
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Correction.Affine (Secret Body)
open Correction.Affine.Digits.Feedback
open Correction.Affine.Digits.Feedback.Eliminate
open Tangent.Clique.Direct.Flip.Original (size size_eq)

variable (k : ℕ)
local notation "N" => dimension k
local notation "M" => count k
local notation "R" => ZMod (modulus k)
local notation "W" => width k
local notation "S" => StoredParity.Circuit.wires k
local notation "V" => View k
local notation "save" => storeTranscript (native k) (n := N) (p := publicSamples k)
local notation "raw" => batch (modulus k) N M W

open Filter
variable (f : Guess k)

local notation "Y" => Body k
local notation "signal" => StoredParity.signal (native k) (publicSamples k)

local notation "r₀" => publicSamples k
local notation "vec" => Recycle.Vec (modulus k) N
local notation "src" => Recycle.Table vec r₀
variable {m : ℕ}

open Disclosure.Selective.Counts (radixSize upWord up_product upMask reducedSignal up_norm
  radix_factor downWord down_up_low digitWeight digit_small up_gates)
open TFHE.NoiseBounds
local notation "D" => radixSize k
local notation "Z" => ZMod (radixSize k)
local notation "B" => GSWOneCircular.weight k
local notation "w" => (width k - cutoff k)
local notation "lo" => Fin (GSWOneCircular.weight k)
local notation "low" => Fin (publicSamples k) → Fin (dimension k) → Fin (GSWOneCircular.weight k)
local notation "hi" => Recycle.Table (Recycle.Vec (radixSize k) (dimension k)) (publicSamples k)
local notation "pub" => BatchTranscript Z N r₀
local notation "auxB" => BatchTranscript Z N M


local notation "T" => ZMod (radixSize k * radixSize k)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "coef" => digitWeight k ∘ GSWMixedStoredView.weight (native k) N r₀
local notation "kind" => shape (native k) N r₀

local notation "Square" => Matrix (Fin N) (Fin N) T
local notation "VectorT" => Fin N → T
local notation "NoiseT" => Edge k → T

local notation "MatE" => Matrix (Edge k) (Edge k) T
local notation "MatA" => Matrix (Edge k) (Fin N) T
local notation "E₀" => Fintype.card (Edge k)

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem hard_responses (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ P : Polynomial ℕ, ∃ δ : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∃ᶠ i in atTop, ∃ (h₃ : 3 ≤ i) (G : System i → Bool) (p : Picks i),
        Builds (systemWires i) {G} (J.eval i) ∧
        recognitionRisk i G p (narrowPrecision i) ≤ δ i ∧
        ∀ (r : Slots i) (t : Edge i) (H : Batch i → Secret i), efficient i H (P.eval i) →
          predicted i h₃ r G t H ≤ δ i := by
  obtain ⟨J,ε,hε,h⟩ := recognition_of_failure hl hn
  refine ⟨J,fun P ↦ ?_⟩
  choose G hg hm using fun i ↦ best_ordinary i (P.eval i)
  refine ⟨fun i ↦ ordinary i (G i) + ε i,
    negligible_ofReal_add (ordinary_secure hl P G hg) hε,?_⟩
  apply ((h ((Polynomial.X + 1)^4)).and_eventually (eventually_ge_atTop 3)).mono
  rintro i ⟨⟨g,p,hs,hr⟩,hi'⟩
  rw [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one] at hr
  change recognitionRisk i g p (narrowPrecision i) ≤ ε i at hr
  have hp : 0 ≤ ordinary i (G i) := by
    unfold ordinary Plain.score expectation
    exact Finset.sum_nonneg fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨hi',g,p,hs,hr.trans (le_add_of_nonneg_left hp),fun r t H hH ↦ ?_⟩
  exact (prediction_bound i hi' r g t H p _ le_rfl).trans (add_le_add (hm i H hH) hr)

theorem rare_agreement (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (δ : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (δ i)) ∧
      ∃ᶠ i in atTop, ∃ (h₃ : 3 ≤ i) (G : System i → Bool) (p : Picks i),
        Builds (systemWires i) {G} (J.eval i) ∧
        recognitionRisk i G p (narrowPrecision i) ≤ δ i ∧
        ∀ (r : Slots i) (t : Edge i), queryAgreement i h₃ r G t ≤ δ i := by
  obtain ⟨J,h⟩ := hard_responses hl hn
  obtain ⟨δ,hδ,hs⟩ := h (probeCost J)
  refine ⟨J,δ,hδ,hs.mono ?_⟩
  rintro i ⟨h₃,G,p,hG,hr,ht⟩
  exact ⟨h₃,G,p,hG,hr,fun r t ↦ ht r t (readBits i G t ∘ unlabelled i h₃ r) (read_gates i h₃ r t G J hG)⟩

theorem circular_of_prediction (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ P L : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ (h₃ : 3 ≤ i) (G : System i → Bool) (p : Picks i),
        Builds (systemWires i) {G} (J.eval i) →
        ((L.eval i : ℕ) : ℝ) * recognitionRisk i G p (narrowPrecision i) < 1 →
        ∃ (r : Slots i) (t : Edge i) (H : Batch i → Secret i), efficient i H (P.eval i) ∧
          1 ≤ ((L.eval i : ℕ) : ℝ) * predicted i h₃ r G t H) : Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := hard_responses hl hn
  obtain ⟨P,L,hs⟩ := h J
  obtain ⟨δ,hδ,ht⟩ := hJ P
  obtain ⟨i,⟨h₃,G,p,hG,hr,hu⟩,hv,he⟩ :=
    (ht.and_eventually (hs.and (eventually_small (scaled L hδ)))).exists
  obtain ⟨r,t,H,hH,ha⟩ := hv h₃ G p hG
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)) he)
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hu r t H hH) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
