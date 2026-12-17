import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutTableCheck

/-! # Failure would force spurious acceptance on almost every uniform input -/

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

theorem table_error_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ L R₁ : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) ∧ soundTest i F (narrowPrecision i) ∧
        ∀ Ω : Set (System i), checkedRun i Ω F (L.eval i) (R₁.eval i) →
          uniformMass i Ω ≤ ε i := by
  obtain ⟨J,hJ⟩ := dense_covers_of_failure hl hn
  refine ⟨J,fun L R₁ ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := hJ (runCost L R₁)
  refine ⟨_,negligible_ofReal_add hε collision_small,?_⟩
  apply (hs.and_eventually (eventually_ge_atTop 1)).mono
  rintro i ⟨⟨F,hF,hf,hu,hg⟩,hk⟩
  refine ⟨F,hF,hf,?_⟩
  intro Ω h
  obtain ⟨a,ha,hx⟩ := check_rejection i Ω F h
  refine hx.trans (add_le_add (hg _ (evaluation_cover i F a ha)
    (evaluation_cost i hk L R₁ F a ha)) ?_)
  exact hu.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem circular_of_checked_tables (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ L R₁ Q : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) → soundTest i F (narrowPrecision i) →
        ∃ Ω : Set (System i), checkedRun i Ω F (L.eval i) (R₁.eval i) ∧
          1 ≤ ((Q.eval i : ℕ):ℝ) * uniformMass i Ω) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := table_error_of_failure hl hn
  obtain ⟨L,R₁,Q,hQ⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ L R₁
  obtain ⟨i,⟨F,hF,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hQ.and (eventually_small (scaled Q hε)))).exists
  obtain ⟨Ω,hc,ha⟩ := ht F hF hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr Ω hc) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
