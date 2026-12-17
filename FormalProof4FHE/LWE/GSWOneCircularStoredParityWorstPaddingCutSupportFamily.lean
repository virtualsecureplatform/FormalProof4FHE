import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutSupport

/-! # Security from partial agreement on accepting outputs -/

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

variable {l : ℕ}

def supportedSet (a : CutTable k l) := {X | supportedValue k (fragmentSize k) X a true}

theorem support_mass (a : CutTable k l) (hf : soundTest k a.wire (narrowPrecision k)) :
    uniformMass k (supportedSet k a) ≤ 1 - uniformMean k (possibleCut k a) +
      uniformMass k {X | fragment k (narrowPrecision k) (fragmentSize k) X} := by
  unfold uniformMass uniformMean
  conv_rhs => lhs; lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := System k)) (1:ℝ)]
  rw [← Finset.expect_sub_distrib,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro X _
  by_cases hs : X ∈ supportedSet k a
  · rw [ite_eq_left hs]
    cases ha : possibleCut k a X
    · split <;> simp
    have ht := support_fragment k _ X a hf hs ha
    simp [ht]
  rw [ite_eq_right hs]
  cases ha : possibleCut k a X <;> split <;> simp

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem support_bound_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ L R₁ : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) ∧ soundTest i F (narrowPrecision i) ∧
        ∀ a : CutTable i (L.eval i), evaluated i F a (R₁.eval i) →
          uniformMass i (supportedSet i a) ≤ ε i := by
  obtain ⟨J,hJ⟩ := dense_covers_of_failure hl hn
  refine ⟨J,fun L R₁ ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := hJ (runCost L R₁)
  refine ⟨_,negligible_ofReal_add hε collision_small,?_⟩
  apply (hs.and_eventually ((eventually_ge_atTop 1).and fragment_rare)).mono
  rintro i ⟨⟨F,hF,hf,_,hg⟩,hk,hu⟩
  refine ⟨F,hF,hf,?_⟩
  intro a ha
  have hx := support_mass i a (by rw [ha.1]; exact hf)
  refine hx.trans (add_le_add (hg _ (evaluation_cover i F a ha)
    (evaluation_cost i hk L R₁ F a ha)) ?_)
  exact hu.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

theorem circular_of_partial_support (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ L R₁ Q : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ F : System i → Bool,
        Builds (systemWires i) {F} (J.eval i) → soundTest i F (narrowPrecision i) →
        ∃ a : CutTable i (L.eval i), evaluated i F a (R₁.eval i) ∧
          1 ≤ ((Q.eval i : ℕ):ℝ) * uniformMass i (supportedSet i a)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := support_bound_of_failure hl hn
  obtain ⟨L,R₁,Q,hQ⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ L R₁
  obtain ⟨i,⟨F,hF,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hQ.and (eventually_small (scaled Q hε)))).exists
  obtain ⟨a,hc,ha⟩ := ht F hF hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr a hc) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
