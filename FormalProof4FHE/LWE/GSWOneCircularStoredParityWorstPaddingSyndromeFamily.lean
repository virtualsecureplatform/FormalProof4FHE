import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingSyndromeRate

/-! # Uniform modular preimage recovery as a consequence of circular failure -/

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

attribute [local irreducible] inversion

theorem inversion_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop, ∃ g : System i → Secret i,
      (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) ∧
      1 < 2 * ((Fintype.card (Edge i):ℝ)+1) * inversion i g (Q.eval i) := by
  obtain ⟨J,ε,hε,h⟩ := equations_of_failure hl hn
  have ht := eventually_small (scaled (2 : Polynomial ℕ) hε)
  refine ⟨J,fun Q ↦ ?_⟩
  apply ((h Q).and_eventually (ht.and (eventually_ge_atTop 1))).mono
  rintro i ⟨⟨g,hg,hr,_⟩,he,hk⟩
  refine ⟨g,hg,?_⟩
  norm_num at he
  rw [mul_assoc]
  linarith [inversion_lower i hk g (Q.eval i)]

theorem circular_of_inversion (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ Q : Polynomial ℕ, ∀ᶠ i in atTop, ∀ g : System i → Secret i,
      (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) →
      2 * ((Fintype.card (Edge i):ℝ)+1) * inversion i g (Q.eval i) ≤ 1) : Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := inversion_of_failure hl hn
  obtain ⟨Q,hQ⟩ := h J
  obtain ⟨i,⟨g,hg,hw⟩,hs⟩ := ((hJ Q).and_eventually hQ).exists
  exact hw.not_ge (hs g hg)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
