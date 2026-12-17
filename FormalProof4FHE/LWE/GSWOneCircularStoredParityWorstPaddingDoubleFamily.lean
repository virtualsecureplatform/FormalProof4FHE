import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingDoubleUniform

/-! # Simultaneous recovery from the product equations alone -/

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

theorem equations_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ Q : Polynomial ℕ, ∃ᶠ i in atTop, ∃ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) ∧
        equationRisk i g (Q.eval i) ≤ ε i ∧
        ∃ p : Picks i, systemRisk i g p (Q.eval i) ≤ ε i := by
  obtain ⟨J,ε,hε,h⟩ := short_of_failure hl hn
  refine ⟨systemCost+J,ε,hε,fun Q ↦ ?_⟩
  apply ((h (Q+size+1)).and_eventually (eventually_ge_atTop 1)).mono
  rintro i ⟨⟨g,hg,hr⟩,hi'⟩
  obtain ⟨p⟩ := picks_exist i hi'
  rw [Polynomial.eval_add,Polynomial.eval_add,Polynomial.eval_one,size_eq] at hr
  have hs := (system_bound i g p (Q.eval i)).trans hr
  refine ⟨g ∘ fromSystem i p,fun o ↦ ?_,(equation_bound i _ p _).trans hs,p,hs⟩
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using!
    (system_size i hi' p).series ((hg o).subst (fromSystem i p))

theorem circular_of_equations (hl : Hard dimension)
    (hh : ∀ J : Polynomial ℕ, ∃ Q : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) →
        (1/2:ℝ) ≤ equationRisk i g (Q.eval i)) : Circular := by
  by_contra hn
  obtain ⟨J,ε,hε,h⟩ := equations_of_failure hl hn
  obtain ⟨Q,hQ⟩ := hh J
  have ht := Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.eventually_small
    (Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle.scaled
      (2 : Polynomial ℕ) hε)
  obtain ⟨i,⟨g,hg,hr,_⟩,hq,he⟩ := ((h Q).and_eventually (hQ.and ht)).exists
  have := hq g hg
  norm_num at he
  linarith

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
