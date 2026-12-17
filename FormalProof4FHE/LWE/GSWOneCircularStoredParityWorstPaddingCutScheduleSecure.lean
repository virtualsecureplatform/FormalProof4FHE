import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScheduleGates

/-! # Uniform security for reversible transformations of selected rows -/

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

theorem uniform_change (F : System k → Bool) (G : System k → System k)
    (hg : Function.Injective G) :
    uniformMean k (F ∘ G) = uniformMean k F :=
  Fintype.expect_equiv (Equiv.ofBijective G ⟨hg,Finite.surjective_of_injective hg⟩)
    _ _ (fun _ ↦ rfl)

theorem transformed_secure (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (G : System i → System i) (F : System i → Bool),
        Function.Injective G →
        Builds (systemWires i) (pull G (systemWires i)) (P.eval i) →
        Builds (systemWires i) {F} (J.eval i) →
        |nativeMean i hk r (F ∘ G) - uniformMean i F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := independent_cut_secure hl (P+J)
  refine ⟨ε,hε,?_⟩
  intro i hk r G F hg hc hf
  rw [← uniform_change i F G hg,native_uniform_gap]
  apply h
  rw [Polynomial.eval_add]
  simpa only [pull,Set.image_singleton] using! hc.series (hf.subst G)

theorem schedule_secure (hl : Hard dimension) (P J : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ i (hk : 3 ≤ i) (r : Slots i) (L : Schedule i) (F : System i → Bool),
        ordered i L → scheduleReady i L (P.eval i) →
        Builds (systemWires i) {F} (J.eval i) →
        |nativeMean i hk r (F ∘ shiftRows i L) - uniformMean i F| ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := transformed_secure hl (scheduleCost P) J
  exact ⟨ε,hε,fun i hk r L F ho hg hf ↦
    h i hk r _ F (shift_injective i (by omega) L ho) (schedule_gates i (by omega) L P hg) hf⟩

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
