import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutParityRate

/-! # A weak approximation of one pinned parity suffices for circular security -/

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

theorem hard_pins_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ P : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (j : Edge i) (G : System i → Bool),
          Builds (systemWires i) {G} (P.eval i) →
          |pinnedRate i hk r j (accepts i g (narrowPrecision i)) G - 1/2| ≤ ε i := by
  obtain ⟨J,δ,hδ,h⟩ := equations_of_failure hl hn
  refine ⟨J,fun P ↦ ?_⟩
  obtain ⟨ε,hε,he⟩ := parity_comparison hl P
  refine ⟨_,negligible_ofReal_add (negligible_ofReal_add hδ hδ) hε,?_⟩
  let Q : Polynomial ℕ := (Polynomial.X+1)^4
  apply ((h (2*Q+size)).and_eventually (separated_eventually (2*Q))).mono
  rintro i ⟨⟨g,hg,_,p,hr⟩,hd⟩
  refine ⟨g,hg,?_⟩
  intro hk r j G hG
  rw [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,size_eq] at hr
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat] at hd
  have hq : Q.eval i = narrowPrecision i := by
    rw [show Q = (Polynomial.X+1)^4 from rfl,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    rfl
  rw [hq] at hr hd
  refine (he i hk r j _ G hG).trans (add_le_add ?_ le_rfl)
  refine (cut_risk_bound i (by omega) g p _ (by omega)).trans ?_
  rw [two_mul]
  exact add_le_add hr hr

theorem circular_of_pinned_parity (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ P Q : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (j : Edge i) (G : System i → Bool),
          Builds (systemWires i) {G} (P.eval i) ∧
          1 ≤ ((Q.eval i : ℕ):ℝ) * |pinnedRate i hk r j (accepts i g (narrowPrecision i)) G - 1/2|) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := hard_pins_of_failure hl hn
  obtain ⟨P,Q,hQ⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ P
  obtain ⟨i,⟨g,hg,hr⟩,ht,he⟩ := (hs.and_eventually
    (hQ.and (eventually_small (scaled Q hε)))).exists
  obtain ⟨hk,r,j,G,hG,ha⟩ := ht g hg
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r j G hG) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
