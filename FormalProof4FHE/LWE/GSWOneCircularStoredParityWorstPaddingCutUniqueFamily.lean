import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutUnique

/-! # A native zero-versus-one test suffices for fresh GSW security -/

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

theorem circular_of_unique_pin (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ P Q : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (j : Edge i) (G : System i → Bool),
          Builds (systemWires i) {G} (P.eval i) ∧
          1 ≤ ((Q.eval i : ℕ):ℝ) * (uniqueRate i hk r j (accepts i g (narrowPrecision i)) G - 1/2)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := hard_pins_of_failure hl hn
  obtain ⟨P,Q,hQ⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ P
  have hd : ∀ᶠ i in atTop, 4*narrowPrecision i < radixSize i := by
    filter_upwards [separated_eventually (2*(Polynomial.X+1)^4)] with i hi'
    rw [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one] at hi'
    rw [show 4*narrowPrecision i = 2*(2*(i+1)^4) by change 4*(i+1)^4 = _; ring]
    exact hi'
  obtain ⟨i,⟨g,hg,hr⟩,ht,hb,he⟩ := (hs.and_eventually
    (hQ.and (hd.and (eventually_small (scaled Q (negligible_ofReal_add collision_small hε)))))).exists
  obtain ⟨hk,r,j,G,hG,ha⟩ := ht g hg
  have hu := (abs_le.mp (unique_bound i hk r j _ G hb (accepts_sound i g _))).2
  have hp := (abs_le.mp (hr hk r j G hG)).2
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hu,hp]) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
