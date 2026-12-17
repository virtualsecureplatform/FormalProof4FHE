import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingProbeCompletion

/-! # A public search criterion for the fresh one-circular game -/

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

open Tangent.Clique.Direct.MaskCell.Block.TableGame.Arithmetic

theorem extract_gates (hk : 3 ≤ k) (F : System k → Bool) (j : Edge k)
    (H : Builder k) (P J : Polynomial ℕ) (h : built k H (P.eval k))
    (hf : Builds (systemWires k) {F} (J.eval k)) :
    efficient k (readBits k F j ∘ H) ((P+probeCost J).eval k) := by
  intro i
  have ha := (probe_gates k j i).series (hf.subst (probe k j i))
  simp only [pull,Set.image_singleton] at ha
  have ht := combine ha (Builds.constant _ false) (fun x _ ↦ !x)
  have hu := Builds.series h (ht.subst H)
  simp only [add_zero,pull,Set.image_singleton,adder,
    Disclosure.Selective.Counts.high_width k (by omega)] at hu
  simp only [probeCost,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,
    Polynomial.eval_X,Polynomial.eval_one]
  exact hu

theorem circular_of_completion (hl : Hard dimension)
    (h : ∀ J : Polynomial ℕ, ∃ P L : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ (h₃ : 3 ≤ i) (G : System i → Bool) (p : Picks i),
        Builds (systemWires i) {G} (J.eval i) →
        ((L.eval i : ℕ) : ℝ) * recognitionRisk i G p (narrowPrecision i) < 1 →
        ∃ (r : Slots i) (H : Builder i), built i H (P.eval i) ∧
          1 ≤ ((L.eval i : ℕ) : ℝ) * completionRate i h₃ r G H) : Circular := by
  apply circular_of_prediction hl
  intro J
  obtain ⟨P,L,hs⟩ := h J
  refine ⟨P+probeCost J,L+L,?_⟩
  filter_upwards [hs] with i hv h₃ G p hG hr
  rw [Polynomial.eval_add,Nat.cast_add] at hr
  have hn : 0 ≤ recognitionRisk i G p (narrowPrecision i) := by
    apply Finset.expect_nonneg
    intro A _
    split <;> norm_num
  obtain ⟨r,H,hH,ha⟩ := hv h₃ G p hG (by
    rw [add_mul] at hr
    exact lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hn)) hr)
  let t := p ⟨0,by unfold publicSamples; omega⟩
  refine ⟨r,t,_,extract_gates i h₃ G t H P J hH hG,?_⟩
  have ht := ha.trans (mul_le_mul_of_nonneg_left (completion_bound i h₃ r G t H p)
    (Nat.cast_nonneg _))
  rw [Polynomial.eval_add,Nat.cast_add,add_mul]
  rw [add_mul] at hr
  rw [mul_add] at ht
  linarith only [hr,ht]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
