import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutPunctureAgreement

/-! # A one-bit correlation criterion for the original circular game -/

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


open Tangent.Clique.Direct.MaskCell.Block (Dimension.raise_dimension)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)

noncomputable def bitBias (hk : 3 ≤ k) (r : Slots k) (σ : Order d k) (p : Fin (N-d))
    (f : System k → Secret k) (g : BitReader k) :=
  |2 * bitAgreement k hk r σ p f g - 1|

theorem bit_decorrelation_of_failure {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (σ : Order (dim i) i)
          (p : Fin (dimension i - dim i)) (g : BitReader i),
          (∀ t, Builds (systemWires i) {g t} (K.eval i)) →
          equationRisk i f (narrowPrecision i) + bitBias i hk r σ p f g ≤ ε i := by
  obtain ⟨J,δ,hδ,h⟩ := equations_of_failure (Dimension.raise_dimension hfit hl) hn
  refine ⟨J,fun K ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := puncture_hiding hl (K+1)
  refine ⟨_,negligible_ofReal_add hδ (negligible_ofReal_add hδ (negligible_ofReal_add hε hδ)),?_⟩
  apply (h ((Polynomial.X+1)^4)).mono
  rintro i ⟨f,hf,hr,_⟩
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] at hr
  refine ⟨f,hf,?_⟩
  intro hk r σ p g hg
  have ht := hs i hk r σ p _ (comparison_gates i K g hg)
  exact add_le_add hr ((bit_agreement_bound i hk r σ p f g).trans
    (add_le_add hr (add_le_add ht hr)))

theorem circular_of_bit_correlation {dim : ℕ → ℕ} (hfit : ∀ i, dim i ≤ dimension i)
    (hl : Hard dim)
    (h : ∀ J : Polynomial ℕ, ∃ K R : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (σ : Order (dim i) i)
          (p : Fin (dimension i - dim i)) (g : BitReader i),
          (∀ t, Builds (systemWires i) {g t} (K.eval i)) ∧
          1 ≤ ((R.eval i : ℕ):ℝ) *
            (equationRisk i f (narrowPrecision i) + bitBias i hk r σ p f g)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := bit_decorrelation_of_failure hfit hl hn
  obtain ⟨K,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ K
  obtain ⟨i,⟨f,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨hk,r,σ,p,g,hg,ha⟩ := ht f hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r σ p g hg) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
