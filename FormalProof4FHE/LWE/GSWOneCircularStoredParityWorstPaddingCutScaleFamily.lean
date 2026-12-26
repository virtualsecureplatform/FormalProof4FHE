import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutScaleDecoder

/-! # Exponential error tolerance on a common subsequence -/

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


open Disclosure.Selective.Counts (ticket_embed share share_lower)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (eventually_small scaled)
local notation "mag" => LatticeCrypto.centeredRepr
local notation "BoxVec" => Fin (Fintype.card (Edge k)) → T

open Tangent.Clique.Direct.Flip.Original (size size_eq)

def exponentialRadius (P : Polynomial ℕ) (i : ℕ) := 2^i / (P.eval i+1)

theorem exponential_dominates (P Q : Polynomial ℕ) :
    ∀ᶠ i in atTop, Q.eval i ≤ exponentialRadius P i := by
  filter_upwards [eventually_polynomial_lt (Q*(P+1))] with i hi'
  rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_one] at hi'
  exact (Nat.le_div_iff_mul_le (Nat.succ_pos _)).mpr hi'.le

theorem radius_covered (P : Polynomial ℕ) :
    ∀ᶠ i in atTop, P.eval i * (exponentialRadius (2*P) i + 1) ≤ 2^i := by
  filter_upwards [eventually_polynomial_lt (2*P)] with i hi'
  have hh := Nat.div_mul_le_self (2^i) ((2*P).eval i+1)
  change exponentialRadius (2*P) i * ((2*P).eval i+1) ≤ 2^i at hh
  rw [Polynomial.eval_mul,Polynomial.eval_ofNat] at hi'
  conv at hh => lhs; rhs; rw [Polynomial.eval_mul,Polynomial.eval_ofNat]
  nlinarith

attribute [local irreducible] score in
theorem charged_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J P : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∀ b : ℕ, P.eval i * (b+1) ≤ 2^i →
        simultaneousEquations i (J.eval i) b (ε i) := by
  obtain ⟨L,F,d,hf,hu⟩ := (circular_failure_iff hl).mp hn
  let P : Polynomial ℕ := 3 * (Polynomial.X+1)^d
  refine ⟨chargedDecoderCost L P,equationCharge P,budgetLoss P,budgetLoss_small P,?_⟩
  apply (hu.and_eventually (eventually_ge_atTop 3)).mono
  rintro i ⟨hs,hi'⟩ b hb
  apply scale_equations i hi' L P (F i) (hf i) _ _ b hb
  · simp [P]
  intro s
  simp only [P,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,
    Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow,Nat.cast_add,Nat.cast_one,mul_assoc]
  linarith only [hs s]

theorem exponential_of_failure (hl : Hard dimension) (hn : ¬Circular) :
    ∃ (J P : Polynomial ℕ) (ε : ℕ → ℝ), negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, simultaneousEquations i (J.eval i) (exponentialRadius P i) (ε i) := by
  obtain ⟨J,P,ε,hε,h⟩ := charged_of_failure hl hn
  refine ⟨J,2*P,ε,hε,?_⟩
  exact (h.and_eventually (radius_covered P)).mono fun _ hi' ↦ hi'.1 _ hi'.2

theorem circular_of_exponential_risk (hl : Hard dimension)
    (h : ∀ J P : Polynomial ℕ, ∃ R : Polynomial ℕ, ∀ᶠ i in atTop,
      ∀ g : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ g X o} (J.eval i)) →
        1 ≤ ((R.eval i : ℕ):ℝ) * equationRisk i g (exponentialRadius P i)) :
    Circular := by
  by_contra hn
  obtain ⟨J,P,ε,hε,hs⟩ := exponential_of_failure hl hn
  obtain ⟨R,hR⟩ := h J P
  obtain ⟨i,⟨g,hg,hr,_⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  exact he.not_ge ((ht g hg).trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
