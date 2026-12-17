import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorAdaptive

/-! # A sufficient preservation condition for the original circular game -/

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


open Tangent.Clique.Direct.Reorder.Block (cubic)
open Tangent.Clique.Direct.MaskCell.Block (Dimension.raise_dimension)
open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle
  (scaled eventually_small)

theorem block_instability_of_failure (hl : Hard cubic) (hn : ¬Circular) :
    ∃ J : Polynomial ℕ, ∀ K M Q : Polynomial ℕ, ∃ ε : ℕ → ℝ,
      negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∃ᶠ i in atTop, ∃ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) ∧
        ∀ (hk : 3 ≤ i) (r : Slots i) (l : ℕ)
          (g : Fin (M.eval i) → System i → Secret i),
          2^l ≤ Q.eval i →
          (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (K.eval i)) →
          equationRisk i f (narrowPrecision i) + preservationMass i hk r (windowObs i (windowSize i))
            (2^(blockCount i*l)) f g ≤ ε i := by
  obtain ⟨J,δ,hδ,h⟩ := equations_of_failure (Dimension.raise_dimension
    Tangent.Clique.Direct.Reorder.Block.fits hl) hn
  refine ⟨J,fun K M Q ↦ ?_⟩
  obtain ⟨ε,hε,hs⟩ := cubic_window_hard hl K M Q
  refine ⟨_,negligible_ofReal_add hδ (negligible_ofReal_add hε hδ),?_⟩
  apply ((h ((Polynomial.X+1)^4)).and_eventually hs).mono
  rintro i ⟨⟨f,hf,hr,_⟩,hi'⟩
  simp only [Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,Polynomial.eval_X] at hr
  refine ⟨f,hf,?_⟩
  intro hk r l g hp ht
  exact add_le_add hr ((preservation_bound i hk r (windowObs i (windowSize i))
            (2^(blockCount i*l)) f g).trans
    (add_le_add (hi' hk r l g ht hp) hr))

theorem circular_of_block_preservation (hl : Hard cubic)
    (h : ∀ J : Polynomial ℕ, ∃ K M Q R : Polynomial ℕ,
      ∀ᶠ i in atTop, ∀ f : System i → Secret i,
        (∀ o, Builds (systemWires i) {fun X ↦ f X o} (J.eval i)) →
        ∃ (hk : 3 ≤ i) (r : Slots i) (l : ℕ)
          (g : Fin (M.eval i) → System i → Secret i),
          2^l ≤ Q.eval i ∧
          (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (K.eval i)) ∧
          1 ≤ ((R.eval i : ℕ):ℝ) *
            (equationRisk i f (narrowPrecision i) + preservationMass i hk r (windowObs i (windowSize i))
            (2^(blockCount i*l)) f g)) :
    Circular := by
  by_contra hn
  obtain ⟨J,hJ⟩ := block_instability_of_failure hl hn
  obtain ⟨K,M,Q,R,hR⟩ := h J
  obtain ⟨ε,hε,hs⟩ := hJ K M Q
  obtain ⟨i,⟨f,hf,hr⟩,ht,he⟩ := (hs.and_eventually
    (hR.and (eventually_small (scaled R hε)))).exists
  obtain ⟨hk,r,l,g,hp,hu,ha⟩ := ht f hf
  exact he.not_ge (ha.trans (mul_le_mul_of_nonneg_left (hr hk r l g hp hu) (Nat.cast_nonneg _)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
