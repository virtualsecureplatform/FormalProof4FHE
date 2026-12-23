import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorHard

/-! # Polynomially many adaptive vertex reads under cubic-dimensional binary LWE -/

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
open Tangent.Clique.Direct.Flip.Original (size size_eq)

def blockCount := 2 * (k+1)^2

theorem cubic_window_hard (hl : Hard cubic) (J M Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (l : ℕ)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        2^l ≤ Q.eval i →
        certifiedHit i hk r (windowObs i (windowSize i)) (2^(blockCount i*l)) g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := blocks_window_hard hl J M (2*(Polynomial.X+1)^2) Q
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r l g hg hq
  simp only [Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_X] at hi'
  apply hi' hk r l g (by positivity) _ hq hg
  rw [← size_eq]
  simp only [size,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
    Polynomial.eval_one,Polynomial.eval_X,cubic]
  exact le_of_eq (by ring)

theorem adaptive_cubic_hard (hl : Hard cubic) (J M Q : Polynomial ℕ) :
    ∃ ε : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (ε i)) ∧
      ∀ᶠ i in atTop, ∀ (hk : 3 ≤ i) (r : Slots i) (d l : ℕ)
        (g : Fin (M.eval i) → System i → Secret i),
        (∀ a o, Builds (systemWires i) {fun X ↦ g a X o} (J.eval i)) →
        2^l ≤ Q.eval i → d ≤ blockCount i*l →
         adaptiveVertices i (windowObs i (windowSize i)) d g →
        genuineSuccess i hk r g ≤ ε i := by
  obtain ⟨ε,hε,h⟩ := cubic_window_hard hl J M Q
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with i hi'
  intro hk r d l g hg hq hd ha
  refine le_trans ?_ (hi' hk r l g hg hq)
  unfold genuineSuccess certifiedHit rowMean
  apply Span.mono_E
  intro s
  apply Span.mono_E
  intro e
  apply Finset.expect_le_expect
  intro A _
  simp only [flag]
  split
  · rename_i hx
    rw [ite_eq_left (adaptive_certificate i _ (window_regular i _) _ (Nat.pow_le_pow_right (by decide) hd)
      g ha s _ A hx)]
  split <;> norm_num

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
