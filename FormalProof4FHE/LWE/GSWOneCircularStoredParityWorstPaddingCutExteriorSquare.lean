import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExteriorCost

/-! # Averaging over disjoint hidden blocks -/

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




theorem blocks_linear (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (hr : regularObservation k R)
    (B : Fin n → Order d k) (hb : separates k B) (hn : 0 < n) (l : ℕ)
    (g : Fin m → System k → Secret k) (c : ℝ) :
    2*c*certifiedHit k hk r R (2^(n*l)) g ≤
      (∑ j, blockHit k hk r (B j) (fun _ ↦ g)) + c^2 * ((2:ℝ)^l * Real.exp (∑ j, boundaryMass k R j)) := by
  unfold certifiedHit blockHit rowMean
  rw [← Span.sum_E]
  set C := c^2 * ((2:ℝ)^l * Real.exp (∑ j, boundaryMass k R j))
  rw [← expectation_const ($ᵗ Secret k) C,← expectation_add,← expectation_const_mul]
  apply Span.mono_E
  intro s
  rw [← Span.sum_E]
  rw [← expectation_const (ProbComp.sampleIID (count k) (narrow k)) C,
    ← expectation_add,← expectation_const_mul]
  apply Span.mono_E
  intro e
  rw [← Finset.expect_sum_comm]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (vertex_price_mean k R s (rowNoise k hk r e))
      (by positivity)) (sq_nonneg c)))
  simp only [Finset.mul_expect,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  exact block_point k R hr B hb hn l g s _ A c

theorem blocks_square (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (hr : regularObservation k R)
    (B : Fin n → Order d k) (hb : separates k B) (hn : 0 < n) (l : ℕ)
    (g : Fin m → System k → Secret k) :
    (certifiedHit k hk r R (2^(n*l)) g)^2 ≤
      (2:ℝ)^l * Real.exp (∑ j, boundaryMass k R j) * (∑ j, blockHit k hk r (B j) (fun _ ↦ g)) := by
  let u := (2:ℝ)^l * Real.exp (∑ j, boundaryMass k R j)
  have hu : 0 < u := by unfold u; positivity
  let c := certifiedHit k hk r R (2^(n*l)) g / u
  have h : 2*c*certifiedHit k hk r R (2^(n*l)) g ≤ (∑ j, blockHit k hk r (B j) (fun _ ↦ g)) + c^2*u := by
    exact blocks_linear k hk r R hr B hb hn l g c
  unfold c at h
  field_simp at h
  change _ ≤ u * _
  linarith only [h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
