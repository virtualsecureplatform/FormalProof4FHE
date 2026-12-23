import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowCondition

/-! # A second moment bound for prediction with retained visible products -/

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


noncomputable def retainedHit (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ 𝔼 b : Coins k, flag (∃ a, g a (randomizedRows k R A s e b) = s))

noncomputable def tossedHit (hk : 3 ≤ k) (r : Slots k) (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ 𝔼 b : Coins k, flag (∃ a,
    g a (labelledRows k A s e ((coinModel k b).eval k s)) = s))

theorem retained_point (R : Observation k) (hr : regularObservation k R)
    (s : Secret k) (y : NoiseT) (F : Coins k → ℝ) (hf : ∀ b, F b ∈ Set.Icc (0:ℝ) 1)
    (c : ℝ) : 2*c*(𝔼 b, F (retainVisible k R s y b)) ≤
      (𝔼 b, F b) + c^2 * matchPrice k R s y := by
  let x := 𝔼 b, F (retainVisible k R s y b)
  have hx : x ≤ 1 := by
    conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Coins k)) (1:ℝ)]
    exact Finset.expect_le_expect (fun b _ ↦ (hf _).2)
  have hn : 0 ≤ x := Finset.expect_nonneg (fun b _ ↦ (hf _).1)
  have hp : 0 < matchPrice k R s y := by
    apply Finset.prod_pos
    intro j _
    unfold rowPrice visibility
    split_ifs <;> norm_num
  have ht : x^2 ≤ matchPrice k R s y * (𝔼 b, F b) :=
    (pow_two x).le.trans ((mul_le_of_le_one_right hn hx).trans
      (retain_le k R hr s y F (fun b ↦ (hf b).1)))
  change 2*c*x ≤ _
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [ht,sq_nonneg (x-c*matchPrice k R s y)]

theorem retained_linear (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (hr : regularObservation k R) (g : Fin m → System k → Secret k) (c : ℝ) :
    2*c*retainedHit k hk r R g ≤
      tossedHit k hk r g + c^2 * Real.exp (∑ j, boundaryMass k R j) := by
  unfold retainedHit tossedHit rowMean
  set C := c^2 * Real.exp (∑ j, boundaryMass k R j)
  rw [← expectation_const ($ᵗ Secret k) C,← expectation_add,← expectation_const_mul]
  apply Span.mono_E
  intro s
  rw [← expectation_const (ProbComp.sampleIID (count k) (narrow k)) C,
    ← expectation_add,← expectation_const_mul]
  apply Span.mono_E
  intro e
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (match_price_bound k R s (rowNoise k hk r e)) (sq_nonneg c)))
  rw [Finset.mul_expect,Finset.mul_expect,← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  let F := fun b : Coins k ↦ flag (∃ a, g a
    (labelledRows k A s (rowNoise k hk r e) ((coinModel k b).eval k s)) = s)
  exact retained_point k R hr s _ F (by
    intro b
    unfold F flag
    split <;> simp) c

theorem retained_square (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (hr : regularObservation k R) (g : Fin m → System k → Secret k) :
    (retainedHit k hk r R g)^2 ≤ Real.exp (∑ j, boundaryMass k R j) * tossedHit k hk r g := by
  let p := Real.exp (∑ j, boundaryMass k R j)
  have hp : 0 < p := Real.exp_pos _
  have h := retained_linear k hk r R hr g (retainedHit k hk r R g / p)
  change _ ≤ tossedHit k hk r g + _ * p at h
  field_simp at h
  change _ ≤ p * _
  linarith only [h]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
