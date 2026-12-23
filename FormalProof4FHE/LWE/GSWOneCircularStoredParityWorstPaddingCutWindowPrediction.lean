import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWindowDigits

/-! # Prediction from a view retaining arbitrary low-boundary observations -/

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

noncomputable def retainedPrediction (hk : 3 ≤ k) (r : Slots k) (R : Observation k) (f : System k → Secret k)
    (g : Fin m → System k → Secret k) :=
  rowMean k hk r (fun s e A ↦ 𝔼 z : Coins k, flag (∃ a,
    g a (randomizedRows k R A s e z) = f (equations k A s e)))

theorem retained_prediction_fixed (R : Observation k) (f : System k → Secret k) (g : Fin m → System k → Secret k)
    (s : Secret k) (e : NoiseT)
    (he : ∀ j, (LatticeCrypto.centeredRepr (e j)).natAbs ≤ narrowPrecision k) :
    (𝔼 A, 𝔼 z : Coins k, flag (∃ a,
      g a (randomizedRows k R A s e z) = f (equations k A s e))) ≤
    (𝔼 A, 𝔼 z : Coins k, flag (∃ a,
      g a (randomizedRows k R A s e z) = s)) +
      equationRisk k f (narrowPrecision k) := by
  unfold equationRisk
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro A _
  split
  · rename_i hd
    rw [hd s e he,add_zero]
  conv_rhs => rhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coins k)) (1:ℝ)]
  rw [← Finset.expect_add_distrib]
  apply Finset.expect_le_expect
  intro z _
  simp only [flag]
  split <;> split <;> norm_num

theorem retained_prediction_bound (hk : 3 ≤ k) (r : Slots k) (R : Observation k)
    (f : System k → Secret k) (g : Fin m → System k → Secret k) :
    retainedPrediction k hk r R f g ≤ retainedHit k hk r R g + equationRisk k f (narrowPrecision k) := by
  unfold retainedPrediction retainedHit rowMean
  rw [← expectation_const ($ᵗ Secret k) (equationRisk k f (narrowPrecision k)),
    ← expectation_add]
  apply Span.mono_E
  intro s
  rw [← expectation_const (ProbComp.sampleIID (count k) (narrow k))
    (equationRisk k f (narrowPrecision k)),← expectation_add]
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support (ProbComp.sampleIID (count k) (narrow k))
  · apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    exact retained_prediction_fixed k R f g s _ (fun j ↦
      (trim_norm k hk _).trans (narrow_support_bound k _
        (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e he (r j))))
  simp [probOutput_eq_zero_of_not_mem_support he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
