import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutNativeMean

/-! # A native decision gap for adding the second endpoint -/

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

local notation "errors" => ProbComp.sampleIID M (narrow k)

noncomputable def bothMean (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) :=
  rowMean k hk r (fun s e C ↦ outputValue k F (cutSystem k C s e (cutBits k s)))

theorem fixed_gap (F : System k → Bool) (b : ℕ) (s : Secret k) (e : NoiseT)
    (he : ∀ i, (mag (e i)).natAbs ≤ b) :
    1 - (if cutBits k s = cutBits k (fun _ ↦ false) then (1:ℝ) else 0) - 2 * cutRisk k F b ≤
      𝔼 C, (outputValue k F (cutSystem k C s e (cutBits k s)) -
        outputValue k F (plainCut k C s e)) := by
  unfold cutRisk
  conv_lhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k))
    (1 - (if cutBits k s = cutBits k (fun _ ↦ false) then (1:ℝ) else 0))]
  rw [Finset.mul_expect,← Finset.expect_sub_distrib]
  apply Finset.expect_le_expect
  intro C _
  have h (X : System k) : outputValue k F X = if F X then 1 else 0 := by
    cases hv : F X <;> simp [outputValue,hv]
  rw [h,h]
  by_cases hc : readsCut k F b C
  · have hz : (fun _ : Edge k ↦ false) = cutBits k (fun _ ↦ false) := rfl
    rw [ite_eq_left hc,plainCut]
    simp only [hc s e he,hz,ite_true,mul_zero,sub_zero]
    simp only [eq_comm (a := cutBits k s)]
    exact le_rfl
  rw [ite_eq_right hc]
  split <;> split <;> split <;> norm_num

private theorem lower_noise (a : ℝ) (f' : Body k → ℝ) (h : ∀ e, e ∈ support errors → a ≤ f' e) :
    a ≤ expectation errors f' := by
  rw [← expectation_const errors a]
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support errors
  · exact mul_le_mul_of_nonneg_left (h e he) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support he]

theorem native_gap (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) :
    1 - 2/(2:ℝ)^N - 2 * cutRisk k F (narrowPrecision k) ≤
      bothMean k hk r F - nativeMean k hk r F := by
  rw [native_rows,bothMean]
  unfold rowMean
  simp only [← SquaredBias.expectation_sub,← Finset.expect_sub_distrib]
  have he : (1:ℝ) - 2/2^N - 2 * cutRisk k F (narrowPrecision k) =
      expectation ($ᵗ Secret k) (fun s ↦
        1 - (if cutBits k s = cutBits k (fun _ ↦ false) then (1:ℝ) else 0) -
        2 * cutRisk k F (narrowPrecision k)) := by
    rw [SquaredBias.expectation_uniform_eq_sum_div,← Fintype.expect_eq_sum_div_card,
      Finset.expect_sub_distrib,Finset.expect_sub_distrib,cut_collision,
      Finset.expect_const Finset.univ_nonempty,Finset.expect_const Finset.univ_nonempty]
  rw [he]
  apply Span.mono_E
  intro s
  apply lower_noise
  intro e hx
  apply fixed_gap
  intro j
  exact (trim_norm k hk _).trans (narrow_support_bound k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (r j)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
