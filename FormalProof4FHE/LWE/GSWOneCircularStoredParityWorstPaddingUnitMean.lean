import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingUnitError

/-! # Averaging the one-unit decision test over both mask blocks -/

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

theorem unit_gap_leading (hk : 1 ≤ k) (F : System k → Bool) (p : Picks k) (b : ℕ)
    (j : Edge k) (U : Square) (hu : IsUnit U) (x : VectorT) (s : Secret k)
    (e : NoiseT) (he : ∀ i, (mag (e i)).natAbs ≤ b) :
    1 - 2 * recognitionRisk k F p b ≤ 𝔼 C, firstErrorGap k F j U C x s e := by
  unfold recognitionRisk
  rw [← restrict_uniform k p,← Fintype.expect_equiv (normalEquiv k U hu)
    (fun C ↦ if recognizes k F p b (restrictMasks k p (normalMasks k U C)) then (0:ℝ) else 1)
    (fun C ↦ if recognizes k F p b (restrictMasks k p C) then (0:ℝ) else 1) (fun _ ↦ rfl)]
  conv_lhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k))
    (1:ℝ)]
  rw [Finset.mul_expect,← Finset.expect_sub_distrib]
  apply Finset.expect_le_expect
  intro C _
  by_cases h : recognizes k F p b (restrictMasks k p (normalMasks k U C))
  · rw [ite_eq_left h,unit_gap_exact k hk F p b j U hu C h x s e he]
    norm_num
  rw [ite_eq_right h]
  simp only [firstErrorGap,firstErrorTest]
  split <;> split <;> norm_num

noncomputable def firstErrorMean (F : System k → Bool) (j : Edge k)
    (x : VectorT) (s : Secret k) (e : NoiseT) :=
  𝔼 U, 𝔼 C, firstErrorGap k F j U C x s e

theorem unit_gap_mean (hk : 1 ≤ k) (F : System k → Bool) (p : Picks k) (b : ℕ)
    (hr : 2 * recognitionRisk k F p b ≤ 1) (j : Edge k)
    (x : VectorT) (s : Secret k) (e : NoiseT) (he : ∀ i, (mag (e i)).natAbs ≤ b) :
    1 - 2 * recognitionRisk k F p b ≤ ((N:ℝ)+1) * firstErrorMean k F j x s e := by
  unfold firstErrorMean
  apply leading_mass k hk _ _ (sub_nonneg.mpr hr) _ (fun U hu ↦
    unit_gap_leading k hk F p b j U hu x s e he)
  intro U
  by_cases hu : IsUnit U
  · exact (sub_nonneg.mpr hr).trans (unit_gap_leading k hk F p b j U hu x s e he)
  simp [firstErrorGap,firstErrorTest,hu]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
