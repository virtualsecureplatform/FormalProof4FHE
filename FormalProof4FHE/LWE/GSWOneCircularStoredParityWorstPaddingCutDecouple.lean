import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCopy

/-! # The signed gap from decoupling the two blocks of LWE errors -/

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

noncomputable def copyGap (F : System k → Bool) (U : Square) (C : Coefficients k)
    (x : VectorT) (s t : Secret k) (e : NoiseT) : ℝ :=
  let y := firstBody k U x s
  cutTest k F U C y (cutBody k C x e (cutBits k s)) -
    cutTest k F U C y (cutBody k C x e (cutBits k t))

theorem copy_bound (F : System k → Bool) (b : ℕ) (U : Square) (hu : IsUnit U)
    (x : VectorT) (s t : Secret k) (e : NoiseT) (he : ∀ i, (mag (e i)).natAbs ≤ b) :
    1 - (if cutBits k t = cutBits k s then (1:ℝ) else 0) - 2 * cutRisk k F b ≤
      𝔼 C, copyGap k F U C x s t e := by
  unfold cutRisk
  rw [← Fintype.expect_equiv (normalEquiv k U hu)
    (fun C ↦ if readsCut k F b (normalMasks k U C) then (0:ℝ) else 1)
    (fun C ↦ if readsCut k F b C then (0:ℝ) else 1) (fun _ ↦ rfl)]
  conv_lhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k))
    (1 - (if cutBits k t = cutBits k s then (1:ℝ) else 0))]
  rw [Finset.mul_expect,← Finset.expect_sub_distrib]
  apply Finset.expect_le_expect
  intro C _
  simp only [copyGap,cutTest,hu,true_and,cut_normalized k U hu]
  by_cases h : readsCut k F b (normalMasks k U C)
  · simp only [h,ite_true,h s e he,mul_zero,sub_zero,le_refl]
  rw [ite_eq_right h]
  split <;> split <;> split <;> norm_num

noncomputable def copyMean (F : System k → Bool) (x : VectorT) (s : Secret k)
    (e : NoiseT) := 𝔼 U, 𝔼 t, 𝔼 C, copyGap k F U C x s t e

theorem copy_transfer (hk : 1 ≤ k) (F : System k → Bool) (b : ℕ)
    (hr : 0 ≤ 1 - 2 / (2:ℝ)^N - 2 * cutRisk k F b)
    (x : VectorT) (s : Secret k) (e : NoiseT) (he : ∀ i, (mag (e i)).natAbs ≤ b) :
    1 - 2 / (2:ℝ)^N - 2 * cutRisk k F b ≤ ((N:ℝ)+1) * copyMean k F x s e := by
  have ht (U : Square) (hu : IsUnit U) :
      1 - 2 / (2:ℝ)^N - 2 * cutRisk k F b ≤ 𝔼 t, 𝔼 C, copyGap k F U C x s t e := by
    have h := Finset.expect_le_expect (s := Finset.univ)
      (fun t _ ↦ copy_bound k F b U hu x s t e he)
    rw [Finset.expect_sub_distrib,Finset.expect_sub_distrib,cut_collision,
      Finset.expect_const Finset.univ_nonempty,Finset.expect_const Finset.univ_nonempty] at h
    exact h
  unfold copyMean
  apply leading_mass k hk _ _ hr _ ht
  intro U
  by_cases hu : IsUnit U
  · exact hr.trans (ht U hu)
  simp [copyGap,cutTest,hu]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
