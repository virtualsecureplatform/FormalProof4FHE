import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutMiddleFamily

/-! # Removing false labels from signed tests on independent cuts -/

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

noncomputable def fixedResponse (F : System k → Bool) (s : Secret k) (e : NoiseT)
    (t : Secret k) := 𝔼 C, outputValue k F (cutSystem k C s e (cutBits k t))

theorem response_off (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (F : System k → Bool) (hf : soundTest k F b) (s : Secret k) (e : NoiseT)
    (he : ∀ j, (mag (e j)).natAbs ≤ b) (t : Secret k) (β : ℝ) (hβ : |β| ≤ 1) :
    |β * fixedResponse k F s e t -
      (if cutBits k t = cutBits k s then β else 0) * fixedResponse k F s e s| ≤ packCost k := by
  by_cases ht : cutBits k t = cutBits k s
  · rw [ite_eq_left ht]
    simp only [fixedResponse,ht,sub_self,abs_zero]
    unfold packCost
    positivity
  have hn : 0 ≤ fixedResponse k F s e t := Finset.expect_nonneg
    (fun _ _ ↦ ENNReal.toReal_nonneg)
  rw [ite_eq_right ht,zero_mul,sub_zero,abs_mul,abs_of_nonneg hn]
  exact (mul_le_of_le_one_left hn hβ).trans (false_cut k hk b hb F hf s e he _ ht)

theorem fixed_mode_error (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (F : System k → Bool) (hf : soundTest k F b)
    (u : Secret k) (hu : Even (modeDegree k u)) (hp : 0 < modeDegree k u)
    (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b) :
    |(𝔼 C, 𝔼 t, cutWave k s u * cutWave k t u *
        (outputValue k F (cutSystem k C s e (cutBits k t)) - outputValue k F (plainCut k C s e))) -
        2/(2:ℝ)^N * fixedResponse k F s e s| ≤ packCost k := by
  let β := fun t ↦ cutWave k s u * cutWave k t u
  have hm : (𝔼 t, β t) = 0 := by
    rw [show (𝔼 t, β t) = cutWave k s u * 𝔼 t, cutWave k t u from
      (Finset.mul_expect _ _ _).symm,wave_centered k u hp,mul_zero]
  have hx : (𝔼 t, if cutBits k t = cutBits k s then β t else 0) = 2/(2:ℝ)^N := by
    rw [← cut_collision k s]
    apply Finset.expect_congr rfl
    intro t _
    split
    · exact wave_fiber k s t u hu ‹_›
    rfl
  rw [Finset.expect_comm]
  change |(𝔼 t, 𝔼 C, β t * (_ - _)) - _| ≤ _
  simp only [← Finset.mul_expect,Finset.expect_sub_distrib,mul_sub]
  rw [← Finset.expect_mul,hm,zero_mul,sub_zero,← hx,Finset.expect_mul,
    ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := Secret k)) (packCost k)]
  apply Finset.expect_le_expect
  intro t _
  exact response_off k hk b hb F hf s e he t (β t) (by simp [β,abs_mul,wave_abs])

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
