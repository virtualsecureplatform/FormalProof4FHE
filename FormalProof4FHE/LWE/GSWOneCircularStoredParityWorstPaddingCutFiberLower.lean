import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutWaveFiber

/-! # A fixed-secret lower bound at every positive even frequency -/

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

theorem fiber_contribution (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (F : System k → Bool) (hf : soundTest k F b) (u : Secret k) (hu : Even (modeDegree k u))
    (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b) (t : Secret k) :
    (if cutBits k t = cutBits k s then (1:ℝ) else 0) * (1 - cutRisk k F b) - packCost k ≤
      cutWave k s u * cutWave k t u *
        (𝔼 C, outputValue k F (cutSystem k C s e (cutBits k t))) := by
  have ho (X : System k) : outputValue k F X = if F X then 1 else 0 := by
    cases hv : F X <;> simp [outputValue,hv]
  by_cases ht : cutBits k t = cutBits k s
  · rw [ite_eq_left ht,wave_fiber k s t u hu ht,one_mul,one_mul]
    apply le_trans (sub_le_self _ (show 0 ≤ packCost k by unfold packCost; positivity))
    unfold cutRisk
    conv_lhs => lhs; rw [← Finset.expect_const (Finset.univ_nonempty (α := Coefficients k)) (1:ℝ)]
    rw [← Finset.expect_sub_distrib]
    apply Finset.expect_le_expect
    intro C _
    rw [ho]
    split
    · rename_i hr
      rw [ite_eq_left ((hr s e he _).mpr ht)]
      norm_num
    split <;> norm_num
  rw [ite_eq_right ht,zero_mul,zero_sub]
  have ha := false_cut k hk b hb F hf s e he (cutBits k t) ht
  have hn : 0 ≤ 𝔼 C, outputValue k F (cutSystem k C s e (cutBits k t)) := by
    apply Finset.expect_nonneg
    intro C _
    rw [ho]
    split <;> norm_num
  apply (neg_le_neg ha).trans
  exact neg_le_of_abs_le (by rw [abs_mul,abs_mul,wave_abs,wave_abs,one_mul,one_mul,abs_of_nonneg hn])

theorem fixed_wave_lower (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (F : System k → Bool) (hf : soundTest k F b)
    (u : Secret k) (hu : Even (modeDegree k u)) (hp : 0 < modeDegree k u)
    (s : Secret k) (e : NoiseT) (he : ∀ j, (mag (e j)).natAbs ≤ b) :
    2/(2:ℝ)^N * (1 - cutRisk k F b) - packCost k ≤
      𝔼 C, 𝔼 t, cutWave k s u * cutWave k t u *
        (outputValue k F (cutSystem k C s e (cutBits k t)) - outputValue k F (plainCut k C s e)) := by
  have hh := Finset.expect_le_expect (s := Finset.univ)
    (fun t _ ↦ fiber_contribution k hk b hb F hf u hu s e he t)
  rw [Finset.expect_sub_distrib,← Finset.expect_mul,cut_collision,
    Finset.expect_const Finset.univ_nonempty] at hh
  rw [Finset.expect_comm]
  simp only [← Finset.mul_expect,Finset.expect_sub_distrib,mul_sub]
  rw [← mul_sub,← Finset.expect_mul,← Finset.mul_expect,wave_centered k u hp,
    mul_zero,zero_mul,sub_zero]
  exact hh

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
