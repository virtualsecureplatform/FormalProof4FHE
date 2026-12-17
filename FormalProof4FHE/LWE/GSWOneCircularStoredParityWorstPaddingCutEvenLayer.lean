import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutFiberLower

/-! # Uniform lower bounds on positive even modes and layers -/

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

private theorem packed_noise (a : ℝ) (f' : Body k → ℝ) (h : ∀ e, e ∈ support errors → a ≤ f' e) :
    a ≤ expectation errors f' := by
  rw [← expectation_const errors a]
  unfold expectation
  apply Finset.sum_le_sum
  intro e _
  by_cases he : e ∈ support errors
  · exact mul_le_mul_of_nonneg_left (h e he) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support he]

theorem even_mode_bound (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool)
    (hb : 4*narrowPrecision k < D) (hf : soundTest k F (narrowPrecision k))
    (u : Secret k) (hu : Even (modeDegree k u)) (hp : 0 < modeDegree k u) :
    2/(2:ℝ)^N * (1 - cutRisk k F (narrowPrecision k)) - packCost k ≤ cutMode k hk r F u := by
  have he (u : Secret k) : cutMode k hk r F u =
      rowMean k hk r (fun s e C ↦ 𝔼 t,
        cutWave k s u * cutWave k t u * (outputValue k F (cutSystem k C s e (cutBits k t)) -
          outputValue k F (plainCut k C s e))) :=
    row_interchange k hk r (fun t s e C ↦
      cutWave k s u * cutWave k t u * (outputValue k F (cutSystem k C s e (cutBits k t)) -
        outputValue k F (plainCut k C s e)))
  rw [he,rowMean]
  conv_lhs => rw [← expectation_const ($ᵗ Secret k)
    (2/(2:ℝ)^N * (1 - cutRisk k F (narrowPrecision k)) - packCost k)]
  apply Span.mono_E
  intro s
  apply packed_noise
  intro e hx
  apply fixed_wave_lower k (by omega) _ hb F hf u hu hp
  intro j
  exact (trim_norm k hk _).trans (narrow_support_bound k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (r j)))

theorem edge_capacity (hk : 3 ≤ k) : 3*N+2 ≤ E₀ := by
  have hd : 18 ≤ N := by
    change 18 ≤ 2 * (k+1)^5 * 1
    have := Nat.pow_le_pow_left (by omega : 4 ≤ k+1) 5
    omega
  let φ : Fin 4 × Fin (N-4) → Edge k := fun p ↦
    ⟨(⟨p.1.val,by omega⟩,⟨p.2.val+4,by omega⟩),by change p.1.val < p.2.val+4; omega⟩
  have hi' : Function.Injective φ := by
    intro p q h
    have he := congrArg Subtype.val h
    simp [φ,Fin.ext_iff] at he
    exact Prod.ext (Fin.ext he.1) (Fin.ext he.2)
  have ht := Fintype.card_le_of_injective φ hi'
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at ht
  omega

theorem many_edges (hk : 3 ≤ k) : 2*N+2 ≤ E₀ := by
  have := edge_capacity k hk
  omega

theorem packed_small (hk : 3 ≤ k) : (2:ℝ)^N * packCost k ≤ 1/4 := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (many_edges k hk)
  rw [pow_add,two_mul,pow_add] at h
  rw [packCost,← mul_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h]

theorem even_layer_lower (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool)
    (hb : 4*narrowPrecision k < D) (hf : soundTest k F (narrowPrecision k))
    (hr : cutRisk k F (narrowPrecision k) ≤ 1/4) (j : ℕ) (hj : Even j) (hp : 0 < j) :
    ((modeLayer k j).card : ℝ) ≤ (2:ℝ)^N * layerSum k hk r F j := by
  rw [layerSum,Finset.mul_sum]
  conv_lhs => rw [← mul_one ((modeLayer k j).card : ℝ),← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro u h
  have hd := (Finset.mem_filter.mp h).2
  subst j
  have ht := mul_le_mul_of_nonneg_left (even_mode_bound k hk r F hb hf u hj hp)
    (by positivity : (0:ℝ) ≤ 2^N)
  rw [mul_sub,← mul_assoc,mul_div_cancel₀ _ (by positivity)] at ht
  linarith only [ht,packed_small k hk,hr]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
