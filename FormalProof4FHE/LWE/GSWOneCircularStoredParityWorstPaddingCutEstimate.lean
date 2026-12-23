import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutResponse

/-! # The positive even spectrum measures true acceptance up to packing error -/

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

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage (bounded)
local notation "errors" => ProbComp.sampleIID M (narrow k)

theorem bounded_on_support {α : Type} [Fintype α] (p : ProbComp α) (G : α → ℝ)
    (a : ℝ) (h : ∀ x, x ∈ support p → |G x| ≤ a) :
    |expectation p G| ≤ a := by
  conv_rhs => rw [← expectation_const p a]
  unfold expectation
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : x ∈ support p
  · rw [abs_mul,abs_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul_of_nonneg_left (h x hx) ENNReal.toReal_nonneg
  simp [probOutput_eq_zero_of_not_mem_support hx]

theorem mode_estimate (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool)
    (hb : 4*narrowPrecision k < D) (hf : soundTest k F (narrowPrecision k))
    (u : Secret k) (hu : Even (modeDegree k u)) (hp : 0 < modeDegree k u) :
    |cutMode k hk r F u - 2/(2:ℝ)^N * bothMean k hk r F| ≤ packCost k := by
  have he (u : Secret k) : cutMode k hk r F u =
      rowMean k hk r (fun s e C ↦ 𝔼 t,
        cutWave k s u * cutWave k t u * (outputValue k F (cutSystem k C s e (cutBits k t)) -
          outputValue k F (plainCut k C s e))) :=
    row_interchange k hk r (fun t s e C ↦
      cutWave k s u * cutWave k t u * (outputValue k F (cutSystem k C s e (cutBits k t)) -
        outputValue k F (plainCut k C s e)))
  rw [he,bothMean]
  simp only [rowMean,← expectation_const_mul,← SquaredBias.expectation_sub]
  apply bounded
  intro s
  apply bounded_on_support
  intro e hx
  apply fixed_mode_error k (by omega) _ hb F hf u hu hp
  intro j
  exact (trim_norm k hk _).trans (narrow_support_bound k _
    (TFHE.Native.KeySwitchRecovery.mem_support_mOfFn_apply _ _ e hx (r j)))

theorem layer_estimate (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool)
    (hb : 4*narrowPrecision k < D) (hf : soundTest k F (narrowPrecision k))
    (j : ℕ) (hj : Even j) (hp : 0 < j) :
    |layerSum k hk r F j - ((modeLayer k j).card:ℝ) * (2/(2:ℝ)^N * bothMean k hk r F)| ≤
      ((modeLayer k j).card:ℝ) * packCost k := by
  rw [layerSum,← nsmul_eq_mul,← Finset.sum_const,← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro u h
  have he := (Finset.mem_filter.mp h).2
  subst j
  exact mode_estimate k hk r F hb hf u hj hp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
