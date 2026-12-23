import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutCurveSecurity

/-! # A complete Walsh layer is a function of the distance hint -/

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

def modeLayer (j : ℕ) := Finset.univ.filter (fun u : Secret k ↦ j = modeDegree k u)

noncomputable def layerWeight (j : ℕ) (g : Fin (N+1)) : ℝ :=
  Polynomial.coeff (((1:Polynomial ℝ)+Polynomial.X)^(N-g.val) *
    (1-Polynomial.X)^g.val) j

theorem layer_kernel (j : ℕ) (s t : Secret k) :
    layerWeight k j (cutDistance k s t) =
      ∑ u ∈ modeLayer k j, cutWave k s u * cutWave k t u := by
  have he : ((1:Polynomial ℝ)+Polynomial.X)^(N-(cutDistance k s t).val) *
      (1-Polynomial.X)^(cutDistance k s t).val =
      ∑ u, Polynomial.C (cutWave k s u * cutWave k t u) * Polynomial.X^(modeDegree k u) := by
    apply Polynomial.funext
    intro ρ
    simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_one,
      Polynomial.eval_X,Polynomial.eval_sub,Polynomial.eval_finsetSum,Polynomial.eval_C]
    refine (mode_kernel k ρ s t).symm.trans ?_
    apply Finset.sum_congr rfl
    intro u _
    rw [mul_comm]
  rw [layerWeight,he,Polynomial.finsetSum_coeff,modeLayer,Finset.sum_filter]
  simp only [Polynomial.coeff_C_mul_X_pow]

theorem wave_swap (s t : Secret k) : cutWave k s t = cutWave k t s := by
  simp only [cutWave,Overlap.count,Query.overlap,Bool.and_comm]

theorem wave_inner (u v : Secret k) :
    (𝔼 s, cutWave k s u * cutWave k s v) = if u = v then (1:ℝ) else 0 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp_rw [fun s ↦ wave_swap k s u,fun s ↦ wave_swap k s v]
  rw [wave_sum]
  split <;> simp

theorem layer_second (j : ℕ) (t : Secret k) :
    (𝔼 s, (layerWeight k j (cutDistance k s t))^2) = ((modeLayer k j).card : ℝ) := by
  have he (u v : Secret k) :
      (𝔼 s, cutWave k s u * cutWave k t u * (cutWave k s v * cutWave k t v)) =
        if u = v then (1:ℝ) else 0 := by
    have h (s : Secret k) : cutWave k s u * cutWave k t u * (cutWave k s v * cutWave k t v) =
        cutWave k s u * cutWave k s v * (cutWave k t u * cutWave k t v) := by ring
    simp only [h,← Finset.expect_mul,wave_inner]
    split
    · subst v
      rw [one_mul,← sq,← sq_abs,wave_abs,one_pow]
    rw [zero_mul]
  simp only [layer_kernel,sq,Finset.sum_mul,Finset.mul_sum,Finset.expect_sum_comm,he]
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
