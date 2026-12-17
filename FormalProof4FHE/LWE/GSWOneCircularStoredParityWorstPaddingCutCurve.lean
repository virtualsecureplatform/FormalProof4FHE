import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutDistance

/-! # A single polynomial combining every mode of the true cut -/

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

def modeDegree (u : Secret k) : ℕ := ∑ i, if u i then 1 else 0

theorem mode_kernel (ρ : ℝ) (s t : Secret k) :
    (∑ u, ρ^(modeDegree k u) * (cutWave k s u * cutWave k t u)) =
      radialWeight k ρ (cutDistance k s t) := by
  rw [radial_product]
  simp only [modeDegree,cutWave,Overlap.count,Query.overlap,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    ρ^(if b then (1:ℕ) else 0) * ((-1:ℝ)^(if s i && b then (1:ℕ) else 0) *
      (-1:ℝ)^(if t i && b then (1:ℕ) else 0)))]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.sum_bool]
  cases s j <;> cases t j <;> simp [bitWeight] <;> ring

theorem radial_normalized (ρ : ℝ) (t : Secret k) :
    (𝔼 s, radialWeight k ρ (cutDistance k s t)) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [radial_product]
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦ bitWeight ρ b (t j))]
  have he (j : Fin N) : (∑ b, bitWeight ρ b (t j)) = 2 := by
    rw [Fintype.sum_bool]
    cases t j <;> simp [bitWeight] <;> ring
  simp only [he]
  simp [Secret]

noncomputable def noiseCurve (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) (ρ : ℝ) :=
  ∑ u, ρ^(modeDegree k u) * cutMode k hk r F u

theorem curve_one (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) :
    noiseCurve k hk r F 1 = bothMean k hk r F - nativeMean k hk r F := by
  simp only [noiseCurve,one_pow,one_mul,cut_mode_sum]

theorem curve_law (hk : 3 ≤ k) (r : Slots k) (F : System k → Bool) (ρ : ℝ) :
    noiseCurve k hk r F ρ =
      expectation ($ᵗ Secret k) (fun t ↦ rowMean k hk r (fun s e C ↦
        radialWeight k ρ (cutDistance k s t) *
          (outputValue k F (cutSystem k C s e (cutBits k t)) -
            outputValue k F (plainCut k C s e)))) := by
  simp only [noiseCurve,cutMode,rowMean,← expectation_const_mul,← Span.sum_E,
    Finset.mul_expect,← Finset.expect_sum_comm]
  have he (s t : Secret k) (x : ℝ) :
      (∑ u, ρ^(modeDegree k u) * (cutWave k s u * cutWave k t u * x)) =
        radialWeight k ρ (cutDistance k s t) * x := by
    rw [← mode_kernel,Finset.sum_mul]
    simp only [mul_assoc]
  simp only [he]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
