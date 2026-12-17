import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutHintSecurity

/-! # Walsh inversion on independent copies of the secret -/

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

def cutWave (s u : Secret k) : ℝ := (-1:ℝ)^(Overlap.count s u).val

theorem wave_abs (s u : Secret k) : |cutWave k s u| = 1 := by
  simp [cutWave,abs_pow]

theorem wave_sum (s t : Secret k) :
    ∑ u, cutWave k s u * cutWave k t u =
      if s = t then (Fintype.card (Secret k) : ℝ) else 0 := by
  by_cases h : s = t
  · subst t
    have hw (u : Secret k) : cutWave k s u * cutWave k s u = 1 := by
      rw [← sq,← sq_abs,wave_abs,one_pow]
    simp [hw]
  rw [ite_eq_right h]
  simp only [cutWave,Overlap.count,Query.overlap,← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) ↦
    (-1:ℝ)^(if s i && b then (1:ℕ) else 0) * (-1:ℝ)^(if t i && b then (1:ℕ) else 0))]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  rw [Fintype.sum_bool]
  cases hs : s j <;> cases ht : t j <;> simp_all

theorem wave_recover (s : Secret k) (G : Secret k → ℝ) :
    (∑ u, 𝔼 t, cutWave k s u * cutWave k t u * G t) = G s := by
  rw [← Finset.expect_sum_comm,Fintype.expect_eq_sum_div_card]
  simp only [← Finset.sum_mul,wave_sum,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]
  exact mul_div_cancel_left₀ _ (by positivity)

def overlapHint (h : N < 2^(2*scale k-1)) (u : Secret k) : LinearHint k N where
  vector := binaryEmbed u
  value := fun s ↦ Overlap.count s u
  dot := fun s ↦ by rw [sub_zero]; exact Query.inner s u
  small := h

theorem overlap_fits : ∀ᶠ i in atTop, dimension i < 2^(2*scale i-1) := by
  filter_upwards [eventually_polynomial_lt size] with i h
  rw [size_eq] at h
  exact h.trans_le (Nat.pow_le_pow_right (by decide) (by unfold scale; omega))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
