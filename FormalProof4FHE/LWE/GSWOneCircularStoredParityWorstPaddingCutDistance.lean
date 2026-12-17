import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutHintMoment

/-! # Hamming distance as an affine hint and its product weights -/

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

def cutDistance (s t : Secret k) : Fin (N+1) :=
  ⟨∑ j, if s j = t j then 0 else 1, Nat.lt_succ_of_le (by
    refine le_trans (Finset.sum_le_sum (g := fun _ ↦ 1) fun j _ ↦ ?_) ?_
    · split <;> decide
    simp)⟩

def distanceHint (h : N < 2^(2*scale k-1)) (t : Secret k) : LinearHint k N where
  vector := fun j ↦ if t j then -1 else 1
  offset := ∑ j, if t j then 1 else 0
  value := fun s ↦ cutDistance k s t
  dot := by
    intro s
    simp only [dotProduct,cutDistance,Nat.cast_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    cases hs : s j <;> cases t j <;> simp [binaryEmbed,hs]
  small := h

def radialWeight (ρ : ℝ) (g : Fin (N+1)) := (1+ρ)^(N-g.val) * (1-ρ)^g.val

def bitWeight (ρ : ℝ) (a b : Bool) := if a = b then 1+ρ else 1-ρ

theorem radial_product (ρ : ℝ) (s t : Secret k) :
    radialWeight k ρ (cutDistance k s t) = ∏ j, bitWeight ρ (s j) (t j) := by
  have he : N - (cutDistance k s t).val = ∑ j, if s j = t j then 1 else 0 := by
    have hs : (∑ j, if s j = t j then 1 else 0) + (cutDistance k s t).val = N := by
      simp only [cutDistance,← Finset.sum_add_distrib]
      have hu (j : Fin N) : (if s j = t j then 1 else 0) +
          (if s j = t j then 0 else 1) = 1 := by split <;> simp
      simp [hu]
    omega
  rw [radialWeight,he]
  simp only [cutDistance,← Finset.prod_pow_eq_pow_sum,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  unfold bitWeight
  split <;> simp

theorem radial_second (ρ : ℝ) (t : Secret k) :
    (𝔼 s, (radialWeight k ρ (cutDistance k s t))^2) = (1+ρ^2)^N := by
  rw [Fintype.expect_eq_sum_div_card]
  simp only [radial_product,← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun j (b : Bool) ↦ (bitWeight ρ b (t j))^2)]
  have he (j : Fin N) : (∑ b, (bitWeight ρ b (t j))^2) = (1+ρ^2)*2 := by
    rw [Fintype.sum_bool]
    cases t j <;> simp [bitWeight] <;> ring
  simp only [he,Finset.prod_const,Finset.card_univ,Fintype.card_fin,mul_pow]
  have hc : (Fintype.card (Secret k) : ℝ) = 2^N := by simp [Secret]
  rw [hc,mul_div_cancel_right₀ _ (by positivity)]

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
