import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutLargeLayer

/-! # Packing independent half-digit shifts for a wrong secret -/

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

def packShift (i : Fin N) (ww : Edge k → Bool) : Coefficients k :=
  fun j ↦ Pi.single i (if ww j then halfDigit k else 0)

theorem packed_residual (i : Fin N) (ww : Edge k → Bool) (C : Coefficients k)
    (s t : Secret k) (e : NoiseT) (v : Edge k → Bool) (j : Edge k) :
    residual k t (productBit k t j) (cutSystem k (C + packShift k i ww) s e v j) =
      residual k t (productBit k t j) (cutSystem k C s e v j) +
      (binaryEmbed s i - binaryEmbed t i) * (if ww j then halfDigit k else 0) := by
  simp only [residual,cutSystem,Pi.add_apply,packShift,dotProduct_sub,dotProduct_add,
    dotProduct_single]
  ring

theorem pack_unique (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D) (C : Coefficients k)
    (s t : Secret k) (i : Fin N) (hne : s i ≠ t i) (e : NoiseT) (v ww z : Edge k → Bool)
    (hw : consistent k t (cutSystem k (C + packShift k i ww) s e v) b)
    (hz : consistent k t (cutSystem k (C + packShift k i z) s e v) b) : ww = z := by
  funext j
  have hh := half_separated k hk b hb
  have h₁ := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hw j) (hz j))
  have h₂ := (centeredRepr_sub_natAbs_le _ _).trans (Nat.add_le_add (hz j) (hw j))
  simp only [packed_residual,add_sub_add_left_eq_sub] at h₁ h₂
  cases hs : s i <;> cases ht : t i <;> cases ha : ww j <;> cases hc : z j <;>
    simp [binaryEmbed,hs,ht,ha,hc] at hne h₁ h₂ ⊢ <;> omega

private theorem pack_avg {α ι : Type} [Fintype α] [AddCommGroup α] [Fintype ι]
    [Nonempty ι] (G : α → Prop) (d : ι → α)
    (hu : ∀ C x y, G (C + d x) → G (C + d y) → x = y) :
    (𝔼 C, if G C then (1:ℝ) else 0) ≤ 1/(Fintype.card ι : ℝ) := by
  let A := fun C ↦ if G C then (1:ℝ) else 0
  have ht (x : ι) : (𝔼 C, A C) = 𝔼 C, A (C + d x) :=
    (Fintype.expect_equiv (Equiv.addRight (d x)) _ A (fun _ ↦ rfl)).symm
  change (𝔼 C, A C) ≤ _
  rw [le_div_iff₀ (by positivity),mul_comm]
  have he : (Fintype.card ι:ℝ) * (𝔼 C, A C) = ∑ x, 𝔼 C, A (C + d x) := by
    simp_rw [← ht]
    simp
  rw [he,← Finset.expect_sum_comm]
  conv_rhs => rw [← Finset.expect_const (Finset.univ_nonempty (α := α)) (1:ℝ)]
  apply Finset.expect_le_expect
  intro C _
  unfold A
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  norm_cast
  apply Finset.card_le_one.mpr
  intro x hx y hy
  exact hu C x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

theorem wrong_consistency (hk : 1 ≤ k) (b : ℕ) (hb : 4*b < D)
    (s t : Secret k) (hne : s ≠ t) (e : NoiseT) (v : Edge k → Bool) :
    (𝔼 C, if consistent k t (cutSystem k C s e v) b then (1:ℝ) else 0) ≤ 1/2^E₀ := by
  obtain ⟨i,hi'⟩ := Function.ne_iff.mp hne
  have hc : (Fintype.card (Edge k → Bool) : ℝ) = 2^E₀ := by simp
  rw [← hc]
  exact pack_avg (fun C ↦ consistent k t (cutSystem k C s e v) b) (packShift k i)
    (fun C ↦ pack_unique k hk b hb C s t i hi' e v)

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
