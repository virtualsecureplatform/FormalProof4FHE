import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutExpansionFamily

/-! # Counting points distinguished by a family closed under XOR -/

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

variable {α : Type} [Fintype α]

private def agreeSign (a b : Bool) : ℝ := if a = b then 1 else -1

omit [Fintype α] in
private theorem flip_cancel (U : Finset (α → Bool))
    (hc : ∀ f ∈ U, ∀ g ∈ U, (fun x ↦ xor (f x) (g x)) ∈ U)
    (s t : α) (g : α → Bool) (hg : g ∈ U) (hne : g s ≠ g t) :
    (∑ f ∈ U, agreeSign (f s) (f t)) = 0 := by
  let τ := fun (f : α → Bool) x ↦ xor (f x) (g x)
  have ht : Function.Involutive τ := by
    intro f
    funext x
    simp [τ]
  have h : (∑ f ∈ U, agreeSign (f s) (f t)) =
      ∑ f ∈ U, -agreeSign (f s) (f t) := by
    apply Finset.sum_bij' (fun f _ ↦ τ f) (fun f _ ↦ τ f)
    · exact fun f hf ↦ hc f hf g hg
    · exact fun f hf ↦ hc f hf g hg
    · exact fun f _ ↦ ht f
    · exact fun f _ ↦ ht f
    intro f _
    unfold τ
    cases hs : g s <;> cases ht' : g t <;> cases f s <;> cases f t <;>
      simp [hs,ht',agreeSign] at hne ⊢
  rw [Finset.sum_neg_distrib] at h
  linarith

theorem xor_separation_bound (U : Finset (α → Bool)) (hz : (fun _ ↦ false) ∈ U)
    (hc : ∀ f ∈ U, ∀ g ∈ U, (fun x ↦ xor (f x) (g x)) ∈ U)
    (hs : ∀ s t : α, s ≠ t → ∃ f ∈ U, f s ≠ f t) :
    Fintype.card α ≤ U.card := by
  have he (s t : α) : (∑ f ∈ U, agreeSign (f s) (f t)) =
      if s = t then (U.card : ℝ) else 0 := by
    by_cases h : s = t
    · subst t
      simp [agreeSign]
    obtain ⟨g,hg,hne⟩ := hs s t h
    rw [ite_eq_right h]
    exact flip_cancel U hc s t g hg hne
  have hn (f : α → Bool) (_ : f ∈ U) :
      0 ≤ ∑ s, ∑ t, agreeSign (f s) (f t) := by
    let z (x : α) : ℝ := if f x then 1 else -1
    have h (s t : α) : agreeSign (f s) (f t) = z s * z t := by
      unfold z
      cases f s <;> cases f t <;> norm_num [agreeSign]
    simp_rw [h,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_self_nonneg _
  have ht := Finset.single_le_sum hn hz
  rw [Finset.sum_comm (s := U)] at ht
  have hu (s : α) : (∑ f ∈ U, ∑ t, agreeSign (f s) (f t)) = (U.card : ℝ) := by
    rw [Finset.sum_comm]
    simp [he]
  simp only [hu] at ht
  simp [agreeSign] at ht
  rcases (Nat.eq_zero_or_pos (Fintype.card α)) with ha|ha
  · omega
  exact_mod_cast (le_of_mul_le_mul_left ht (by exact_mod_cast ha : 0 < (Fintype.card α : ℝ)))

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
