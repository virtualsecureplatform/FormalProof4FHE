import FormalProof4FHE.LWE.GSWOneCircularPairedEntropyProjection

/-! # Conditional error of the two responses under a common key -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedEntropy

open GSWSelfKey Prediction GSWSampling Security GSWStoredSecurityView
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters
open LeftoverHash (binarySubsetSum)
open Restriction (Masks)
open BoundedMoment
open NativeBias (coins uniform_average)
open PairedCompression (counts translated)
open PairedAverage (profile partialMean sampled profile_unit partial_unit)
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.Reorder.Block (cubic fits)
open PairedSecurity (innerNoise innerRadius inner_bound price price_eval)
open NativeCoupled (sample uniform)
open NativeExtend (medium)
open NativeHints (deviation)
open FreshEntropy (Source)

/-! ## Replacing the second secret at fixed side information -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => cubic k
local notation "Q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Wires" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))
local notation "Law" => NativeCoupled.sample (medium k)
local notation "Table" => PairedAverage.response k
local notation "half" k:arg => (1/2:ℝ)^k
local notation "Weights" => Bits (dimension k) → ℝ

def Close (b : ℕ) (ε : ℝ) :=
  ∀ (E : Box) (F : Test), Mixture Wires F b → ∀ s t,
    |Law E F s t - sampled (Table E F) s t| ≤ ε

theorem fresh (E : Box) (F : Test) (s : Ks) :
    |(𝔼 t, sampled (Table E F) s t) - 𝔼 X, 𝔼 u, Table E F s X u| ≤ half k := by
  let G := Fin D → ZMod Q
  have hc : Fintype.card Unit * Fintype.card G * 2^(2*k) ≤ 2^N := by
    simpa only [G,Fintype.card_unit,one_mul,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      using PairedAverage.room k
  have h := PairedCompression.extract k (fun _ : Ks ↦ ()) hc
    (fun _ ↦ Table E F s) (fun _ ↦ profile_unit _ _ _ _ s)
  simp only [Finset.expect_const Finset.univ_nonempty] at h
  exact h

noncomputable def fee (ε : ℝ) := ε + (half k + ε)

variable {b : ℕ} {ε : ℝ}

theorem pointwise (h : Close k b ε) (E : Box) (F : Test) (hf : Mixture Wires F b) (s t : Ks) :
    |Law E F s t - 𝔼 u, Law E F s u| ≤ fee k ε + |deviation t (Table E F s)| := by
  let a := sampled (Table E F) s t
  let c := 𝔼 X, 𝔼 u, Table E F s X u
  have h₀ : |Law E F s t - a| ≤ ε := h E F hf s t
  have h₁ : |c - 𝔼 u, Law E F s u| ≤ half k + ε := by
    refine (abs_sub_le _ (𝔼 u, sampled (Table E F) s u) _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm]
      exact fresh k E F s
    rw [abs_sub_comm]
    exact uniform_average _ _ (h E F hf s)
  rw [fee,add_right_comm ε,add_assoc]
  exact (abs_sub_le _ a _).trans (add_le_add h₀ ((abs_sub_le _ c _).trans (add_le_add le_rfl h₁)))

theorem separate {L : Type} [Fintype L] (h : Close k b ε)
    (E : Box) (F : Test) (hf : Mixture Wires F b)
    (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) (r : Ks → Ks) (z : Ks → L)
    (hz : Describes E F μ r z) :
    (∑ s, μ s * |Law E F (r s) s - 𝔼 t, Law E F (r s) t|) ≤
      (∑ s, μ s) * fee k ε + root D Q (Fintype.card L) μ := by
  refine le_trans ?_ (add_le_add le_rfl
    (estimate (d := D) (innerNoise k) (medium k) E F μ hμ r z hz))
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (pointwise k h E F hf (r s) s) (hμ s)

theorem fixed_second (h : Close k b ε) (E : Box) (F : Test) (hf : Mixture Wires F b)
    (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) (t : Ks) :
    (∑ s, μ s * |Law E F s t - 𝔼 u, Law E F u t|) ≤
      (∑ s, μ s) * fee k ε + root D Q 1 μ := by
  have hs := separate k h (inverse E) (fun p ↦ F p.swap) (swap_gates hf)
    μ hμ (fun _ ↦ t) (fun _ ↦ ()) (fun _ _ _ _ _ ↦ rfl)
  rw [Fintype.card_unit] at hs
  simp only [reverse_sample (medium k) E F]
  exact hs

theorem to_independent (h : Close k b ε) (E : Box) (F : Test) (hf : Mixture Wires F b)
    (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) :
    (∑ s, μ s * |(𝔼 t, Law E F s t) - NativeCoupled.independent k E F|) ≤
      (∑ s, μ s) * fee k ε + root D Q 1 μ := by
  simp only [NativeCoupled.independent,← Finset.expect_sub_distrib]
  exact FreshEntropy.mean hμ (fun s t ↦ Law E F s t - 𝔼 u, Law E F u t)
    (fixed_second k h E F hf μ hμ)

end

/-! ## Absolute error before averaging over labels and binary secrets -/

section

variable (k : ℕ)
local notation "N" => dimension k
local notation "D" => cubic k
local notation "Q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Wires" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))
local notation "Law" => NativeCoupled.sample (medium k)
local notation "Weights" => Bits (dimension k) → ℝ

variable {L : Type} [Fintype L]

omit [Fintype L] in
theorem root_mono (μ : Weights) {l l' : ℕ} (h : l ≤ l') : root D Q l μ ≤ root D Q l' μ := by
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h)

def Independent (b : ℕ) (δ : ℝ) :=
  ∀ (E : Box) (F : Test), Mixture Wires F b →
    |NativeCoupled.independent k E F - uniform E F| ≤ δ

omit [Fintype L] in
theorem chain {S : Type} [Fintype S] (μ : S → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (f g : S → ℝ) (u v : ℝ) {a b r : ℝ}
    (hf : (∑ s, μ s * |f s - g s|) ≤ (∑ s, μ s) * a + r)
    (hg : (∑ s, μ s * |g s - u|) ≤ (∑ s, μ s) * a + r)
    (hu : |u-v| ≤ b) :
    (∑ s, μ s * |f s - v|) ≤ (∑ s, μ s) * (a + (a + b)) + (r+r) := by
  rw [mul_add,mul_add,add_add_add_comm]
  have ht : (∑ s, μ s * |g s - v|) ≤ (∑ s, μ s) * a + r + (∑ s, μ s)*b := by
    refine le_trans ?_ (add_le_add hg le_rfl)
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ ↦ ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((abs_sub_le _ u _).trans (add_le_add le_rfl hu)) (hμ s)
  rw [add_right_comm _ ((∑ s, μ s) * b) r]
  refine le_trans ?_ (add_le_add hf ht)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ (g s) _) (hμ s)

theorem finite {b : ℕ} {ε δ : ℝ} (h : Close k b ε) (hi : Independent k b δ)
    (E : Box) (F : Test) (hf : Mixture Wires F b)
    (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) (z : Ks → L) (hz : Describes E F μ id z) :
    (∑ s, μ s * |Law E F s s - uniform E F|) ≤
      (∑ s, μ s) * (fee k ε + (fee k ε + δ)) +
        (root D Q (Fintype.card L) μ + root D Q (Fintype.card L) μ) := by
  have hl : 1 ≤ Fintype.card L := Fintype.card_pos_iff.mpr ⟨z (fun _ ↦ false)⟩
  have ht := (to_independent k h E F hf μ hμ).trans
    (add_le_add le_rfl (root_mono k μ hl))
  have hs := separate k h E F hf μ hμ id z hz
  exact chain μ hμ (fun s ↦ Law E F s s) (fun s ↦ 𝔼 t, Law E F s t)
    (NativeCoupled.independent k E F) (uniform E F) hs ht (hi E F hf)

variable {J : Type} [Fintype J]

noncomputable def error (μ : J → Weights) (E : J → Box) (F : J → Test) :=
  ∑ a, ∑ s, μ a s * |Law (E a) (F a) s s - uniform (E a) (F a)|

/-- First sample (a,s), then both noisy batches with a common s.
The public label a can specify the translation and the entire observer. -/
theorem bound {p : ℕ} {ε δ : ℝ} (h : Close k p ε) (hi : Independent k p δ)
    (μ : J → Weights) (b : J → ℝ) (hs : Source k μ b)
    (E : J → Box) (F : J → Test) (hf : ∀ a, Mixture Wires (F a) p)
    (z : J → Ks → L) (hz : ∀ a, Describes (E a) (F a) (μ a) id (z a)) :
    error k μ E F ≤ fee k ε + (fee k ε + δ) +
      2 * Real.sqrt ((∑ a, b a) * (volume N D Q (Fintype.card L):ℝ)) := by
  refine (Finset.sum_le_sum (fun a _ ↦ finite k h hi (E a) (F a) (hf a)
    (μ a) (hs.nonneg a) (z a) (hz a))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul,hs.normalized,one_mul,
    Finset.sum_add_distrib,two_mul]
  have ht := FreshEntropy.sum_root (fun a ↦ ∑ s, μ a s) (fun a ↦ ∑ s, μ a s ^ 2)
    b (volume N D Q (Fintype.card L):ℝ)
    (fun a ↦ Finset.sum_nonneg fun s _ ↦ hs.nonneg a s) hs.positive (by positivity)
    hs.normalized hs.collision
  exact add_le_add le_rfl (add_le_add ht ht)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedEntropy
