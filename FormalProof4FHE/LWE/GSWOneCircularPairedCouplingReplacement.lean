import FormalProof4FHE.LWE.GSWOneCircularPairedEntropySecurity
import FormalProof4FHE.LWE.GSWOneCircularPrecisionGatesDegree

/-! # Choosing the first key after fixing the second -/

open OracleComp Matrix Filter
open scoped BigOperators Classical FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.PairedCoupling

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
open PairedEntropy (Independent fee root Describes volume)
open PrecisionGates (twoWidths twoWidths_fits)

/-! ## Replacing a secret at a variable compression dimension -/

section

variable (k : ℕ)
local notation "N" => dimension k
variable {d : ℕ}
local notation "Q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Wires" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))
local notation "Law" => NativeCoupled.sample (medium k)
local notation "Table" => profile d (innerNoise k) (medium k)
local notation "half" k:arg => (1/2:ℝ)^k
local notation "Weights" => Bits (dimension k) → ℝ

variable (d) in
def Close (b : ℕ) (ε : ℝ) :=
  ∀ (E : Box) (F : Test), Mixture Wires F b → ∀ s t,
    |Law E F s t - sampled (Table E F) s t| ≤ ε

theorem replacement (hd : d ≤ cubic k) (E : Box) (F : Test) (s : Ks) :
    |(𝔼 t, sampled (Table E F) s t) - 𝔼 X, 𝔼 u, Table E F s X u| ≤ half k := by
  let G := Fin d → ZMod Q
  have hc : Fintype.card Unit * Fintype.card G * 2^(2*k) ≤ 2^N := by
    simpa only [G,Fintype.card_unit,one_mul,Fintype.card_fun,Fintype.card_fin,ZMod.card]
      using (le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos Q) hd))
        (PairedAverage.room k))
  have h := PairedCompression.extract k (fun _ : Ks ↦ ()) hc
    (fun _ ↦ Table E F s) (fun _ ↦ profile_unit _ _ _ _ s)
  simp only [Finset.expect_const Finset.univ_nonempty] at h
  exact h

variable {b : ℕ} {ε : ℝ}

theorem pointwise (hd : d ≤ cubic k) (h : Close k d b ε) (E : Box) (F : Test) (hf : Mixture Wires F b)
    (s t : Ks) :
    |Law E F s t - 𝔼 u, Law E F s u| ≤ fee k ε + |deviation t (Table E F s)| := by
  let a := sampled (Table E F) s t
  let c := 𝔼 X, 𝔼 u, Table E F s X u
  have h₀ : |Law E F s t - a| ≤ ε := h E F hf s t
  have h₁ : |c - 𝔼 u, Law E F s u| ≤ half k + ε := by
    refine (abs_sub_le _ (𝔼 u, sampled (Table E F) s u) _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm]
      exact replacement k hd E F s
    rw [abs_sub_comm]
    exact uniform_average _ _ (h E F hf s)
  rw [fee,add_right_comm ε,add_assoc]
  exact (abs_sub_le _ a _).trans (add_le_add h₀ ((abs_sub_le _ c _).trans (add_le_add le_rfl h₁)))

theorem separate {L : Type} [Fintype L] (hd : d ≤ cubic k) (h : Close k d b ε)
    (E : Box) (F : Test) (hf : Mixture Wires F b)
    (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) (r : Ks → Ks) (z : Ks → L)
    (hz : Describes E F μ r z) :
    (∑ s, μ s * |Law E F (r s) s - 𝔼 t, Law E F (r s) t|) ≤
      (∑ s, μ s) * fee k ε + root d Q (Fintype.card L) μ := by
  refine le_trans ?_ (add_le_add le_rfl
    (PairedEntropy.estimate (d := d) (innerNoise k) (medium k) E F μ hμ r z hz))
  rw [Finset.sum_mul,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (pointwise k hd h E F hf (r s) s) (hμ s)

theorem fixed_second (hd : d ≤ cubic k) (h : Close k d b ε) (E : Box) (F : Test) (hf : Mixture Wires F b)
    (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) (t : Ks) :
    (∑ s, μ s * |Law E F s t - 𝔼 u, Law E F u t|) ≤
      (∑ s, μ s) * fee k ε + root d Q 1 μ := by
  have hs := separate k hd h (PairedEntropy.inverse E) (fun p ↦ F p.swap) (PairedEntropy.swap_gates hf)
    μ hμ (fun _ ↦ t) (fun _ ↦ ()) (fun _ _ _ _ _ ↦ rfl)
  rw [Fintype.card_unit] at hs
  simp only [PairedEntropy.reverse_sample (medium k) E F]
  exact hs

theorem to_independent (hd : d ≤ cubic k) (h : Close k d b ε) (E : Box) (F : Test) (hf : Mixture Wires F b)
    (μ : Weights) (hμ : ∀ s, 0 ≤ μ s) :
    (∑ s, μ s * |(𝔼 t, Law E F s t) - NativeCoupled.independent k E F|) ≤
      (∑ s, μ s) * fee k ε + root d Q 1 μ := by
  simp only [NativeCoupled.independent,← Finset.expect_sub_distrib]
  exact FreshEntropy.mean hμ (fun s t ↦ Law E F s t - 𝔼 u, Law E F u t)
    (fixed_second k hd h E F hf μ hμ)

end

/-! ## Worst first keys compatible with each second key -/

section

variable {K : Type} [Fintype K] [Nonempty K]

noncomputable def second (μ : K → K → ℝ) (t : K) := ∑ s, μ s t

/-- For each t, pick a first key on the joint support. No independence
or efficient procedure for making these choices is needed. -/
theorem maximize (μ g : K → K → ℝ) (hμ : ∀ s t, 0 ≤ μ s t) :
    ∃ r : K → K, (∀ t, second μ t ≠ 0 → μ (r t) t ≠ 0) ∧
      (∑ s, ∑ t, μ s t * g s t) ≤ ∑ t, second μ t * g (r t) t := by
  have h (t : K) : ∃ s, (second μ t ≠ 0 → μ s t ≠ 0) ∧
      ∀ j, μ j t ≠ 0 → g j t ≤ g s t := by
    let U := Finset.univ.filter (fun s ↦ μ s t ≠ 0)
    by_cases hu : U.Nonempty
    · obtain ⟨s,hs,hb⟩ := U.exists_max_image (fun s ↦ g s t) hu
      exact ⟨s,fun _ ↦ (Finset.mem_filter.mp hs).2,
        fun j hj ↦ hb j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩
    have hz (j : K) : μ j t = 0 := by
      by_contra hj
      exact hu ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩
    exact ⟨Classical.arbitrary _,fun ht ↦ False.elim (ht (by simp [second,hz])),
      fun j hj ↦ False.elim (hj (hz j))⟩
  choose r hr hb using h
  refine ⟨r,hr,?_⟩
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [second,Finset.sum_mul]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases hs : μ s t = 0
  · simp [hs]
  exact mul_le_mul_of_nonneg_left (hb t s hs) (hμ s t)

end

section

variable (k : ℕ)
variable {d : ℕ}
local notation "Q" => modulus k
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Wires" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))
local notation "Law" => NativeCoupled.sample (medium k)
local notation "Pair" => Bits (dimension k) → Bits (dimension k) → ℝ

def Constant (μ : Pair) (E : Box) (F : Test) :=
  ∀ s t s' t', μ s t ≠ 0 → μ s' t' ≠ 0 → translated E F s = translated E F s'

/-- The original keys can have any dependence. Here the correction of
the first response is constant on the joint support at one label. -/
theorem joint {b : ℕ} {ε : ℝ} (hd : d ≤ cubic k) (h : Close k d b ε)
    (E : Box) (F : Test) (hf : Mixture Wires F b)
    (μ : Pair) (hμ : ∀ s t, 0 ≤ μ s t) (hc : Constant k μ E F) :
    (∑ s, ∑ t, μ s t * |Law E F s t - 𝔼 u, Law E F s u|) ≤
      (∑ t, second μ t) * fee k ε + root d Q 1 (second μ) := by
  obtain ⟨r,hr,he⟩ := maximize μ (fun s t ↦ |Law E F s t - 𝔼 u, Law E F s u|) hμ
  have ht (t : Ks) : 0 ≤ second μ t := Finset.sum_nonneg fun s _ ↦ hμ s t
  have hs := separate k hd h E F hf (second μ) ht r (fun _ ↦ ())
    (fun s t a b _ ↦ hc _ _ _ _ (hr s a) (hr t b))
  rw [Fintype.card_unit] at hs
  exact he.trans hs

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedCoupling
