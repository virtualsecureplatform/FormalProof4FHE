import FormalProof4FHE.LWE.GSWOneCircularPairedCouplingMarginals
import FormalProof4FHE.LWE.GSWOneCircularFreshSphereCount

/-! # Uniform marginals, arbitrary lists and Hamming spheres -/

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

/-! ## An arbitrary list of second keys for each first key -/

section

variable (k : ℕ)
local notation "N" => dimension k
variable {d : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "Box" => NativeTranspose.Interior k
local notation "Test" => NativeCoupled.Test k
local notation "Wires" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))
local notation "Law" => NativeCoupled.sample (medium k)
local notation "half" k:arg => (1/2:ℝ)^k
local notation "Pair" => Bits (dimension k) → Bits (dimension k) → ℝ

local notation "Card" => (Fintype.card (Bits (dimension k)):ℝ)
local notation "mass" => Unit → Bits (dimension k) → Bits (dimension k) → Bits (dimension k) → ℝ

noncomputable def prior (p : Pair) : mass :=
  fun _ i s t ↦ if i = s then p s t / Card else 0

theorem prior_left (p : Pair) (hp : ∀ s, ∑ t, p s t = 1) (a : Unit) (s : Ks) :
    left k (prior k p) a s = 1/Card := by
  simp [left,prior,← Finset.sum_div,hp]

theorem prior_right (p : Pair) (a : Unit × Ks) (t : Ks) :
    right k (prior k p) a t = p a.2 t / Card := by
  simp [right,second,prior]

theorem prior_const (p : Pair) (i : Ks) (E : Box) (F : Test) :
    Constant k (prior k p () i) E F := by
  intro s t s' t' hs ht
  have h : i = s := by
    by_contra h
    exact hs (by simp [prior,h])
  have h' : i = s' := by
    by_contra h'
    exact ht (by simp [prior,h'])
  rw [← h,← h']

theorem prior_error (p : Pair) (E : Box) (F : Test) :
    error k (prior k p) (fun _ ↦ E) (fun _ ↦ F) =
      𝔼 s, ∑ t, p s t * |Law E F s t - uniform E F| := by
  rw [error,Fintype.sum_unique,Finset.sum_comm,Fintype.expect_eq_sum_div_card]
  refine Eq.trans (Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm) ?_
  simp only [prior,ite_mul,zero_mul,Fintype.sum_ite_eq',div_mul_eq_mul_div,← Finset.sum_div]

theorem kernel {m : ℕ} {γ : ℝ} (h : Secure k d m γ) (hd : reserve k d ≤ N)
    (p : Pair) (h0 : ∀ s t, 0 ≤ p s t) (hp : ∀ s, ∑ t, p s t = 1)
    (hb : ∀ s t, p s t ≤ half (reserve k d))
    (E : Box) (F : Test) (hf : Mixture Wires F m) :
    (𝔼 s, ∑ t, p s t * |Law E F s t - uniform E F|) ≤ γ := by
  rw [← prior_error]
  refine h Unit (Bits N) (prior k p) ?_ (fun _ ↦ 1/Card)
    (fun _ ↦ half (reserve k d)/Card) ?_ ?_ ?_ ?_ (fun _ ↦ E) (fun _ ↦ F)
    (fun _ ↦ hf) (fun _ i ↦ prior_const k p i E F)
  · intro a i s t
    rw [prior]
    split
    · exact div_nonneg (h0 s t) (by positivity)
    exact le_rfl
  · refine FreshEntropy.of_cap k _ _ ?_ ?_ ?_
    · intro a s
      rw [prior_left k p hp]
      positivity
    · rw [Fintype.sum_unique]
      simp_rw [prior_left k p hp]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div,div_self (by positivity)]
    exact fun a s ↦ (prior_left k p hp a s).le
  · refine FreshEntropy.of_cap k _ _ ?_ ?_ ?_
    · intro a t
      rw [prior_right]
      exact div_nonneg (h0 _ _) (by positivity)
    · rw [Fintype.sum_prod_type,Fintype.sum_unique]
      simp only [prior_right,← Finset.sum_div,hp]
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,div_self (by positivity)]
    intro a t
    rw [prior_right]
    exact div_le_div_of_nonneg_right (hb _ _) (by positivity)
  · rw [Fintype.sum_unique,FreshLabels.card_keys,div_pow,one_pow]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hd)
  rw [Fintype.sum_prod_type,Fintype.sum_unique,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    mul_div_cancel₀ _ (by positivity)]

theorem lists {m : ℕ} {γ : ℝ} (h : Secure k d m γ)
    (A : Ks → Finset (Ks)) (hA : ∀ s, 2^reserve k d ≤ (A s).card)
    (E : Box) (F : Test) (hf : Mixture Wires F m) :
    (𝔼 s, 𝔼 t ∈ A s, |Law E F s t - uniform E F|) ≤ γ := by
  have hc : Fintype.card (Bits N) = 2^N := by simp [Bits]
  have hd := (hA (fun _ ↦ false)).trans (Finset.card_le_univ _)
  rw [hc] at hd
  have hr := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd
  have hh := FreshLabels.allowed k (reserve k d) (2^reserve k d) A
    (by positivity) hA (by rw [hc])
  have hb (s t : Ks) : FreshLabels.weights A s t ≤ half (reserve k d) := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,div_pow,one_pow,one_div,inv_pow] using hh.cap s t
  have ht := kernel k h hr (FreshLabels.weights A) hh.nonneg hh.normalized hb E F hf
  simpa only [FreshLabels.average] using ht

end

/-! ## Any joint distribution with uniform binary marginals -/

section

variable (k : ℕ)
local notation "N" => dimension k
variable {d : ℕ}
local notation "Ks" => Bits (dimension k)
local notation "Test" => NativeCoupled.Test k
local notation "Wires" => NativeCoupled.joint (batch (modulus k) (dimension k)
  ((dimension k+1)*count k) (width k))
local notation "Law" => NativeCoupled.sample (medium k)
local notation "half" k:arg => (1/2:ℝ)^k
local notation "Weights" => Bits (dimension k) → ℝ
local notation "Pair" => Bits (dimension k) → Bits (dimension k) → ℝ

local notation "Card" => (Fintype.card (Bits (dimension k)):ℝ)

theorem flat {J : Type} [Unique J] [Fintype J] (μ : J → Weights)
    (hu : ∀ a s, μ a s = 1/Card) : Source k μ (fun _ ↦ 1/Card) := by
  refine FreshEntropy.of_cap k _ _ ?_ ?_ (fun a s ↦ (hu a s).le)
  · intro a s
    rw [hu]
    positivity
  rw [Fintype.sum_unique]
  simp_rw [hu]
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one_div,div_self (by positivity)]

theorem flat_cost {J : Type} [Unique J] [Fintype J] (hd : reserve k d ≤ N) :
    (∑ _ : J, 1/Card) ≤ half (reserve k d) := by
  rw [Fintype.sum_unique,FreshLabels.card_keys,div_pow,one_pow]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hd)

/-- Both marginals are uniform, with no hypothesis on the conditional
law of one key given the other. The interior masks are exact transposes. -/
theorem coupling {m : ℕ} {γ : ℝ} (h : Secure k d m γ) (hd : reserve k d ≤ N)
    (p : Pair) (h0 : ∀ s t, 0 ≤ p s t) (hp : ∀ s, ∑ t, p s t = 1)
    (hq : ∀ t, ∑ s, p s t = 1) (F : Test) (hf : Mixture Wires F m) :
    (𝔼 s, ∑ t, p s t * |Law 0 F s t - uniform 0 F|) ≤ γ := by
  let μ : Unit → Unit → Pair := fun _ _ s t ↦ p s t / Card
  have hl (a : Unit) (s : Ks) : left k μ a s = 1/Card := by
    rw [left,Fintype.sum_unique]
    simp only [μ,← Finset.sum_div,hp]
  have hr (a : Unit × Unit) (t : Ks) : right k μ a t = 1/Card := by
    simp only [right,second,μ,← Finset.sum_div,hq]
  have he (a i : Unit) : Constant k (μ a i) 0 F :=
    fun s _ t _ _ _ ↦ PairedCompression.covers_zero F s t rfl
  let _inst : Unique (Unit × Unit) := ⟨⟨((),())⟩,fun _ ↦ rfl⟩
  have hh := h Unit Unit μ (fun _ _ s t ↦ div_nonneg (h0 s t) (by positivity))
    _ _ (flat k (left k μ) hl) (flat k (right k μ) hr)
    (flat_cost k hd) (flat_cost k hd) (fun _ ↦ 0) (fun _ ↦ F) (fun _ ↦ hf) he
  rw [error,Fintype.sum_unique,Fintype.sum_unique] at hh
  rw [Fintype.expect_eq_sum_div_card]
  simpa only [μ,div_mul_eq_mul_div,← Finset.sum_div] using hh

theorem permutation {m : ℕ} {γ : ℝ} (h : Secure k d m γ) (hd : reserve k d ≤ N)
    (e : Ks ≃ Ks) (F : Test) (hf : Mixture Wires F m) :
    (𝔼 s, |Law 0 F s (e s) - uniform 0 F|) ≤ γ := by
  let p : Pair := fun s t ↦ if e s = t then 1 else 0
  have hr (t : Ks) : ∑ s, p s t = 1 := by
    simp only [p,← Equiv.eq_symm_apply,Fintype.sum_ite_eq']
  have hh := coupling k h hd p (fun s t ↦ by unfold p; split <;> norm_num)
    (fun s ↦ by simp [p]) hr F hf
  simpa only [p,ite_mul,one_mul,zero_mul,Fintype.sum_ite_eq] using hh

end

/-! ## Nearby second keys with the entire gadget translation -/

section

open FreshSphere (order sphere)
open Switch.Slice.Partial.Graph.Owners.Combined.Active (size_eq)

section

variable (k : ℕ)
local notation "N" => dimension k
variable {d : ℕ}
local notation "Test" => NativeCoupled.Test k

local notation "R" => reserve k (twoWidths k)

def distance := R / order k + 1

theorem reserve_le (hk : 16 ≤ k) : R ≤ 3 * (k+1)^4 := by
  have hu : order k < k+1 := Nat.log_lt_self 2 (Nat.succ_ne_zero k)
  have ht : Nat.clog 2 (N+1) ≤ 6*(k+1) := (FreshSphere.cost k).trans (by omega)
  have hW : width k = (k+1)^2 := rfl
  rw [reserve,FreshEntropy.reserve,twoWidths,hW]
  refine le_trans (Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ ht) _) _) ?_
  have ha := Nat.mul_le_mul_right ((k+1)^3) (show 14 ≤ k+1 by omega)
  have hb : k+1 ≤ (k+1)^3 := Nat.le_self_pow (by decide) _
  nlinarith only [ha,hb]

theorem room (hk : 16 ≤ k) : R ≤ N := by
  refine (reserve_le k hk).trans ?_
  rw [size_eq,pow_succ _ 4,mul_comm _ (k+1),← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem short (hk : 16 ≤ k) :
    distance k * order k ≤ 4*(k+1)^4 ∧ distance k ≤ (k+1)^4 := by
  have ho : 4 ≤ order k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hx : order k ≤ (k+1)^4 :=
    (Nat.log_lt_self 2 (Nat.succ_ne_zero k)).le.trans (Nat.le_self_pow (by decide) _)
  have ht : distance k * order k ≤ 4*(k+1)^4 := by
    rw [distance,add_mul,one_mul]
    have hh := (Nat.div_mul_le_self R (order k)).trans (reserve_le k hk)
    omega
  have hh := Nat.mul_le_mul_left (distance k) ho
  exact ⟨ht,by omega⟩

theorem choices (hk : 16 ≤ k) : 2^R ≤ (dimension k).choose (distance k) := by
  have ho : 4 ≤ order k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hx : R ≤ order k * distance k := by
    rw [distance,mul_add,mul_one]
    have := Nat.mod_add_div R (order k)
    have := Nat.mod_lt R (show 0 < order k by omega)
    omega
  refine (Nat.pow_le_pow_right (by decide : 0 < 2) hx).trans ?_
  rw [pow_mul]
  apply FreshSphere.choose_lower
  have ht := (short k hk).2
  have hu := Nat.mul_le_mul ht (show 2^order k ≤ k+1 from Nat.pow_log_le_self 2 (by omega))
  have hv := Nat.pow_le_pow_right (Nat.succ_pos k) (by decide : 4 ≤ 5)
  rw [size_eq]
  rw [← pow_succ] at hu
  change distance k * 2^order k ≤ (k+1)^5 at hu
  change (k+1)^4 ≤ (k+1)^5 at hv
  omega

end

open NativeLinearHint (signals offset)

/-- The second key is uniform at distance j from the first key.
One negligible function works for all allowed j, translations and tests. -/
theorem nearby (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ᶠ i in atTop, ∀ j, distance i ≤ j → j + distance i ≤ dimension i →
        ∀ (E : NativeTranspose.Interior i) (F : NativeCoupled.Test i),
        Mixture (signals i) F (P.eval i) →
        (𝔼 s, 𝔼 t ∈ sphere s j, |sample (medium i) E F s t - uniform E F|) ≤ γ i := by
  obtain ⟨γ,hγ,h⟩ := two_widths hl P
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h,eventually_ge_atTop 16] with i hi hk
  intro j hj hr E F hf
  refine lists i hi (fun s ↦ sphere s j) ?_ E F hf
  intro s
  rw [FreshSphere.card]
  exact (choices i hk).trans (FreshSphere.band hj hr)

/-- The public translation is exactly the one in the self-key conversion. -/
theorem gadget (hl : Hard twoWidths) (P : Polynomial ℕ)
    (j : ℕ → ℕ) (hj : ∀ᶠ i in atTop, distance i ≤ j i ∧ j i + distance i ≤ dimension i)
    (F : ∀ i, NativeCoupled.Test i) (hf : NativeLinearHint.Efficient F P) :
    negligible (fun i ↦ ENNReal.ofReal
      (𝔼 s, 𝔼 t ∈ sphere s (j i), |sample (medium i) (offset i) (F i) s t -
        uniform (offset i) (F i)|)) := by
  obtain ⟨γ,hγ,h⟩ := nearby hl P
  refine negligible_of_eventuallyLE ?_ hγ
  filter_upwards [h,hj] with i hi hh
  exact ENNReal.ofReal_le_ofReal (hi _ hh.1 hh.2 _ _ (hf i))

theorem exact_transpose (hl : Hard twoWidths) (P : Polynomial ℕ) :
    ∃ γ : ℕ → ℝ, negligible (fun i ↦ ENNReal.ofReal (γ i)) ∧
      ∀ᶠ i in atTop, ∀ p : Bits (dimension i) → Bits (dimension i) → ℝ,
        (∀ s t, 0 ≤ p s t) → (∀ s, ∑ t, p s t = 1) → (∀ t, ∑ s, p s t = 1) →
        ∀ F, Mixture (signals i) F (P.eval i) →
        (𝔼 s, ∑ t, p s t * |sample (medium i) 0 F s t - uniform 0 F|) ≤ γ i := by
  obtain ⟨γ,hγ,h⟩ := two_widths hl P
  refine ⟨γ,hγ,?_⟩
  filter_upwards [h,eventually_ge_atTop 16] with i hi hk
  exact coupling i hi (room i hk)

end

end FormalProof4FHE.LWE.GSWOneCircular.PairedCoupling
