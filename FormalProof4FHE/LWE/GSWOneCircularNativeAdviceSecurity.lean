import FormalProof4FHE.LWE.GSWOneCircularNativeAdvicePlan

/-! # Security with a bounded summary of the entire normalized key -/

open scoped BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.NativeAdvice
open Prediction NativeMoment
open NativeCube (mean_power)
open NativeBias (sampleAt)

section

variable {n u a b g k m : ℕ}

def Price (n u a b g k : ℕ) : Prop :=
  (n.choose u * 2^b) * 2^(2^(2*a)*(2*g+k)) ≤ 2^(a*u)

theorem small (h : n.choose u * 2^b * 2^(m*(2*g+k)) ≤ 2^(a*u)) :
    ((2:ℝ)^g)^m * (((n.choose u : ℝ)*2^b) * (((2:ℝ)^g)^(m-1) * (1/(2:ℝ)^a)^u)) ≤
      ((1/2:ℝ)^k)^m := by
  calc
    _ ≤ ((2:ℝ)^g)^m * (((n.choose u : ℝ)*2^b) * (((2:ℝ)^g)^m * (1/(2:ℝ)^a)^u)) := by
      have hu : (1:ℝ) ≤ 2^g := one_le_pow₀ (by norm_num)
      gcongr
      omega
    _ = ((n.choose u : ℝ)*2^b) * (2:ℝ)^(g*m+g*m) / 2^(a*u) := by
      rw [pow_add,pow_mul,pow_mul,div_pow,one_pow]
      ring
    _ ≤ _ := by
      rw [← pow_mul,div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,
        mul_assoc ((n.choose u : ℝ)*2^b),← pow_add,show g*m+g*m+k*m = m*(2*g+k) by ring]
      exact_mod_cast h

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot square_bound)
open NativeOrientation (PairTest maskedGap randomGap unpacked normal select)
open NativeProtocol (undo)
open NativeBias (orbitBits)
open GSWStoredSecurityView GSWMixedStoredView
open BooleanRestriction (bitValue value_abs)
open NativeHybrid (Accurate)
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => NativeAux.bits k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

theorem menu_accurate {a u b : ℕ} (ha : 0 < a) (hp : Price N u a b g k)
    {F : Scores} (hf : Menu u b F) :
    Accurate k (2*a) F ((1/2:ℝ)^k) := by
  intro Y
  unfold NativeHybrid.error
  apply le_of_pow_le_pow_left₀ (by positivity : 2^(2*a) ≠ (0:ℕ)) (by positivity)
  refine (compare a ha (image_covers k _) _ (NativeCube.representative k (2*a)) Y F hf).trans ?_
  rw [NativeAux.image_card,Nat.cast_pow,Nat.cast_ofNat]
  exact small hp

end

end

/-! ## Mixtures and a shift depending on the input batch -/

section

variable {n u a b : ℕ} {I : Type} [Fintype I] {X : Type}
local notation "Tests" => X → Bits n → ℝ

theorem Menu.flip {F : Tests} (h : Menu u b F) (p : X → Bits n) :
    Menu u (n+b) (fun x s ↦ F x (Parity.combine s (p x))) := by
  obtain ⟨R,hR,V,hc,hv,hl⟩ := h
  refine ⟨Bits n × R,inferInstance,fun i s ↦ V i.2 (Parity.combine s i.1),
    ?_,fun _ _ ↦ hv _ _,?_⟩
  · rw [Fintype.card_prod,pow_add]
    have hcard : Fintype.card (Bits n) = 2^n := by simp [Bits]
    rw [hcard]
    exact Nat.mul_le_mul_left _ hc
  intro x
  obtain ⟨L,hL⟩ := hl x
  refine ⟨fun s ↦ ((L (Parity.combine s (p x))).1,p x,(L (Parity.combine s (p x))).2),
    fun s ↦ ⟨?_,(hL _).2⟩⟩
  intro y hy
  have he : L (Parity.combine y (p x)) = L (Parity.combine s (p x)) :=
    (hL _).1 _ fun j hj ↦ congrArg (fun d ↦ d ^^ p x j) (hy j hj)
  simp only [he]

theorem Mixed.flip {F : Tests} (h : Mixed u b F) (p : X → Bits n) :
    Mixed u (n+b) (fun x s ↦ F x (Parity.combine s (p x))) := by
  obtain ⟨R,hR,w,B,hp,hs,hb,he⟩ := h
  exact ⟨R,hR,w,fun r x s ↦ B r x (Parity.combine s (p x)),hp,hs,
    fun r ↦ (hb r).flip p,fun x s ↦ he x _⟩

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot square_bound)
open NativeOrientation (PairTest maskedGap randomGap unpacked normal select)
open NativeProtocol (undo)
open NativeBias (orbitBits)
open GSWStoredSecurityView GSWMixedStoredView
open BooleanRestriction (bitValue value_abs)
open NativeHybrid (Accurate)
variable (k : ℕ)
local notation "N" => dimension k
local notation "g" => NativeAux.bits k
local notation "Scores" => HelperEntropy.Observation k → Bits (dimension k) → ℝ

open NativeBias (correlated independentMean)
open NativeHybrid (error)
open NativeCube (lowBits)

theorem mixed_accurate {a u b : ℕ} (ha : 0 < a) (hc : Price N u a b g k)
    {F : Scores} (hf : Mixed u b F) :
    Accurate k (2*a) F ((1/2:ℝ)^k) := by
  intro Y
  obtain ⟨R,hR,p,B,hp,hs,hb,he⟩ := hf
  calc
    _ ≤ ∑ r, p r * error k (lowBits k (2*a)) (fun T z ↦ B r (Y T z)) := by
      simp only [error,correlated,independentMean,he,Finset.expect_sum_comm,
        ← Finset.mul_expect,← Finset.sum_sub_distrib,← mul_sub]
      simp only [Finset.mul_expect,← Finset.expect_sum_comm]
      refine Finset.expect_le_expect fun s _ ↦ ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      exact Finset.sum_le_sum fun i _ ↦ (by rw [abs_mul,abs_of_nonneg (hp i)])
    _ ≤ ∑ r, p r * (1/2:ℝ)^k := Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left (menu_accurate k ha hc (hb r) Y) (hp r)
    _ = _ := by rw [← Finset.sum_mul,hs,one_mul]

end

end

/-! ## Security for decisions with access to the entire vector -/

section

open OracleComp Filter
open scoped FormalProof4FHE ENNReal
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open StoredParity.Circuit StoredParity.Circuit.Correction
open StoredParity.Circuit.Correction.Worst.Padding
open Mini.Remix (atRoot square_bound)
open NativeOrientation (PairTest maskedGap randomGap unpacked normal select)
open NativeProtocol (undo)
open NativeBias (orbitBits)
open GSWStoredSecurityView GSWMixedStoredView
open BooleanRestriction (bitValue value_abs)

variable (k : ℕ)

def capacity (i : ℕ) := (order i - 1)*dimension i
def summary (i : ℕ) := (order i - 2)*dimension i

theorem order_grows (c : ℕ) : ∀ᶠ i in atTop, c ≤ order i := by
  filter_upwards [Mini.Remix.grows.eventually (eventually_ge_atTop (2^(c+3)))] with i hi
  have h := Nat.le_log_of_pow_le Nat.one_lt_two (show 2^(c+3) ≤ atRoot i from hi)
  unfold order
  omega

theorem capacity_price : ∀ᶠ i in atTop,
    Price (dimension i) (dimension i) (order i) (capacity i) (NativeAux.bits i) i := by
  filter_upwards [vanishing 1] with i hi
  rw [one_mul] at hi
  have h := NativeMoment.valid i
  rw [Price,Nat.choose_self,one_mul,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have ht := h.2.2.2.trans hi
  rw [capacity,Nat.sub_mul,one_mul]
  have hn := Nat.mul_le_mul_right (dimension i) (show 1 ≤ order i from h.1)
  rw [one_mul] at hn
  omega

theorem summary_price : ∀ᶠ i in atTop,
    Price (dimension i) (dimension i) (order i) (dimension i + summary i) (NativeAux.bits i) i := by
  filter_upwards [capacity_price,order_grows 2] with i hi ha
  rwa [summary,← one_add_mul,show 1+(order i-2) = order i-1 by omega]

theorem original_secure (hl : Hard dimension) (P : Polynomial ℕ)
    (D : ∀ i, ViewObserver i) (hd : Small D P) (u b : ℕ → ℕ)
    (h : ∀ᶠ i in atTop,
      Price (dimension i) (u i) (order i) (b i) (NativeAux.bits i) i ∧
      Mixed (u i) (b i) (orbitBits i (undo i (D i)))) :
    negligible (fun i ↦ ENNReal.ofReal (advantage (native i) (dimension i)
      (publicSamples i) (fresh i) (D i))) := by
  apply NativeHybrid.original_secure hl P D hd _ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [h] with i hi
  exact ⟨_,(NativeMoment.valid i).2.1,mixed_accurate i (NativeMoment.valid i).1 hi.1 hi.2⟩

theorem pair_secure (hl : Hard dimension) (P : Polynomial ℕ) (D : PairTest)
    (hd : NativeOrientation.Efficient P D) (u b : ℕ → ℕ)
    (h : ∀ᶠ i in atTop,
      Price (dimension i) (u i) (order i) (dimension i+b i) (NativeAux.bits i) i ∧
      Mixed (u i) (b i) (response i D)) :
    negligible (fun i ↦ ENNReal.ofReal (randomGap i (D i))) := by
  have hs := NativeOrientation.back_size hd
  have hc : ∀ᶠ i in atTop,
      Price (dimension i) (u i) (order i) (dimension i+b i) (NativeAux.bits i) i ∧
      Mixed (u i) (dimension i+b i) (orbitBits i (undo i (D i ∘ unpacked i))) := by
    filter_upwards [h] with i hi
    refine ⟨hi.1,?_⟩
    rw [funext (orbit_eq i D)]
    exact hi.2.flip (select i)
  have hm : negligible (fun i ↦ ENNReal.ofReal (maskedGap i (D i))) := by
    refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
      (negligible_ofReal_add (original_secure hl _ _ hs u (fun i ↦ dimension i+b i) hc)
        NativeFlip.retry_small)
    have he := neg_le_abs _ |>.trans (NativeOrientation.unpacked_gap i (D i))
    linarith
  refine negligible_of_le (fun i ↦ ENNReal.ofReal_le_ofReal ?_)
    (negligible_ofReal_add hm (NativeOrientation.gap_close hl hd))
  linarith [neg_le_abs (maskedGap i (D i) - randomGap i (D i))]

/-- The summary can be computed from the entire normalized key. The
response has access to all supplied bits, with no depth restriction. -/
theorem summary_secure (hl : Hard dimension) (P : Polynomial ℕ) (D : PairTest)
    (hd : NativeOrientation.Efficient P D)
    (h : ∀ᶠ i in atTop, Mixed (dimension i) (summary i) (response i D)) :
    negligible (fun i ↦ ENNReal.ofReal (randomGap i (D i))) := by
  exact pair_secure hl P D hd dimension summary (summary_price.and h)

end

end FormalProof4FHE.LWE.GSWOneCircular.NativeAdvice
