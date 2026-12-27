import FormalProof4FHE.LWE.GSWOneCircularAdaptiveWordsReplay
import FormalProof4FHE.LWE.GSWOneCircularResponseSpreadSecurity

/-! # Quartic query depth for arbitrary additive response words -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical

namespace FormalProof4FHE.LWE.GSWOneCircular.AdaptiveWords
open GSWSampling GSWSelfKey Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters
open Sketch (Vec Bits Mask)
open Sketch.Noisy (depth)
open Sketch (accept Tree adaptive collect)
open AdditiveColumns (atShift change energy)

/-! ## Full stored keys with a budget for the remaining response words -/

section

open PairBalance (test)
open Extrapolate (score)
open BoundedMoment
variable (k : ℕ)
local notation "n" => dimension k
local notation "Y" => Vec (modulus k) (count k)
local notation "Mat" => Sketch.Mask (modulus k) (dimension k) (count k)
local notation "Ks" => Sketch.Bits (dimension k)
local notation "offer" => ViewObserver k
local notation "J" => StoredParity.signal (native k) (publicSamples k)
local notation "adv" => advantage (native k) (dimension k) (publicSamples k) (fresh k)
local notation "obs" => NativeHints.translated k
local notation "Half" => (1/2:ℝ)^k

noncomputable def read (D : offer) (A : Mat) (y : Y) := test k D (A,y)

def Within (r : ℕ) (D : offer) := ∃ d N : ℕ,
  N * (2 * (2^scale k)^d) ≤ 2^r ∧ Observed (read k D) d N

theorem score_eq (D : offer) (s : Ks) (w : Y) :
    score (obs s (0,w)) D = atShift (fresh k) (read k D) s w := by
  simp only [PairBalance.eval,atShift,read,Prod.mk_add_mk,add_zero,expectation,
    ProbComp.sampleIID,FiniteProduct.probOutput_fin_mOfFn,ENNReal.toReal_prod,Sketch.Noisy.mass]
  exact Finset.expect_congr rfl fun A _ ↦ Finset.sum_congr rfl fun e _ ↦ by
    rw [add_right_comm _ e w]

theorem sum_bound (hk : 1 ≤ k) (r : ℕ) (D : offer) (h : Within k r D) (F : Ks → Y) :
    (∑ s, change (fresh k) (read k D) F s ^ 2) ≤ (2:ℝ)^r := by
  obtain ⟨d,N,hN,ho⟩ := h
  have hh := finite (q := modulus k) ⟨retries k,by unfold modulus; rfl⟩ (fresh k)
    (UniformInterval.sample_total _ _ _)
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (Sketch.Noisy.fresh_point k hk) _ ho F
  refine hh.trans ?_
  exact_mod_cast hN

theorem finite_game (hk : 1 ≤ k) (r : ℕ) (D : offer) (h : Within k r D) :
    adv D ^ 2 ≤ (2:ℝ)^r / 2^n := by
  rw [CommonResponse.origin,sq_abs]
  simp only [CommonResponse.gap,CommonResponse.value,Bool.false_eq_true,ite_true,ite_false,
    zero_add,score_eq,← Finset.expect_sub_distrib]
  refine (CommonResponse.jensen (fun s ↦ change (fresh k) (read k D) J s)).trans ?_
  rw [Fintype.expect_eq_sum_div_card]
  have hc : Fintype.card (Ks) = 2^n := by simp [Sketch.Bits]
  rw [hc,Nat.cast_pow,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (sum_bound k hk r D h J) (by positivity)

theorem small (hk : 1 ≤ k) (hn : 2*k ≤ n) (D : offer) (h : Within k (n-2*k) D) :
    adv D ≤ Half := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← ResponseSpread.arithmetic hn,mul_one_div]
  exact finite_game k hk _ D h

theorem of_tree {d r : ℕ} {I C : Type} [Fintype I] [Fintype C] (D : offer)
    (L : I → Y →+ ZMod (modulus k)) (coins : ProbComp C)
    (U : Mat → C → Tree I (ZMod (modulus k)) d)
    (h : adaptive (native k) (publicSamples k) D L coins U)
    (e : ℕ) (he : Fintype.card I ≤ 2^e) (hd : (e + scale k)*d + 1 ≤ r) :
    Within k r D := by
  refine ⟨d,_,?_,adaptive_observed L coins U (read k D) h⟩
  calc
    _ ≤ (2^e)^d * (2 * (2^scale k)^d) := by gcongr
    _ = 2^((e + scale k)*d + 1) := by
      rw [← pow_mul,← pow_mul,pow_succ,add_mul,pow_add]
      ring
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hd

theorem quartic (D : offer) {d : ℕ} {I C : Type} [Fintype I] [Fintype C]
    (L : I → Y →+ ZMod (modulus k)) (coins : ProbComp C)
    (U : Mat → C → Tree I (ZMod (modulus k)) d)
    (h : adaptive (native k) (publicSamples k) D L coins U)
    (he : Fintype.card I ≤ 2^k) (hd : d ≤ depth k) :
    Within k (n-2*k) D := by
  refine of_tree k D L coins U h k he ?_
  have hu := Nat.mul_le_mul_left (k + scale k) hd
  have hr := Sketch.Noisy.room k
  rw [add_mul,add_mul] at hu
  rw [add_mul]
  omega

end

/-! ## Statistical security of the original fresh game for adaptive additive queries -/

section

local notation "Adv" => fun (i : ℕ) (D : ViewObserver i) ↦
  advantage (native i) (dimension i) (publicSamples i) (fresh i) D
local notation "MaskAt" i:arg => Sketch.Mask (modulus i) (dimension i) (count i)
local notation "Y" i:arg => Vec (modulus i) (count i)

theorem original (D : ∀ i, ViewObserver i)
    (h : ∀ᶠ i in atTop, Within i (dimension i-2*i) (D i)) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [h,eventually_ge_atTop 1] with i hi hk
  have hr := Sketch.Noisy.room i
  exact ENNReal.ofReal_le_ofReal (small i hk (by omega) _ hi)

theorem adaptive_secure (D : ∀ i, ViewObserver i)
    {d : ℕ → ℕ} {I C : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (C i)]
    (L : ∀ i, I i → Y i →+ ZMod (modulus i)) (coins : ∀ i, ProbComp (C i))
    (U : ∀ i, MaskAt i → C i → Tree (I i) (ZMod (modulus i)) (d i))
    (h : ∀ᶠ i in atTop, adaptive (native i) (publicSamples i) (D i) (L i) (coins i) (U i))
    (he : ∀ᶠ i in atTop, Fintype.card (I i) ≤ 2^i)
    (hd : ∀ᶠ i in atTop, d i ≤ depth i) :
    negligible (fun i ↦ ENNReal.ofReal (Adv i (D i))) := by
  apply original
  filter_upwards [h,he,hd] with i hx hy hz
  exact quartic i _ _ _ _ hx hy hz

end

end FormalProof4FHE.LWE.GSWOneCircular.AdaptiveWords
