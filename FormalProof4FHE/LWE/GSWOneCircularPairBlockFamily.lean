import FormalProof4FHE.LWE.GSWOneCircularPairBlockGame

/-! # Fixed-pair approximation in a smaller dimension for the full stored-key game -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters Security StoredParity

variable {d l r : ℕ → ℕ} (u v : ∀ k, Fin (d k))
  (S : ∀ k, Solver (modulus k) (d k) (r k))
  (e : ∀ k, Fin (d k) ⊕ Fin (l k) ≃ Fin (dimension k))
  (A : ∀ k, Candidate k)

def samples (d r : ℕ → ℕ) (k : ℕ) := (d k).choose 2 * (1+r k) + count k

def challenge (k : ℕ) := trial (u k) (v k) (cutoff k) (S k) (e k)
  (native k) (publicSamples k) (wideRadius k) (retries k) (verifier A k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (samples d r k) (narrow k))
    (challenge u v S e A k)

noncomputable def successRate (k : ℕ) :=
  (rate (narrow k) (u k) (v k) (cutoff k) (tolerance k) (S k)).toReal

theorem finite (k : ℕ) (hk : 3 ≤ k) (hu : u k ≠ v k) :
    (successRate u v S k)^((d k).choose 2) * WeakCompiler.chance A k ≤
      cost u v S e A k + (1/2:ℝ)^k + overhead (count k) k := by
  have hq : 2 ∣ modulus k := by
    rw [modulus]
    exact dvd_pow_self _ (by simp [scale])
  have hr := real_le (fresh k) (native k) (publicSamples k) (wideRadius k) (A k) (fresh_bound k)
  refine (mul_le_mul_of_nonneg_left hr (pow_nonneg ENNReal.toReal_nonneg _)).trans ?_
  refine (upper (u k) (v k) (cutoff k) (tolerance k) (S k) (e k) (native k)
    (publicSamples k) (narrow k) (narrowPrecision k) (wideRadius k) (retries k)
    (verifier A k) hq hu rfl (Product.scale_bound k hk) (narrow_support_bound k)).trans ?_
  exact add_le_add (add_le_add le_rfl ((false_positive (native k) (publicSamples k)
    (wideRadius k) (A k)).trans (margin k (by omega)))) le_rfl

variable (D : ∀ k, ViewObserver k)

theorem circular (P : Polynomial ℕ)
    (hu : ∀ᶠ k in Filter.atTop, u k ≠ v k)
    (hp : ∀ᶠ k in Filter.atTop, 1 ≤ ((P.eval k : ℕ) : ℝ) * (successRate u v S k)^((d k).choose 2))
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (cost u v S e (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine circular_of_search D hz fun j ↦ ?_
  let A := WeakCompiler.candidate D j
  have ht := negligible_ofReal_add (negligible_ofReal_add (hc j)
    DiscreteGaussianTail.half_pow_negligible) native_overhead_negligible
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul ht P)
  filter_upwards [hu, hp, Filter.eventually_ge_atTop 3] with k h h' hk
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (le_mul_of_one_le_left (WeakCompiler.chance_nonneg A k) h').trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (finite u v S e A k hk h) (Nat.cast_nonneg _)

noncomputable def failure (k : ℕ) :=
  Pr[fails (u k) (v k) (S k) (cutoff k) (tolerance k) |
    instanceDraw (d k) (r k) (narrow k)].toReal

theorem rate_eq (k : ℕ) : successRate u v S k = 1 - failure u v S k := by
  have ht := congrArg ENNReal.toReal (probEvent_compl
    (instanceDraw (d k) (r k) (narrow k))
    (fails (u k) (v k) (S k) (cutoff k) (tolerance k)))
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top,
    probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  exact eq_sub_of_add_eq' ht

theorem threshold (k N : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : 0 ≤ x) (hf : x ≤ 1)
    (he : 2 * ((N:ℝ) + layers k) * x ≤ layers k) :
    1 ≤ (((Polynomial.X+1 : Polynomial ℕ).eval k : ℕ) : ℝ) * (1-x)^N := by
  let L := layers k
  have hl : 0 < L := Nat.log_pos (by decide) (by omega)
  have hn : N ≤ (N/L+1)*L := by
    rw [Nat.add_mul, one_mul, Nat.mul_comm _ L]
    have hd := Nat.div_add_mod N L
    have hm := Nat.mod_lt N hl
    omega
  have ht : 2 * ((N/L+1:ℕ):ℝ) * x ≤ 1 := by
    apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ) by exact_mod_cast hl)
    rw [one_mul, mul_right_comm, mul_assoc (2:ℝ) _ (L:ℝ)]
    have hb : ((N/L+1:ℕ):ℝ) * L ≤ (N:ℝ) + L := by
      exact_mod_cast (show (N/L+1)*L ≤ N+L by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
      hx).trans he
  refine (grouped hx hf hn ht).trans
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sub_nonneg.mpr hf) _))
  have hpow : 2^L ≤ (Polynomial.X+1 : Polynomial ℕ).eval k := by
    simpa [L, layers] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  exact_mod_cast hpow

theorem logarithmic (hu : ∀ᶠ k in Filter.atTop, u k ≠ v k)
    (hp : ∀ᶠ k in Filter.atTop, 2 * (((d k).choose 2 : ℝ) + layers k) *
      failure u v S k ≤ layers k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (cost u v S e (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine circular u v S e D (Polynomial.X+1) hu ?_ hz hc
  filter_upwards [hp, Filter.eventually_ge_atTop 1] with k he hk
  have hf : failure u v S k ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probEvent_le_one
  rw [rate_eq]
  exact threshold k _ hk _ ENNReal.toReal_nonneg hf he

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh.Block
