import FormalProof4FHE.LWE.GSWOneCircularPairJoint

/-! # A logarithmic relaxation of the fixed-pair error threshold -/

open OracleComp
open scoped FormalProof4FHE ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
open GSWQuadraticPreimageParameters RecursiveQuadraticParameters Security

variable {r : ℕ → ℕ} (H : ∀ k, Algorithm k (r k))

def helpers (r : ℕ → ℕ) (k : ℕ) := (dimension k).choose 2 * (1+r k)

def plan (k : ℕ) : WeakCompiler.Plan k (helpers r k) :=
  Product.compiler (native k) (publicSamples k) (cutoff k)
    (build (first k) (second k) (cutoff k) (H k))

theorem pair_lower (k : ℕ) (hk : 3 ≤ k) :
    (1 - (pairError H k).toReal)^((dimension k).choose 2) ≤
      WeakCompiler.probability (plan H) k := by
  have hq : 2 ∣ modulus k := by
    rw [modulus]
    exact dvd_pow_self _ (by simp [scale])
  have ht := congrArg ENNReal.toReal (probEvent_compl
    (instanceDraw (dimension k) (r k) (narrow k))
    (fails (first k) (second k) (H k) (cutoff k) (tolerance k)))
  rw [ENNReal.toReal_add probEvent_ne_top probEvent_ne_top,
    probFailure_eq_zero, tsub_zero, ENNReal.toReal_one] at ht
  rw [show 1 - (pairError H k).toReal = (rate (narrow k) (first k) (second k)
    (cutoff k) (tolerance k) (H k)).toReal from (eq_sub_of_add_eq' ht).symm]
  exact lower (narrow k) (first k) (second k) (cutoff k) (tolerance k) (H k)
    (native k) (publicSamples k) (narrowPrecision k) hq (distinct k) rfl
    (Product.scale_bound k hk) (narrow_support_bound k)

theorem grouped {N L B : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (he : ε ≤ 1)
    (hc : N ≤ B*L) (hb : 2*(B:ℝ)*ε ≤ 1) :
    1 ≤ (2:ℝ)^L * (1-ε)^N := by
  have h := one_add_mul_le_pow (by linarith : -2 ≤ -ε) B
  rw [← sub_eq_add_neg] at h
  have ht : 1 ≤ 2 * (1-ε)^B := by linarith
  have hl := one_le_pow₀ ht (n := L)
  rw [mul_pow, ← pow_mul] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (sub_nonneg.mpr he) (by linarith) hc) (by positivity))

theorem sufficient (P : Polynomial ℕ)
    (h : ∀ᶠ k in Filter.atTop, ∃ B L : ℕ, (dimension k).choose 2 ≤ B*L ∧
      2^L ≤ P.eval k ∧ 2*(B:ℝ)*(pairError H k).toReal ≤ 1) :
    WeakCompiler.Sufficient (plan H) P := by
  unfold WeakCompiler.Sufficient
  filter_upwards [h, Filter.eventually_ge_atTop 3] with k hk hk'
  obtain ⟨B,L,hn,hp,hb⟩ := hk
  have he : (pairError H k).toReal ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top probEvent_le_one
  exact (grouped ENNReal.toReal_nonneg he hn hb).trans (mul_le_mul
    (by exact_mod_cast hp) (pair_lower H k hk') (pow_nonneg (sub_nonneg.mpr he) _) (by positivity))

theorem circular_of_pair (D : ∀ k, ViewObserver k) (P : Polynomial ℕ)
    (h : ∀ᶠ k in Filter.atTop, ∃ B L : ℕ, (dimension k).choose 2 ≤ B*L ∧
      2^L ≤ P.eval k ∧ 2*(B:ℝ)*(pairError H k).toReal ≤ 1)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (WeakCompiler.cost (plan H) (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) :=
  WeakCompiler.circular (plan H) D P (sufficient H P h) hz hc

def layers (k : ℕ) := Nat.log 2 (k+1)

theorem logarithmic (D : ∀ k, ViewObserver k)
    (h : ∀ᶠ k in Filter.atTop, 2 * (((dimension k).choose 2 : ℝ) + layers k) *
      (pairError H k).toReal ≤ layers k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hc : ∀ j, negligible (fun k ↦ ENNReal.ofReal
      (WeakCompiler.cost (plan H) (WeakCompiler.candidate D j) k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) := by
  refine circular_of_pair H D (Polynomial.X + 1) ?_ hz hc
  filter_upwards [h, Filter.eventually_ge_atTop 1] with k he hk
  let N := (dimension k).choose 2
  let L := layers k
  have hl : 0 < L := Nat.log_pos (by decide) (by omega)
  refine ⟨N / L + 1, L, ?_, ?_, ?_⟩
  · rw [Nat.add_mul, one_mul, Nat.mul_comm _ L]
    have hd := Nat.div_add_mod N L
    have hm := Nat.mod_lt N hl
    change N ≤ _
    omega
  · simpa [L, layers] using Nat.pow_log_le_self 2 (Nat.succ_ne_zero k)
  apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ) by exact_mod_cast hl)
  rw [one_mul, mul_right_comm, mul_assoc (2:ℝ) _ (L:ℝ)]
  have hb : ((N/L+1:ℕ):ℝ) * L ≤ (N:ℝ) + L := by
    exact_mod_cast (show (N/L+1)*L ≤ N+L by
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2))
    ENNReal.toReal_nonneg).trans he

end FormalProof4FHE.LWE.GSWOneCircular.Pair.Refresh
