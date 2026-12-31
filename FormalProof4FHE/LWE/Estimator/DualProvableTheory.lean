/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.DualProvable
public import FormalProof4FHE.LWE.Estimator.DualTheory
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Int.ModEq

@[expose] public section

/-!
# Formal Correctness of Ducas–Pulles Dual-Sieve Score Correction & Provable Dual Attacks

Proves the mathematical foundations and real-valued soundness theorems for:
1. **Ducas–Pulles (`ePrint 2023/302` CRYPTO 2023 & `ePrint 2023/1850`)**:
   - `besselXi_alternating_bounds`: exact alternating-series tail bound for the normalized
     Bessel / hypergeometric score function `ξ(α, x) = ₀F₁(; α + 1; -π² x²)` over `ℝ`.
   - `besselXiInterval_contains_of_le_one` & `besselXiInterval_contains_small`: certified
     interval soundness of `DualProvable.besselXiInterval` over `ℝ`.
   - `dp23_positive_score_regime`: Lemma 4 of `ePrint 2023/1850`
     (`r_p · r_sat ≤ e / 2 → (r_p GH(n)) · (r_sat GH(n)) ≤ n / (4π)`).
2. **Pouly–Shen (`ePrint 2023/1508` EUROCRYPT 2024)**:
   - `pouly_shen_separation_margin`: exact score-separation guarantee `gW(e) > gW(e + x) + η`.
   - `pouly_shen_hoeffding_union_bound`: exact Hoeffding + union-bound sample complexity
     `N ≥ (log(2/ε) + n_guess · log q) / (2 δ²) → q^{n_guess} · 2 exp(-2 N δ²) ≤ ε`.
3. **Qu–Xu (`ePrint 2025/859` Asiacrypt 2025)**:
   - `qu_xu_modswitch_congruence_equiv`: exact formalization of Lemma 8 of `ePrint 2025/859`
     characterizing the modulus-switched lattice kernel over `ℤ` / `ZMod p` / `ZMod q`.
   - `qu_xu_crt_unique_recovery`: exact CRT recovery uniqueness modulo coprime primes
     with `∏ p_j > q`.
4. **End-to-End Provable Dual Lower-Bound Soundness**:
   - `thetaZInterval_lo_le`: soundness of the 1D discrete Gaussian sum lower bound via
     exact Poisson summation `ρ_r(ℤ) = r · ρ_{1/r}(ℤ)`.
   - `certifyProvableDualLowerBound_sound`: real-valued soundness of
     `DualProvable.certifyProvableDualLowerBound` over `ℝ` (`decide +kernel` compatible).
-/

namespace FormalProof4FHE.LWE.Estimator

open FormalProof4FHE.LWE.Estimator.Interval
open FormalProof4FHE.LWE.Estimator.DualProvable

/-! ### 1. Ducas–Pulles Bessel / Hypergeometric Score Function `ξ(α, x)` over `ℝ` -/

noncomputable section

/-- Rising factorial (Pochhammer symbol) `(a)_k = ∏_{j=0}^{k-1} (a + j)` over `ℝ`. -/
def pochhammerReal (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => pochhammerReal a k * (a + (k : ℝ))

theorem pochhammerReal_pos {a : ℝ} (ha : 0 < a) : ∀ k : ℕ, 0 < pochhammerReal a k
  | 0 => by simp [pochhammerReal]
  | k + 1 => by
    unfold pochhammerReal
    exact mul_pos (pochhammerReal_pos ha k) (by linarith [Nat.cast_nonneg (α := ℝ) k])

/-- Unsigned `k`-th term `a_k(α, z) = z^k / (k! · (α + 1)_k)` of `₀F₁(; α + 1; -z)`. -/
def besselXiTerm (α z : ℝ) (k : ℕ) : ℝ :=
  z ^ k / ((k.factorial : ℝ) * pochhammerReal (α + 1) k)

theorem besselXiTerm_zero (α z : ℝ) : besselXiTerm α z 0 = 1 := by
  simp [besselXiTerm, pochhammerReal]

theorem besselXiTerm_succ (α z : ℝ) (k : ℕ) :
    besselXiTerm α z (k + 1) =
      besselXiTerm α z k * z / (((k + 1 : ℕ) : ℝ) * (α + 1 + (k : ℝ))) := by
  unfold besselXiTerm
  rw [pochhammerReal, pow_succ, Nat.factorial_succ, div_mul_eq_mul_div, div_div]
  refine congrArg (z ^ k * z / ·) ?_
  push_cast
  ring

theorem besselXiTerm_nonneg {α z : ℝ} (hα : -1 < α) (hz : 0 ≤ z) (k : ℕ) :
    0 ≤ besselXiTerm α z k := by
  unfold besselXiTerm
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hpoch : 0 < pochhammerReal (α + 1) k := pochhammerReal_pos (by linarith) k
  exact div_nonneg (pow_nonneg hz k) (mul_nonneg (le_of_lt hfac) (le_of_lt hpoch))

/-- Geometric decay bound on `besselXiTerm α z` past a threshold `M`. -/
theorem besselXiTerm_tail_le {α z : ℝ} (hα : -1 < α) (hz : 0 ≤ z) {M : ℕ} :
    ∀ j : ℕ,
      besselXiTerm α z (M + j) ≤
        besselXiTerm α z M * (z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)))) ^ j := by
  intro j
  induction j with
  | zero => simp
  | succ k ih =>
    rw [show M + (k + 1) = (M + k) + 1 by omega, besselXiTerm_succ, pow_succ]
    have hdenM : 0 < ((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)) := by
      have h1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
      have h2 : 0 < α + 1 + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
      exact mul_pos h1 h2
    have hdenK : ((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)) ≤
        ((M + k + 1 : ℕ) : ℝ) * (α + 1 + ((M + k : ℕ) : ℝ)) := by
      have h1 : ((M + 1 : ℕ) : ℝ) ≤ ((M + k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ M + k + 1)
      have h2 : α + 1 + (M : ℝ) ≤ α + 1 + ((M + k : ℕ) : ℝ) := by
        have : (M : ℝ) ≤ ((M + k : ℕ) : ℝ) := by exact_mod_cast (by omega : M ≤ M + k)
        linarith
      exact mul_le_mul h1 h2 (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by positivity)
    have hnumNn : 0 ≤ besselXiTerm α z (M + k) * z :=
      mul_nonneg (besselXiTerm_nonneg hα hz _) hz
    have hdivLe :
        besselXiTerm α z (M + k) * z / (((M + k + 1 : ℕ) : ℝ) * (α + 1 + ((M + k : ℕ) : ℝ))) ≤
        besselXiTerm α z (M + k) * z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ))) :=
      div_le_div_of_nonneg_left hnumNn hdenM hdenK
    have hrNn : 0 ≤ z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ))) :=
      div_nonneg hz (le_of_lt hdenM)
    calc
      besselXiTerm α z (M + k) * z / (((M + k + 1 : ℕ) : ℝ) * (α + 1 + ((M + k : ℕ) : ℝ)))
          ≤ besselXiTerm α z (M + k) * z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ))) := hdivLe
      _ = besselXiTerm α z (M + k) * (z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)))) := by ring
      _ ≤ (besselXiTerm α z M * (z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)))) ^ k) *
            (z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)))) :=
          mul_le_mul_of_nonneg_right ih hrNn
      _ = besselXiTerm α z M * ((z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)))) ^ k *
            (z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ))))) := by ring

theorem besselXiTerm_antitone_tail {α z : ℝ} (hα : -1 < α) (hz : 0 ≤ z) {M : ℕ}
    (hstep : z ≤ ((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ))) {k : ℕ} (hk : M ≤ k) :
    besselXiTerm α z (k + 1) ≤ besselXiTerm α z k := by
  rw [besselXiTerm_succ]
  have hdenPos : 0 < ((k + 1 : ℕ) : ℝ) * (α + 1 + (k : ℝ)) := by
    have h1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 < α + 1 + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
    exact mul_pos h1 h2
  have hle : z ≤ ((k + 1 : ℕ) : ℝ) * (α + 1 + (k : ℝ)) := by
    have h1 : ((M + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : M + 1 ≤ k + 1)
    have h2 : α + 1 + (M : ℝ) ≤ α + 1 + (k : ℝ) := by
      have : (M : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith
    exact le_trans hstep (mul_le_mul h1 h2 (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by positivity))
  have hratio : z / (((k + 1 : ℕ) : ℝ) * (α + 1 + (k : ℝ))) ≤ 1 := (div_le_one hdenPos).mpr hle
  calc
    besselXiTerm α z k * z / (((k + 1 : ℕ) : ℝ) * (α + 1 + (k : ℝ)))
        = besselXiTerm α z k * (z / (((k + 1 : ℕ) : ℝ) * (α + 1 + (k : ℝ)))) := by ring
    _ ≤ besselXiTerm α z k * 1 :=
        mul_le_mul_of_nonneg_left hratio (besselXiTerm_nonneg hα hz k)
    _ = besselXiTerm α z k := mul_one _

/-- Exact real normalized Bessel / hypergeometric score function (`ePrint 2023/1850`, §2):
`ξ(α, x) = ₀F₁(; α + 1; -π² x²) = ∑'_{k=0}^∞ (-1)^k · (π² x²)^k / (k! · (α + 1)_k)`. -/
def besselXiReal (α x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * besselXiTerm α (Real.pi ^ 2 * x ^ 2) k

/-- Helper: partial sums of an alternating non-increasing nonnegative sequence stay in `[0, a 0]`. -/
private theorem alt_partial_sum_bounds {a : ℕ → ℝ}
    (hnn : ∀ n, 0 ≤ a n) (hanti : ∀ n, a (n + 1) ≤ a n) (N : ℕ) :
    0 ≤ ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  have h2m : ∀ m : ℕ,
      0 ≤ ∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k ∧
      ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k ≤ a 0 := by
    intro m
    induction m with
    | zero =>
      refine ⟨by simp, by simp⟩
    | succ k ih =>
      constructor
      · rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ]
        have hpair : (-1 : ℝ) ^ (2 * k) * a (2 * k) + (-1 : ℝ) ^ (2 * k + 1) * a (2 * k + 1) =
            a (2 * k) - a (2 * k + 1) := by
          rw [pow_mul, neg_one_sq, one_pow, one_mul, pow_succ, pow_mul, neg_one_sq, one_pow]
          ring
        have hge : 0 ≤ a (2 * k) - a (2 * k + 1) := sub_nonneg.mpr (hanti (2 * k))
        linarith [ih.1]
      · rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, Finset.sum_range_succ,
            Finset.sum_range_succ]
        have hpair : (-1 : ℝ) ^ (2 * k + 1) * a (2 * k + 1) +
            (-1 : ℝ) ^ (2 * k + 1 + 1) * a (2 * k + 1 + 1) =
            -(a (2 * k + 1) - a (2 * k + 2)) := by
          have h1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by
            rw [pow_succ, pow_mul, neg_one_sq, one_pow]; norm_num
          have h2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := by
            rw [pow_succ, h1]; norm_num
          rw [h1, h2]; ring
        have hle : -(a (2 * k + 1) - a (2 * k + 2)) ≤ 0 := by
          linarith [hanti (2 * k + 1)]
        linarith [ih.2]
  rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega]
    refine ⟨(h2m m).1, ?_⟩
    have hsucc : ∑ k ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ k * a k =
        (∑ k ∈ Finset.range (2 * m), (-1 : ℝ) ^ k * a k) + a (2 * m) := by
      rw [Finset.sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    linarith [(h2m m).2, hnn (2 * m)]
  · refine ⟨?_, (h2m m).2⟩
    rw [Finset.sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    linarith [(h2m m).1, hnn (2 * m)]

/-- **Ducas–Pulles Bessel Alternating-Series Tail Bound (`ePrint 2023/1850`)**:
For any `α > -1`, `z ≥ 0`, and truncation index `M` in the strictly decreasing regime
`z < (M + 1) · (α + 1 + M)`, the hypergeometric series `∑' k, (-1)^k · a_k(α, z)` is
summable and its truncation error at `M` is bounded in absolute value by `a_M(α, z)`! -/
theorem besselXi_alternating_bounds {α z : ℝ} (hα : -1 < α) (hz : 0 ≤ z) {M : ℕ}
    (hstep : z < ((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ))) :
    Summable (fun k : ℕ => (-1 : ℝ) ^ k * besselXiTerm α z k) ∧
      |(∑' k : ℕ, (-1 : ℝ) ^ k * besselXiTerm α z k) -
        ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * besselXiTerm α z k| ≤ besselXiTerm α z M := by
  have hdenM : 0 < ((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)) := by
    have h1 : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
    have h2 : 0 < α + 1 + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) M]
    exact mul_pos h1 h2
  set r : ℝ := z / (((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)))
  have hr0 : 0 ≤ r := div_nonneg hz (le_of_lt hdenM)
  have hr1 : r < 1 := (div_lt_one hdenM).mpr hstep
  have htailSum : Summable (fun j : ℕ => (-1 : ℝ) ^ (j + M) * besselXiTerm α z (j + M)) := by
    refine Summable.of_norm_bounded (g := fun j : ℕ => besselXiTerm α z M * r ^ j) ?_ ?_
    · exact (summable_geometric_of_lt_one hr0 hr1).mul_left _
    · intro j
      rw [Nat.add_comm j M, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (besselXiTerm_nonneg hα hz _)]
      exact besselXiTerm_tail_le hα hz j
  have hfullSum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * besselXiTerm α z k) :=
    (summable_nat_add_iff M).mp htailSum
  refine ⟨hfullSum, ?_⟩
  rw [← Summable.sum_add_tsum_nat_add M hfullSum, add_sub_cancel_left]
  have hfac : (∑' j : ℕ, (-1 : ℝ) ^ (j + M) * besselXiTerm α z (j + M)) =
      (-1 : ℝ) ^ M * ∑' j : ℕ, (-1 : ℝ) ^ j * besselXiTerm α z (M + j) := by
    rw [← tsum_mul_left]
    congr 1; ext j; rw [Nat.add_comm j M, pow_add]; ring
  rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hshiftSum : Summable (fun j : ℕ => (-1 : ℝ) ^ j * besselXiTerm α z (M + j)) := by
    have := htailSum.mul_left ((-1 : ℝ) ^ M)
    refine this.congr fun j => ?_
    rw [Nat.add_comm j M, ← mul_assoc, ← pow_add, show M + (M + j) = 2 * M + j by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
  have hlim : Filter.Tendsto
      (fun N => ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * besselXiTerm α z (M + j))
      Filter.atTop (nhds (∑' j : ℕ, (-1 : ℝ) ^ j * besselXiTerm α z (M + j))) :=
    hshiftSum.hasSum.tendsto_sum_nat
  have hbd : ∀ N, 0 ≤ ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * besselXiTerm α z (M + j) ∧
      ∑ j ∈ Finset.range N, (-1 : ℝ) ^ j * besselXiTerm α z (M + j) ≤ besselXiTerm α z M := by
    intro N
    have := alt_partial_sum_bounds (a := fun j => besselXiTerm α z (M + j))
      (fun j => besselXiTerm_nonneg hα hz _)
      (fun j => by
        rw [show M + (j + 1) = (M + j) + 1 by omega]
        exact besselXiTerm_antitone_tail hα hz (le_of_lt hstep) (by omega))
      N
    simpa using this
  have hge0 : 0 ≤ ∑' j : ℕ, (-1 : ℝ) ^ j * besselXiTerm α z (M + j) :=
    ge_of_tendsto' hlim fun N => (hbd N).1
  have hleA : (∑' j : ℕ, (-1 : ℝ) ^ j * besselXiTerm α z (M + j)) ≤ besselXiTerm α z M :=
    le_of_tendsto' hlim fun N => (hbd N).2
  rw [abs_of_nonneg hge0]
  exact hleA

/-- **Soundness of `DualProvable.besselXiInterval` over `ℝ`**:
Whenever `alpha.Contains α`, `xI.Contains x`, `-1 < α`, and `|ξ(α, x)| ≤ 1`,
`besselXiInterval alpha xI terms prec` rigorously encloses `besselXiReal α x`! -/
theorem besselXiInterval_contains_of_le_one {alpha xI : Interval} {α x : ℝ}
    {terms prec : ℕ} (hαI : alpha.Contains α) (hxI : xI.Contains x)
    (hα : -1 < α) (hbd : |besselXiReal α x| ≤ 1) :
    (DualProvable.besselXiInterval alpha xI terms prec).Contains (besselXiReal α x) := by
  have hbdPair : (-1 : ℝ) ≤ besselXiReal α x ∧ besselXiReal α x ≤ 1 := abs_le.mp hbd
  unfold DualProvable.besselXiInterval
  by_cases halpLo : alpha.lo ≤ -1
  · rw [ite_eq_left halpLo]
    exact ⟨by simpa using hbdPair.1, by simpa using hbdPair.2⟩
  rw [ite_eq_right halpLo]
  have halpLoGt : (-1 : ℚ) < alpha.lo := not_le.mp halpLo
  set piX := Interval.mulRound Interval.pi xI prec
  have hpiX : piX.Contains (Real.pi * x) := pi_contains.mulRound hxI prec
  set zRaw := Interval.mulRound piX piX prec
  have hzRaw : zRaw.Contains (Real.pi ^ 2 * x ^ 2) := by
    have := hpiX.mulRound hpiX prec
    rwa [show Real.pi * x * (Real.pi * x) = Real.pi ^ 2 * x ^ 2 by ring] at this
  set z : ℝ := Real.pi ^ 2 * x ^ 2
  have hzNn : 0 ≤ z := by positivity
  set zI : Interval := ⟨max 0 zRaw.lo, max 0 zRaw.hi⟩
  have hzI : zI.Contains z := by
    constructor
    · simp only [zI, Rat.cast_max, Rat.cast_zero]; exact max_le hzNn hzRaw.1
    · simp only [zI, Rat.cast_max, Rat.cast_zero]; exact le_max_of_le_right hzRaw.2
  dsimp only
  set minNeeded : ℕ :=
    max terms ((Interval.ratCeil (zI.hi / max (1 / 16 : ℚ) (alpha.lo + 1))).toNat + 8)
  set M : ℕ := min minNeeded 96
  set thresh : ℚ := ((M + 1 : ℕ) : ℚ) * (alpha.lo + 1 + (M : ℚ))
  by_cases hth : zI.hi ≥ thresh
  · rw [ite_eq_left hth]
    exact ⟨by simpa using hbdPair.1, by simpa using hbdPair.2⟩
  rw [ite_eq_right hth]
  have hstepR : z < ((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)) := by
    have hzLtQ : zI.hi < thresh := not_le.mp hth
    have hzLtR : (zI.hi : ℝ) < (thresh : ℝ) := by exact_mod_cast hzLtQ
    have hthCast : (thresh : ℝ) = ((M + 1 : ℕ) : ℝ) * ((alpha.lo : ℝ) + 1 + (M : ℝ)) := by
      simp only [thresh]; push_cast; ring
    rw [hthCast] at hzLtR
    have hmono : ((M + 1 : ℕ) : ℝ) * ((alpha.lo : ℝ) + 1 + (M : ℝ)) ≤
        ((M + 1 : ℕ) : ℝ) * (α + 1 + (M : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith [hαI.1]) (by positivity)
    exact lt_of_le_of_lt hzI.2 (lt_of_lt_of_le hzLtR hmono)
  let goFn : ℕ → Interval → Interval → Interval × Interval :=
    DualProvable.besselXiInterval.go alpha prec zI M
  have hinv : ∀ (rem : ℕ) (k : ℕ) (termI acc : Interval),
      k + rem = M →
      termI.Contains (besselXiTerm α z k) →
      acc.Contains (∑ j ∈ Finset.range k, (-1 : ℝ) ^ j * besselXiTerm α z j) →
      (goFn k termI acc).1.Contains (∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * besselXiTerm α z j) ∧
        (goFn k termI acc).2.Contains (besselXiTerm α z M) := by
    intro rem
    induction rem with
    | zero =>
      intro k termI acc hk hterm hacc
      have hkEq : k = M := by omega
      subst hkEq
      have hge : M ≥ M := le_refl M
      unfold goFn
      rw [DualProvable.besselXiInterval.go.eq_def]
      simp only [hge, ↓reduceIte]
      exact ⟨hacc, hterm⟩
    | succ r ih =>
      intro k termI acc hk hterm hacc
      have hnotGe : ¬ k ≥ M := by omega
      unfold goFn
      rw [DualProvable.besselXiInterval.go.eq_def]
      simp only [hnotGe, ↓reduceIte]
      have hnextAcc :
          (if k % 2 == 0 then (Interval.add acc termI).roundOut prec
           else (Interval.sub acc termI).roundOut prec).Contains
          (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j * besselXiTerm α z j) := by
        rw [Finset.sum_range_succ]
        by_cases hev : k % 2 = 0
        · have hb : (k % 2 == 0) = true := by simp [hev]
          rw [ite_eq_left hb]
          have hpow : (-1 : ℝ) ^ k = 1 := by
            obtain ⟨q, hq⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
            rw [hq, pow_mul, neg_one_sq, one_pow]
          rw [hpow, one_mul]
          exact (hacc.add hterm).roundOut prec
        · have hb : (k % 2 == 0) = false := by simp [hev]
          rw [ite_eq_right (by simp [hb])]
          have hpow : (-1 : ℝ) ^ k = -1 := by
            obtain ⟨q, hq⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
            rw [hq, pow_succ, pow_mul, neg_one_sq, one_pow]; norm_num
          rw [hpow, neg_one_mul, ← sub_eq_add_neg]
          exact (hacc.sub hterm).roundOut prec
      have hdenC :
          (Interval.mul (Interval.ofNat (k + 1))
            (Interval.add alpha (Interval.ofNat (k + 1)))).Contains
          (((k + 1 : ℕ) : ℝ) * (α + 1 + (k : ℝ))) := by
        have h1 : (Interval.ofNat (k + 1)).Contains ((k + 1 : ℕ) : ℝ) := ofNat_contains (k + 1)
        have h2 : (Interval.add alpha (Interval.ofNat (k + 1))).Contains (α + 1 + (k : ℝ)) := by
          have := hαI.add (ofNat_contains (k + 1))
          rwa [show α + ((k + 1 : ℕ) : ℝ) = α + 1 + (k : ℝ) by push_cast; ring] at this
        exact h1.mul h2
      have hdenPosQ :
          0 < (Interval.mul (Interval.ofNat (k + 1))
            (Interval.add alpha (Interval.ofNat (k + 1)))).lo := by
        have h1Pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
        have h2LoPos : (0 : ℚ) < alpha.lo + ((k + 1 : ℕ) : ℚ) := by
          have : (1 : ℚ) ≤ ((k + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
          linarith
        have hαLe : alpha.lo ≤ alpha.hi := by
          have : (alpha.lo : ℝ) ≤ (alpha.hi : ℝ) := le_trans hαI.1 hαI.2
          exact_mod_cast this
        have h2HiPos : (0 : ℚ) < alpha.hi + ((k + 1 : ℕ) : ℚ) := by linarith
        rw [Interval.mul_of_nonneg (by simpa [Interval.ofNat, Interval.point] using h1Pos.le)
            (by simpa [Interval.add, Interval.ofNat, Interval.point] using h2LoPos.le)]
        simpa [Interval.ofNat, Interval.point, Interval.add] using mul_pos h1Pos h2LoPos
      have hnumC : (Interval.mulRound termI zI prec).Contains (besselXiTerm α z k * z) :=
        hterm.mulRound hzI prec
      have hnextRaw :
          (Interval.divPos (Interval.mulRound termI zI prec)
            (Interval.mul (Interval.ofNat (k + 1)) (Interval.add alpha (Interval.ofNat (k + 1)))) prec).Contains
          (besselXiTerm α z (k + 1)) := by
        rw [besselXiTerm_succ]
        exact hnumC.divPos hdenC hdenPosQ prec
      have hnextTerm :
          (⟨max 0 (Interval.divPos (Interval.mulRound termI zI prec)
              (Interval.mul (Interval.ofNat (k + 1)) (Interval.add alpha (Interval.ofNat (k + 1)))) prec).lo,
            max 0 (Interval.divPos (Interval.mulRound termI zI prec)
              (Interval.mul (Interval.ofNat (k + 1)) (Interval.add alpha (Interval.ofNat (k + 1)))) prec).hi⟩ : Interval).Contains
          (besselXiTerm α z (k + 1)) := by
        constructor
        · simp only [Rat.cast_max, Rat.cast_zero]
          exact max_le (besselXiTerm_nonneg hα hzNn (k + 1)) hnextRaw.1
        · simp only [Rat.cast_max, Rat.cast_zero]
          exact le_max_of_le_right hnextRaw.2
      exact ih (k + 1) _ _ (by omega) hnextTerm hnextAcc
  have hgo := hinv M 0 (Interval.point 1) (Interval.point 0) (by omega)
    (by simpa [besselXiTerm_zero] using point_contains 1)
    (by simpa using point_contains 0)
  have halt := (besselXi_alternating_bounds hα hzNn hstepR).2
  have hremLe : besselXiTerm α z M ≤
      max (0 : ℝ) ((goFn 0 (Interval.point 1) (Interval.point 0)).2.hi : ℝ) :=
    le_max_of_le_right hgo.2.2
  have hxiDef : besselXiReal α x = ∑' k : ℕ, (-1 : ℝ) ^ k * besselXiTerm α z k := rfl
  have habs := abs_le.mp halt
  rw [← hxiDef] at habs
  have hgo1 : ((goFn 0 (Interval.point 1) (Interval.point 0)).1.lo : ℝ) ≤
      ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * besselXiTerm α z j := hgo.1.1
  have hgo2 : ∑ j ∈ Finset.range M, (-1 : ℝ) ^ j * besselXiTerm α z j ≤
      ((goFn 0 (Interval.point 1) (Interval.point 0)).1.hi : ℝ) := hgo.1.2
  constructor
  · simp only [Rat.cast_max, Rat.cast_neg, Rat.cast_one, Rat.cast_sub, Rat.cast_zero]
    apply max_le hbdPair.1
    linarith
  · simp only [Rat.cast_min, Rat.cast_one, Rat.cast_add, Rat.cast_max, Rat.cast_zero]
    apply le_min hbdPair.2
    linarith

/-- **Unconditional Small-Argument Soundness of `besselXiInterval`**:
Whenever `π² x² < α + 1`, we automatically have `|ξ(α, x)| ≤ 1`, so
`besselXiInterval alpha xI terms prec` unconditionally encloses `besselXiReal α x`! -/
theorem besselXiInterval_contains_small {alpha xI : Interval} {α x : ℝ}
    {terms prec : ℕ} (hαI : alpha.Contains α) (hxI : xI.Contains x)
    (hα : -1 < α) (hsmall : Real.pi ^ 2 * x ^ 2 < α + 1) :
    (DualProvable.besselXiInterval alpha xI terms prec).Contains (besselXiReal α x) := by
  have hbd : |besselXiReal α x| ≤ 1 := by
    have hzNn : 0 ≤ Real.pi ^ 2 * x ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have h0 := (besselXi_alternating_bounds (M := 0) hα hzNn (by simpa using hsmall)).2
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, besselXiTerm_zero] at h0
    exact h0
  exact besselXiInterval_contains_of_le_one hαI hxI hα hbd

/-- **Ducas–Pulles Positive-Score Regime Boundary (Lemma 4 of `ePrint 2023/1850`)**:
If `GH(n)² ≤ n / (2πe)` and `r_p · r_sat ≤ e / 2`, then
`(r_p · GH(n)) · (r_sat · GH(n)) ≤ n / (4π)` (strictly below the first zero `j_{n/2,1}/(2π)`
of `ξ(n/2, ·)`). -/
theorem dp23_positive_score_regime {n : ℕ} {rp rsat gh : ℝ}
    (hrp : 0 ≤ rp) (hrsat : 0 ≤ rsat)
    (hgh : gh ^ 2 ≤ (n : ℝ) / (2 * Real.pi * Real.exp 1))
    (hreg : rp * rsat ≤ Real.exp 1 / 2) :
    (rp * gh) * (rsat * gh) ≤ (n : ℝ) / (4 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  have hprod : 0 ≤ rp * rsat := mul_nonneg hrp hrsat
  calc
    (rp * gh) * (rsat * gh) = (rp * rsat) * gh ^ 2 := by ring
    _ ≤ (rp * rsat) * ((n : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left hgh hprod
    _ ≤ (Real.exp 1 / 2) * ((n : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        mul_le_mul_of_nonneg_right hreg (by positivity)
    _ = (n : ℝ) / (4 * Real.pi) := by
        field_simp [ne_of_gt hpi, ne_of_gt he]
        ring

/-! ### 2. Pouly–Shen (`ePrint 2023/1508`) Provable Dual Attack Theorems -/

/-- **Pouly–Shen Score Separation Margin (`ePrint 2023/1508`, Lemma 9 / Theorem 6)**:
If the empirical cosine score `gW` uniformly approximates the periodic Gaussian reference `gL`
within `δ` at both the true guess `e` and an incorrect guess `e + x`, and the reference gap
satisfies `gL(e) - gL(e + x) > 2δ + η`, then `gW(e) > gW(e + x) + η`! -/
theorem pouly_shen_separation_margin {gWe gWex gLe gLex δ η : ℝ}
    (happroxE : |gWe - gLe| ≤ δ)
    (happroxEx : |gWex - gLex| ≤ δ)
    (hgap : gLe - gLex > 2 * δ + η) :
    gWe > gWex + η := by
  have h1 := (abs_le.mp happroxE).1
  have h2 := (abs_le.mp happroxEx).2
  linarith

/-- **Pouly–Shen Hoeffding Union-Bound Sample Complexity (`ePrint 2023/1508`, §4.3–4.4)**:
For any target failure probability `ε ∈ (0, 1)`, modulus `q ≥ 1`, guessed dimension `nGuess`,
and precision `δ > 0`, taking
`N ≥ (log(2/ε) + nGuess · log q) / (2 δ²)`
guarantees the Hoeffding union-bound failure probability over all `q^{nGuess}` candidate guesses
is at most `ε`: `q^{nGuess} · 2 exp(-2 N δ²) ≤ ε`! -/
theorem pouly_shen_hoeffding_union_bound {ε δ N : ℝ} {q nGuess : ℕ}
    (hε : 0 < ε) (hδ : 0 < δ) (hq : 1 ≤ q)
    (hN : (Real.log (2 / ε) + (nGuess : ℝ) * Real.log (q : ℝ)) / (2 * δ ^ 2) ≤ N) :
    ((q : ℝ) ^ nGuess) * (2 * Real.exp (-2 * N * δ ^ 2)) ≤ ε := by
  have h2d2 : 0 < 2 * δ ^ 2 := by positivity
  have hmul : Real.log (2 / ε) + (nGuess : ℝ) * Real.log (q : ℝ) ≤ 2 * N * δ ^ 2 := by
    have h1 := (div_le_iff₀ h2d2).mp hN
    linarith
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hexp : Real.exp (-2 * N * δ ^ 2) ≤
      Real.exp (-(Real.log (2 / ε) + (nGuess : ℝ) * Real.log (q : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsimp : Real.exp (-(Real.log (2 / ε) + (nGuess : ℝ) * Real.log (q : ℝ))) =
      (ε / 2) * ((q : ℝ) ^ nGuess)⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log (by positivity : (0 : ℝ) < 2 / ε),
        Real.exp_nat_mul, Real.exp_log hqPos, inv_div]
  calc
    ((q : ℝ) ^ nGuess) * (2 * Real.exp (-2 * N * δ ^ 2))
        ≤ ((q : ℝ) ^ nGuess) * (2 * ((ε / 2) * ((q : ℝ) ^ nGuess)⁻¹)) := by
          rw [← hsimp]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (by norm_num))
            (by positivity)
    _ = ε := by
          have hqPowNe : ((q : ℝ) ^ nGuess) ≠ 0 := pow_ne_zero nGuess (ne_of_gt hqPos)
          field_simp [hqPowNe]

/-! ### 3. Qu–Xu (`ePrint 2025/859`) Provable Modulus-Switching & CRT Dual Attack Theorems -/

/-- **Qu–Xu Modulus-Switching Kernel Equivalence (Lemma 8 of `ePrint 2025/859`, pp. 14–15)**:
Let `p, q : ℕ` be coprime (`Nat.Coprime p q`), `A_guess ∈ ℤ^{m × n_guess}`,
`A_round ∈ ℤ^{m × n_guess}` (representing `⌊(p/q) A_guess⌋`), and `A_dual ∈ ℤ^{m × n_dual}`.
Suppose `[A_guess | A_dual]` has full column rank over `ZMod q` and `A_round` has full
column rank over `ZMod p`. Then for all integer vectors `(x₁, x₂, x₃)`:
`q · (A_round *ᵥ x₁) + (p · A_guess - q · A_round) *ᵥ x₂ + p · (A_dual *ᵥ x₃) ≡ 0 (mod p·q)`
holds **if and only if**
`x₁ ≡ x₂ (mod p)` ∧ `x₂ ≡ 0 (mod q)` ∧ `x₃ ≡ 0 (mod q)`! -/
theorem qu_xu_modswitch_congruence_equiv {m nGuess nDual p q : ℕ}
    (hcop : Nat.Coprime p q)
    (A_guess A_round : Matrix (Fin m) (Fin nGuess) ℤ)
    (A_dual : Matrix (Fin m) (Fin nDual) ℤ)
    (hFullQ : ∀ (u : Fin nGuess → ℤ) (v : Fin nDual → ℤ),
      (∀ i, ((A_guess.mulVec u i + A_dual.mulVec v i) : ℤ) ≡ 0 [ZMOD (q : ℤ)]) →
      (∀ j, u j ≡ 0 [ZMOD (q : ℤ)]) ∧ (∀ j, v j ≡ 0 [ZMOD (q : ℤ)]))
    (hFullP : ∀ (w : Fin nGuess → ℤ),
      (∀ i, (A_round.mulVec w i : ℤ) ≡ 0 [ZMOD (p : ℤ)]) →
      ∀ j, w j ≡ 0 [ZMOD (p : ℤ)])
    (x₁ x₂ : Fin nGuess → ℤ) (x₃ : Fin nDual → ℤ) :
    (∀ i : Fin m,
      (q : ℤ) * (A_round.mulVec x₁ i) +
      ((p : ℤ) • A_guess - (q : ℤ) • A_round).mulVec x₂ i +
      (p : ℤ) * (A_dual.mulVec x₃ i) ≡ 0 [ZMOD ((p * q : ℕ) : ℤ)]) ↔
    ((∀ j, x₁ j ≡ x₂ j [ZMOD (p : ℤ)]) ∧
     (∀ j, x₂ j ≡ 0 [ZMOD (q : ℤ)]) ∧
     (∀ j, x₃ j ≡ 0 [ZMOD (q : ℤ)])) := by
  have hid : ∀ i : Fin m,
      (q : ℤ) * (A_round.mulVec x₁ i) +
      ((p : ℤ) • A_guess - (q : ℤ) • A_round).mulVec x₂ i +
      (p : ℤ) * (A_dual.mulVec x₃ i) =
      (q : ℤ) * (A_round.mulVec (x₁ - x₂) i) +
      (p : ℤ) * (A_guess.mulVec x₂ i + A_dual.mulVec x₃ i) := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    have hsum1 : ∑ j : Fin nGuess, (q : ℤ) * (A_round i j * x₁ j) +
        ∑ j : Fin nGuess, ((p : ℤ) * A_guess i j - (q : ℤ) * A_round i j) * x₂ j =
        ∑ j : Fin nGuess, (q : ℤ) * (A_round i j * (x₁ j - x₂ j)) +
        ∑ j : Fin nGuess, (p : ℤ) * (A_guess i j * x₂ j) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [Finset.sum_add_distrib, hsum1, add_assoc]
    simp only [mul_add, Finset.mul_sum]
  have hcopInt : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  constructor
  · intro hcong
    have hmodQ : ∀ i, A_guess.mulVec x₂ i + A_dual.mulVec x₃ i ≡ 0 [ZMOD (q : ℤ)] := by
      intro i
      have hi := hcong i
      rw [hid i, Int.modEq_zero_iff_dvd] at hi
      have hdvdQ : (q : ℤ) ∣ (q : ℤ) * (A_round.mulVec (x₁ - x₂) i) +
          (p : ℤ) * (A_guess.mulVec x₂ i + A_dual.mulVec x₃ i) :=
        dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ hi
      have hdvdPQ : (q : ℤ) ∣ (p : ℤ) * (A_guess.mulVec x₂ i + A_dual.mulVec x₃ i) :=
        (dvd_add_right (dvd_mul_right (q : ℤ) _)).mp hdvdQ
      exact Int.modEq_zero_iff_dvd.mpr (hcopInt.symm.dvd_of_dvd_mul_left hdvdPQ)
    have ⟨hx2Q, hx3Q⟩ := hFullQ x₂ x₃ hmodQ
    have hmodP : ∀ i, A_round.mulVec (x₁ - x₂) i ≡ 0 [ZMOD (p : ℤ)] := by
      intro i
      have hi := hcong i
      rw [hid i, Int.modEq_zero_iff_dvd] at hi
      have hdvdP : (p : ℤ) ∣ (q : ℤ) * (A_round.mulVec (x₁ - x₂) i) +
          (p : ℤ) * (A_guess.mulVec x₂ i + A_dual.mulVec x₃ i) :=
        dvd_trans ⟨(q : ℤ), by push_cast; ring⟩ hi
      have hdvdQP : (p : ℤ) ∣ (q : ℤ) * (A_round.mulVec (x₁ - x₂) i) :=
        (dvd_add_left (dvd_mul_right (p : ℤ) _)).mp hdvdP
      exact Int.modEq_zero_iff_dvd.mpr (hcopInt.dvd_of_dvd_mul_left hdvdQP)
    have hdiffP := hFullP (x₁ - x₂) hmodP
    refine ⟨fun j => ?_, hx2Q, hx3Q⟩
    have h0 := hdiffP j
    simp only [Pi.sub_apply] at h0
    exact Int.modEq_iff_dvd.mpr (by
      have := Int.modEq_zero_iff_dvd.mp h0
      simpa [sub_eq_add_neg] using dvd_neg.mpr this)
  · rintro ⟨hx12, hx2Q, hx3Q⟩ i
    rw [hid i, Int.modEq_zero_iff_dvd]
    have hpDvd : (p : ℤ) ∣ A_round.mulVec (x₁ - x₂) i := by
      unfold Matrix.mulVec dotProduct
      refine Finset.dvd_sum fun j _ => ?_
      have hj : (p : ℤ) ∣ (x₁ j - x₂ j) := by
        have := Int.modEq_iff_dvd.mp (hx12 j)
        simpa using dvd_neg.mpr this
      exact dvd_mul_of_dvd_right hj _
    have hqDvd : (q : ℤ) ∣ (A_guess.mulVec x₂ i + A_dual.mulVec x₃ i) := by
      refine dvd_add ?_ ?_
      · unfold Matrix.mulVec dotProduct
        refine Finset.dvd_sum fun j _ =>
          dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp (hx2Q j)) _
      · unfold Matrix.mulVec dotProduct
        refine Finset.dvd_sum fun j _ =>
          dvd_mul_of_dvd_right (Int.modEq_zero_iff_dvd.mp (hx3Q j)) _
    have hterm1 : ((p * q : ℕ) : ℤ) ∣ (q : ℤ) * A_round.mulVec (x₁ - x₂) i := by
      obtain ⟨k, hk⟩ := hpDvd
      refine ⟨k, ?_⟩
      rw [hk]; push_cast; ring
    have hterm2 : ((p * q : ℕ) : ℤ) ∣ (p : ℤ) * (A_guess.mulVec x₂ i + A_dual.mulVec x₃ i) := by
      obtain ⟨k, hk⟩ := hqDvd
      refine ⟨k, ?_⟩
      rw [hk]; push_cast; ring
    exact dvd_add hterm1 hterm2

/-- **Qu–Xu CRT Unique Secret Recovery (`ePrint 2025/859`, §4.3)**:
If `ps : List ℕ` is a list of pairwise coprime moduli whose product exceeds `q`,
then any two integer secrets `s, s' ∈ [0, q)` that agree modulo every `p ∈ ps`
must be equal (`s = s'`)! -/
theorem qu_xu_crt_unique_recovery {ps : List ℕ} {q : ℕ} {s s' : ℤ}
    (hpw : ps.Pairwise Nat.Coprime)
    (hprod : q < ps.prod)
    (hs0 : 0 ≤ s) (hsq : s < (q : ℤ))
    (hs'0 : 0 ≤ s') (hs'q : s' < (q : ℤ))
    (hmod : ∀ p ∈ ps, s ≡ s' [ZMOD (p : ℤ)]) :
    s = s' := by
  have hdvdProd : ∀ (L : List ℕ), L.Pairwise Nat.Coprime →
      (∀ p ∈ L, (p : ℤ) ∣ (s' - s)) → ((L.prod : ℕ) : ℤ) ∣ (s' - s) := by
    intro L
    induction L with
    | nil => intro _ _; simp
    | cons a t ih =>
      intro hpw' hdiv
      rw [List.pairwise_cons] at hpw'
      have ha : (a : ℤ) ∣ (s' - s) := hdiv a (List.mem_cons_self ..)
      have ht : ((t.prod : ℕ) : ℤ) ∣ (s' - s) :=
        ih hpw'.2 fun p hp => hdiv p (List.mem_cons_of_mem a hp)
      have hcopT : Nat.Coprime a t.prod := Nat.coprime_list_prod_right_iff.mpr hpw'.1
      rw [List.prod_cons, Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcopT).mul_dvd ha ht
  have hdvd : ((ps.prod : ℕ) : ℤ) ∣ (s' - s) :=
    hdvdProd ps hpw fun p hp => Int.modEq_iff_dvd.mp (hmod p hp)
  have hlt : |s' - s| < ((ps.prod : ℕ) : ℤ) := by
    have hprodZ : (q : ℤ) < ((ps.prod : ℕ) : ℤ) := by exact_mod_cast hprod
    rw [abs_lt]
    constructor <;> linarith
  by_contra hne
  have hne0 : s' - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  rcases le_or_gt 0 (s' - s) with hge | hlt0
  · have hpos : 0 < s' - s := lt_of_le_of_ne hge (Ne.symm hne0)
    have hle : ((ps.prod : ℕ) : ℤ) ≤ s' - s := Int.le_of_dvd hpos hdvd
    rw [abs_of_nonneg hge] at hlt
    linarith
  · have hpos : 0 < -(s' - s) := neg_pos.mpr hlt0
    have hle : ((ps.prod : ℕ) : ℤ) ≤ -(s' - s) := Int.le_of_dvd hpos (dvd_neg.mpr hdvd)
    rw [abs_of_neg hlt0] at hlt
    linarith

/-! ### 4. End-to-End Real-Valued Soundness of `certifyProvableDualLowerBound` -/

/-- Exact real-valued Gaussian width `σ_e = √(2π) · stddev(χ_e)`. -/
def gaussianWidthSigmaEReal (p : LWEParams) (m : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi) * p.xe.stddevReal m

/-- Exact real-valued Pouly–Shen sample complexity `log₂(N(m, s))` (Eq. (24) of `2023/1508`):
`log₂(m + n · log₂ q) + 2 · log₂(100) + m · s² · σ_e² / ln 2`. -/
def provableDualSampleLog2Real (p : LWEParams) (m : ℕ) (s : ℝ) : ℝ :=
  Real.log ((m : ℝ) + (p.n : ℝ) * (Real.log (p.q : ℝ) / Real.log 2)) / Real.log 2 +
  2 * (Real.log 100 / Real.log 2) +
  (m : ℝ) * s ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2 / Real.log 2

/-- Exact real-valued Pouly–Shen / Qu–Xu separation threshold `s_min(m)`:
`√e / (q^{1 - n/m} - 2 √e σ_e)`. -/
def provableDualSMinReal (p : LWEParams) (m : ℕ) : ℝ :=
  Real.exp (1 / 2) /
    (Real.exp ((((m - p.n : ℕ) : ℝ) / (m : ℝ)) * Real.log (p.q : ℝ)) -
      2 * Real.exp (1 / 2) * gaussianWidthSigmaEReal p m)

/-- Exact real-valued lower bound on the 1D discrete Gaussian sum `ρ_r(ℤ)`:
`1 + 2 exp(-π/r²) + 2 exp(-4π/r²)` for `r ≤ 1`, and `r · (1 + 2 exp(-π r²) + 2 exp(-4π r²))`
for `r > 1` (by exact Poisson summation `ρ_r(ℤ) = r · ρ_{1/r}(ℤ)`). -/
def thetaZLowerReal (r : ℝ) : ℝ :=
  if r ≤ 1 then
    1 + 2 * Real.exp (-Real.pi / r ^ 2) + 2 * Real.exp (-4 * Real.pi / r ^ 2)
  else
    r * (1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2))

theorem thetaZLowerReal_ge_one {r : ℝ} (hr : 0 < r) : 1 ≤ thetaZLowerReal r := by
  unfold thetaZLowerReal
  split_ifs with h
  · have h1 : 0 ≤ Real.exp (-Real.pi / r ^ 2) := le_of_lt (Real.exp_pos _)
    have h2 : 0 ≤ Real.exp (-4 * Real.pi / r ^ 2) := le_of_lt (Real.exp_pos _)
    linarith
  · have hr1 : 1 < r := not_le.mp h
    have h1 : 0 ≤ Real.exp (-Real.pi * r ^ 2) := le_of_lt (Real.exp_pos _)
    have h2 : 0 ≤ Real.exp (-4 * Real.pi * r ^ 2) := le_of_lt (Real.exp_pos _)
    nlinarith

theorem thetaZLowerReal_ge_self {r : ℝ} (_hr : 0 < r) : r ≤ thetaZLowerReal r := by
  unfold thetaZLowerReal
  split_ifs with h
  · have h1 : 0 ≤ Real.exp (-Real.pi / r ^ 2) := le_of_lt (Real.exp_pos _)
    have h2 : 0 ≤ Real.exp (-4 * Real.pi / r ^ 2) := le_of_lt (Real.exp_pos _)
    linarith
  · have hr1 : 1 < r := not_le.mp h
    have h1 : 0 ≤ Real.exp (-Real.pi * r ^ 2) := le_of_lt (Real.exp_pos _)
    have h2 : 0 ≤ Real.exp (-4 * Real.pi * r ^ 2) := le_of_lt (Real.exp_pos _)
    nlinarith

private theorem five_term_le_tsum_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) ∧
    1 + 2 * Real.exp (-c) + 2 * Real.exp (-4 * c) ≤
      ∑' k : ℤ, Real.exp (-c * (k : ℝ) ^ 2) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    have hgeom : Summable (fun n : ℕ => (Real.exp (-c)) ^ n) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    refine hgeom.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) fun n => ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    cases n with
    | zero => simp
    | succ k =>
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      have hsq : ((k + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left hsq hc.le]
  have hSum : Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
    apply Summable.of_nat_of_neg hnat
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat
  refine ⟨hSum, ?_⟩
  let S : Finset ℤ := {-2, -1, 0, 1, 2}
  have hle := hSum.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le)
  have hS : ∑ k ∈ S, Real.exp (-c * (k : ℝ) ^ 2) =
      1 + 2 * Real.exp (-c) + 2 * Real.exp (-4 * c) := by
    simp only [S, Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
      Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)),
      Finset.sum_singleton]
    have h0 : Real.exp (-c * ((0 : ℤ) : ℝ) ^ 2) = 1 := by norm_num
    have h1 : Real.exp (-c * ((1 : ℤ) : ℝ) ^ 2) = Real.exp (-c) := by congr 1; norm_num
    have hm1 : Real.exp (-c * ((-1 : ℤ) : ℝ) ^ 2) = Real.exp (-c) := by congr 1; norm_num
    have h2 : Real.exp (-c * ((2 : ℤ) : ℝ) ^ 2) = Real.exp (-4 * c) := by congr 1; push_cast; ring
    have hm2 : Real.exp (-c * ((-2 : ℤ) : ℝ) ^ 2) = Real.exp (-4 * c) := by congr 1; push_cast; ring
    rw [h0, h1, hm1, h2, hm2]
    ring
  linarith

/-- **Poisson-Summation Lower Bound for `thetaZLowerReal` (`A5`)**:
For EVERY `r > 0`, the 5-term lower bound `thetaZLowerReal r` is bounded above by the full
1D discrete Gaussian theta function `ρ_r(ℤ) = ∑' k : ℤ, exp(-π (k / r)²)`, using Mathlib's
Poisson summation (`Real.tsum_exp_neg_mul_int_sq`) when `r > 1` and nonnegativity of the
dropped `|k| ≥ 3` terms. -/
theorem thetaZLowerReal_le_tsum {r : ℝ} (hr : 0 < r) :
    thetaZLowerReal r ≤ ∑' k : ℤ, Real.exp (-Real.pi * ((k : ℝ) / r) ^ 2) := by
  unfold thetaZLowerReal
  split_ifs with hr1
  · have hc : 0 < Real.pi / r ^ 2 := by positivity
    have h5 := (five_term_le_tsum_exp_neg_mul_int_sq hc).2
    have hfun : (fun k : ℤ => Real.exp (-(Real.pi / r ^ 2) * (k : ℝ) ^ 2)) =
        (fun k : ℤ => Real.exp (-Real.pi * ((k : ℝ) / r) ^ 2)) := by
      ext k; congr 1; rw [div_pow]; ring
    rw [hfun] at h5
    have h1 : -(Real.pi / r ^ 2) = -Real.pi / r ^ 2 := by ring
    have h4 : -4 * (Real.pi / r ^ 2) = -4 * Real.pi / r ^ 2 := by ring
    rwa [h1, h4] at h5
  · set a : ℝ := 1 / r ^ 2
    have haPos : 0 < a := by dsimp only [a]; positivity
    have hPoisson := Real.tsum_exp_neg_mul_int_sq haPos
    have hLhsEq : (fun k : ℤ => Real.exp (-Real.pi * ((k : ℝ) / r) ^ 2)) =
        (fun k : ℤ => Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) := by
      ext k; congr 1; dsimp only [a]; rw [div_pow]; ring
    have hFactorEq : (1 : ℝ) / a ^ (1 / 2 : ℝ) = r := by
      rw [← Real.sqrt_eq_rpow]
      dsimp only [a]
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div, Real.sqrt_sq hr.le]
    have hRhsEq : (fun k : ℤ => Real.exp (-Real.pi / a * (k : ℝ) ^ 2)) =
        (fun k : ℤ => Real.exp (-(Real.pi * r ^ 2) * (k : ℝ) ^ 2)) := by
      ext k; congr 1; dsimp only [a]; field_simp [hr.ne']
    rw [hLhsEq, hPoisson, hFactorEq, hRhsEq]
    have hc : 0 < Real.pi * r ^ 2 := by positivity
    have h5 := (five_term_le_tsum_exp_neg_mul_int_sq hc).2
    have h1 : -(Real.pi * r ^ 2) = -Real.pi * r ^ 2 := by ring
    have h4 : -4 * (Real.pi * r ^ 2) = -4 * Real.pi * r ^ 2 := by ring
    have h5' : 1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2) ≤
        ∑' k : ℤ, Real.exp (-(Real.pi * r ^ 2) * (k : ℝ) ^ 2) := by
      simpa only [← h1, ← h4] using h5
    exact mul_le_mul_of_nonneg_left h5' hr.le

/-- Monotonicity of `thetaZLowerReal` on `(0, ∞)`: `0 < r₁ ≤ r₂ → thetaZLowerReal r₁ ≤ thetaZLowerReal r₂`. -/
theorem thetaZLowerReal_mono {r₁ r₂ : ℝ} (h1 : 0 < r₁) (hle : r₁ ≤ r₂) :
    thetaZLowerReal r₁ ≤ thetaZLowerReal r₂ := by
  have hmonoSmall : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      1 + 2 * Real.exp (-Real.pi / a ^ 2) + 2 * Real.exp (-4 * Real.pi / a ^ 2) ≤
      1 + 2 * Real.exp (-Real.pi / b ^ 2) + 2 * Real.exp (-4 * Real.pi / b ^ 2) := by
    intro a b ha hab
    have hsq : a ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ ha.le hab 2
    have h1' : Real.pi / b ^ 2 ≤ Real.pi / a ^ 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (sq_pos_of_pos ha) hsq
    have h4' : 4 * Real.pi / b ^ 2 ≤ 4 * Real.pi / a ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha) hsq
    have he1 : Real.exp (-Real.pi / a ^ 2) ≤ Real.exp (-Real.pi / b ^ 2) :=
      Real.exp_le_exp.mpr (by rw [neg_div, neg_div]; linarith)
    have he4 : Real.exp (-4 * Real.pi / a ^ 2) ≤ Real.exp (-4 * Real.pi / b ^ 2) :=
      Real.exp_le_exp.mpr (by
        have hA : -4 * Real.pi / a ^ 2 = -(4 * Real.pi / a ^ 2) := by ring
        have hB : -4 * Real.pi / b ^ 2 = -(4 * Real.pi / b ^ 2) := by ring
        rw [hA, hB]; linarith)
    linarith
  have hmonoLarge : MonotoneOn
      (fun r : ℝ => r * (1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2)))
      (Set.Ici 1) := by
    let f : ℝ → ℝ := fun r =>
      r * (1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2))
    have hderiv : ∀ r : ℝ, HasDerivAt f
        (1 + 2 * (1 - 2 * Real.pi * r ^ 2) * Real.exp (-Real.pi * r ^ 2) +
          2 * (1 - 8 * Real.pi * r ^ 2) * Real.exp (-4 * Real.pi * r ^ 2)) r := by
      intro r
      have hd1 : HasDerivAt (fun x : ℝ => -Real.pi * x ^ 2) (-Real.pi * (2 * r)) r := by
        simpa [pow_one] using (hasDerivAt_pow 2 r).const_mul (-Real.pi)
      have hde1 : HasDerivAt (fun x : ℝ => Real.exp (-Real.pi * x ^ 2))
          (Real.exp (-Real.pi * r ^ 2) * (-Real.pi * (2 * r))) r :=
        hd1.exp
      have hd4 : HasDerivAt (fun x : ℝ => -4 * Real.pi * x ^ 2) (-4 * Real.pi * (2 * r)) r := by
        simpa [pow_one] using (hasDerivAt_pow 2 r).const_mul (-4 * Real.pi)
      have hde4 : HasDerivAt (fun x : ℝ => Real.exp (-4 * Real.pi * x ^ 2))
          (Real.exp (-4 * Real.pi * r ^ 2) * (-4 * Real.pi * (2 * r))) r :=
        hd4.exp
      have hinner : HasDerivAt
          (fun x : ℝ => 1 + 2 * Real.exp (-Real.pi * x ^ 2) + 2 * Real.exp (-4 * Real.pi * x ^ 2))
          (0 + 2 * (Real.exp (-Real.pi * r ^ 2) * (-Real.pi * (2 * r))) +
            2 * (Real.exp (-4 * Real.pi * r ^ 2) * (-4 * Real.pi * (2 * r)))) r :=
        ((hasDerivAt_const r (1 : ℝ)).add (hde1.const_mul 2)).add (hde4.const_mul 2)
      have hmul := (hasDerivAt_id' r).mul hinner
      convert hmul using 1
      ring
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun r _ => (hderiv r).continuousAt.continuousWithinAt
    · exact fun r _ => (hderiv r).differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Ici] at hr
      rw [(hderiv r).deriv]
      have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
      have hrGt1 : 1 < r := hr
      set u : ℝ := Real.pi * r ^ 2
      have hu3 : 3 ≤ u := by
        have hr1 : 1 ≤ r ^ 2 := by nlinarith
        dsimp only [u]; nlinarith
      have htNn : 0 ≤ u - 3 := by linarith
      -- Bound `2 * (2 u - 1) * exp(-u) ≤ 3 / 4` via `exp u ≥ ∑_{j=0}^4 u^j / j!`
      have hexpU : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
        have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ u) 5
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
        norm_num [Nat.factorial] at h
        linarith
      have hpoly1 : 2 * (2 * u - 1) ≤ (3 / 4 : ℝ) * (1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24) := by
        set t := u - 3
        have huEq : u = t + 3 := by dsimp [t]; ring
        rw [huEq]
        nlinarith [sq_nonneg t, sq_nonneg (t ^ 2), mul_nonneg htNn (sq_nonneg t)]
      have hterm1 : 2 * (2 * u - 1) * Real.exp (-u) ≤ 3 / 4 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos u)]
        linarith [mul_le_mul_of_nonneg_left hexpU (by norm_num : (0 : ℝ) ≤ 3 / 4)]
      -- Bound `2 * (8 u - 1) * exp(-4u) ≤ 1 / 4` via `exp (4u) ≥ ∑_{j=0}^3 (4u)^j / j!`
      have hexp4U : 1 + 4 * u + (4 * u) ^ 2 / 2 + (4 * u) ^ 3 / 6 ≤ Real.exp (4 * u) := by
        have h := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 4 * u) 4
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
          Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
        norm_num [Nat.factorial] at h
        linarith
      have hpoly2 : 2 * (8 * u - 1) ≤ (1 / 4 : ℝ) * (1 + 4 * u + (4 * u) ^ 2 / 2 + (4 * u) ^ 3 / 6) := by
        set t := u - 3
        have huEq : u = t + 3 := by dsimp [t]; ring
        rw [huEq]
        nlinarith [sq_nonneg t, mul_nonneg htNn (sq_nonneg t)]
      have hterm2 : 2 * (8 * u - 1) * Real.exp (-4 * u) ≤ 1 / 4 := by
        have hneg : -4 * u = -(4 * u) := by ring
        rw [hneg, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos (4 * u))]
        linarith [mul_le_mul_of_nonneg_left hexp4U (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have hrew1 : -Real.pi * r ^ 2 = -u := by dsimp [u]; ring
      have hrew4 : -4 * Real.pi * r ^ 2 = -4 * u := by dsimp [u]; ring
      have hrew2 : 2 * Real.pi * r ^ 2 = 2 * u := by dsimp [u]; ring
      have hrew8 : 8 * Real.pi * r ^ 2 = 8 * u := by dsimp [u]; ring
      rw [hrew1, hrew4, hrew2, hrew8]
      linarith
  unfold thetaZLowerReal
  by_cases h1le : r₁ ≤ 1
  · rw [ite_eq_left h1le]
    by_cases h2le : r₂ ≤ 1
    · rw [ite_eq_left h2le]; exact hmonoSmall h1 hle
    · rw [ite_eq_right h2le]
      have h2ge1 : 1 ≤ r₂ := le_of_lt (not_le.mp h2le)
      calc 1 + 2 * Real.exp (-Real.pi / r₁ ^ 2) + 2 * Real.exp (-4 * Real.pi / r₁ ^ 2)
          ≤ 1 + 2 * Real.exp (-Real.pi / 1 ^ 2) + 2 * Real.exp (-4 * Real.pi / 1 ^ 2) :=
            hmonoSmall h1 h1le
        _ = 1 * (1 + 2 * Real.exp (-Real.pi * 1 ^ 2) + 2 * Real.exp (-4 * Real.pi * 1 ^ 2)) := by
            norm_num
        _ ≤ r₂ * (1 + 2 * Real.exp (-Real.pi * r₂ ^ 2) + 2 * Real.exp (-4 * Real.pi * r₂ ^ 2)) :=
            hmonoLarge (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) h2ge1 h2ge1
  · rw [ite_eq_right h1le]
    have h1gt : 1 < r₁ := not_le.mp h1le
    rw [ite_eq_right (show ¬ r₂ ≤ 1 by linarith)]
    exact hmonoLarge h1gt.le (le_trans h1gt.le hle) hle

theorem log2_thetaZLowerReal_exp_nonneg (x : ℝ) :
    0 ≤ Real.log (thetaZLowerReal (Real.exp x)) / Real.log 2 :=
  div_nonneg (Real.log_nonneg (thetaZLowerReal_ge_one (Real.exp_pos x)))
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

theorem log2_thetaZLowerReal_exp_ge (x : ℝ) :
    x / Real.log 2 ≤ Real.log (thetaZLowerReal (Real.exp x)) / Real.log 2 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hln2.le
  calc x = Real.log (Real.exp x) := (Real.log_exp x).symm
    _ ≤ Real.log (thetaZLowerReal (Real.exp x)) :=
      Real.log_le_log (Real.exp_pos x) (thetaZLowerReal_ge_self (Real.exp_pos x))

/-- Exact real GSA MCMC rejection-sampling `log₂` overhead (`Pouly–Shen 2023/1508` Eq. 25, 36, 37;
`Li–Wang–Wang 2026/2166` Thm 8; `Li–Wang–Wang 2026/2186` Thm 2) on an `M`-dimensional dual lattice
of volume `q^{nDual}` at blocksize `beta` and Gaussian width `s > 0`:
`∑_{i=0}^{M-1} log₂(thetaZLowerReal(‖b_i*‖ / (q · s)))` where under GSA
`ln ‖b_i*‖ = (M - 2i) ln δ(β) + (nDual / M) ln q`. -/
noncomputable def mcmcOverheadReal (M nDual q beta : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range M,
    Real.log (thetaZLowerReal
      (Real.exp (((M : ℝ) - 2 * (i : ℝ)) * logDeltaReal beta +
        ((nDual : ℝ) / (M : ℝ)) * Real.log (q : ℝ) - Real.log (q : ℝ) - Real.log s))) /
      Real.log 2

theorem mcmcOverheadReal_nonneg (M nDual q beta : ℕ) (s : ℝ) :
    0 ≤ mcmcOverheadReal M nDual q beta s :=
  Finset.sum_nonneg fun _ _ => log2_thetaZLowerReal_exp_nonneg _

/-- Exact 1D discrete Gaussian theta series `ρ_r(ℤ) = ∑' k : ℤ, exp(-π (k / r)²)` over `ℝ`. -/
noncomputable def thetaZExactReal (r : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * ((k : ℝ) / r) ^ 2)

/-- Exact infinite-theta GSA MCMC rejection-sampling `log₂` overhead (`Pouly–Shen 2023/1508`
Eq. 25, 36, 37; `Li–Wang–Wang 2026/2166` Thm 8; `Li–Wang–Wang 2026/2186` Thm 2) using the
full infinite 1D discrete Gaussian theta series `ρ_r(ℤ) = thetaZExactReal r` instead of its
5-term lower truncation `thetaZLowerReal r`. -/
noncomputable def mcmcOverheadExactThetaReal (M nDual q beta : ℕ) (s : ℝ) : ℝ :=
  ∑ i ∈ Finset.range M,
    Real.log (thetaZExactReal
      (Real.exp (((M : ℝ) - 2 * (i : ℝ)) * logDeltaReal beta +
        ((nDual : ℝ) / (M : ℝ)) * Real.log (q : ℝ) - Real.log (q : ℝ) - Real.log s))) /
      Real.log 2

/-- **Truncated-to-Exact Infinite-Theta MCMC Dominance**:
For EVERY `(M, nDual, q, beta, s)`, the 5-term Poisson-summation lower bound `mcmcOverheadReal`
lies below the exact infinite-theta GSA MCMC overhead `mcmcOverheadExactThetaReal`, directly
via `thetaZLowerReal_le_tsum` (`ρ_r(ℤ) ≥ thetaZLowerReal r ≥ 1 > 0`). -/
theorem mcmcOverheadReal_le_exactTheta (M nDual q beta : ℕ) (s : ℝ) :
    mcmcOverheadReal M nDual q beta s ≤ mcmcOverheadExactThetaReal M nDual q beta s := by
  unfold mcmcOverheadReal mcmcOverheadExactThetaReal
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine Finset.sum_le_sum fun i _ => ?_
  apply div_le_div_of_nonneg_right _ hln2.le
  set r : ℝ := Real.exp (((M : ℝ) - 2 * (i : ℝ)) * logDeltaReal beta +
    ((nDual : ℝ) / (M : ℝ)) * Real.log (q : ℝ) - Real.log (q : ℝ) - Real.log s)
  have hr : 0 < r := Real.exp_pos _
  exact Real.log_le_log (lt_of_lt_of_le zero_lt_one (thetaZLowerReal_ge_one hr))
    (thetaZLowerReal_le_tsum hr)

theorem mcmcOverheadExactThetaReal_nonneg (M nDual q beta : ℕ) (s : ℝ) :
    0 ≤ mcmcOverheadExactThetaReal M nDual q beta s :=
  le_trans (mcmcOverheadReal_nonneg M nDual q beta s)
    (mcmcOverheadReal_le_exactTheta M nDual q beta s)

theorem arith_prog_sum_real (k : ℕ) (A d : ℝ) :
    ∑ i ∈ Finset.range k, (A - (i : ℝ) * (2 * d)) =
      (k : ℝ) * A - ((k * (k - 1) : ℕ) : ℝ) * d := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hmul : (((m + 1) * m : ℕ) : ℝ) = ((m * (m - 1) : ℕ) : ℝ) + 2 * (m : ℝ) := by
      cases m with
      | zero => simp
      | succ t => push_cast; ring
    simp only [Nat.add_sub_cancel]
    rw [hmul]
    push_cast
    ring

/-- **Unconditional Real Soundness of `DualProvable.mcmcPrefixClosedLog2`**:
Proves that the `O(1)` closed-form first-half arithmetic-progression bound is a genuine lower bound
on the full `M`-coordinate GSA MCMC rejection-sampling overhead `mcmcOverheadReal M nDual q beta s`,
avoiding the second-half `2i > M` GSA sign flip and requiring ZERO `hMcmc` assumptions! -/
theorem mcmcPrefixClosedLog2_le_real
    {mMinDim M nDual q beta : ℕ} {volRatioLo logDLo logSHi : ℚ} {logQ : Interval} {s : ℝ}
    (hmPos : 1 ≤ mMinDim)
    (hmLe : mMinDim ≤ M)
    (hvolNn : (0 : ℚ) ≤ volRatioLo)
    (hvolLe : (volRatioLo : ℝ) ≤ (nDual : ℝ) / (M : ℝ))
    (hlogD : (logDLo : ℝ) ≤ logDeltaReal beta)
    (hq1 : 1 ≤ q)
    (hlogQC : logQ.Contains (Real.log (q : ℝ)))
    (hlogS : Real.log s ≤ (logSHi : ℝ)) :
    ((DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo logDLo logQ logSHi : ℚ) : ℝ) ≤
      mcmcOverheadReal M nDual q beta s := by
  unfold DualProvable.mcmcPrefixClosedLog2
  by_cases hguard : (mMinDim == 0 || decide (logDLo ≤ 0) || decide (Interval.ln2.hi ≤ 0)) = true
  · rw [ite_eq_left hguard]; simpa using mcmcOverheadReal_nonneg M nDual q beta s
  rw [ite_eq_right hguard]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at hguard
  have hlogDPosQ : (0 : ℚ) < logDLo := hguard.1.2
  have hln2HiPosQ : (0 : ℚ) < Interval.ln2.hi := hguard.2
  set A : ℚ := (mMinDim : ℚ) * logDLo + volRatioLo * logQ.lo - logQ.hi - logSHi
  by_cases hA : A ≤ 0
  · rw [ite_eq_left hA]; simpa using mcmcOverheadReal_nonneg M nDual q beta s
  rw [ite_eq_right hA]
  set B : ℚ := 2 * logDLo
  set kCand : ℕ := (Interval.ratFloor (A / B)).toNat + 1
  set k : ℕ := min (mMinDim / 2 + 1) kCand
  by_cases hk0 : (k == 0) = true
  · rw [ite_eq_left hk0]; simpa using mcmcOverheadReal_nonneg M nDual q beta s
  rw [ite_eq_right hk0]
  have hkPos : 1 ≤ k := by simp only [beq_iff_eq] at hk0; omega
  by_cases hlast : A < ((k - 1 : ℕ) : ℚ) * B
  · rw [ite_eq_left hlast]; simpa using mcmcOverheadReal_nonneg M nDual q beta s
  rw [ite_eq_right hlast]
  have hlastGeQ : ((k - 1 : ℕ) : ℚ) * B ≤ A := not_lt.mp hlast
  have hlastGeR : ((k - 1 : ℕ) : ℝ) * (2 * (logDLo : ℝ)) ≤ (A : ℝ) := by
    have : (((k - 1 : ℕ) : ℚ) * B : ℝ) ≤ (A : ℝ) := by exact_mod_cast hlastGeQ
    simpa [B] using this
  have hkLeHalf : k ≤ mMinDim / 2 + 1 := Nat.min_le_left _ _
  have hkLeM : k ≤ M := by omega
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2HiGe : Real.log 2 ≤ (Interval.ln2.hi : ℝ) := ln2_contains.2
  have hln2HiPosR : (0 : ℝ) < (Interval.ln2.hi : ℝ) := by exact_mod_cast hln2HiPosQ
  have hlogDPosR : (0 : ℝ) < (logDLo : ℝ) := by exact_mod_cast hlogDPosQ
  have hlogQNn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq1)
  have hvolNnR : (0 : ℝ) ≤ (volRatioLo : ℝ) := by exact_mod_cast hvolNn
  -- Bound each term `i ∈ Finset.range k`
  have htermLe : ∀ i ∈ Finset.range k,
      ((A : ℝ) - (i : ℝ) * (2 * (logDLo : ℝ))) / (Interval.ln2.hi : ℝ) ≤
        Real.log (thetaZLowerReal
          (Real.exp (((M : ℝ) - 2 * (i : ℝ)) * logDeltaReal beta +
            ((nDual : ℝ) / (M : ℝ)) * Real.log (q : ℝ) - Real.log (q : ℝ) - Real.log s))) /
          Real.log 2 := by
    intro i hi
    have hiLt : i < k := Finset.mem_range.mp hi
    have hiLe1 : (i : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ k - 1 by omega)
    have hnumNn : 0 ≤ (A : ℝ) - (i : ℝ) * (2 * (logDLo : ℝ)) := by
      have hmul : (i : ℝ) * (2 * (logDLo : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) * (2 * (logDLo : ℝ)) :=
        mul_le_mul_of_nonneg_right hiLe1 (by linarith)
      linarith
    have h2iLe : 2 * i ≤ mMinDim := by omega
    have hcoefNn : 0 ≤ (mMinDim : ℝ) - 2 * (i : ℝ) := by
      have : (2 * (i : ℝ)) ≤ (mMinDim : ℝ) := by exact_mod_cast h2iLe
      linarith
    have hcoefLe : (mMinDim : ℝ) - 2 * (i : ℝ) ≤ (M : ℝ) - 2 * (i : ℝ) := by
      have : (mMinDim : ℝ) ≤ (M : ℝ) := by exact_mod_cast hmLe
      linarith
    have hgsaTerm : ((mMinDim : ℝ) - 2 * (i : ℝ)) * (logDLo : ℝ) ≤
        ((M : ℝ) - 2 * (i : ℝ)) * logDeltaReal beta :=
      mul_le_mul hcoefLe hlogD hlogDPosR.le (le_trans hcoefNn hcoefLe)
    have hvolTerm : (volRatioLo : ℝ) * (logQ.lo : ℝ) ≤ ((nDual : ℝ) / (M : ℝ)) * Real.log (q : ℝ) :=
      calc (volRatioLo : ℝ) * (logQ.lo : ℝ)
          ≤ (volRatioLo : ℝ) * Real.log (q : ℝ) := mul_le_mul_of_nonneg_left hlogQC.1 hvolNnR
        _ ≤ ((nDual : ℝ) / (M : ℝ)) * Real.log (q : ℝ) := mul_le_mul_of_nonneg_right hvolLe hlogQNn
    have hAEq : (A : ℝ) - (i : ℝ) * (2 * (logDLo : ℝ)) =
        ((mMinDim : ℝ) - 2 * (i : ℝ)) * (logDLo : ℝ) +
          (volRatioLo : ℝ) * (logQ.lo : ℝ) - (logQ.hi : ℝ) - (logSHi : ℝ) := by
      simp only [A, Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
      ring
    set x_i : ℝ := ((M : ℝ) - 2 * (i : ℝ)) * logDeltaReal beta +
      ((nDual : ℝ) / (M : ℝ)) * Real.log (q : ℝ) - Real.log (q : ℝ) - Real.log s
    have hargLe : (A : ℝ) - (i : ℝ) * (2 * (logDLo : ℝ)) ≤ x_i := by
      rw [hAEq]; dsimp only [x_i]; linarith [hlogQC.2, hlogS]
    calc ((A : ℝ) - (i : ℝ) * (2 * (logDLo : ℝ))) / (Interval.ln2.hi : ℝ)
        ≤ ((A : ℝ) - (i : ℝ) * (2 * (logDLo : ℝ))) / Real.log 2 :=
          div_le_div_of_nonneg_left hnumNn hln2Pos hln2HiGe
      _ ≤ x_i / Real.log 2 := div_le_div_of_nonneg_right hargLe hln2Pos.le
      _ ≤ Real.log (thetaZLowerReal (Real.exp x_i)) / Real.log 2 := log2_thetaZLowerReal_exp_ge x_i
  set numQ : ℚ := (k : ℚ) * A - ((k * (k - 1) : ℕ) : ℚ) * logDLo
  have hsumK : ∑ i ∈ Finset.range k,
      ((A : ℝ) - (i : ℝ) * (2 * (logDLo : ℝ))) / (Interval.ln2.hi : ℝ) =
      ((numQ / Interval.ln2.hi : ℚ) : ℝ) := by
    rw [← Finset.sum_div, arith_prog_sum_real]
    dsimp only [numQ]
    push_cast
    ring
  have hsumLe : ((numQ / Interval.ln2.hi : ℚ) : ℝ) ≤
      mcmcOverheadReal M nDual q beta s := by
    rw [← hsumK]
    exact le_trans (Finset.sum_le_sum htermLe)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkLeM)
        fun _ _ _ => log2_thetaZLowerReal_exp_nonneg _)
  change ((max 0 (numQ / Interval.ln2.hi) : ℚ) : ℝ) ≤
    mcmcOverheadReal M nDual q beta s
  simp only [Rat.cast_max, Rat.cast_zero]
  exact max_le (mcmcOverheadReal_nonneg M nDual q beta s) hsumLe

/-- Specification of `DualProvable.allBlocksInRangeGo`. -/
theorem allBlocksInRangeGo_eq_true {f : ℕ → ℕ → Bool} {hi st : ℕ} (hst : 1 ≤ st) :
    ∀ (rem cur m : ℕ),
      DualProvable.allBlocksInRangeGo f hi st cur rem = true →
      cur ≤ m → m ≤ hi → m < cur + rem * st →
      ∃ mLo mHi : ℕ, cur ≤ mLo ∧ mLo ≤ m ∧ m ≤ mHi ∧ mHi ≤ hi ∧ f mLo mHi = true := by
  intro rem
  induction rem with
  | zero => intro cur m _ h1 _ h3; omega
  | succ k ih =>
    intro cur m hgo hcur hmhi hcov
    unfold DualProvable.allBlocksInRangeGo at hgo
    have hnotGt : ¬ cur > hi := by omega
    rw [ite_eq_right hnotGt] at hgo
    dsimp only at hgo
    set curHi := min hi (cur + st - 1)
    cases hf : f cur curHi with
    | false => rw [hf] at hgo; simp at hgo
    | true =>
      rw [hf] at hgo
      simp only [↓reduceIte] at hgo
      by_cases hmIn : m ≤ curHi
      · exact ⟨cur, curHi, le_rfl, hcur, hmIn, Nat.min_le_left _ _, hf⟩
      · have hmGt : curHi + 1 ≤ m := by omega
        have hcurHiEq : curHi = cur + st - 1 := by
          have : cur + st - 1 < hi := by omega
          exact Nat.min_eq_right (le_of_lt this)
        have hcov' : m < (curHi + 1) + k * st := by
          have : (k + 1) * st = k * st + st := by ring
          omega
        rcases ih (curHi + 1) m hgo hmGt hmhi hcov' with ⟨mLo, mHi, h1, h2, h3, h4, h5⟩
        exact ⟨mLo, mHi, by omega, h2, h3, h4, h5⟩

/-- Specification of `DualProvable.allBlocksInRange`. -/
theorem allBlocksInRange_eq_true {f : ℕ → ℕ → Bool} {lo hi step m : ℕ}
    (h : DualProvable.allBlocksInRange f lo hi step = true)
    (hlo : lo ≤ m) (hhi : m ≤ hi) :
    ∃ mLo mHi : ℕ, lo ≤ mLo ∧ mLo ≤ m ∧ m ≤ mHi ∧ mHi ≤ hi ∧ f mLo mHi = true := by
  unfold DualProvable.allBlocksInRange at h
  dsimp only at h
  set st := max 1 step
  have hst : 1 ≤ st := le_max_left 1 step
  rw [ite_eq_right (by omega : ¬ hi < lo)] at h
  have hcov : m < lo + ((hi - lo + 1 + st - 1) / st) * st := by
    have hdiv := Nat.div_add_mod (hi - lo + 1 + st - 1) st
    have hmod := Nat.mod_lt (hi - lo + 1 + st - 1) (by omega : 0 < st)
    have hcomm : st * ((hi - lo + 1 + st - 1) / st) = ((hi - lo + 1 + st - 1) / st) * st :=
      Nat.mul_comm _ _
    omega
  exact allBlocksInRangeGo_eq_true hst _ lo m h hlo hhi hcov

/-- Soundness of `DualProvable.checkDualMcmcBlock` across ALL 31 `RedCostModel`s! -/
theorem checkDualMcmcBlock_allModels_sound
    {model : RedCostModel} {targetBits volRatioLo : ℚ}
    {mMinDim M bLo bHi beta : ℕ} {logQ : Interval} {grid : List (ℚ × ℚ)} {prec : ℕ}
    (hvalid : (bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo)
    (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) (hmLe : mMinDim ≤ M)
    (hck : DualProvable.checkDualMcmcBlock model targetBits mMinDim volRatioLo logQ grid prec bLo bHi = true) :
    (targetBits : ℝ) ≤ log2CostReal model beta M ∨
    ∃ b0 b1 : ℕ, ((b0 = 40 ∧ b1 = 40) ∨ 41 ≤ b0) ∧ b0 ≤ beta ∧ beta ≤ b1 ∧
      ∀ pair ∈ grid,
        targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo
          (logDeltaBlockInterval b0 b1 prec).lo logQ pair.2 := by
  unfold DualProvable.checkDualMcmcBlock at hck
  dsimp only at hck
  have hb40 : 40 ≤ bLo := by rcases hvalid with ⟨rfl, _⟩ | h41 <;> omega
  by_cases hbkz : targetBits ≤ model.unboundedCostBlockLower bLo bHi mMinDim prec
  · left
    exact le_trans (by exact_mod_cast hbkz) (unboundedCostBlockLower_sound model hb40 hlo hhi hmLe)
  · rw [ite_eq_right hbkz] at hck
    right
    refine ⟨bLo, bHi, hvalid, hlo, hhi, fun pair hmem => ?_⟩
    have hall := List.all_eq_true.mp hck pair hmem
    exact of_decide_eq_true hall

/-- Soundness of `DualProvable.checkDualMcmcBlock`. -/
theorem checkDualMcmcBlock_sound
    {model : RedCostModel} {targetBits volRatioLo : ℚ}
    {mMinDim M bLo bHi beta : ℕ} {logQ : Interval} {grid : List (ℚ × ℚ)} {prec : ℕ}
    (_hslope : 0 < model.linearSlopeLower)
    (hvalid : (bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo)
    (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) (hmLe : mMinDim ≤ M)
    (hck : DualProvable.checkDualMcmcBlock model targetBits mMinDim volRatioLo logQ grid prec bLo bHi = true) :
    (targetBits : ℝ) ≤ log2CostReal model beta M ∨
    ∃ b0 b1 : ℕ, ((b0 = 40 ∧ b1 = 40) ∨ 41 ≤ b0) ∧ b0 ≤ beta ∧ beta ≤ b1 ∧
      ∀ pair ∈ grid,
        targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo
          (logDeltaBlockInterval b0 b1 prec).lo logQ pair.2 :=
  checkDualMcmcBlock_allModels_sound hvalid hlo hhi hmLe hck

/-- Soundness of `DualProvable.checkDualMcmcBisect` across ALL 31 `RedCostModel`s! -/
theorem checkDualMcmcBisect_allModels_sound
    {model : RedCostModel} {targetBits volRatioLo : ℚ}
    {mMinDim M beta : ℕ} {logQ : Interval} {grid : List (ℚ × ℚ)} {prec : ℕ}
    (hmLe : mMinDim ≤ M) :
    ∀ (fuel bLo bHi : ℕ), 41 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      DualProvable.checkDualMcmcBisect model targetBits mMinDim volRatioLo logQ grid prec bLo bHi fuel = true →
      (targetBits : ℝ) ≤ log2CostReal model beta M ∨
      ∃ b0 b1 : ℕ, ((b0 = 40 ∧ b1 = 40) ∨ 41 ≤ b0) ∧ b0 ≤ beta ∧ beta ≤ b1 ∧
        ∀ pair ∈ grid,
          targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo
            (logDeltaBlockInterval b0 b1 prec).lo logQ pair.2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro bLo bHi hb41 hlo hhi hck
    unfold DualProvable.checkDualMcmcBisect at hck
    exact checkDualMcmcBlock_allModels_sound (Or.inr hb41) hlo hhi hmLe hck
  | succ f ih =>
    intro bLo bHi hb41 hlo hhi hck
    unfold DualProvable.checkDualMcmcBisect at hck
    by_cases hblk : DualProvable.checkDualMcmcBlock model targetBits mMinDim volRatioLo logQ grid prec bLo bHi = true
    · exact checkDualMcmcBlock_allModels_sound (Or.inr hb41) hlo hhi hmLe hblk
    · rw [ite_eq_right hblk] at hck
      by_cases hge : bLo ≥ bHi
      · rw [ite_eq_left hge] at hck; simp at hck
      · rw [ite_eq_right hge] at hck
        dsimp only at hck
        have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hck
        set mid := (bLo + bHi) / 2
        by_cases hleMid : beta ≤ mid
        · exact ih bLo mid hb41 hlo hleMid hL
        · exact ih (mid + 1) bHi (by omega) (by omega) hhi hR

/-- Soundness of `DualProvable.checkDualMcmcBisect`. -/
theorem checkDualMcmcBisect_sound
    {model : RedCostModel} {targetBits volRatioLo : ℚ}
    {mMinDim M beta : ℕ} {logQ : Interval} {grid : List (ℚ × ℚ)} {prec : ℕ}
    (_hslope : 0 < model.linearSlopeLower) (hmLe : mMinDim ≤ M) :
    ∀ (fuel bLo bHi : ℕ), 41 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      DualProvable.checkDualMcmcBisect model targetBits mMinDim volRatioLo logQ grid prec bLo bHi fuel = true →
      (targetBits : ℝ) ≤ log2CostReal model beta M ∨
      ∃ b0 b1 : ℕ, ((b0 = 40 ∧ b1 = 40) ∨ 41 ≤ b0) ∧ b0 ≤ beta ∧ beta ≤ b1 ∧
        ∀ pair ∈ grid,
          targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo
            (logDeltaBlockInterval b0 b1 prec).lo logQ pair.2 :=
  checkDualMcmcBisect_allModels_sound hmLe

/-- Soundness of `DualProvable.checkDualMcmcBetaRange` across ALL 31 `RedCostModel`s! -/
theorem checkDualMcmcBetaRange_allModels_sound
    {model : RedCostModel} {targetBits volRatioLo : ℚ}
    {mMinDim M bLim beta prec : ℕ} {logQ : Interval} {grid : List (ℚ × ℚ)}
    (hb40 : 40 ≤ beta) (hbLim : beta ≤ bLim) (hmLe : mMinDim ≤ M)
    (hck : DualProvable.checkDualMcmcBetaRange model targetBits mMinDim volRatioLo logQ grid bLim prec = true) :
    (targetBits : ℝ) ≤ log2CostReal model beta M ∨
    ∃ b0 b1 : ℕ, ((b0 = 40 ∧ b1 = 40) ∨ 41 ≤ b0) ∧ b0 ≤ beta ∧ beta ≤ b1 ∧
      ∀ pair ∈ grid,
        targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo
          (logDeltaBlockInterval b0 b1 prec).lo logQ pair.2 := by
  unfold DualProvable.checkDualMcmcBetaRange at hck
  rw [ite_eq_right (by omega : ¬ bLim < 40)] at hck
  cases h40 : DualProvable.checkDualMcmcBlock model targetBits mMinDim volRatioLo logQ grid prec 40 40 with
  | false => rw [h40] at hck; simp at hck
  | true =>
    rw [h40] at hck
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
    by_cases hbeq : beta = 40
    · subst hbeq
      exact checkDualMcmcBlock_allModels_sound (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl hmLe h40
    · have hb41 : 41 ≤ beta := by omega
      rw [ite_eq_right (by omega : ¬ bLim ≤ 40)] at hck
      have hLoop : ∀ (rem b0 : ℕ), 41 ≤ b0 →
          DualProvable.checkDualMcmcLoopB model targetBits mMinDim volRatioLo logQ grid bLim prec b0 rem = true →
          b0 ≤ beta → beta < b0 + rem * 16 →
          (targetBits : ℝ) ≤ log2CostReal model beta M ∨
          ∃ x0 x1 : ℕ, ((x0 = 40 ∧ x1 = 40) ∨ 41 ≤ x0) ∧ x0 ≤ beta ∧ beta ≤ x1 ∧
            ∀ pair ∈ grid,
              targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo
                (logDeltaBlockInterval x0 x1 prec).lo logQ pair.2 := by
        intro rem
        induction rem with
        | zero => intro b0 _ _ h1 h2; omega
        | succ k ih =>
          intro b0 hb041 hloop hge hlt
          unfold DualProvable.checkDualMcmcLoopB at hloop
          rw [ite_eq_right (by omega : ¬ b0 > bLim)] at hloop
          dsimp only at hloop
          set bHi := min bLim (b0 + 15)
          cases hbi : DualProvable.checkDualMcmcBisect model targetBits mMinDim volRatioLo logQ grid prec b0 bHi 2 with
          | false => rw [hbi] at hloop; simp at hloop
          | true =>
            rw [hbi] at hloop
            simp only [↓reduceIte] at hloop
            by_cases hleHi : beta ≤ bHi
            · exact checkDualMcmcBisect_allModels_sound hmLe 2 b0 bHi hb041 hge hleHi hbi
            · have hbHiEq : bHi = b0 + 15 := Nat.min_eq_right (by omega)
              exact ih (bHi + 1) (by omega) hloop (by omega) (by
                have : (k + 1) * 16 = k * 16 + 16 := by ring
                omega)
      have hcov : beta < 41 + ((bLim - 41 + 16) / 16) * 16 := by
        have hdiv := Nat.div_add_mod (bLim - 41 + 16) 16
        have hmod := Nat.mod_lt (bLim - 41 + 16) (by norm_num : 0 < 16)
        have hcomm : 16 * ((bLim - 41 + 16) / 16) = ((bLim - 41 + 16) / 16) * 16 := Nat.mul_comm _ _
        omega
      exact hLoop _ 41 le_rfl hck hb41 hcov

/-- Soundness of `DualProvable.checkDualMcmcBetaRange`. -/
theorem checkDualMcmcBetaRange_sound
    {model : RedCostModel} {targetBits volRatioLo : ℚ}
    {mMinDim M bLim beta prec : ℕ} {logQ : Interval} {grid : List (ℚ × ℚ)}
    (_hslope : 0 < model.linearSlopeLower)
    (hb40 : 40 ≤ beta) (hbLim : beta ≤ bLim) (hmLe : mMinDim ≤ M)
    (hck : DualProvable.checkDualMcmcBetaRange model targetBits mMinDim volRatioLo logQ grid bLim prec = true) :
    (targetBits : ℝ) ≤ log2CostReal model beta M ∨
    ∃ b0 b1 : ℕ, ((b0 = 40 ∧ b1 = 40) ∨ 41 ≤ b0) ∧ b0 ≤ beta ∧ beta ≤ b1 ∧
      ∀ pair ∈ grid,
        targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo
          (logDeltaBlockInterval b0 b1 prec).lo logQ pair.2 :=
  checkDualMcmcBetaRange_allModels_sound hb40 hbLim hmLe hck

/-- Soundness of `DualProvable.checkDualMcmcBetaRangeFrom2` across ALL 31 `RedCostModel`s and ALL `2 ≤ beta ≤ bLim`! -/
theorem checkDualMcmcBetaRangeFrom2_allModels_sound
    {model : RedCostModel} {targetBits volRatioLo : ℚ}
    {mMinDim M bLim beta prec : ℕ} {logQ : Interval} {grid : List (ℚ × ℚ)}
    (hprec : 8 ≤ prec)
    (hb2 : 2 ≤ beta) (hbLim : beta ≤ bLim) (hmLe : mMinDim ≤ M)
    (hck : DualProvable.checkDualMcmcBetaRangeFrom2 model targetBits mMinDim volRatioLo logQ grid bLim prec = true) :
    (targetBits : ℝ) ≤ log2CostReal model beta M ∨
    ∃ logDLo : ℚ, (logDLo : ℝ) ≤ logDeltaReal beta ∧
      ∀ pair ∈ grid,
        targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo logDLo logQ pair.2 := by
  unfold DualProvable.checkDualMcmcBetaRangeFrom2 at hck
  rw [ite_eq_right (by omega : ¬ bLim < 2)] at hck
  dsimp only at hck
  have ⟨hSmall, hLarge⟩ := Bool.and_eq_true_iff.mp hck
  by_cases hlt40 : beta < 40
  · right
    refine ⟨(logDeltaInterval 40 prec).lo, ?_, fun pair hmem => ?_⟩
    · exact le_trans (logDeltaInterval_contains 40 prec hprec).1 (logDeltaReal_40_le_of_le40 (by omega))
    · exact of_decide_eq_true (List.all_eq_true.mp hSmall pair hmem)
  · rcases checkDualMcmcBetaRange_allModels_sound (by omega) hbLim hmLe hLarge with hbkz | ⟨b0, b1, hbVal, hb0, hb1, hGrid⟩
    · exact Or.inl hbkz
    · right
      exact ⟨(logDeltaBlockInterval b0 b1 prec).lo,
        (logDeltaBlockInterval_contains hbVal hb0 hb1 hprec).1, hGrid⟩

/-- Soundness of `DualProvable.checkDualMcmcBetaRangeFrom2` across ALL `2 ≤ beta ≤ bLim`:
either BKZ cost `(targetBits : ℝ) ≤ log2CostReal model beta M`, OR there exists `logDLo : ℚ`
with `(logDLo : ℝ) ≤ logDeltaReal beta` such that EVERY `(log2NLo, logSHi) ∈ grid` satisfies
`targetBits ≤ log2NLo + mcmcPrefixClosedLog2 mMinDim volRatioLo logDLo logQ logSHi`! -/
theorem checkDualMcmcBetaRangeFrom2_sound
    {model : RedCostModel} {targetBits volRatioLo : ℚ}
    {mMinDim M bLim beta prec : ℕ} {logQ : Interval} {grid : List (ℚ × ℚ)}
    (hprec : 8 ≤ prec)
    (_hslope : 0 < model.linearSlopeLower)
    (hb2 : 2 ≤ beta) (hbLim : beta ≤ bLim) (hmLe : mMinDim ≤ M)
    (hck : DualProvable.checkDualMcmcBetaRangeFrom2 model targetBits mMinDim volRatioLo logQ grid bLim prec = true) :
    (targetBits : ℝ) ≤ log2CostReal model beta M ∨
    ∃ logDLo : ℚ, (logDLo : ℝ) ≤ logDeltaReal beta ∧
      ∀ pair ∈ grid,
        targetBits ≤ pair.1 + DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo logDLo logQ pair.2 :=
  checkDualMcmcBetaRangeFrom2_allModels_sound hprec hb2 hbLim hmLe hck

/-- Soundness of `DualProvable.thetaZInterval`'s lower bound over `ℝ`. -/
theorem thetaZInterval_lo_le {rI : Interval} {r : ℝ} {prec : ℕ}
    (hrI : rI.Contains r) (hrLo : 0 < rI.lo) :
    ((DualProvable.thetaZInterval rI prec).lo : ℝ) ≤ thetaZLowerReal r := by
  have hrPos : 0 < r := lt_of_lt_of_le (by exact_mod_cast hrLo) hrI.1
  have hevalSmall : ∀ (sI : Interval) (s : ℝ), sI.Contains s → 0 < sI.lo →
      let s2 := Interval.mul sI sI
      let x := Interval.divPos Interval.pi s2 prec
      ((if x.lo ≥ 60 then (⟨1, 1 + 1 / (2 ^ 80 : ℚ)⟩ : Interval)
       else if x.hi ≥ 100000 then (⟨1, 7⟩ : Interval)
       else
        let t1 := Interval.exp (Interval.neg x) prec
        let x4 := Interval.scaleNonneg 4 x
        let t2 := if x4.lo ≥ 60 then ⟨0, 1 / (2 ^ 80 : ℚ)⟩
                  else Interval.exp (Interval.neg x4) prec
        let x5 := Interval.scaleNonneg 5 x
        let geomDenLo : ℚ :=
          if x5.lo ≥ 60 then 1 - 1 / (2 ^ 80 : ℚ)
          else max (1 / 2) (1 - (Interval.exp (Interval.neg x5) prec).hi)
        (⟨1 + 2 * max 0 t1.lo + 2 * max 0 t2.lo,
          1 + 2 * max 0 t1.hi + 2 * max 0 t2.hi / geomDenLo⟩ : Interval).roundOut prec).lo : ℝ) ≤
      1 + 2 * Real.exp (-Real.pi / s ^ 2) + 2 * Real.exp (-4 * Real.pi / s ^ 2) := by
    intro sI s hsI hsLo
    dsimp only
    set s2 := Interval.mul sI sI
    set x := Interval.divPos Interval.pi s2 prec
    have hsLe : sI.lo ≤ sI.hi := by
      have : (sI.lo : ℝ) ≤ (sI.hi : ℝ) := le_trans hsI.1 hsI.2
      exact_mod_cast this
    have hsHiPos : (0 : ℚ) < sI.hi := lt_of_lt_of_le hsLo hsLe
    have hs2Pos : 0 < s2.lo := by
      dsimp only [s2]
      rw [Interval.mul_of_nonneg hsLo.le hsLo.le]
      exact mul_pos hsLo hsLo
    have hs2C : s2.Contains (s ^ 2) := by
      have := hsI.mul hsI; rwa [sq]
    have hxC : x.Contains (Real.pi / s ^ 2) := pi_contains.divPos hs2C hs2Pos prec
    have hxLoNn : (0 : ℝ) ≤ (x.lo : ℝ) := by
      have : (0 : ℚ) ≤ x.lo := by
        -- `x = divPos pi s2 prec`, `pi.lo > 0`, `s2.lo > 0` => `floorDyadic prec (pi.lo / s2.hi) ≥ 0`
        unfold x Interval.divPos Interval.mulRound Interval.roundOut
        have hpiLo : (0 : ℚ) < Interval.pi.lo := by norm_num [Interval.pi]
        have hs2Hi : (0 : ℚ) < s2.hi := lt_of_lt_of_le hs2Pos (by
          have : (s2.lo : ℝ) ≤ (s2.hi : ℝ) := le_trans hs2C.1 hs2C.2
          exact_mod_cast this)
        have hinvLo : (0 : ℚ) ≤ (Interval.invPos s2 prec).lo := by
          unfold Interval.invPos
          rw [ite_eq_left hs2Pos]
          simp only [Interval.roundOut]
          exact floorDyadic_nonneg _ (div_nonneg (by norm_num) (le_of_lt hs2Hi))
        have hinvHi : (0 : ℚ) ≤ (Interval.invPos s2 prec).hi := by
          have hinvC := hs2C.invPos hs2Pos prec
          have : ((Interval.invPos s2 prec).lo : ℝ) ≤ ((Interval.invPos s2 prec).hi : ℝ) :=
            le_trans hinvC.1 hinvC.2
          exact le_trans hinvLo (by exact_mod_cast this)
        have hpiHi : (0 : ℚ) ≤ Interval.pi.hi := by norm_num [Interval.pi]
        have hmulNn : (0 : ℚ) ≤ (Interval.mul Interval.pi (Interval.invPos s2 prec)).lo := by
          rw [Interval.mul_of_nonneg hpiLo.le hinvLo]
          exact mul_nonneg hpiLo.le hinvLo
        exact floorDyadic_nonneg prec hmulNn
      exact_mod_cast this
    by_cases hx60 : x.lo ≥ 60
    · rw [ite_eq_left hx60]
      simp only [Rat.cast_one]
      have h1 : 0 ≤ Real.exp (-Real.pi / s ^ 2) := le_of_lt (Real.exp_pos _)
      have h2 : 0 ≤ Real.exp (-4 * Real.pi / s ^ 2) := le_of_lt (Real.exp_pos _)
      linarith
    · rw [ite_eq_right hx60]
      by_cases hxHi : x.hi ≥ 100000
      · rw [ite_eq_left hxHi]
        simp only [Rat.cast_one]
        have h1 : 0 ≤ Real.exp (-Real.pi / s ^ 2) := le_of_lt (Real.exp_pos _)
        have h2 : 0 ≤ Real.exp (-4 * Real.pi / s ^ 2) := le_of_lt (Real.exp_pos _)
        linarith
      · rw [ite_eq_right hxHi]
        have hxLoLt : (x.lo : ℝ) < 60 := by exact_mod_cast (not_le.mp hx60)
        have hxHiLt : (x.hi : ℝ) < 100000 := by exact_mod_cast (not_le.mp hxHi)
        have hxHiNn : (0 : ℝ) ≤ (x.hi : ℝ) := le_trans hxLoNn (le_trans hxC.1 hxC.2)
        have hnegX : (Interval.neg x).Contains (-Real.pi / s ^ 2) := by
          simpa [neg_div] using hxC.neg
        have ht1 := hnegX.exp
          (by simp only [Interval.neg, Rat.cast_neg, abs_neg, abs_of_nonneg hxHiNn]; linarith)
          (by simp only [Interval.neg, Rat.cast_neg, abs_neg, abs_of_nonneg hxLoNn]; linarith) prec
        have ht1Lo : ((max 0 (Interval.exp (Interval.neg x) prec).lo : ℚ) : ℝ) ≤
            Real.exp (-Real.pi / s ^ 2) := by
          simp only [Rat.cast_max, Rat.cast_zero]
          exact max_le (le_of_lt (Real.exp_pos _)) ht1.1
        have ht2Lo : ((max 0 (if (Interval.scaleNonneg 4 x).lo ≥ 60 then (⟨0, 1 / (2 ^ 80 : ℚ)⟩ : Interval)
            else Interval.exp (Interval.neg (Interval.scaleNonneg 4 x)) prec).lo : ℚ) : ℝ) ≤
            Real.exp (-4 * Real.pi / s ^ 2) := by
          by_cases hx4 : (Interval.scaleNonneg 4 x).lo ≥ 60
          · rw [ite_eq_left hx4]
            simp only [max_self, Rat.cast_zero]
            exact le_of_lt (Real.exp_pos _)
          · rw [ite_eq_right hx4]
            have h4x : (Interval.scaleNonneg 4 x).Contains (4 * Real.pi / s ^ 2) := by
              have := hxC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)
              simp only [Rat.cast_ofNat] at this
              rwa [show (4 : ℝ) * (Real.pi / s ^ 2) = 4 * Real.pi / s ^ 2 by ring] at this
            have hneg4x : (Interval.neg (Interval.scaleNonneg 4 x)).Contains (-4 * Real.pi / s ^ 2) := by
              have := h4x.neg
              rwa [show -(4 * Real.pi / s ^ 2) = -4 * Real.pi / s ^ 2 by ring] at this
            have ht2 := hneg4x.exp
              (by
                simp only [Interval.neg, Interval.scaleNonneg, Rat.cast_neg, Rat.cast_mul,
                  Rat.cast_ofNat, abs_neg]
                rw [abs_of_nonneg (by linarith)]; linarith)
              (by
                simp only [Interval.neg, Interval.scaleNonneg, Rat.cast_neg, Rat.cast_mul,
                  Rat.cast_ofNat, abs_neg]
                rw [abs_of_nonneg (by linarith)]; linarith) prec
            simp only [Rat.cast_max, Rat.cast_zero]
            exact max_le (le_of_lt (Real.exp_pos _)) ht2.1
        have hround := floorDyadic_le prec
          (1 + 2 * max 0 (Interval.exp (Interval.neg x) prec).lo +
            2 * max 0 (if (Interval.scaleNonneg 4 x).lo ≥ 60 then (⟨0, 1 / (2 ^ 80 : ℚ)⟩ : Interval)
              else Interval.exp (Interval.neg (Interval.scaleNonneg 4 x)) prec).lo)
        have hroundR : ((Interval.roundOut
          ⟨1 + 2 * max 0 (Interval.exp (Interval.neg x) prec).lo +
            2 * max 0 (if (Interval.scaleNonneg 4 x).lo ≥ 60 then ⟨0, 1 / (2 ^ 80 : ℚ)⟩
              else Interval.exp (Interval.neg (Interval.scaleNonneg 4 x)) prec).lo,
           1 + 2 * max 0 (Interval.exp (Interval.neg x) prec).hi +
            2 * max 0 (if (Interval.scaleNonneg 4 x).lo ≥ 60 then ⟨0, 1 / (2 ^ 80 : ℚ)⟩
              else Interval.exp (Interval.neg (Interval.scaleNonneg 4 x)) prec).hi /
              (if (Interval.scaleNonneg 5 x).lo ≥ 60 then 1 - 1 / (2 ^ 80 : ℚ)
               else max (1 / 2) (1 - (Interval.exp (Interval.neg (Interval.scaleNonneg 5 x)) prec).hi))⟩ prec).lo : ℝ) ≤
            ((1 + 2 * max 0 (Interval.exp (Interval.neg x) prec).lo +
              2 * max 0 (if (Interval.scaleNonneg 4 x).lo ≥ 60 then (⟨0, 1 / (2 ^ 80 : ℚ)⟩ : Interval)
                else Interval.exp (Interval.neg (Interval.scaleNonneg 4 x)) prec).lo : ℚ) : ℝ) := by
          simpa [Interval.roundOut] using (Rat.cast_le (K := ℝ)).mpr hround
        calc
          _ ≤ _ := hroundR
          _ = 1 + 2 * ((max 0 (Interval.exp (Interval.neg x) prec).lo : ℚ) : ℝ) +
              2 * ((max 0 (if (Interval.scaleNonneg 4 x).lo ≥ 60 then (⟨0, 1 / (2 ^ 80 : ℚ)⟩ : Interval)
                else Interval.exp (Interval.neg (Interval.scaleNonneg 4 x)) prec).lo : ℚ) : ℝ) := by
            push_cast; ring
          _ ≤ 1 + 2 * Real.exp (-Real.pi / s ^ 2) + 2 * Real.exp (-4 * Real.pi / s ^ 2) := by
            linarith
  have hrightBound : ∀ (R : Interval), R.Contains r → 1 ≤ R.lo →
      let invR := Interval.invPos R prec
      let thInv := if invR.lo ≤ 0 then Interval.point 1 else
        let s2 := Interval.mul invR invR
        let x := Interval.divPos Interval.pi s2 prec
        if x.lo ≥ 60 then (⟨1, 1 + 1 / (2 ^ 80 : ℚ)⟩ : Interval)
        else if x.hi ≥ 100000 then (⟨1, 7⟩ : Interval)
        else
          let t1 := Interval.exp (Interval.neg x) prec
          let x4 := Interval.scaleNonneg 4 x
          let t2 := if x4.lo ≥ 60 then ⟨0, 1 / (2 ^ 80 : ℚ)⟩
                    else Interval.exp (Interval.neg x4) prec
          let x5 := Interval.scaleNonneg 5 x
          let geomDenLo : ℚ :=
            if x5.lo ≥ 60 then 1 - 1 / (2 ^ 80 : ℚ)
            else max (1 / 2) (1 - (Interval.exp (Interval.neg x5) prec).hi)
          (⟨1 + 2 * max 0 t1.lo + 2 * max 0 t2.lo,
            1 + 2 * max 0 t1.hi + 2 * max 0 t2.hi / geomDenLo⟩ : Interval).roundOut prec
      ((Interval.mulRound R thInv prec).lo : ℝ) ≤
        r * (1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2)) := by
    intro R hRC hR1
    dsimp only
    have hRPos : (0 : ℚ) < R.lo := lt_of_lt_of_le (by norm_num) hR1
    set invR := Interval.invPos R prec
    set thInv : Interval := if invR.lo ≤ 0 then Interval.point 1 else
      let s2 := Interval.mul invR invR
      let x := Interval.divPos Interval.pi s2 prec
      if x.lo ≥ 60 then (⟨1, 1 + 1 / (2 ^ 80 : ℚ)⟩ : Interval)
      else if x.hi ≥ 100000 then (⟨1, 7⟩ : Interval)
      else
        let t1 := Interval.exp (Interval.neg x) prec
        let x4 := Interval.scaleNonneg 4 x
        let t2 := if x4.lo ≥ 60 then ⟨0, 1 / (2 ^ 80 : ℚ)⟩
                  else Interval.exp (Interval.neg x4) prec
        let x5 := Interval.scaleNonneg 5 x
        let geomDenLo : ℚ :=
          if x5.lo ≥ 60 then 1 - 1 / (2 ^ 80 : ℚ)
          else max (1 / 2) (1 - (Interval.exp (Interval.neg x5) prec).hi)
        (⟨1 + 2 * max 0 t1.lo + 2 * max 0 t2.lo,
          1 + 2 * max 0 t1.hi + 2 * max 0 t2.hi / geomDenLo⟩ : Interval).roundOut prec
    have hthLo : (thInv.lo : ℝ) ≤ 1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2) := by
      by_cases hinv : invR.lo ≤ 0
      · simp only [thInv, hinv, ↓reduceIte, Interval.point, Rat.cast_one]
        have h1 : 0 ≤ Real.exp (-Real.pi * r ^ 2) := le_of_lt (Real.exp_pos _)
        have h2 : 0 ≤ Real.exp (-4 * Real.pi * r ^ 2) := le_of_lt (Real.exp_pos _)
        linarith
      · simp only [thInv, hinv, ↓reduceIte]
        have hinvC : invR.Contains (1 / r) := by
          simpa [one_div] using hRC.invPos hRPos prec
        have h := hevalSmall invR (1 / r) hinvC (not_le.mp hinv)
        have hsq1 : -Real.pi / (1 / r) ^ 2 = -Real.pi * r ^ 2 := by
          field_simp [ne_of_gt hrPos]
        have hsq4 : -4 * Real.pi / (1 / r) ^ 2 = -4 * Real.pi * r ^ 2 := by
          field_simp [ne_of_gt hrPos]
        rwa [hsq1, hsq4] at h
    have hround := floorDyadic_le prec (Interval.mul R thInv).lo
    have hroundR : ((Interval.mulRound R thInv prec).lo : ℝ) ≤ ((Interval.mul R thInv).lo : ℝ) := by
      simpa [Interval.mulRound, Interval.roundOut] using (Rat.cast_le (K := ℝ)).mpr hround
    have hmulLo : ((Interval.mul R thInv).lo : ℝ) ≤ (R.lo : ℝ) * (thInv.lo : ℝ) := by
      have : (Interval.mul R thInv).lo ≤ R.lo * thInv.lo := by
        have hRle : R.lo ≤ R.hi := hRC.valid
        unfold Interval.mul
        rw [ite_eq_left (le_of_lt hRPos)]
        split_ifs with h1 h2 <;> dsimp only
        · exact le_rfl
        · nlinarith
        · nlinarith
      exact_mod_cast this
    have hRloNn : (0 : ℝ) ≤ (R.lo : ℝ) := by exact_mod_cast (le_of_lt hRPos)
    have hTargetPos : 0 ≤ 1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2) := by
      have h1 : 0 ≤ Real.exp (-Real.pi * r ^ 2) := le_of_lt (Real.exp_pos _)
      have h2 : 0 ≤ Real.exp (-4 * Real.pi * r ^ 2) := le_of_lt (Real.exp_pos _)
      linarith
    calc
      ((Interval.mulRound R thInv prec).lo : ℝ) ≤ ((Interval.mul R thInv).lo : ℝ) := hroundR
      _ ≤ (R.lo : ℝ) * (thInv.lo : ℝ) := hmulLo
      _ ≤ (R.lo : ℝ) * (1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2)) :=
          mul_le_mul_of_nonneg_left hthLo hRloNn
      _ ≤ r * (1 + 2 * Real.exp (-Real.pi * r ^ 2) + 2 * Real.exp (-4 * Real.pi * r ^ 2)) :=
          mul_le_mul_of_nonneg_right hRC.1 hTargetPos
  unfold DualProvable.thetaZInterval
  rw [ite_eq_right (not_le.mpr hrLo)]
  dsimp only
  by_cases hhi1 : rI.hi ≤ 1
  · rw [ite_eq_left hhi1]
    have hrLe1 : r ≤ 1 := le_trans hrI.2 (by exact_mod_cast hhi1)
    unfold thetaZLowerReal
    rw [ite_eq_left hrLe1]
    exact hevalSmall rI r hrI hrLo
  · rw [ite_eq_right hhi1]
    by_cases hlo1 : rI.lo ≥ 1
    · rw [ite_eq_left hlo1]
      unfold thetaZLowerReal
      by_cases hr1 : r ≤ 1
      · have hrEq : r = 1 := le_antisymm hr1 (le_trans (by exact_mod_cast hlo1) hrI.1)
        subst hrEq
        rw [ite_eq_left (le_refl 1)]
        simpa using hrightBound rI hrI hlo1
      · rw [ite_eq_right hr1]
        exact hrightBound rI hrI hlo1
    · rw [ite_eq_right hlo1]
      unfold thetaZLowerReal
      by_cases hr1 : r ≤ 1
      · rw [ite_eq_left hr1]
        simp only [Rat.cast_min]
        refine le_trans (min_le_left _ _) ?_
        exact hevalSmall ⟨rI.lo, 1⟩ r ⟨hrI.1, by simpa using hr1⟩ hrLo
      · rw [ite_eq_right hr1]
        simp only [Rat.cast_min]
        refine le_trans (min_le_right _ _) ?_
        exact hrightBound ⟨1, rI.hi⟩ ⟨by simpa using le_of_lt (not_le.mp hr1), hrI.2⟩ (le_refl 1)

/-- Exact real-valued lower bound on the Provable Dual Attack total `log₂` cost at
`(m, nGuess, beta, s)` (Pouly–Shen `ePrint 2023/1508` Eq. (24) & Qu–Xu `2025/859` §4.2):
`max(T_BKZ(beta, m), nGuess · log₂(guessMod), log₂(N(m, s)), log₂(N(m, s)) + mcmcLog2)`. -/
def provableDualCostLowerReal (p : LWEParams) (model : RedCostModel)
    (m nGuess beta : ℕ) (s : ℝ) (guessMod : ℕ) (mcmcLog2 : ℝ) : ℝ :=
  max (log2CostReal model beta m)
    (max ((nGuess : ℝ) * (Real.log (guessMod : ℝ) / Real.log 2))
      (max (provableDualSampleLog2Real p m s)
        (provableDualSampleLog2Real p m s + mcmcLog2)))

/-- Helper lemma for `DualProvable.allInRange`. -/
theorem allInRange_eq_true {f : ℕ → Bool} {start count : ℕ}
    (h : DualProvable.allInRange f start count = true) :
    ∀ i : ℕ, start ≤ i → i < start + count → f i = true := by
  induction count generalizing start with
  | zero => intro i h1 h2; omega
  | succ rem ih =>
    intro i h1 h2
    unfold DualProvable.allInRange at h
    cases hf : f start with
    | false => simp [hf] at h
    | true =>
      simp only [hf, ↓reduceIte] at h
      by_cases hi : i = start
      · subst hi; exact hf
      · exact ih h i (by omega) (by omega)

/-- Alternating Taylor bounds for `exp(-v)` on `[0, ∞)`:
even partial sums (`2k` terms) lie below `exp(-v)` and odd partial sums (`2k + 1` terms) lie above. -/
private theorem exp_neg_taylor_even_odd :
    ∀ (k : ℕ) (v : ℝ), 0 ≤ v →
      (∑ j ∈ Finset.range (2 * k), (-v) ^ j / (j.factorial : ℝ)) ≤ Real.exp (-v) ∧
      Real.exp (-v) ≤ ∑ j ∈ Finset.range (2 * k + 1), (-v) ^ j / (j.factorial : ℝ) := by
  have hderivSum : ∀ (m : ℕ) (x : ℝ),
      HasDerivAt (fun t : ℝ => Real.exp (-t) - ∑ j ∈ Finset.range (m + 1), (-t) ^ j / (j.factorial : ℝ))
        (-(Real.exp (-x) - ∑ j ∈ Finset.range m, (-x) ^ j / (j.factorial : ℝ))) x := by
    intro m x
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    have hsum : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range (m + 1), (-t) ^ j / (j.factorial : ℝ))
        (-∑ j ∈ Finset.range m, (-x) ^ j / (j.factorial : ℝ)) x := by
      have hterm : ∀ j ∈ Finset.range (m + 1),
          HasDerivAt (fun t : ℝ => (-t) ^ j / (j.factorial : ℝ))
            (if j = 0 then 0 else -((-x) ^ (j - 1) / ((j - 1).factorial : ℝ))) x := by
        intro j _
        cases j with
        | zero => simp [hasDerivAt_const]
        | succ r =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
          have hp : HasDerivAt (fun t : ℝ => (-t) ^ (r + 1))
              (((r + 1 : ℕ) : ℝ) * (-x) ^ r * (-1)) x := by
            simpa using ((hasDerivAt_id' x).fun_neg).fun_pow (r + 1)
          have hd := hp.div_const (((r + 1).factorial : ℝ))
          convert hd using 1
          rw [Nat.factorial_succ]
          have hrPos : ((r + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have hfPos : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos r).ne'
          push_cast
          field_simp [hrPos, hfPos]
      have htot := HasDerivAt.fun_sum hterm
      convert htot using 1
      rw [Finset.sum_range_succ']
      simp
    convert hexp.sub hsum using 1
    ring
  have hstepLe : ∀ m : ℕ,
      (∀ t : ℝ, 0 ≤ t → ∑ j ∈ Finset.range m, (-t) ^ j / (j.factorial : ℝ) ≤ Real.exp (-t)) →
      ∀ v : ℝ, 0 ≤ v → Real.exp (-v) ≤ ∑ j ∈ Finset.range (m + 1), (-v) ^ j / (j.factorial : ℝ) := by
    intro m hm v hv
    let g : ℝ → ℝ := fun t => Real.exp (-t) - ∑ j ∈ Finset.range (m + 1), (-t) ^ j / (j.factorial : ℝ)
    have hanti : AntitoneOn g (Set.Ici 0) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
      · exact fun t _ => (hderivSum m t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderivSum m t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderivSum m t).deriv]
        linarith [hm t ht.le]
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [Finset.sum_range_succ']
      simp
    have hgv : g v ≤ g 0 := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hv hv
    dsimp only [g] at hgv hg0
    linarith
  have hstepGe : ∀ m : ℕ,
      (∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ ∑ j ∈ Finset.range m, (-t) ^ j / (j.factorial : ℝ)) →
      ∀ v : ℝ, 0 ≤ v → ∑ j ∈ Finset.range (m + 1), (-v) ^ j / (j.factorial : ℝ) ≤ Real.exp (-v) := by
    intro m hm v hv
    let g : ℝ → ℝ := fun t => Real.exp (-t) - ∑ j ∈ Finset.range (m + 1), (-t) ^ j / (j.factorial : ℝ)
    have hmono : MonotoneOn g (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · exact fun t _ => (hderivSum m t).continuousAt.continuousWithinAt
      · exact fun t _ => (hderivSum m t).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ici] at ht
        rw [(hderivSum m t).deriv]
        linarith [hm t ht.le]
    have hg0 : g 0 = 0 := by
      dsimp only [g]
      rw [Finset.sum_range_succ']
      simp
    have hgv : g 0 ≤ g v := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hv hv
    dsimp only [g] at hgv hg0
    linarith
  intro k
  induction k with
  | zero =>
    intro v hv
    refine ⟨by simpa using (Real.exp_pos (-v)).le, ?_⟩
    simpa using Real.exp_le_one_iff.mpr (by linarith : -v ≤ 0)
  | succ m ih =>
    have heven : ∀ v : ℝ, 0 ≤ v →
        ∑ j ∈ Finset.range (2 * m + 2), (-v) ^ j / (j.factorial : ℝ) ≤ Real.exp (-v) :=
      hstepGe (2 * m + 1) (fun t ht => (ih t ht).2)
    have hodd : ∀ v : ℝ, 0 ≤ v →
        Real.exp (-v) ≤ ∑ j ∈ Finset.range (2 * m + 3), (-v) ^ j / (j.factorial : ℝ) :=
      hstepLe (2 * m + 2) heven
    intro v hv
    exact ⟨by simpa [Nat.mul_add] using heven v hv, by simpa [Nat.mul_add] using hodd v hv⟩

private theorem fact_eq_natFactorial : ∀ n : ℕ, Interval.fact n = n.factorial
  | 0 => rfl
  | n + 1 => by simp [Interval.fact, Nat.factorial_succ, fact_eq_natFactorial n]

private theorem expSmallRat_lo_le (u : ℚ) {n : ℕ} (hn : n = 5 ∨ n = 8) (prec : ℕ) :
    ((Interval.expSmallRat u n prec).lo : ℝ) ≤ Real.exp (u : ℝ) := by
  unfold Interval.expSmallRat
  dsimp only
  set s := Interval.expTaylorSum u n
  set au := if 0 ≤ u then u else -u
  set rem := au ^ n * ((n + 1 : ℕ) : ℚ) / (((Interval.fact n) * n : ℕ) : ℚ)
  have hround : ((Interval.roundOut ⟨s - rem, s + rem⟩ prec).lo : ℝ) ≤ ((s - rem : ℚ) : ℝ) := by
    unfold Interval.roundOut; dsimp only
    exact_mod_cast floorDyadic_le prec (s - rem)
  refine le_trans hround ?_
  rw [Rat.cast_sub]
  have hsEq : (s : ℝ) = ∑ k ∈ Finset.range n, (u : ℝ) ^ k / (k.factorial : ℝ) := expTaylorSum_eq u n
  have hauNn : (0 : ℝ) ≤ (au : ℝ) := by
    dsimp only [au]
    split_ifs with hu
    · exact_mod_cast hu
    · exact_mod_cast (by linarith [not_le.mp hu] : (0 : ℚ) ≤ -u)
  have hremNn : (0 : ℝ) ≤ (rem : ℝ) := by
    dsimp only [rem]; rw [fact_eq_natFactorial]; push_cast; positivity
  rw [hsEq]
  by_cases hu : 0 ≤ u
  · have huR : (0 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hsum := Real.sum_le_exp_of_nonneg huR n
    linarith
  · have huLt : (u : ℝ) < 0 := by exact_mod_cast (not_le.mp hu)
    set v : ℝ := -(u : ℝ)
    have hvPos : 0 < v := by dsimp [v]; linarith
    have huEq : (u : ℝ) = -v := by dsimp [v]; ring
    rw [huEq]
    rcases hn with rfl | rfl
    · have hev := (exp_neg_taylor_even_odd 3 v hvPos.le).1
      rw [show 2 * 3 = 5 + 1 by rfl, Finset.sum_range_succ] at hev
      have hterm5 : (-v) ^ 5 / ((5 : ℕ).factorial : ℝ) = -(v ^ 5 / 120) := by
        norm_num [Nat.factorial]; ring
      rw [hterm5] at hev
      have hauEq : (au : ℝ) = v := by
        dsimp only [au]; rw [ite_eq_right hu]; simp [v]
      have hremEq : (rem : ℝ) = v ^ 5 * 6 / 600 := by
        dsimp only [rem]; rw [fact_eq_natFactorial]; push_cast; rw [hauEq]; norm_num [Nat.factorial]
      rw [hremEq]
      have hv5Nn : 0 ≤ v ^ 5 := pow_nonneg hvPos.le 5
      linarith
    · have hev := (exp_neg_taylor_even_odd 4 v hvPos.le).1
      linarith

private theorem expSmallRat_hi_ge_one_of_nonneg {b : ℚ} (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) (prec : ℕ) :
    (1 : ℚ) ≤ (Interval.expSmallRat b n prec).hi := by
  unfold Interval.expSmallRat
  dsimp only
  have hround : Interval.expTaylorSum b n +
      (if 0 ≤ b then b else -b) ^ n * ((n + 1 : ℕ) : ℚ) / (((Interval.fact n) * n : ℕ) : ℚ) ≤
      (Interval.roundOut ⟨Interval.expTaylorSum b n -
        (if 0 ≤ b then b else -b) ^ n * ((n + 1 : ℕ) : ℚ) / (((Interval.fact n) * n : ℕ) : ℚ),
        Interval.expTaylorSum b n +
        (if 0 ≤ b then b else -b) ^ n * ((n + 1 : ℕ) : ℚ) / (((Interval.fact n) * n : ℕ) : ℚ)⟩ prec).hi :=
    le_ceilDyadic prec _
  refine le_trans ?_ hround
  have hR : (1 : ℝ) ≤ ((Interval.expTaylorSum b n +
      (if 0 ≤ b then b else -b) ^ n * ((n + 1 : ℕ) : ℚ) / (((Interval.fact n) * n : ℕ) : ℚ) : ℚ) : ℝ) := by
    rw [Rat.cast_add, expTaylorSum_eq b n, ite_eq_left hb]
    have hbR : (0 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have h0mem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hsum1 : (1 : ℝ) ≤ ∑ k ∈ Finset.range n, (b : ℝ) ^ k / (k.factorial : ℝ) := by
      have h := Finset.single_le_sum (f := fun k : ℕ => (b : ℝ) ^ k / (k.factorial : ℝ))
        (fun k _ => div_nonneg (pow_nonneg hbR k) (Nat.cast_nonneg _)) h0mem
      simpa using h
    have hremNn : (0 : ℝ) ≤ ((b ^ n * ((n + 1 : ℕ) : ℚ) / (((Interval.fact n) * n : ℕ) : ℚ) : ℚ) : ℝ) := by
      push_cast; positivity
    linarith
  exact_mod_cast hR

private theorem expRat_contains_of_le (x : ℚ) (hx : (x : ℝ) ≤ 1000000) (prec : ℕ) :
    (Interval.expRat x prec).Contains (Real.exp (x : ℝ)) := by
  by_cases hxGe : -(1000000 : ℝ) ≤ (x : ℝ)
  · exact expRat_contains x (abs_le.mpr ⟨hxGe, hx⟩) prec
  have hxNeg : (x : ℝ) < -1000000 := not_le.mp hxGe
  unfold Interval.expRat
  set k : ℤ := Interval.ratFloor (x / Interval.ln2.hi)
  set kLn2I : Interval := if 0 ≤ k then Interval.scaleNonneg (k : ℚ) Interval.ln2
    else Interval.neg (Interval.scaleNonneg ((-k : ℤ) : ℚ) Interval.ln2)
  set rI : Interval := Interval.sub (Interval.point x) kLn2I
  set rRounded : Interval := rI.roundOut (prec + 4)
  have hln2HiPos : (0 : ℝ) < (Interval.ln2.hi : ℝ) := by norm_num [Interval.ln2]
  have hkLe : (k : ℝ) ≤ (x : ℝ) / (Interval.ln2.hi : ℝ) := by
    exact_mod_cast ratFloor_le (x / Interval.ln2.hi)
  have hkGt : (x : ℝ) / (Interval.ln2.hi : ℝ) - 1 < (k : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (lt_ratFloor_add_one (x / Interval.ln2.hi))
    push_cast at h; linarith
  have hkNegR : (k : ℝ) < 0 := lt_of_le_of_lt hkLe (div_neg_of_neg_of_pos (by linarith) hln2HiPos)
  have hkNotNn : ¬ (0 : ℤ) ≤ k := by
    intro h
    have hR : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast h
    linarith
  have hkLn2 : kLn2I.Contains ((k : ℝ) * Real.log 2) := by
    dsimp only [kLn2I]; rw [ite_eq_right hkNotNn]
    have hk' : (0 : ℚ) ≤ ((-k : ℤ) : ℚ) := by exact_mod_cast (show (0 : ℤ) ≤ -k by omega)
    simpa [neg_mul] using (ln2_contains.scaleNonneg hk').neg
  have hrI : rRounded.Contains ((x : ℝ) - (k : ℝ) * Real.log 2) :=
    ((point_contains x).sub hkLn2).roundOut (prec + 4)
  have hrIHiBounds : (0 : ℝ) ≤ (rI.hi : ℝ) ∧ (rI.hi : ℝ) ≤ 1 := by
    have hhiEq : (rI.hi : ℝ) = (x : ℝ) - (k : ℝ) * (Interval.ln2.hi : ℝ) := by
      dsimp only [rI, kLn2I]; rw [ite_eq_right hkNotNn]
      simp [Interval.sub, Interval.point, Interval.neg, Interval.scaleNonneg]
    rw [hhiEq]
    have h1 : (k : ℝ) * (Interval.ln2.hi : ℝ) ≤ (x : ℝ) := (le_div_iff₀ hln2HiPos).mp hkLe
    have h2 : (x : ℝ) - (Interval.ln2.hi : ℝ) < (k : ℝ) * (Interval.ln2.hi : ℝ) := by
      have h := (div_lt_iff₀ hln2HiPos).mp (show (x : ℝ) / (Interval.ln2.hi : ℝ) < (k : ℝ) + 1 by linarith)
      linarith
    have hln2Le1 : (Interval.ln2.hi : ℝ) ≤ 1 := by norm_num [Interval.ln2]
    exact ⟨by linarith, by linarith⟩
  have hrRndHiBounds : (0 : ℝ) ≤ (rRounded.hi : ℝ) ∧ (rRounded.hi : ℝ) ≤ 2 := by
    have hge : (rI.hi : ℝ) ≤ (rRounded.hi : ℝ) := by exact_mod_cast le_ceilDyadic (prec + 4) rI.hi
    have hlt := ceilDyadic_lt_add_inv_twoPow (prec + 4) rI.hi
    have hpow1 : (1 : ℚ) ≤ ((2 ^ (prec + 4) : ℕ) : ℚ) := by exact_mod_cast Nat.one_le_two_pow
    have hinv1 : (1 : ℚ) / ((2 ^ (prec + 4) : ℕ) : ℚ) ≤ 1 := (div_le_one (by positivity)).mpr hpow1
    have hle : (rRounded.hi : ℝ) ≤ (rI.hi : ℝ) + 1 := by
      have : rRounded.hi ≤ rI.hi + 1 := by dsimp [rRounded, Interval.roundOut]; linarith
      exact_mod_cast this
    exact ⟨le_trans hrIHiBounds.1 hge, by linarith [hrIHiBounds.2]⟩
  have hord : Interval.seriesOrder prec = 5 ∨ Interval.seriesOrder prec = 8 := by
    unfold Interval.seriesOrder; split_ifs <;> simp
  have heval : ∀ (halves : ℕ) (a b : ℚ) (y : ℝ),
      (a : ℝ) ≤ y → y ≤ (b : ℝ) → (0 : ℝ) ≤ (b : ℝ) → (b : ℝ) ≤ (2 : ℝ) ^ halves →
      (Interval.expRat.evalReduced prec a b halves).Contains (Real.exp y) := by
    intro halves
    induction halves with
    | zero =>
      intro a b y hay hyb hb0 hb1
      simp only [pow_zero] at hb1
      unfold Interval.expRat.evalReduced
      dsimp only
      have hlo : ((Interval.expSmallRat a (Interval.seriesOrder prec) prec).lo : ℝ) ≤ Real.exp y :=
        le_trans (expSmallRat_lo_le a hord prec) (Real.exp_le_exp.mpr hay)
      have hbAbs : |(b : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, hb1⟩
      have hordPos : 0 < Interval.seriesOrder prec := by rcases hord with h | h <;> omega
      have hhiB := expSmallRat_contains b hbAbs hordPos prec
      have hhi : Real.exp y ≤
          ((if a == b then (Interval.expSmallRat a (Interval.seriesOrder prec) prec).hi
            else (Interval.expSmallRat b (Interval.seriesOrder prec) prec).hi : ℚ) : ℝ) := by
        split_ifs with heq
        · rw [beq_iff_eq.mp heq]; exact le_trans (Real.exp_le_exp.mpr hyb) hhiB.2
        · exact le_trans (Real.exp_le_exp.mpr hyb) hhiB.2
      exact ⟨hlo, hhi⟩
    | succ h ih =>
      intro a b y hay hyb hb0 hbLim
      unfold Interval.expRat.evalReduced
      dsimp only
      set ma : ℚ := if 0 ≤ a then a else -a
      set mb : ℚ := if 0 ≤ b then b else -b
      by_cases hsm : (decide (ma ≤ 1 / 8) && decide (mb ≤ 1 / 8)) = true
      · rw [ite_eq_left hsm]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hsm
        have haAbs : |(a : ℝ)| ≤ 1 := by
          have hma : ma ≤ 1 / 8 := hsm.1
          dsimp only [ma] at hma
          by_cases ha : 0 ≤ a
          · rw [ite_eq_left ha] at hma
            exact abs_le.mpr ⟨by exact_mod_cast (by linarith : (-1 : ℚ) ≤ a), by exact_mod_cast (by linarith : a ≤ 1)⟩
          · rw [ite_eq_right ha] at hma
            exact abs_le.mpr ⟨by exact_mod_cast (by linarith : (-1 : ℚ) ≤ a), by exact_mod_cast (by linarith : a ≤ 1)⟩
        have hbAbs : |(b : ℝ)| ≤ 1 := abs_le.mpr ⟨by linarith, by
          have hmb : mb ≤ 1 / 8 := hsm.2
          dsimp only [mb] at hmb
          have hbQ : (0 : ℚ) ≤ b := by exact_mod_cast hb0
          rw [ite_eq_left hbQ] at hmb
          exact_mod_cast (by linarith : b ≤ 1)⟩
        have hordPos : 0 < Interval.seriesOrder prec := by rcases hord with h | h <;> omega
        have hloA := expSmallRat_contains a haAbs hordPos prec
        have hhiB := expSmallRat_contains b hbAbs hordPos prec
        refine ⟨le_trans hloA.1 (Real.exp_le_exp.mpr hay), ?_⟩
        split_ifs with heq
        · rw [beq_iff_eq.mp heq]; exact le_trans (Real.exp_le_exp.mpr hyb) hhiB.2
        · exact le_trans (Real.exp_le_exp.mpr hyb) hhiB.2
      · rw [ite_eq_right hsm]
        have hsub := ih (a / 2) (b / 2) (y / 2)
          (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
          (by push_cast; rw [pow_succ] at hbLim; linarith)
        have hsq := hsub.mulRound hsub prec
        have hexp : Real.exp (y / 2) * Real.exp (y / 2) = Real.exp y := by
          rw [← Real.exp_add]; ring_nf
        rwa [hexp] at hsq
  have hexpR := heval 20 rRounded.lo rRounded.hi ((x : ℝ) - (k : ℝ) * Real.log 2)
    hrI.1 hrI.2 hrRndHiBounds.1 (by linarith [hrRndHiBounds.2] : (rRounded.hi : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ))
  have hscalePos : (0 : ℝ) < (Interval.twoPowInt k : ℝ) := by
    rw [twoPowInt_cast]; exact zpow_pos (by norm_num) k
  have hscaled : (⟨max 0 (Interval.twoPowInt k * (Interval.expRat.evalReduced prec rRounded.lo rRounded.hi 20).lo),
      Interval.twoPowInt k * (Interval.expRat.evalReduced prec rRounded.lo rRounded.hi 20).hi⟩ : Interval).Contains
      (Real.exp (x : ℝ)) := by
    have hexpSplit : Real.exp (x : ℝ) = (Interval.twoPowInt k : ℝ) * Real.exp ((x : ℝ) - (k : ℝ) * Real.log 2) := by
      rw [twoPowInt_cast, show (2 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 2) by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]]
      rw [← Real.exp_add]; ring_nf
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_mul]
      exact max_le (Real.exp_pos _).le (by rw [hexpSplit]; exact mul_le_mul_of_nonneg_left hexpR.1 hscalePos.le)
    · simp only [Rat.cast_mul]
      rw [hexpSplit]
      exact mul_le_mul_of_nonneg_left hexpR.2 hscalePos.le
  exact hscaled.roundOut prec

private theorem mul_hi_ge_sq_hi (I : Interval) (hhi : 0 ≤ I.hi) :
    I.hi * I.hi ≤ (Interval.mul I I).hi := by
  unfold Interval.mul
  split_ifs <;> dsimp only <;> (try split_ifs) <;> nlinarith

private theorem expRat_hi_ge_exp30_of_gt {y : ℚ} (hy : (1000000 : ℝ) < (y : ℝ)) (prec : ℕ) :
    Real.exp 30 ≤ ((Interval.expRat y prec).hi : ℝ) := by
  unfold Interval.expRat
  set k : ℤ := Interval.ratFloor (y / Interval.ln2.hi)
  have hln2HiPos : (0 : ℚ) < Interval.ln2.hi := by norm_num [Interval.ln2]
  have hln2HiLe1 : Interval.ln2.hi ≤ 1 := by norm_num [Interval.ln2]
  have hyQ : (1000000 : ℚ) < y := by exact_mod_cast hy
  have hkGe1000000 : (1000000 : ℤ) ≤ k := by
    have hgt : (1000000 : ℚ) < y / Interval.ln2.hi := by
      rw [lt_div_iff₀ hln2HiPos]; nlinarith
    have hlt := lt_ratFloor_add_one (y / Interval.ln2.hi)
    have : ((1000000 : ℤ) : ℚ) < ((k + 1 : ℤ) : ℚ) := by push_cast; linarith
    have : (1000000 : ℤ) < k + 1 := by exact_mod_cast this
    omega
  have hkNn : (0 : ℤ) ≤ k := by omega
  set kLn2I : Interval := if 0 ≤ k then Interval.scaleNonneg (k : ℚ) Interval.ln2
    else Interval.neg (Interval.scaleNonneg ((-k : ℤ) : ℚ) Interval.ln2)
  set rI : Interval := Interval.sub (Interval.point y) kLn2I
  set rRounded : Interval := rI.roundOut (prec + 4)
  have hrIHiNn : (0 : ℚ) ≤ rI.hi := by
    have hhiEq : rI.hi = y - (k : ℚ) * Interval.ln2.lo := by
      dsimp only [rI, kLn2I]; rw [ite_eq_left hkNn]
      simp [Interval.sub, Interval.point, Interval.scaleNonneg]
    rw [hhiEq]
    have hkLe : (k : ℚ) * Interval.ln2.hi ≤ y :=
      (le_div_iff₀ hln2HiPos).mp (ratFloor_le (y / Interval.ln2.hi))
    have hln2Le : Interval.ln2.lo ≤ Interval.ln2.hi := by norm_num [Interval.ln2]
    have hkNnQ : (0 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hkNn
    nlinarith
  have hrRndHiNn : (0 : ℚ) ≤ rRounded.hi := le_trans hrIHiNn (le_ceilDyadic (prec + 4) rI.hi)
  have hordPos : 1 ≤ Interval.seriesOrder prec := by unfold Interval.seriesOrder; split_ifs <;> omega
  have hevalHi : ∀ (halves : ℕ) (a b : ℚ), 0 ≤ b →
      (1 : ℚ) ≤ (Interval.expRat.evalReduced prec a b halves).hi := by
    intro halves
    induction halves with
    | zero =>
      intro a b hb
      unfold Interval.expRat.evalReduced
      dsimp only
      split_ifs with heq
      · rw [beq_iff_eq.mp heq]; exact expSmallRat_hi_ge_one_of_nonneg hb hordPos prec
      · exact expSmallRat_hi_ge_one_of_nonneg hb hordPos prec
    | succ h ih =>
      intro a b hb
      unfold Interval.expRat.evalReduced
      dsimp only
      set ma : ℚ := if 0 ≤ a then a else -a
      set mb : ℚ := if 0 ≤ b then b else -b
      by_cases hsm : (decide (ma ≤ 1 / 8) && decide (mb ≤ 1 / 8)) = true
      · rw [ite_eq_left hsm]
        dsimp only
        split_ifs with heq
        · rw [beq_iff_eq.mp heq]; exact expSmallRat_hi_ge_one_of_nonneg hb hordPos prec
        · exact expSmallRat_hi_ge_one_of_nonneg hb hordPos prec
      · rw [ite_eq_right hsm]
        have hsub := ih (a / 2) (b / 2) (by linarith)
        set subI := Interval.expRat.evalReduced prec (a / 2) (b / 2) h
        have hmul := mul_hi_ge_sq_hi subI (le_trans zero_le_one hsub)
        have hsq1 : (1 : ℚ) ≤ subI.hi * subI.hi := by nlinarith
        exact le_trans (le_trans hsq1 hmul) (le_ceilDyadic prec _)
  have hexpRGe1 : (1 : ℚ) ≤ (Interval.expRat.evalReduced prec rRounded.lo rRounded.hi 20).hi :=
    hevalHi 20 rRounded.lo rRounded.hi hrRndHiNn
  have hscGe : (Interval.twoPowInt k : ℚ) ≤
      ((⟨max 0 (Interval.twoPowInt k * (Interval.expRat.evalReduced prec rRounded.lo rRounded.hi 20).lo),
        Interval.twoPowInt k * (Interval.expRat.evalReduced prec rRounded.lo rRounded.hi 20).hi⟩ : Interval).roundOut prec).hi := by
    have hpos : (0 : ℚ) ≤ Interval.twoPowInt k := by
      have : (0 : ℝ) ≤ (Interval.twoPowInt k : ℝ) := by rw [twoPowInt_cast]; positivity
      exact_mod_cast this
    exact le_trans (by nlinarith) (le_ceilDyadic prec _)
  have hpowGe : Real.exp 30 ≤ (Interval.twoPowInt k : ℝ) := by
    rw [twoPowInt_cast]
    have hexp30 : Real.exp 30 ≤ (2 : ℝ) ^ (60 : ℤ) := by
      have he1 : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
      have h30 : Real.exp 30 = (Real.exp 1) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h30]
      calc (Real.exp 1) ^ 30 ≤ (4 : ℝ) ^ 30 := pow_le_pow_left₀ (Real.exp_pos 1).le he1 30
        _ = (2 : ℝ) ^ (60 : ℤ) := by norm_num
    have h60 : (60 : ℤ) ≤ k := by omega
    exact le_trans hexp30 (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h60)
  exact le_trans hpowGe (by exact_mod_cast hscGe)

private theorem thetaZInterval_lo_le_of_le {rI : Interval} {r : ℝ} {prec : ℕ}
    (hrPos : 0 < r) (hvalid : rI.lo ≤ rI.hi) (hloLe : (rI.lo : ℝ) ≤ r) :
    ((DualProvable.thetaZInterval rI prec).lo : ℝ) ≤ thetaZLowerReal r := by
  by_cases hle0 : rI.lo ≤ 0
  · unfold DualProvable.thetaZInterval
    rw [ite_eq_left hle0]
    simpa [Interval.point] using thetaZLowerReal_ge_one hrPos
  · have hrLoPos : 0 < rI.lo := not_le.mp hle0
    have hC : rI.Contains (rI.lo : ℝ) := ⟨le_rfl, by exact_mod_cast hvalid⟩
    have h1 := thetaZInterval_lo_le hC hrLoPos (prec := prec)
    have h2 := thetaZLowerReal_mono (by exact_mod_cast hrLoPos) hloLe
    exact le_trans h1 h2

private theorem log2_lo_le_of_le {th : Interval} {y : ℝ} {prec : ℕ}
    (hy1 : 1 ≤ y) (hloLe : (th.lo : ℝ) ≤ y) :
    ((Interval.log2 th prec).lo : ℝ) ≤ Real.log y / Real.log 2 := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htargetNn : 0 ≤ Real.log y / Real.log 2 := div_nonneg (Real.log_nonneg hy1) hln2Pos.le
  have hdivOfLo : ∀ (A : Interval), (A.lo : ℝ) ≤ Real.log y →
      ((Interval.divPos A Interval.ln2 prec).lo : ℝ) ≤ Real.log y / Real.log 2 := by
    intro A hALo
    unfold Interval.divPos Interval.mulRound
    have hround : ((Interval.roundOut (Interval.mul A (Interval.invPos Interval.ln2 prec)) prec).lo : ℝ) ≤
        ((Interval.mul A (Interval.invPos Interval.ln2 prec)).lo : ℝ) := by
      simpa [Interval.roundOut] using (Rat.cast_le (K := ℝ)).mpr (floorDyadic_le prec _)
    refine le_trans hround ?_
    have hln2LoPos : 0 < Interval.ln2.lo := by norm_num [Interval.ln2]
    have hinvC := ln2_contains.invPos hln2LoPos prec
    set invB := Interval.invPos Interval.ln2 prec
    have hinvLoNn : (0 : ℚ) ≤ invB.lo := by
      dsimp only [invB]; unfold Interval.invPos
      rw [ite_eq_left hln2LoPos]
      dsimp only [Interval.roundOut]
      have hhiPos : (0 : ℚ) < Interval.ln2.hi := by norm_num [Interval.ln2]
      exact floorDyadic_nonneg _ (div_nonneg zero_le_one hhiPos.le)
    have hinvHiNn : (0 : ℚ) ≤ invB.hi := le_trans hinvLoNn hinvC.valid
    have hmulLe : ((Interval.mul A invB).lo : ℝ) ≤ Real.log y / Real.log 2 := by
      unfold Interval.mul
      by_cases hALoNn : 0 ≤ A.lo
      · rw [ite_eq_left hALoNn, ite_eq_left hinvLoNn]
        dsimp only; rw [Rat.cast_mul]
        calc (A.lo : ℝ) * (invB.lo : ℝ)
            ≤ Real.log y * (Real.log 2)⁻¹ :=
              mul_le_mul hALo hinvC.1 (by exact_mod_cast hinvLoNn) (Real.log_nonneg hy1)
          _ = Real.log y / Real.log 2 := by rw [div_eq_mul_inv]
      · rw [ite_eq_right hALoNn]
        have hALoNeg : (A.lo : ℝ) < 0 := by exact_mod_cast (not_le.mp hALoNn)
        have hinvLoR : (0 : ℝ) ≤ (invB.lo : ℝ) := by exact_mod_cast hinvLoNn
        have hinvHiR : (0 : ℝ) ≤ (invB.hi : ℝ) := by exact_mod_cast hinvHiNn
        by_cases hAHiLe : A.hi ≤ 0
        · rw [ite_eq_left hAHiLe, ite_eq_left hinvLoNn]
          dsimp only; rw [Rat.cast_mul]
          exact le_trans (mul_nonpos_of_nonpos_of_nonneg hALoNeg.le hinvHiR) htargetNn
        · rw [ite_eq_right hAHiLe, ite_eq_left hinvLoNn]
          dsimp only; rw [Rat.cast_mul]
          exact le_trans (mul_nonpos_of_nonpos_of_nonneg hALoNeg.le hinvHiR) htargetNn
    exact hmulLe
  unfold Interval.log2 Interval.log
  by_cases hle0 : th.lo ≤ 0
  · rw [ite_eq_left hle0]
    exact hdivOfLo (Interval.point 0) (by simpa [Interval.point] using Real.log_nonneg hy1)
  · rw [ite_eq_right hle0]
    have hthPosQ : 0 < th.lo := not_le.mp hle0
    have hlogC := logRat_contains th.lo hthPosQ prec
    exact hdivOfLo _ (le_trans hlogC.1 (Real.log_le_log (by exact_mod_cast hthPosQ) hloLe))

/-- **Unconditional Real Soundness of `DualProvable.mcmcOverheadLog2` (`A4`)**:
Whenever `DualProvable.mcmcOverheadLog2 m nDual q beta (Interval.point sCheck) prec = some mcmcI`,
for ANY real `0 < s ≤ sCheck`, `(mcmcI.lo : ℝ) ≤ mcmcOverheadReal m nDual q beta s` — with ZERO
tautological hypotheses and ZERO width assumptions! -/
theorem mcmcOverheadLog2_lo_le_real
    {m nDual q beta prec : ℕ} {sCheck : ℚ} {s : ℝ} {mcmcI : Interval}
    (hprec : 10 ≤ prec)
    (hm1 : 1 ≤ m) (hq1 : 1 ≤ q) (hbeta : 2 ≤ beta)
    (hsPos : 0 < s) (hsLe : s ≤ (sCheck : ℝ))
    (hmcmc : DualProvable.mcmcOverheadLog2 m nDual q beta (Interval.point sCheck) prec = some mcmcI) :
    (mcmcI.lo : ℝ) ≤ mcmcOverheadReal m nDual q beta s := by
  have hsCheckPosR : (0 : ℝ) < (sCheck : ℝ) := lt_of_lt_of_le hsPos hsLe
  have hsCheckPosQ : (0 : ℚ) < sCheck := by exact_mod_cast hsCheckPosR
  unfold DualProvable.mcmcOverheadLog2 at hmcmc
  have hnotBad : ¬ ((m == 0) || decide (beta < 2) || decide ((Interval.point sCheck).lo ≤ 0)) = true := by
    simp [Interval.point, show m ≠ 0 by omega, show ¬ beta < 2 by omega, not_le.mpr hsCheckPosQ]
  rw [ite_eq_right hnotBad] at hmcmc
  injection hmcmc with hmcmcEq
  subst hmcmcEq
  set logD := logDeltaInterval beta prec
  set logQ := Interval.logRat (q : ℚ) prec
  set logQS := Interval.add logQ (Interval.log (Interval.point sCheck) prec)
  set logVolPerDim := Interval.divPos (Interval.scaleNonneg (nDual : ℚ) logQ) (Interval.ofNat m) prec
  set logB1 := Interval.add (Interval.scaleNonneg (m : ℚ) logD) logVolPerDim
  set twoLogD := Interval.scaleNonneg 2 logD
  have hlogDC : logD.Contains (logDeltaReal beta) := logDeltaInterval_contains beta prec (by omega)
  have hqPosQ : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have hmPosQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (show 0 < m by omega)
  have hlogQC : logQ.Contains (Real.log (q : ℝ)) := logRat_contains (q : ℚ) hqPosQ prec
  have hlogSC : (Interval.log (Interval.point sCheck) prec).Contains (Real.log (sCheck : ℝ)) :=
    (point_contains sCheck).log hsCheckPosQ prec
  have hlogQSC : logQS.Contains (Real.log (q : ℝ) + Real.log (sCheck : ℝ)) := hlogQC.add hlogSC
  have hlogVolC : logVolPerDim.Contains (((nDual : ℝ) / (m : ℝ)) * Real.log (q : ℝ)) := by
    have hnum := hlogQC.scaleNonneg (Nat.cast_nonneg nDual)
    have hdiv := hnum.divPos (ofNat_contains m) hmPosQ prec
    simpa [Rat.cast_natCast, mul_div_right_comm] using hdiv
  have hlogB1C : logB1.Contains ((m : ℝ) * logDeltaReal beta + ((nDual : ℝ) / (m : ℝ)) * Real.log (q : ℝ)) := by
    have h1 := hlogDC.scaleNonneg (Nat.cast_nonneg m)
    simpa [Rat.cast_natCast] using h1.add hlogVolC
  have htwoLogDC : twoLogD.Contains (2 * logDeltaReal beta) := by
    simpa using hlogDC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  let xReal : ℕ → ℝ := fun j =>
    ((m : ℝ) - 2 * (j : ℝ)) * logDeltaReal beta +
      ((nDual : ℝ) / (m : ℝ)) * Real.log (q : ℝ) - Real.log (q : ℝ) - Real.log s
  let xCheck : ℕ → ℝ := fun j =>
    ((m : ℝ) - 2 * (j : ℝ)) * logDeltaReal beta +
      ((nDual : ℝ) / (m : ℝ)) * Real.log (q : ℝ) - (Real.log (q : ℝ) + Real.log (sCheck : ℝ))
  have hxCheckLe : ∀ j, xCheck j ≤ xReal j := by
    intro j
    have hlogSLe : Real.log s ≤ Real.log (sCheck : ℝ) := Real.log_le_log hsPos hsLe
    dsimp only [xCheck, xReal]; linarith
  have hgo : ∀ (rem i : ℕ) (curLogB acc : Interval),
      rem = m - i → i ≤ m →
      curLogB.Contains (((m : ℝ) - 2 * (i : ℝ)) * logDeltaReal beta +
        ((nDual : ℝ) / (m : ℝ)) * Real.log (q : ℝ)) →
      (acc.lo : ℝ) ≤ ∑ j ∈ Finset.range i,
        Real.log (thetaZLowerReal (Real.exp (xReal j))) / Real.log 2 →
      ((DualProvable.mcmcOverheadLog2.go m prec logQS twoLogD i curLogB acc).lo : ℝ) ≤
        mcmcOverheadReal m nDual q beta s := by
    intro rem
    induction rem with
    | zero =>
      intro i curLogB acc hrem hiLe _ hacc
      have hiEq : i = m := by omega
      subst hiEq
      rw [DualProvable.mcmcOverheadLog2.go, ite_eq_left le_rfl]
      exact hacc
    | succ r ih =>
      intro i curLogB acc hrem hiLe hcurC hacc
      have hiLt : i < m := by omega
      rw [DualProvable.mcmcOverheadLog2.go, ite_eq_right (by omega : ¬ i ≥ m)]
      dsimp only
      set logRatio := Interval.sub curLogB logQS
      have hlrC : logRatio.Contains (xCheck i) := hcurC.sub hlogQSC
      have hnextCurC : ((Interval.sub curLogB twoLogD).roundOut).Contains
          (((m : ℝ) - 2 * ((i + 1 : ℕ) : ℝ)) * logDeltaReal beta +
            ((nDual : ℝ) / (m : ℝ)) * Real.log (q : ℝ)) := by
        have hsub := (hcurC.sub htwoLogDC).roundOut defaultPrec
        convert hsub using 1
        push_cast; ring
      by_cases htail : logRatio.hi < -3 / 2
      · rw [ite_eq_left htail]
        exact le_trans hacc
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hiLe)
            fun _ _ _ => log2_thetaZLowerReal_exp_nonneg _)
      rw [ite_eq_right htail]
      by_cases hbig : logRatio.lo > 30
      · rw [ite_eq_left hbig]
        set log2R := Interval.divPos logRatio Interval.ln2 prec
        have hlog2RC : log2R.Contains (xCheck i / Real.log 2) :=
          hlrC.divPos ln2_contains (by norm_num [Interval.ln2]) prec
        have htermLe : (log2R.lo : ℝ) ≤
            Real.log (thetaZLowerReal (Real.exp (xReal i))) / Real.log 2 :=
          le_trans hlog2RC.1
            (le_trans (div_le_div_of_nonneg_right (hxCheckLe i) (Real.log_pos (by norm_num)).le)
              (log2_thetaZLowerReal_exp_ge (xReal i)))
        have hnextAccLe :
            (((Interval.add acc ⟨log2R.lo, log2R.hi + 1 / (2 ^ 80 : ℚ)⟩).roundOut prec).lo : ℝ) ≤
              ∑ j ∈ Finset.range (i + 1),
                Real.log (thetaZLowerReal (Real.exp (xReal j))) / Real.log 2 := by
          have hround : (((Interval.add acc ⟨log2R.lo, log2R.hi + 1 / (2 ^ 80 : ℚ)⟩).roundOut prec).lo : ℝ) ≤
              (acc.lo : ℝ) + (log2R.lo : ℝ) := by
            have h := floorDyadic_le prec (acc.lo + log2R.lo)
            simpa [Interval.roundOut, Interval.add, Rat.cast_add] using (Rat.cast_le (K := ℝ)).mpr h
          rw [Finset.sum_range_succ]
          linarith
        exact ih (i + 1) _ _ (by omega) (by omega) hnextCurC hnextAccLe
      rw [ite_eq_right hbig]
      have hlrLoLe30 : (logRatio.lo : ℝ) ≤ 30 := by exact_mod_cast (not_lt.mp hbig)
      have hlrLoLe1M : (logRatio.lo : ℝ) ≤ 1000000 := by linarith
      set rI := Interval.exp logRatio prec
      have hrILoC := expRat_contains_of_le logRatio.lo hlrLoLe1M prec
      have hrILoLe : (rI.lo : ℝ) ≤ Real.exp (xReal i) :=
        le_trans hrILoC.1 (Real.exp_le_exp.mpr (le_trans hlrC.1 (hxCheckLe i)))
      have hrIValid : rI.lo ≤ rI.hi := by
        have hhiEq : rI.hi = (Interval.expRat logRatio.hi prec).hi := by
          dsimp only [rI]; unfold Interval.exp; dsimp only
          split_ifs with heq
          · rw [beq_iff_eq.mp heq]
          · rfl
        have hloEq : rI.lo = (Interval.expRat logRatio.lo prec).lo := rfl
        rw [hloEq, hhiEq]
        by_cases hhi1M : (logRatio.hi : ℝ) ≤ 1000000
        · have hrIHiC := expRat_contains_of_le logRatio.hi hhi1M prec
          have hR : ((Interval.expRat logRatio.lo prec).lo : ℝ) ≤
              ((Interval.expRat logRatio.hi prec).hi : ℝ) :=
            le_trans hrILoC.1 (le_trans (Real.exp_le_exp.mpr (by exact_mod_cast hlrC.valid)) hrIHiC.2)
          exact_mod_cast hR
        · have hhiGt := expRat_hi_ge_exp30_of_gt (not_le.mp hhi1M) prec
          have hR : ((Interval.expRat logRatio.lo prec).lo : ℝ) ≤
              ((Interval.expRat logRatio.hi prec).hi : ℝ) :=
            le_trans hrILoC.1 (le_trans (Real.exp_le_exp.mpr hlrLoLe30) hhiGt)
          exact_mod_cast hR
      set th := DualProvable.thetaZInterval rI prec
      have hthLoLe : (th.lo : ℝ) ≤ thetaZLowerReal (Real.exp (xReal i)) :=
        thetaZInterval_lo_le_of_le (Real.exp_pos _) hrIValid hrILoLe
      set log2Th := Interval.log2 th prec
      have hlog2ThLe : (log2Th.lo : ℝ) ≤
          Real.log (thetaZLowerReal (Real.exp (xReal i))) / Real.log 2 :=
        log2_lo_le_of_le (thetaZLowerReal_ge_one (Real.exp_pos _)) hthLoLe
      have hnextAccLe :
          (((Interval.add acc log2Th).roundOut prec).lo : ℝ) ≤
            ∑ j ∈ Finset.range (i + 1),
              Real.log (thetaZLowerReal (Real.exp (xReal j))) / Real.log 2 := by
        have hround : (((Interval.add acc log2Th).roundOut prec).lo : ℝ) ≤
            (acc.lo : ℝ) + (log2Th.lo : ℝ) := by
          have h := floorDyadic_le prec (acc.lo + log2Th.lo)
          simpa [Interval.roundOut, Interval.add, Rat.cast_add] using (Rat.cast_le (K := ℝ)).mpr h
        rw [Finset.sum_range_succ]
        linarith
      exact ih (i + 1) _ _ (by omega) (by omega) hnextCurC hnextAccLe
  exact hgo m 0 logB1 (Interval.point 0) (by omega) (Nat.zero_le _) (by simpa using hlogB1C)
    (by simp [Interval.point])

/-- **Unconditional End-to-End Real-Valued Soundness of `DualProvable.certifyProvableDualLowerBound` (`A4`)**:
If `certifyProvableDualLowerBound rawParams model targetBits maxBeta modSwitch smallSecretMod prec = true`,
then for EVERY valid parameter choice `(m, nGuess, beta, s)` with:
- `m ∈ [p.n + 1, mMax]` (`p = rawParams.normalize prec`),
- `nGuess < p.n`, `40 ≤ beta ≤ min maxBeta m`,
- the Pouly–Shen separation condition `q^{1 - n/m} > 2 √e σ_e` satisfied at `m`, and
- ANY real `s ≥ s_min(m)`,
the exact real-valued Provable Dual Attack cost (directly against `mcmcOverheadReal m (p.n - nGuess) p.q beta s`,
with ZERO tautological `hMcmc` hypothesis!) is at least `(targetBits : ℝ)`! -/
theorem certifyProvableDualLowerBound_sound
    (rawParams : LWEParams) (model : RedCostModel) (targetBits : ℚ) (maxBeta : ℕ)
    (modSwitch : Bool) (smallSecretMod : Option ℕ) (prec : ℕ)
    (hprec : 10 ≤ prec)
    (hguard : model.progCGuard prec = true)
    (hcert : DualProvable.certifyProvableDualLowerBound
      rawParams model targetBits maxBeta modSwitch smallSecretMod prec = true) :
    let p := rawParams.normalize prec
    let mMin := p.n + 1
    let mMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
    let guessMod : ℕ :=
      if !modSwitch then p.q
      else match smallSecretMod with | some pMod => max 2 pMod | none => 2
    ∀ (m nGuess beta : ℕ) (s : ℝ),
      mMin ≤ m → m ≤ mMax →
      nGuess < p.n →
      40 ≤ beta → beta ≤ min maxBeta m →
      0 ≤ (p.xe.varianceInterval m prec).lo →
      1 ≤ p.q →
      0 < Real.exp ((((m - p.n : ℕ) : ℝ) / (m : ℝ)) * Real.log (p.q : ℝ)) -
          2 * Real.exp (1 / 2) * gaussianWidthSigmaEReal p m →
      provableDualSMinReal p m ≤ s →
      (targetBits : ℝ) ≤
        provableDualCostLowerReal p model m nGuess beta s guessMod
          (mcmcOverheadReal m (p.n - nGuess) p.q beta s) := by
  intro p mMin mMax guessMod m nGuess beta s
    hmLo hmHi hng hbetaLo hbetaHi hvarE hq1 hgapPos hsGe
  unfold DualProvable.certifyProvableDualLowerBound at hcert
  have hnotSkip : ¬ (mMax < mMin || maxBeta < 40) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]
    exact ⟨le_trans hmLo hmHi, le_trans hbetaLo (le_trans hbetaHi (Nat.min_le_left _ _))⟩
  dsimp only at hcert
  change (if (mMax < mMin || maxBeta < 40) = true then false else _) = true at hcert
  rw [ite_eq_right hnotSkip] at hcert
  have hmBound : m < (rawParams.normalize prec).n + 1 +
      ((match (rawParams.normalize prec).m with
        | none => 2 * (rawParams.normalize prec).n
        | some mLim => min mLim (2 * (rawParams.normalize prec).n)) + 1 -
        ((rawParams.normalize prec).n + 1)) := by
    change m < mMin + (mMax + 1 - mMin)
    omega
  have hmCheck := allInRange_eq_true hcert m hmLo hmBound
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmPosQ : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (by omega : 0 < p.q)
  have hgmPosQ : (0 : ℚ) < (guessMod : ℚ) := by
    dsimp only [guessMod]
    split_ifs with h1
    · exact hqPosQ
    · cases smallSecretMod with
      | none => norm_num
      | some pMod => exact_mod_cast (by omega : 0 < max 2 pMod)
  have hsigmaE : (DualProvable.gaussianWidthSigmaE p m prec).Contains (gaussianWidthSigmaEReal p m) := by
    unfold DualProvable.gaussianWidthSigmaE gaussianWidthSigmaEReal
    exact sqrtTwoPi_contains.mulRound (stddevInterval_contains p.xe m prec hvarE) prec
  have hsqrtE : (Interval.exp (Interval.point (1 / 2)) prec).Contains (Real.exp (1 / 2)) := by
    have hpt : (Interval.point (1 / 2 : ℚ)).Contains (1 / 2 : ℝ) := by
      simpa using point_contains (1 / 2 : ℚ)
    exact hpt.exp (by norm_num [Interval.point]) (by norm_num [Interval.point]) prec
  have hexpFrac : (Interval.divPos (Interval.ofNat (m - p.n)) (Interval.ofNat m) prec).Contains
      (((m - p.n : ℕ) : ℝ) / (m : ℝ)) :=
    (ofNat_contains (m - p.n)).divPos (ofNat_contains m) hmPosQ prec
  have hlogQ : (Interval.logRat (p.q : ℚ) prec).Contains (Real.log (p.q : ℝ)) :=
    logRat_contains (p.q : ℚ) hqPosQ prec
  set qPowArgI := Interval.mulRound
    (Interval.divPos (Interval.ofNat (m - p.n)) (Interval.ofNat m) prec)
    (Interval.logRat (p.q : ℚ) prec) prec
  by_cases hqArgOut : (qPowArgI.lo < -1000000 || qPowArgI.hi > 1000000) = true
  · rw [ite_eq_left hqArgOut] at hmCheck; exact absurd hmCheck (by decide)
  rw [ite_eq_right hqArgOut] at hmCheck
  have hqArgBounds : -1000000 ≤ qPowArgI.lo ∧ qPowArgI.hi ≤ 1000000 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hqArgOut
    exact hqArgOut
  have hqArgValid : qPowArgI.lo ≤ qPowArgI.hi := by
    have hC := hexpFrac.mulRound hlogQ prec
    have : (qPowArgI.lo : ℝ) ≤ (qPowArgI.hi : ℝ) := le_trans hC.1 hC.2
    exact_mod_cast this
  have hqPow : (Interval.exp qPowArgI prec).Contains
      (Real.exp ((((m - p.n : ℕ) : ℝ) / (m : ℝ)) * Real.log (p.q : ℝ))) :=
    (hexpFrac.mulRound hlogQ prec).exp
      (abs_le.mpr ⟨by exact_mod_cast hqArgBounds.1, by exact_mod_cast (le_trans hqArgValid hqArgBounds.2)⟩)
      (abs_le.mpr ⟨by exact_mod_cast (le_trans hqArgBounds.1 hqArgValid), by exact_mod_cast hqArgBounds.2⟩)
      prec
  have hrhs : (Interval.scaleNonneg 2 (Interval.mulRound
      (Interval.exp (Interval.point (1 / 2)) prec)
      (DualProvable.gaussianWidthSigmaE p m prec) prec)).Contains
      (2 * Real.exp (1 / 2) * gaussianWidthSigmaEReal p m) := by
    have h := (hsqrtE.mulRound hsigmaE prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    simp only [Rat.cast_ofNat] at h
    rwa [← mul_assoc] at h
  set gapI := Interval.sub (Interval.exp qPowArgI prec)
    (Interval.scaleNonneg 2 (Interval.mulRound
      (Interval.exp (Interval.point (1 / 2)) prec)
      (DualProvable.gaussianWidthSigmaE p m prec) prec))
  have hgapC : gapI.Contains
      (Real.exp ((((m - p.n : ℕ) : ℝ) / (m : ℝ)) * Real.log (p.q : ℝ)) -
        2 * Real.exp (1 / 2) * gaussianWidthSigmaEReal p m) :=
    hqPow.sub hrhs
  have hgapHiPos : ¬ gapI.hi ≤ 0 := by
    intro hle
    have : (gapI.hi : ℝ) ≤ 0 := by exact_mod_cast hle
    linarith [hgapC.2]
  rw [ite_eq_right hgapHiPos] at hmCheck
  by_cases hgapLoLe : gapI.lo ≤ 0
  · rw [ite_eq_left hgapLoLe] at hmCheck; exact absurd hmCheck (by decide)
  rw [ite_eq_right hgapLoLe] at hmCheck
  have hgapLoPos : 0 < gapI.lo := not_le.mp hgapLoLe
  set sMinI := Interval.divPos (Interval.exp (Interval.point (1 / 2)) prec) gapI prec
  have hsMinC : sMinI.Contains (provableDualSMinReal p m) :=
    hsqrtE.divPos hgapC hgapLoPos prec
  have hsMinPos : 0 < provableDualSMinReal p m := by
    unfold provableDualSMinReal
    exact div_pos (Real.exp_pos _) hgapPos
  have hlog2Q : (Interval.log2 (Interval.ofNat p.q) prec).Contains (Real.log (p.q : ℝ) / Real.log 2) :=
    (ofNat_contains p.q).log2 hqPosQ prec
  have hnLog2Q : (Interval.scaleNonneg (p.n : ℚ) (Interval.log2 (Interval.ofNat p.q) prec)).Contains
      ((p.n : ℝ) * (Real.log (p.q : ℝ) / Real.log 2)) := by
    have h := hlog2Q.scaleNonneg (Nat.cast_nonneg p.n)
    simpa only [Rat.cast_natCast] using h
  set argNI := Interval.add (Interval.ofNat m)
    (Interval.scaleNonneg (p.n : ℚ) (Interval.log2 (Interval.ofNat p.q) prec))
  have hargN : argNI.Contains ((m : ℝ) + (p.n : ℝ) * (Real.log (p.q : ℝ) / Real.log 2)) :=
    (ofNat_contains m).add hnLog2Q
  by_cases hargLe : argNI.lo ≤ 0
  · rw [ite_eq_left hargLe] at hmCheck; exact absurd hmCheck (by decide)
  rw [ite_eq_right hargLe] at hmCheck
  have hargNPos : 0 < argNI.lo := not_le.mp hargLe
  set baseNLog2I := Interval.log2 argNI prec
  have hbaseN : baseNLog2I.Contains
      (Real.log ((m : ℝ) + (p.n : ℝ) * (Real.log (p.q : ℝ) / Real.log 2)) / Real.log 2) :=
    hargN.log2 hargNPos prec
  set log2InvDelta0I := Interval.scaleNonneg 2 (Interval.log2 (Interval.ofNat 100) prec)
  have hinvD0 : log2InvDelta0I.Contains (2 * (Real.log 100 / Real.log 2)) := by
    have h := ((ofNat_contains 100).log2 (by norm_num : (0 : ℚ) < 100) prec).scaleNonneg
      (by norm_num : (0 : ℚ) ≤ 2)
    simpa [log2InvDelta0I] using h
  set sig2I := Interval.mulRound (DualProvable.gaussianWidthSigmaE p m prec)
    (DualProvable.gaussianWidthSigmaE p m prec) prec
  have hsig2C : sig2I.Contains ((gaussianWidthSigmaEReal p m) ^ 2) := by
    have := hsigmaE.mulRound hsigmaE prec; rwa [sq]
  set s2MinI := Interval.mulRound sMinI sMinI prec
  have hs2MinC : s2MinI.Contains ((provableDualSMinReal p m) ^ 2) := by
    have := hsMinC.mulRound hsMinC prec; rwa [sq]
  have hln2PosQ : 0 < Interval.ln2.lo := by norm_num [Interval.ln2]
  set expTermMinI := Interval.divPos
    (Interval.scaleNonneg (m : ℚ) (Interval.mulRound s2MinI sig2I prec)) Interval.ln2 prec
  have hexpTermMinC : expTermMinI.Contains
      ((m : ℝ) * (provableDualSMinReal p m) ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2 / Real.log 2) := by
    have hnum := (hs2MinC.mulRound hsig2C prec).scaleNonneg (Nat.cast_nonneg m)
    simp only [Rat.cast_natCast] at hnum
    have hdiv := hnum.divPos ln2_contains hln2PosQ prec
    rwa [show (m : ℝ) * ((provableDualSMinReal p m) ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2) / Real.log 2 =
      (m : ℝ) * (provableDualSMinReal p m) ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2 / Real.log 2 by ring] at hdiv
  set sampleMinLog2I := Interval.add baseNLog2I (Interval.add log2InvDelta0I expTermMinI)
  have hsampleMinC : sampleMinLog2I.Contains (provableDualSampleLog2Real p m (provableDualSMinReal p m)) := by
    unfold provableDualSampleLog2Real
    have := hbaseN.add (hinvD0.add hexpTermMinC)
    rwa [add_assoc]
  have hsampleMono : provableDualSampleLog2Real p m (provableDualSMinReal p m) ≤
      provableDualSampleLog2Real p m s := by
    unfold provableDualSampleLog2Real
    have hsSq : (provableDualSMinReal p m) ^ 2 ≤ s ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hsMinPos) hsGe 2
    have hsigSq : 0 ≤ (gaussianWidthSigmaEReal p m) ^ 2 := sq_nonneg _
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : (m : ℝ) * (provableDualSMinReal p m) ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2 ≤
        (m : ℝ) * s ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsSq (le_of_lt hmPos)) hsigSq
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hln2)
    linarith
  have hsampleLoLe : (sampleMinLog2I.lo : ℝ) ≤ provableDualSampleLog2Real p m s :=
    le_trans hsampleMinC.1 hsampleMono
  by_cases h1 : targetBits ≤ sampleMinLog2I.lo
  · have ht : (targetBits : ℝ) ≤ (sampleMinLog2I.lo : ℝ) := by exact_mod_cast h1
    unfold provableDualCostLowerReal
    exact le_trans ht (le_trans hsampleLoLe (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
  rw [ite_eq_right h1] at hmCheck
  set needExpI := Interval.sub (Interval.point targetBits) (Interval.add baseNLog2I log2InvDelta0I)
  by_cases hneed : needExpI.hi ≤ 0
  · have hbaseSum : (targetBits : ℝ) ≤
        Real.log ((m : ℝ) + (p.n : ℝ) * (Real.log (p.q : ℝ) / Real.log 2)) / Real.log 2 +
        2 * (Real.log 100 / Real.log 2) := by
      have hhiR : (needExpI.hi : ℝ) ≤ 0 := by exact_mod_cast hneed
      have hhiEq : (needExpI.hi : ℝ) = (targetBits : ℝ) - ((baseNLog2I.lo : ℝ) + (log2InvDelta0I.lo : ℝ)) := by
        simp only [needExpI, Interval.sub, Interval.point, Interval.add]; push_cast; ring
      linarith [hbaseN.1, hinvD0.1]
    have hexpNn : 0 ≤ (m : ℝ) * s ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2 / Real.log 2 :=
      div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hmPos) (sq_nonneg s)) (sq_nonneg _))
        (le_of_lt (Real.log_pos (by norm_num)))
    unfold provableDualCostLowerReal provableDualSampleLog2Real
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  rw [ite_eq_right hneed] at hmCheck
  set denomI := Interval.scaleNonneg (m : ℚ) sig2I
  by_cases hdenLe : denomI.lo ≤ 0
  · rw [ite_eq_left hdenLe] at hmCheck; exact absurd hmCheck (by decide)
  rw [ite_eq_right hdenLe] at hmCheck
  have hdenPosQ : 0 < denomI.lo := not_le.mp hdenLe
  set sSplitSqI := Interval.divPos
    (Interval.mulRound (Interval.point (max 0 needExpI.hi)) Interval.ln2 prec) denomI prec
  by_cases hsqNeg : sSplitSqI.lo < 0
  · rw [ite_eq_left hsqNeg] at hmCheck; exact absurd hmCheck (by decide)
  rw [ite_eq_right hsqNeg] at hmCheck
  have hsqLoNn : 0 ≤ sSplitSqI.lo := not_lt.mp hsqNeg
  set sSplitI := Interval.sqrt sSplitSqI prec
  set sCheckI : Interval := Interval.point (max sMinI.hi sSplitI.hi)
  by_cases hsLarge : (max sMinI.hi sSplitI.hi : ℝ) ≤ s
  · have hsGeSplit : (sSplitI.hi : ℝ) ≤ s := by
      have hle : (sSplitI.hi : ℝ) ≤ (max sMinI.hi sSplitI.hi : ℝ) := by
        exact_mod_cast le_max_right sMinI.hi sSplitI.hi
      exact le_trans hle hsLarge
    have hneedPos : (0 : ℚ) < needExpI.hi := not_le.mp hneed
    have hmaxEq : max 0 needExpI.hi = needExpI.hi := max_eq_right (le_of_lt hneedPos)
    have hnumC : (Interval.mulRound (Interval.point (max 0 needExpI.hi)) Interval.ln2 prec).Contains
        ((needExpI.hi : ℝ) * Real.log 2) := by
      rw [hmaxEq]
      exact (point_contains needExpI.hi).mulRound ln2_contains prec
    have hdenC : denomI.Contains ((m : ℝ) * (gaussianWidthSigmaEReal p m) ^ 2) := by
      have h := hsig2C.scaleNonneg (Nat.cast_nonneg m)
      simpa only [Rat.cast_natCast] using h
    have hsqC : sSplitSqI.Contains
        ((needExpI.hi : ℝ) * Real.log 2 / ((m : ℝ) * (gaussianWidthSigmaEReal p m) ^ 2)) :=
      hnumC.divPos hdenC hdenPosQ prec
    have hdenPosR : 0 < (m : ℝ) * (gaussianWidthSigmaEReal p m) ^ 2 :=
      lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
    have hsqNn : 0 ≤ (needExpI.hi : ℝ) * Real.log 2 / ((m : ℝ) * (gaussianWidthSigmaEReal p m) ^ 2) :=
      div_nonneg (mul_nonneg (by exact_mod_cast (le_of_lt hneedPos))
        (le_of_lt (Real.log_pos (by norm_num)))) (le_of_lt hdenPosR)
    have hsqrtC : sSplitI.Contains
        (Real.sqrt ((needExpI.hi : ℝ) * Real.log 2 / ((m : ℝ) * (gaussianWidthSigmaEReal p m) ^ 2))) :=
      hsqC.sqrt hsqLoNn prec
    have hsqrtLeS :
        Real.sqrt ((needExpI.hi : ℝ) * Real.log 2 / ((m : ℝ) * (gaussianWidthSigmaEReal p m) ^ 2)) ≤ s :=
      le_trans hsqrtC.2 hsGeSplit
    have hsqLeS2 :
        (needExpI.hi : ℝ) * Real.log 2 / ((m : ℝ) * (gaussianWidthSigmaEReal p m) ^ 2) ≤ s ^ 2 := by
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrtLeS 2
      rwa [Real.sq_sqrt hsqNn] at this
    have hmul : (needExpI.hi : ℝ) * Real.log 2 ≤
        (m : ℝ) * s ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2 := by
      have h1 := (div_le_iff₀ hdenPosR).mp hsqLeS2
      linarith
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hexpGe : (needExpI.hi : ℝ) ≤
        (m : ℝ) * s ^ 2 * (gaussianWidthSigmaEReal p m) ^ 2 / Real.log 2 :=
      (le_div_iff₀ hln2Pos).mpr hmul
    have hhiEq : (needExpI.hi : ℝ) = (targetBits : ℝ) - ((baseNLog2I.lo : ℝ) + (log2InvDelta0I.lo : ℝ)) := by
      simp only [needExpI, Interval.sub, Interval.point, Interval.add]; push_cast; ring
    unfold provableDualCostLowerReal provableDualSampleLog2Real
    exact le_trans (by linarith [hbaseN.1, hinvD0.1])
      (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · have hsLeCheck : s ≤ (max sMinI.hi sSplitI.hi : ℝ) := le_of_lt (not_le.mp hsLarge)
    have hngCheck := allInRange_eq_true hmCheck nGuess (Nat.zero_le nGuess) (by
      dsimp only [p] at hng ⊢; omega)
    by_cases hg : targetBits ≤ (Interval.scaleNonneg (nGuess : ℚ)
        (Interval.log2 (Interval.ofNat guessMod) prec)).lo
    · have hgmC : (Interval.scaleNonneg (nGuess : ℚ)
          (Interval.log2 (Interval.ofNat guessMod) prec)).Contains
          ((nGuess : ℝ) * (Real.log (guessMod : ℝ) / Real.log 2)) := by
        have h := ((ofNat_contains guessMod).log2 hgmPosQ prec).scaleNonneg (Nat.cast_nonneg nGuess)
        simpa only [Rat.cast_natCast] using h
      have ht : (targetBits : ℝ) ≤ (nGuess : ℝ) * (Real.log (guessMod : ℝ) / Real.log 2) :=
        le_trans (by exact_mod_cast hg) hgmC.1
      unfold provableDualCostLowerReal
      exact le_trans ht (le_max_of_le_right (le_max_left _ _))
    have hngTrue :
        DualProvable.allInRange
          (fun b =>
            if targetBits ≤ (model.log2Cost b m prec).lo then true
            else
              match DualProvable.mcmcOverheadLog2 m ((rawParams.normalize prec).n - nGuess)
                  (rawParams.normalize prec).q b sCheckI prec with
              | none => false
              | some mcmcI => decide (targetBits ≤ sampleMinLog2I.lo + mcmcI.lo))
          40 (min maxBeta m + 1 - 40) = true := by
      have hbNotLt : ¬ min maxBeta m < 40 := by omega
      cases hms : modSwitch
      · simp only [hms, Bool.not_false, ↓reduceIte] at hngCheck
        simp only [guessMod, p, hms, Bool.not_false, ↓reduceIte] at hg
        rw [ite_eq_right hg, ite_eq_right hbNotLt] at hngCheck
        exact hngCheck
      · simp only [hms, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hngCheck
        simp only [guessMod, hms, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hg
        cases smallSecretMod with
        | none =>
          simp only at hngCheck hg
          rw [ite_eq_right hg, ite_eq_right hbNotLt] at hngCheck
          exact hngCheck
        | some pMod =>
          simp only at hngCheck hg
          rw [ite_eq_right hg, ite_eq_right hbNotLt] at hngCheck
          exact hngCheck
    have hbCheck := allInRange_eq_true hngTrue beta hbetaLo (by omega)
    by_cases hbkz : targetBits ≤ (model.log2Cost beta m prec).lo
    · have hbkzC : (model.log2Cost beta m prec).Contains (log2CostReal model beta m) :=
        log2Cost_contains model (by omega) hprec hguard
      have ht : (targetBits : ℝ) ≤ log2CostReal model beta m :=
        le_trans (by exact_mod_cast hbkz) hbkzC.1
      unfold provableDualCostLowerReal
      exact le_trans ht (le_max_left _ _)
    rw [ite_eq_right hbkz] at hbCheck
    cases hmOpt : DualProvable.mcmcOverheadLog2 m (p.n - nGuess) p.q beta sCheckI prec with
    | none => rw [hmOpt] at hbCheck; simp at hbCheck
    | some mcmcI =>
      rw [hmOpt] at hbCheck
      simp only at hbCheck
      have hsPos : 0 < s := lt_of_lt_of_le hsMinPos hsGe
      have hsLeCheckQ : s ≤ ((max sMinI.hi sSplitI.hi : ℚ) : ℝ) := by
        simpa [Rat.cast_max] using hsLeCheck
      have hmSpec : (mcmcI.lo : ℝ) ≤ mcmcOverheadReal m (p.n - nGuess) p.q beta s :=
        mcmcOverheadLog2_lo_le_real hprec (by omega) hq1 (by omega) hsPos hsLeCheckQ hmOpt
      have hsumQ : targetBits ≤ sampleMinLog2I.lo + mcmcI.lo := of_decide_eq_true hbCheck
      have hsumR : (targetBits : ℝ) ≤ (sampleMinLog2I.lo : ℝ) + (mcmcI.lo : ℝ) := by
        exact_mod_cast hsumQ
      unfold provableDualCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

/-! ### 5. Li–Wang–Wang (`ePrint 2026/2166`, Sept 2026) Provable MATZOV-Style FFT Dual Proofs -/

/-- **MATZOV-Style FFT Phase Decomposition (`ePrint 2026/2166`, Eq. 1)**:
For any dual vector `w ∈ L_q^⊥(A_dual)` (meaning `A_dualᵀ *ᵥ w = 0` over `ZMod q`) and
LWE sample `b = A_guess *ᵥ s_guess + A_fft *ᵥ s_fft + A_dual *ᵥ s_dual + e`, the inner product
`w ⬝ᵥ (b - A_guess *ᵥ s̃_guess)` eliminates `s_dual` identically:
`w ⬝ᵥ (b - A_guess *ᵥ s̃_guess) = w ⬝ᵥ (A_guess *ᵥ (s_guess - s̃_guess)) + w ⬝ᵥ (A_fft *ᵥ s_fft) + w ⬝ᵥ e`! -/
theorem matzov_fft_phase_decomp {m nG nF nD q : ℕ}
    (Ag : Matrix (Fin m) (Fin nG) (ZMod q))
    (Af : Matrix (Fin m) (Fin nF) (ZMod q))
    (Ad : Matrix (Fin m) (Fin nD) (ZMod q))
    (sg sg' : Fin nG → ZMod q) (sf : Fin nF → ZMod q) (sd : Fin nD → ZMod q)
    (e b w : Fin m → ZMod q)
    (hlwe : b = Ag.mulVec sg + Af.mulVec sf + Ad.mulVec sd + e)
    (hdual : Ad.transpose.mulVec w = 0) :
    dotProduct w (b - Ag.mulVec sg') =
      dotProduct w (Ag.mulVec (sg - sg')) + dotProduct w (Af.mulVec sf) + dotProduct w e := by
  have hwd : dotProduct w (Ad.mulVec sd) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdual, zero_dotProduct]
  have hsub : b - Ag.mulVec sg' = Ag.mulVec (sg - sg') + Af.mulVec sf + Ad.mulVec sd + e := by
    rw [hlwe, Matrix.mulVec_sub]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [hsub, dotProduct_add, dotProduct_add, dotProduct_add, hwd, add_zero]

/-- **MATZOV-Style FFT Second-Moment Bound (`ePrint 2026/2166`, §3.3 p. 24)**:
For any finite probability distribution `p : ι → ℝ` (`0 ≤ p v`, `∑ p v = 1`, `∀ v, p v ≤ pMax`)
and involution `neg : ι → ι` (`∀ v, neg (neg v) = v`),
1. `(1/2) ∑ p(v)² + (1/2) ∑ p(v) p(-v) ≤ ∑ p(v)²` (by AM–GM `2 ab ≤ a² + b²`), AND
2. `∑ p(v)² ≤ pMax` (by `p(v) ≤ pMax` and `∑ p(v) = 1`)! -/
theorem matzov_fft_second_moment_bound {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (neg : ι → ι) (pMax : ℝ)
    (hneg : Function.Involutive neg)
    (hnn : ∀ v, 0 ≤ p v)
    (hsum : ∑ v, p v = 1)
    (hmax : ∀ v, p v ≤ pMax) :
    (1 / 2 : ℝ) * (∑ v, (p v) ^ 2) + (1 / 2 : ℝ) * (∑ v, p v * p (neg v)) ≤ ∑ v, (p v) ^ 2 ∧
      ∑ v, (p v) ^ 2 ≤ pMax := by
  have hperm : ∑ v, (p (neg v)) ^ 2 = ∑ v, (p v) ^ 2 :=
    Fintype.sum_equiv hneg.toPerm _ _ fun _ => rfl
  have hcross : ∑ v, p v * p (neg v) ≤ ∑ v, (p v) ^ 2 := by
    have hpt : ∀ v, p v * p (neg v) ≤ (1 / 2 : ℝ) * ((p v) ^ 2 + (p (neg v)) ^ 2) := by
      intro v
      nlinarith [sq_nonneg (p v - p (neg v))]
    calc
      ∑ v, p v * p (neg v)
          ≤ ∑ v, (1 / 2 : ℝ) * ((p v) ^ 2 + (p (neg v)) ^ 2) := Finset.sum_le_sum fun v _ => hpt v
      _ = (1 / 2 : ℝ) * (∑ v, (p v) ^ 2 + ∑ v, (p (neg v)) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ v, (p v) ^ 2 := by rw [hperm]; ring
  constructor
  · linarith
  · calc
      ∑ v, (p v) ^ 2 = ∑ v, p v * p v := by congr 1; ext v; ring
      _ ≤ ∑ v, pMax * p v := Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (hmax v) (hnn v)
      _ = pMax * ∑ v, p v := (Finset.mul_sum ..).symm
      _ = pMax := by rw [hsum, mul_one]

/-- **Coset-Ratio Antitonicity (`ePrint 2026/2166`, §3.2 p. 20)**:
For `0 ≤ p₁ ≤ p₂ < ρ ≤ 1`, the conditional Gaussian score floor
`h*(p) = (ρ - p) / (1 - p)` is antitone in `p`:
`(ρ - p₂) / (1 - p₂) ≤ (ρ - p₁) / (1 - p₁)`. -/
theorem matzov_fft_coset_ratio_mono {p₁ p₂ ρ : ℝ}
    (hp : p₁ ≤ p₂) (hp2 : p₂ < 1) (hρ : ρ ≤ 1) :
    (ρ - p₂) / (1 - p₂) ≤ (ρ - p₁) / (1 - p₁) := by
  have hd1 : 0 < 1 - p₁ := by linarith
  have hd2 : 0 < 1 - p₂ := by linarith
  rw [div_le_div_iff₀ hd2 hd1]
  nlinarith

/-- **MATZOV-Style FFT Threshold Separation (`ePrint 2026/2166`, Theorem 8)**:
Whenever the true secret pair `(s_guess, s_fft)` exceeds the FFT acceptance threshold `C`
(`score(s_guess, s_fft) > C`) and every wrong `s̃_guess ≠ s_guess` falls strictly below `C`
(`∀ s̃_guess ≠ s_guess, ∀ s̃_fft, score(s̃_guess, s̃_fft) < C`), then:
1. The true pair is accepted (`score(s_guess, s_fft) ≥ C`), AND
2. EVERY accepted candidate `(s̃_guess, s̃_fft)` with `score(s̃_guess, s̃_fft) ≥ C` uniquely
   recovers `s̃_guess = s_guess`! -/
theorem matzov_fft_threshold_separation {G F : Type*}
    (score : G → F → ℝ) (sg : G) (sf : F) (C : ℝ)
    (htrue : C < score sg sf)
    (hfalse : ∀ sg' : G, sg' ≠ sg → ∀ sf' : F, score sg' sf' < C) :
    C ≤ score sg sf ∧ ∀ sg' : G, ∀ sf' : F, C ≤ score sg' sf' → sg' = sg := by
  refine ⟨le_of_lt htrue, fun sg' sf' hacc => ?_⟩
  by_contra hne
  have hlt := hfalse sg' hne sf'
  linarith

/-! ### 6. Wang–Wang–Zheng–Zhao (`ePrint 2026/1326`, LaMS) & FFT Dual Certificate Soundness -/

/-- **LaMS $p$-adic Layer Reduction Identity (`ePrint 2026/1326`, Eq. 6)**:
For any `p`-adic split `s_guess = c_i + (p ^ i : ZMod q) • t_i`, subtracting the recovered
low-order digits `A_guess *ᵥ c_i` from `b = A_guess *ᵥ s_guess + A_dual *ᵥ s_dual + e`
produces an exact LWE instance for the shifted higher-order digits `t_i` with matrix
`B_i = (p ^ i : ZMod q) • A_guess` and **identical** error `e`! -/
theorem lams_padic_layer_identity {m nG nD q : ℕ} (p i : ℕ)
    (Ag : Matrix (Fin m) (Fin nG) (ZMod q))
    (Ad : Matrix (Fin m) (Fin nD) (ZMod q))
    (sg ci ti : Fin nG → ZMod q) (sd : Fin nD → ZMod q) (e b : Fin m → ZMod q)
    (hlwe : b = Ag.mulVec sg + Ad.mulVec sd + e)
    (hsplit : sg = ci + ((p ^ i : ℕ) : ZMod q) • ti) :
    b - Ag.mulVec ci = (((p ^ i : ℕ) : ZMod q) • Ag).mulVec ti + Ad.mulVec sd + e := by
  subst hlwe hsplit
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.smul_mulVec]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **LaMS $p$-adic Digit Assembly Identity (`ePrint 2026/1326`, Theorem 3)**:
For any base `p ≥ 2` and `ℓ : ℕ`, if `s < p ^ ℓ`, then the base-`p` digits
`d(i) = (s / p ^ i) % p` satisfy the exact reconstruction identity
  `∑_{i=0}^{ℓ-1} p ^ i * d(i) = s`! -/
theorem lams_padic_reconstruction_unique {p : ℕ} (hp : 2 ≤ p) :
    ∀ (ℓ s : ℕ), s < p ^ ℓ →
      ∑ i ∈ Finset.range ℓ, p ^ i * ((s / p ^ i) % p) = s := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro s hs
    simp only [pow_zero] at hs
    have hs0 : s = 0 := by omega
    subst hs0; simp
  | succ k ih =>
    intro s hs
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, one_mul]
    have hdivLt : s / p < p ^ k := by
      have hpPos : 0 < p := by omega
      rw [Nat.div_lt_iff_lt_mul hpPos]
      simpa [pow_succ] using hs
    have hshift :
        ∑ i ∈ Finset.range k, p ^ (i + 1) * ((s / p ^ (i + 1)) % p) =
          p * ∑ i ∈ Finset.range k, p ^ i * (((s / p) / p ^ i) % p) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_assoc]
    rw [hshift, ih (s / p) hdivLt]
    linarith [Nat.div_add_mod s p]

/-- Exact real-valued lower bound on the Provable MATZOV-Style FFT Dual Attack
(`ePrint 2026/2166`, Theorem 8) with exact real GSA MCMC overhead `mcmcOverheadReal`:
`max(T_BKZ(m, β), nGuess · log₂ K + nFft · log₂ p, log₂ N_min(m, s) + mcmcOverheadReal m (n - (nGuess + nFft)) q beta s)`. -/
noncomputable def provableDualFFTCostLowerReal (model : RedCostModel)
    (n q m beta nGuess nFft kSize pMod : ℕ) (sigmaE s : ℝ) : ℝ :=
  max (log2CostReal model beta m)
    (max ((nGuess : ℝ) * (Real.log (kSize : ℝ) / Real.log 2) +
          (nFft : ℝ) * (Real.log (pMod : ℝ) / Real.log 2))
      (5 + (2 * (m : ℝ) * Real.pi * s ^ 2 * sigmaE ^ 2 / Real.log 2) +
        mcmcOverheadReal m (n - (nGuess + nFft)) q beta s))

/-- **Unconditional End-to-End Real-Valued Soundness of `DualProvable.certifyProvableDualFFTLowerBound`
(`decide +kernel`, zero `hMcmc` assumption!)**:
Whenever `certifyProvableDualFFTLowerBound rawParams model targetBits maxBeta pMod kSize prec = true`,
for EVERY valid parameter tuple `(m, nGuess, nFft, beta, s)` with `n + 1 ≤ m ≤ mMax`,
`nGuess + nFft < n`, `40 ≤ beta ≤ min maxBeta m`, and `0 < s`:
  `(targetBits : ℝ) ≤ provableDualFFTCostLowerReal model p.n p.q m beta nGuess nFft kSize pMod σ_e s`! -/
theorem certifyProvableDualFFTLowerBound_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits : ℚ}
    {maxBeta pMod kSize prec m nGuess nFft beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hmMax : m ≤ 2 * (rawParams.normalize prec).n)
    (hsplit : nGuess + nFft < (rawParams.normalize prec).n)
    (hbetaLo : 40 ≤ beta) (hbetaHi : beta ≤ min maxBeta m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTLowerBound rawParams model targetBits maxBeta pMod kSize prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTCostLowerReal model p.n p.q m beta nGuess nFft kSize pMod
        (p.xe.stddevReal (p.m.getD p.n)) s := by
  set p := rawParams.normalize prec
  set mMin := p.n + 1
  set mMax := 2 * p.n
  unfold DualProvable.certifyProvableDualFFTLowerBound at hcert
  dsimp only at hcert
  by_cases hbad : (p.n < 2 || mMax < mMin || maxBeta < 40 || pMod < 2 || kSize < 2 || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true
  · change (if (p.n < 2 || mMax < mMin || maxBeta < 40 || pMod < 2 || kSize < 2 || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hbad] at hcert; exact absurd hcert (by decide)
  change (if (p.n < 2 || mMax < mMin || maxBeta < 40 || pMod < 2 || kSize < 2 || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have hpMod : 2 ≤ pMod := hbad.1.1.1.2
  have hkSize : 2 ≤ kSize := hbad.1.1.2
  have hq3 : 3 ≤ p.q := hbad.1.2
  have hslope : 0 < model.linearSlopeLower := hbad.2
  set log2PI := Interval.log2 (Interval.ofNat pMod) prec
  set log2KI := Interval.log2 (Interval.ofNat kSize) prec
  set minPerCoord : ℚ := min log2KI.lo log2PI.lo
  by_cases hminBad : minPerCoord ≤ 0
  · change (if minPerCoord ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hminBad] at hcert; exact absurd hcert (by decide)
  change (if minPerCoord ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hminBad] at hcert
  have hminPosQ : (0 : ℚ) < minPerCoord := not_le.mp hminBad
  set logQ := Interval.logRat (p.q : ℚ) prec
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogQC : logQ.Contains (Real.log (p.q : ℝ)) := logRat_contains (p.q : ℚ) hqPosQ prec
  set sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  by_cases hsigBad : sigmaEI.lo ≤ 0
  · change (if sigmaEI.lo ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hsigBad] at hcert; exact absurd hcert (by decide)
  change (if sigmaEI.lo ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hsigC : sigmaEI.Contains (p.xe.stddevReal (p.m.getD p.n)) :=
    stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
  set sig2I := Interval.mulRound sigmaEI sigmaEI prec
  set needExp : ℚ := targetBits - (Interval.point 5).hi
  set nSplitMax : ℕ := min (p.n - 1) ((Interval.ratFloor (targetBits / minPerCoord)).toNat)
  set nDualMin : ℕ := p.n - nSplitMax
  set nSplit : ℕ := nGuess + nFft
  have hpModPosQ : (0 : ℚ) < (Interval.ofNat pMod).lo := by
    simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < pMod by omega)
  have hkSizePosQ : (0 : ℚ) < (Interval.ofNat kSize).lo := by
    simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < kSize by omega)
  have hlog2PC : log2PI.Contains (Real.log (pMod : ℝ) / Real.log 2) :=
    (ofNat_contains pMod).log2 hpModPosQ prec
  have hlog2KC : log2KI.Contains (Real.log (kSize : ℝ) / Real.log 2) :=
    (ofNat_contains kSize).log2 hkSizePosQ prec
  by_cases hbigSplit : nSplitMax < nSplit
  · have hfgQ : targetBits ≤ (nSplit : ℚ) * minPerCoord := by
      have hfloorLt : (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := by
        have hlt1 : min (p.n - 1) (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := hbigSplit
        omega
      have hfloorLe : targetBits / minPerCoord < ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) := by
        have hlt := Interval.lt_ratFloor_add_one (targetBits / minPerCoord)
        push_cast; exact hlt
      have hdivLe : targetBits / minPerCoord ≤ (nSplit : ℚ) := by
        have h1 : (Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) ≤ (nSplit : ℤ) := by omega
        have h2 : ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) ≤ (nSplit : ℚ) := by exact_mod_cast h1
        linarith
      exact (div_le_iff₀ hminPosQ).mp hdivLe
    have hminLeK : (minPerCoord : ℝ) ≤ Real.log (kSize : ℝ) / Real.log 2 :=
      le_trans (by exact_mod_cast min_le_left log2KI.lo log2PI.lo) hlog2KC.1
    have hminLeP : (minPerCoord : ℝ) ≤ Real.log (pMod : ℝ) / Real.log 2 :=
      le_trans (by exact_mod_cast min_le_right log2KI.lo log2PI.lo) hlog2PC.1
    have hfgR : (targetBits : ℝ) ≤ ((nGuess : ℝ) + (nFft : ℝ)) * (minPerCoord : ℝ) := by
      have h1 : (targetBits : ℝ) ≤ (nSplit : ℝ) * (minPerCoord : ℝ) := by exact_mod_cast hfgQ
      simpa only [nSplit, Nat.cast_add] using h1
    have hcomb : ((nGuess : ℝ) + (nFft : ℝ)) * (minPerCoord : ℝ) ≤
        (nGuess : ℝ) * (Real.log (kSize : ℝ) / Real.log 2) +
        (nFft : ℝ) * (Real.log (pMod : ℝ) / Real.log 2) := by
      have h0 := mul_le_mul_of_nonneg_left hminLeK (Nat.cast_nonneg nGuess)
      have h1 := mul_le_mul_of_nonneg_left hminLeP (Nat.cast_nonneg nFft)
      linarith
    unfold provableDualFFTCostLowerReal
    exact le_trans (le_trans hfgR hcomb) (le_max_of_le_right (le_max_left _ _))
  have hnSplitLe : nSplit ≤ nSplitMax := not_lt.mp hbigSplit
  have hnDualLe : nDualMin ≤ p.n - nSplit := by dsimp only [nDualMin, nSplit]; omega
  rcases allBlocksInRange_eq_true hcert hmMin hmMax with ⟨mLo, mHi, hmMinLo, hmLoM, hmMHi, _hmHiMax, hmCheck⟩
  by_cases hneed : needExp ≤ 0
  · have htLe5 : (targetBits : ℝ) ≤ 5 := by
      have h1 : (needExp : ℝ) ≤ 0 := by exact_mod_cast hneed
      have h2 : (needExp : ℝ) = (targetBits : ℝ) - 5 := by
        simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
      linarith
    have htermNn : 0 ≤ 2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
      have := Real.pi_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hmcmcNn := mcmcOverheadReal_nonneg m (p.n - nSplit) p.q beta s
    unfold provableDualFFTCostLowerReal
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  rw [ite_eq_right hneed] at hmCheck
  have hneedPosR : (0 : ℝ) < (needExp : ℝ) := by exact_mod_cast (not_le.mp hneed)
  set bLim := min maxBeta mHi
  have hbetaLeBLim : beta ≤ bLim := by dsimp only [bLim]; omega
  rw [ite_eq_right (by omega : ¬ bLim < 40)] at hmCheck
  set denomI := Interval.scaleNonneg ((2 * mLo : ℕ) : ℚ) (Interval.mulRound Interval.pi sig2I prec)
  by_cases hden : denomI.lo ≤ 0
  · rw [ite_eq_left hden] at hmCheck; simp at hmCheck
  rw [ite_eq_right hden] at hmCheck
  have hdenPosQ : (0 : ℚ) < denomI.lo := not_le.mp hden
  set sSplitSqI := Interval.divPos (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denomI prec
  by_cases hsq : sSplitSqI.lo ≤ 0
  · rw [ite_eq_left hsq] at hmCheck; simp at hmCheck
  rw [ite_eq_right hsq] at hmCheck
  have hsqPosQ : (0 : ℚ) < sSplitSqI.lo := not_le.mp hsq
  have hsig2C : sig2I.Contains ((p.xe.stddevReal (p.m.getD p.n)) ^ 2) := by
    rw [sq]; exact hsigC.mulRound hsigC prec
  set denR : ℝ := 2 * (mLo : ℝ) * Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2
  have hdenC : denomI.Contains denR := by
    have h1 := (pi_contains.mulRound hsig2C prec).scaleNonneg (Nat.cast_nonneg (2 * mLo))
    rwa [show ((((2 * mLo : ℕ) : ℚ) : ℝ) * (Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2)) = denR by
      dsimp only [denR]; push_cast; ring] at h1
  have hdenPosR : 0 < denR := lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set sSplitSqR : ℝ := (needExp : ℝ) * Real.log 2 / denR
  have hdivC : sSplitSqI.Contains sSplitSqR :=
    ((point_contains needExp).mulRound ln2_contains prec).divPos hdenC hdenPosQ prec
  have hsSplitPosR : 0 < sSplitSqR := div_pos (mul_pos hneedPosR hln2Pos) hdenPosR
  have hsqHiPosQ : (0 : ℚ) < sSplitSqI.hi := by
    have hle : (sSplitSqI.lo : ℝ) ≤ (sSplitSqI.hi : ℝ) := le_trans hdivC.1 hdivC.2
    exact lt_of_lt_of_le hsqPosQ (by exact_mod_cast hle)
  have hneedEq : (needExp : ℝ) = (targetBits : ℝ) - 5 := by
    simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
  have hmLoLeM : (mLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLoM
  have hdenMono : denR ≤ 2 * (m : ℝ) * Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 := by
    dsimp only [denR]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
      (sq_nonneg (p.xe.stddevReal (p.m.getD p.n)))
  by_cases hsGe : sSplitSqR ≤ s ^ 2
  · have hmul : (needExp : ℝ) * Real.log 2 ≤ denR * s ^ 2 := by
      have := (div_le_iff₀ hdenPosR).mp hsGe; linarith
    have hexpGe : (needExp : ℝ) ≤ 2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
      rw [le_div_iff₀ hln2Pos]
      have := mul_le_mul_of_nonneg_right hdenMono (sq_nonneg s)
      linarith
    have hmcmcNn := mcmcOverheadReal_nonneg m (p.n - nSplit) p.q beta s
    unfold provableDualFFTCostLowerReal
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  · have hsLt : s ^ 2 < sSplitSqR := not_le.mp hsGe
    set ratio : ℝ := 16 * s ^ 2 / sSplitSqR
    have hratioNn : 0 ≤ ratio := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hsSplitPosR.le
    have hratioLt : ratio < 16 := by dsimp only [ratio]; rw [div_lt_iff₀ hsSplitPosR]; linarith
    set j : ℕ := Nat.floor ratio
    have hjLt : j < 16 := (Nat.floor_lt hratioNn).mpr hratioLt
    have hjLe : (j : ℝ) ≤ ratio := Nat.floor_le hratioNn
    have hjGt : ratio < ((j + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ratio
    rcases checkDualMcmcBetaRange_sound hslope hbetaLo hbetaLeBLim hmLoM hmCheck with hbkz | ⟨b0, b1, hbVal, hb0, hb1, hGrid⟩
    · unfold provableDualFFTCostLowerReal
      exact le_trans hbkz (le_max_left _ _)
    · set fracHi : ℚ := ((j + 1 : ℕ) : ℚ) / 16
      set fracLo : ℚ := (j : ℚ) / 16
      set sHiSqHi : ℚ := fracHi * sSplitSqI.hi
      set logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
      set log2NLo : ℚ := (Interval.point 5).lo + fracLo * needExp
      have hmem : (log2NLo, logSHi) ∈ List.ofFn (fun (idx : Fin 16) =>
          (((Interval.point 5).lo + ((idx.val : ℚ) / 16) * needExp),
           (1 / 2 : ℚ) * (Interval.logRat ((((idx.val + 1 : ℕ) : ℚ) / 16) * sSplitSqI.hi) prec).hi)) :=
        List.mem_ofFn.mpr ⟨⟨j, hjLt⟩, rfl⟩
      have hpair := hGrid (log2NLo, logSHi) hmem
      have hsHiPosQ : (0 : ℚ) < sHiSqHi := mul_pos (by positivity) hsqHiPosQ
      have hlogS : Real.log s ≤ (logSHi : ℝ) := by
        have hs2Lt : s ^ 2 < (fracHi : ℝ) * sSplitSqR := by
          have h1 : 16 * s ^ 2 < ((j + 1 : ℕ) : ℝ) * sSplitSqR := (div_lt_iff₀ hsSplitPosR).mp hjGt
          have hfEq : (fracHi : ℝ) = ((j + 1 : ℕ) : ℝ) / 16 := by
            simp only [fracHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          rw [hfEq]; linarith
        have hs2Le : s ^ 2 ≤ (sHiSqHi : ℝ) := by
          calc s ^ 2 ≤ (fracHi : ℝ) * sSplitSqR := hs2Lt.le
            _ ≤ (fracHi : ℝ) * (sSplitSqI.hi : ℝ) :=
              mul_le_mul_of_nonneg_left hdivC.2 (by exact_mod_cast (show (0 : ℚ) ≤ fracHi by positivity))
            _ = (sHiSqHi : ℝ) := by simp [sHiSqHi]
        have hlogPow : 2 * Real.log s ≤ Real.log (sHiSqHi : ℝ) := by
          have h1 := Real.log_le_log (sq_pos_of_pos hsPos) hs2Le
          rwa [Real.log_pow, Nat.cast_ofNat] at h1
        have hlogRatC := (logRat_contains sHiSqHi hsHiPosQ prec).2
        simp only [logSHi, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        linarith
      have hvolLe : (((nDualMin : ℚ) / (mHi : ℚ) : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) := by
        have hmPosR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hmHiPosR : (0 : ℝ) < (mHi : ℝ) := by exact_mod_cast (show 0 < mHi by omega)
        simp only [Rat.cast_div, Rat.cast_natCast]
        exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmPosR (by exact_mod_cast hmMHi))
          (div_le_div_of_nonneg_right (by exact_mod_cast hnDualLe) hmPosR.le)
      have hlogDC := (logDeltaBlockInterval_contains hbVal hb0 hb1 (by omega : 8 ≤ prec)).1
      have hmcmcLe := mcmcPrefixClosedLog2_le_real (by omega : 1 ≤ mLo) hmLoM
        (by positivity) hvolLe hlogDC (by omega) hlogQC hlogS
      have hexpLo : (fracLo : ℝ) * (needExp : ℝ) ≤
          2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
        have h1 : (j : ℝ) * sSplitSqR ≤ 16 * s ^ 2 := (le_div_iff₀ hsSplitPosR).mp hjLe
        have hfEq : (fracLo : ℝ) = (j : ℝ) / 16 := by
          simp only [fracLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        have h2 : (fracLo : ℝ) * sSplitSqR ≤ s ^ 2 := by rw [hfEq]; linarith
        have h3 : (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) ≤ denR * s ^ 2 := by
          have := mul_le_mul_of_nonneg_left h2 hdenPosR.le
          dsimp only [sSplitSqR] at this
          have hcancel : denR * ((fracLo : ℝ) * ((needExp : ℝ) * Real.log 2 / denR)) =
              (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) := by
            rw [mul_left_comm, mul_div_cancel₀ _ hdenPosR.ne']
          linarith
        have h4 := mul_le_mul_of_nonneg_right hdenMono (sq_nonneg s)
        rw [le_div_iff₀ hln2Pos]; linarith
      have hpairR : (targetBits : ℝ) ≤ (log2NLo : ℝ) +
          ((DualProvable.mcmcPrefixClosedLog2 mLo ((nDualMin : ℚ) / (mHi : ℚ))
            (logDeltaBlockInterval b0 b1 prec).lo logQ logSHi : ℚ) : ℝ) := by
        exact_mod_cast hpair
      have hlog2NLoEq : (log2NLo : ℝ) = 5 + (fracLo : ℝ) * (needExp : ℝ) := by
        simp only [log2NLo, Interval.point, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      unfold provableDualFFTCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))

/-- **Unconditional Globally Unbounded Soundness of `DualProvable.certifyProvableDualFFTLowerBoundUnbounded`
(`∀ β ≥ 40`, zero `hMcmc` assumption!)**: -/
theorem certifyProvableDualFFTLowerBoundUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits : ℚ}
    {pMod kSize prec m nGuess nFft beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hmMax : m ≤ 2 * (rawParams.normalize prec).n)
    (hsplit : nGuess + nFft < (rawParams.normalize prec).n)
    (hbetaLo : 40 ≤ beta)
    (hbetaM : beta ≤ m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTLowerBoundUnbounded
      rawParams model targetBits pMod kSize prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTCostLowerReal model p.n p.q m beta nGuess nFft kSize pMod
        (p.xe.stddevReal (p.m.getD p.n)) s := by
  unfold DualProvable.certifyProvableDualFFTLowerBoundUnbounded at hcert
  by_cases hsl : model.linearSlopeLower ≤ 0
  · rw [ite_eq_left hsl] at hcert; simp at hcert
  rw [ite_eq_right hsl] at hcert
  have hslope : 0 < model.linearSlopeLower := not_le.mp hsl
  dsimp only at hcert
  by_cases hgeCut : model.betaCutoff targetBits ≤ beta
  · have hbkz : (targetBits : ℝ) ≤ log2CostReal model beta m :=
      log2CostReal_ge_of_ge_betaCutoff hslope hgeCut m
    unfold provableDualFFTCostLowerReal
    exact le_trans hbkz (le_max_left _ _)
  · have hltCut : beta < model.betaCutoff targetBits := not_le.mp hgeCut
    rw [ite_eq_right (by omega : ¬ model.betaCutoff targetBits ≤ 40)] at hcert
    exact certifyProvableDualFFTLowerBound_sound hprec hmMin hmMax hsplit hbetaLo
      (le_min (by omega) hbetaM) hvarE hsPos hcert

/-- **Truly Unbounded (`∀ β ≥ 2` and Unbounded `m ≥ n + 1`) Soundness of
`DualProvable.certifyProvableDualFFTLowerBoundTrulyUnbounded`
(`ePrint 2026/2166` Theorem 8, zero `40 ≤ β` floor, zero `m ≤ 2n` cap, zero `hMcmc` assumption!)**: -/
theorem certifyProvableDualFFTLowerBoundTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits : ℚ}
    {pMod kSize prec m nGuess nFft beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim →
      m ≤ mLim + (rawParams.normalize prec).n)
    (hsplit : nGuess + nFft < (rawParams.normalize prec).n)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTLowerBoundTrulyUnbounded
      rawParams model targetBits pMod kSize prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTCostLowerReal model p.n p.q m beta nGuess nFft kSize pMod
        (p.xe.stddevReal (p.m.getD p.n)) s := by
  set p := rawParams.normalize prec
  set mEff := DualProvable.provableDualMaxDim p
  set mMin := p.n + 1
  set mMidMax := match mEff with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
  set hasTail : Bool := DualProvable.dualHasTail mEff p.n
  unfold DualProvable.certifyProvableDualFFTLowerBoundTrulyUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : (p.n < 2 || (mMidMax < mMin && !hasTail) || pMod < 2 || kSize < 2 || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true
  · change (if (p.n < 2 || (mMidMax < mMin && !hasTail) || pMod < 2 || kSize < 2 || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hbad] at hcert; exact absurd hcert (by decide)
  change (if (p.n < 2 || (mMidMax < mMin && !hasTail) || pMod < 2 || kSize < 2 || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have hpMod : 2 ≤ pMod := hbad.1.1.1.2
  have hkSize : 2 ≤ kSize := hbad.1.1.2
  have hq3 : 3 ≤ p.q := hbad.1.2
  have hslope : 0 < model.linearSlopeLower := hbad.2
  set log2PI := Interval.log2 (Interval.ofNat pMod) prec
  set log2KI := Interval.log2 (Interval.ofNat kSize) prec
  set minPerCoord : ℚ := min log2KI.lo log2PI.lo
  by_cases hminBad : minPerCoord ≤ 0
  · change (if minPerCoord ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hminBad] at hcert; exact absurd hcert (by decide)
  change (if minPerCoord ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hminBad] at hcert
  have hminPosQ : (0 : ℚ) < minPerCoord := not_le.mp hminBad
  set logQ := Interval.logRat (p.q : ℚ) prec
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogQC : logQ.Contains (Real.log (p.q : ℝ)) := logRat_contains (p.q : ℚ) hqPosQ prec
  set sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  by_cases hsigBad : sigmaEI.lo ≤ 0
  · change (if sigmaEI.lo ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hsigBad] at hcert; exact absurd hcert (by decide)
  change (if sigmaEI.lo ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hsigC : sigmaEI.Contains (p.xe.stddevReal (p.m.getD p.n)) :=
    stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
  set sig2I := Interval.mulRound sigmaEI sigmaEI prec
  set needExp : ℚ := targetBits - (Interval.point 5).hi
  set nSplitMax : ℕ := min (p.n - 1) ((Interval.ratFloor (targetBits / minPerCoord)).toNat)
  set nDualMin : ℕ := p.n - nSplitMax
  set nSplit : ℕ := nGuess + nFft
  by_cases hgeCut : model.betaCutoff targetBits ≤ beta
  · have hbkz : (targetBits : ℝ) ≤ log2CostReal model beta m :=
      log2CostReal_ge_of_ge_betaCutoff hslope hgeCut m
    unfold provableDualFFTCostLowerReal
    exact le_trans hbkz (le_max_left _ _)
  have hltCut : beta < model.betaCutoff targetBits := not_le.mp hgeCut
  set bCut := model.betaCutoff targetBits
  rw [ite_eq_right (by omega : ¬ bCut ≤ 2)] at hcert
  set maxBeta := bCut - 1
  have hbetaLeMax : beta ≤ maxBeta := by omega
  have hpModPosQ : (0 : ℚ) < (Interval.ofNat pMod).lo := by
    simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < pMod by omega)
  have hkSizePosQ : (0 : ℚ) < (Interval.ofNat kSize).lo := by
    simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < kSize by omega)
  have hlog2PC : log2PI.Contains (Real.log (pMod : ℝ) / Real.log 2) :=
    (ofNat_contains pMod).log2 hpModPosQ prec
  have hlog2KC : log2KI.Contains (Real.log (kSize : ℝ) / Real.log 2) :=
    (ofNat_contains kSize).log2 hkSizePosQ prec
  by_cases hbigSplit : nSplitMax < nSplit
  · have hfgQ : targetBits ≤ (nSplit : ℚ) * minPerCoord := by
      have hfloorLt : (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := by
        have hlt1 : min (p.n - 1) (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := hbigSplit
        omega
      have hfloorLe : targetBits / minPerCoord < ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) := by
        have hlt := Interval.lt_ratFloor_add_one (targetBits / minPerCoord)
        push_cast; exact hlt
      have hdivLe : targetBits / minPerCoord ≤ (nSplit : ℚ) := by
        have h1 : (Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) ≤ (nSplit : ℤ) := by omega
        have h2 : ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) ≤ (nSplit : ℚ) := by exact_mod_cast h1
        linarith
      exact (div_le_iff₀ hminPosQ).mp hdivLe
    have hminLeK : (minPerCoord : ℝ) ≤ Real.log (kSize : ℝ) / Real.log 2 :=
      le_trans (by exact_mod_cast min_le_left log2KI.lo log2PI.lo) hlog2KC.1
    have hminLeP : (minPerCoord : ℝ) ≤ Real.log (pMod : ℝ) / Real.log 2 :=
      le_trans (by exact_mod_cast min_le_right log2KI.lo log2PI.lo) hlog2PC.1
    have hfgR : (targetBits : ℝ) ≤ ((nGuess : ℝ) + (nFft : ℝ)) * (minPerCoord : ℝ) := by
      have h1 : (targetBits : ℝ) ≤ (nSplit : ℝ) * (minPerCoord : ℝ) := by exact_mod_cast hfgQ
      simpa only [nSplit, Nat.cast_add] using h1
    have hcomb : ((nGuess : ℝ) + (nFft : ℝ)) * (minPerCoord : ℝ) ≤
        (nGuess : ℝ) * (Real.log (kSize : ℝ) / Real.log 2) +
        (nFft : ℝ) * (Real.log (pMod : ℝ) / Real.log 2) := by
      have h0 := mul_le_mul_of_nonneg_left hminLeK (Nat.cast_nonneg nGuess)
      have h1 := mul_le_mul_of_nonneg_left hminLeP (Nat.cast_nonneg nFft)
      linarith
    unfold provableDualFFTCostLowerReal
    exact le_trans (le_trans hfgR hcomb) (le_max_of_le_right (le_max_left _ _))
  have hnSplitLe : nSplit ≤ nSplitMax := not_lt.mp hbigSplit
  have hnDualLe : nDualMin ≤ p.n - nSplit := by dsimp only [nDualMin, nSplit]; omega
  -- Unified helper proving `checkAt mLo volRatioLo bLim = true` implies `targetBits ≤ cost`!
  have hCheckAtSound : ∀ (mLo : ℕ) (volRatioLo : ℚ) (bLim : ℕ),
      1 ≤ mLo → mLo ≤ m → (0 : ℚ) ≤ volRatioLo →
      (volRatioLo : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) →
      beta ≤ bLim →
      (if needExp ≤ 0 then true
       else if bLim < 2 then true
       else
         let denom := Interval.scaleNonneg ((2 * mLo : ℕ) : ℚ) (Interval.mulRound Interval.pi sig2I prec)
         if denom.lo ≤ 0 then false
         else
           let sSplitSq := Interval.divPos
             (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denom prec
           if sSplitSq.lo ≤ 0 then false
           else
             let grid : List (ℚ × ℚ) :=
               List.ofFn fun (j : Fin 16) =>
                 let fracHi : ℚ := ((j.val + 1 : ℕ) : ℚ) / 16
                 let fracLo : ℚ := (j.val : ℚ) / 16
                 let sHiSqHi : ℚ := fracHi * sSplitSq.hi
                 let logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
                 let log2NLo : ℚ := (Interval.point 5).lo + fracLo * needExp
                 (log2NLo, logSHi)
             DualProvable.checkDualMcmcBetaRangeFrom2 model targetBits mLo volRatioLo logQ grid bLim prec) = true →
      (targetBits : ℝ) ≤ provableDualFFTCostLowerReal model p.n p.q m beta nGuess nFft kSize pMod
        (p.xe.stddevReal (p.m.getD p.n)) s := by
    intro mLo volRatioLo bLim hmLo1 hmLoM hvolNn hvolLe hbetaLeBLim hmCheck
    by_cases hneed : needExp ≤ 0
    · have htLe5 : (targetBits : ℝ) ≤ 5 := by
        have h1 : (needExp : ℝ) ≤ 0 := by exact_mod_cast hneed
        have h2 : (needExp : ℝ) = (targetBits : ℝ) - 5 := by
          simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
        linarith
      have htermNn : 0 ≤ 2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
        have := Real.pi_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hmcmcNn := mcmcOverheadReal_nonneg m (p.n - nSplit) p.q beta s
      unfold provableDualFFTCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    rw [ite_eq_right hneed] at hmCheck
    have hneedPosR : (0 : ℝ) < (needExp : ℝ) := by exact_mod_cast (not_le.mp hneed)
    rw [ite_eq_right (by omega : ¬ bLim < 2)] at hmCheck
    dsimp only at hmCheck
    set denomI := Interval.scaleNonneg ((2 * mLo : ℕ) : ℚ) (Interval.mulRound Interval.pi sig2I prec)
    by_cases hden : denomI.lo ≤ 0
    · rw [ite_eq_left hden] at hmCheck; simp at hmCheck
    rw [ite_eq_right hden] at hmCheck
    have hdenPosQ : (0 : ℚ) < denomI.lo := not_le.mp hden
    set sSplitSqI := Interval.divPos (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denomI prec
    by_cases hsq : sSplitSqI.lo ≤ 0
    · rw [ite_eq_left hsq] at hmCheck; simp at hmCheck
    rw [ite_eq_right hsq] at hmCheck
    have hsqPosQ : (0 : ℚ) < sSplitSqI.lo := not_le.mp hsq
    have hsig2C : sig2I.Contains ((p.xe.stddevReal (p.m.getD p.n)) ^ 2) := by
      rw [sq]; exact hsigC.mulRound hsigC prec
    set denR : ℝ := 2 * (mLo : ℝ) * Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2
    have hdenC : denomI.Contains denR := by
      have h1 := (pi_contains.mulRound hsig2C prec).scaleNonneg (Nat.cast_nonneg (2 * mLo))
      rwa [show ((((2 * mLo : ℕ) : ℚ) : ℝ) * (Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2)) = denR by
        dsimp only [denR]; push_cast; ring] at h1
    have hdenPosR : 0 < denR := lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set sSplitSqR : ℝ := (needExp : ℝ) * Real.log 2 / denR
    have hdivC : sSplitSqI.Contains sSplitSqR :=
      ((point_contains needExp).mulRound ln2_contains prec).divPos hdenC hdenPosQ prec
    have hsSplitPosR : 0 < sSplitSqR := div_pos (mul_pos hneedPosR hln2Pos) hdenPosR
    have hsqHiPosQ : (0 : ℚ) < sSplitSqI.hi := by
      have hle : (sSplitSqI.lo : ℝ) ≤ (sSplitSqI.hi : ℝ) := le_trans hdivC.1 hdivC.2
      exact lt_of_lt_of_le hsqPosQ (by exact_mod_cast hle)
    have hneedEq : (needExp : ℝ) = (targetBits : ℝ) - 5 := by
      simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
    have hmLoLeM : (mLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLoM
    have hdenMono : denR ≤ 2 * (m : ℝ) * Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 := by
      dsimp only [denR]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
        (sq_nonneg (p.xe.stddevReal (p.m.getD p.n)))
    by_cases hsGe : sSplitSqR ≤ s ^ 2
    · have hmul : (needExp : ℝ) * Real.log 2 ≤ denR * s ^ 2 := by
        have := (div_le_iff₀ hdenPosR).mp hsGe; linarith
      have hexpGe : (needExp : ℝ) ≤ 2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
        rw [le_div_iff₀ hln2Pos]
        have := mul_le_mul_of_nonneg_right hdenMono (sq_nonneg s)
        linarith
      have hmcmcNn := mcmcOverheadReal_nonneg m (p.n - nSplit) p.q beta s
      unfold provableDualFFTCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    · have hsLt : s ^ 2 < sSplitSqR := not_le.mp hsGe
      set ratio : ℝ := 16 * s ^ 2 / sSplitSqR
      have hratioNn : 0 ≤ ratio := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hsSplitPosR.le
      have hratioLt : ratio < 16 := by dsimp only [ratio]; rw [div_lt_iff₀ hsSplitPosR]; linarith
      set j : ℕ := Nat.floor ratio
      have hjLt : j < 16 := (Nat.floor_lt hratioNn).mpr hratioLt
      have hjLe : (j : ℝ) ≤ ratio := Nat.floor_le hratioNn
      have hjGt : ratio < ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ratio
      rcases checkDualMcmcBetaRangeFrom2_sound (by omega) hslope hbetaLo hbetaLeBLim hmLoM hmCheck with hbkz | ⟨logDLo, hlogDC, hGrid⟩
      · unfold provableDualFFTCostLowerReal
        exact le_trans hbkz (le_max_left _ _)
      · set fracHi : ℚ := ((j + 1 : ℕ) : ℚ) / 16
        set fracLo : ℚ := (j : ℚ) / 16
        set sHiSqHi : ℚ := fracHi * sSplitSqI.hi
        set logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
        set log2NLo : ℚ := (Interval.point 5).lo + fracLo * needExp
        have hmem : (log2NLo, logSHi) ∈ List.ofFn (fun (idx : Fin 16) =>
            (((Interval.point 5).lo + ((idx.val : ℚ) / 16) * needExp),
             (1 / 2 : ℚ) * (Interval.logRat ((((idx.val + 1 : ℕ) : ℚ) / 16) * sSplitSqI.hi) prec).hi)) :=
          List.mem_ofFn.mpr ⟨⟨j, hjLt⟩, rfl⟩
        have hpair := hGrid (log2NLo, logSHi) hmem
        have hsHiPosQ : (0 : ℚ) < sHiSqHi := mul_pos (by positivity) hsqHiPosQ
        have hlogS : Real.log s ≤ (logSHi : ℝ) := by
          have hs2Lt : s ^ 2 < (fracHi : ℝ) * sSplitSqR := by
            have h1 : 16 * s ^ 2 < ((j + 1 : ℕ) : ℝ) * sSplitSqR := (div_lt_iff₀ hsSplitPosR).mp hjGt
            have hfEq : (fracHi : ℝ) = ((j + 1 : ℕ) : ℝ) / 16 := by
              simp only [fracHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
            rw [hfEq]; linarith
          have hs2Le : s ^ 2 ≤ (sHiSqHi : ℝ) := by
            calc s ^ 2 ≤ (fracHi : ℝ) * sSplitSqR := hs2Lt.le
              _ ≤ (fracHi : ℝ) * (sSplitSqI.hi : ℝ) :=
                mul_le_mul_of_nonneg_left hdivC.2 (by exact_mod_cast (show (0 : ℚ) ≤ fracHi by positivity))
              _ = (sHiSqHi : ℝ) := by simp [sHiSqHi]
          have hlogPow : 2 * Real.log s ≤ Real.log (sHiSqHi : ℝ) := by
            have h1 := Real.log_le_log (sq_pos_of_pos hsPos) hs2Le
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          have hlogRatC := (logRat_contains sHiSqHi hsHiPosQ prec).2
          simp only [logSHi, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
          linarith
        have hmcmcLe := mcmcPrefixClosedLog2_le_real hmLo1 hmLoM hvolNn hvolLe hlogDC (by omega) hlogQC hlogS
        have hexpLo : (fracLo : ℝ) * (needExp : ℝ) ≤
            2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
          have h1 : (j : ℝ) * sSplitSqR ≤ 16 * s ^ 2 := (le_div_iff₀ hsSplitPosR).mp hjLe
          have hfEq : (fracLo : ℝ) = (j : ℝ) / 16 := by
            simp only [fracLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          have h2 : (fracLo : ℝ) * sSplitSqR ≤ s ^ 2 := by rw [hfEq]; linarith
          have h3 : (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) ≤ denR * s ^ 2 := by
            have := mul_le_mul_of_nonneg_left h2 hdenPosR.le
            dsimp only [sSplitSqR] at this
            have hcancel : denR * ((fracLo : ℝ) * ((needExp : ℝ) * Real.log 2 / denR)) =
                (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) := by
              rw [mul_left_comm, mul_div_cancel₀ _ hdenPosR.ne']
            linarith
          have h4 := mul_le_mul_of_nonneg_right hdenMono (sq_nonneg s)
          rw [le_div_iff₀ hln2Pos]; linarith
        have hpairR : (targetBits : ℝ) ≤ (log2NLo : ℝ) +
            ((DualProvable.mcmcPrefixClosedLog2 mLo volRatioLo logDLo logQ logSHi : ℚ) : ℝ) := by
          exact_mod_cast hpair
        have hlog2NLoEq : (log2NLo : ℝ) = 5 + (fracLo : ℝ) * (needExp : ℝ) := by
          simp only [log2NLo, Interval.point, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        unfold provableDualFFTCostLowerReal
        exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  have ⟨hmidOk, htailOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hmInMid : m ≤ 2 * p.n
  · have hmLeMidMax : m ≤ mMidMax := by
      dsimp only [mMidMax, mEff, DualProvable.provableDualMaxDim]
      cases hpm : p.m with
      | none => exact hmInMid
      | some mLim =>
        dsimp only [Option.map]
        exact le_min (hmCap mLim hpm) hmInMid
    rcases allBlocksInRange_eq_true hmidOk hmMin hmLeMidMax with ⟨mLo, mHi, hmMinLo, hmLoM, hmMHi, _, hmCheck⟩
    have hvolLe : (((nDualMin : ℚ) / (mHi : ℚ) : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) := by
      have hmPosR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      simp only [Rat.cast_div, Rat.cast_natCast]
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmPosR (by exact_mod_cast hmMHi))
        (div_le_div_of_nonneg_right (by exact_mod_cast hnDualLe) hmPosR.le)
    exact hCheckAtSound mLo ((nDualMin : ℚ) / (mHi : ℚ)) (min maxBeta mHi)
      (by omega) hmLoM (by positivity) hvolLe (by omega) hmCheck
  · have hmTail : 2 * p.n + 1 ≤ m := by omega
    have hhasTailTrue : DualProvable.dualHasTail (DualProvable.provableDualMaxDim (rawParams.normalize prec))
        (rawParams.normalize prec).n = true := by
      unfold DualProvable.dualHasTail DualProvable.provableDualMaxDim
      cases hpm : (rawParams.normalize prec).m with
      | none => rfl
      | some mLim =>
        dsimp only [Option.map]
        have hle := hmCap mLim hpm
        have hpn : p.n = (rawParams.normalize prec).n := rfl
        exact decide_eq_true (by omega)
    rw [hhasTailTrue] at htailOk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htailOk
    have hvol0 : ((0 : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) := by
      rw [Rat.cast_zero]; positivity
    exact hCheckAtSound (2 * p.n + 1) 0 maxBeta (by omega) hmTail le_rfl hvol0 hbetaLeMax htailOk

/-- Min-entropy-backed real cost lower bound for `ePrint 2026/2166` Theorem 8:
`max(T_BKZ(m, β), nGuess · hMinPerCoord + nFft · log₂ pMod, 5 + 2 m π s² σ_e² / ln 2 + mcmcOverheadReal ...)`. -/
noncomputable def provableDualFFTUniversalCostLowerReal (model : RedCostModel)
    (n q m beta nGuess nFft pMod : ℕ) (hMinPerCoord sigmaE s : ℝ) : ℝ :=
  max (log2CostReal model beta m)
    (max ((nGuess : ℝ) * hMinPerCoord +
          (nFft : ℝ) * (Real.log (pMod : ℝ) / Real.log 2))
      (5 + (2 * (m : ℝ) * Real.pi * s ^ 2 * sigmaE ^ 2 / Real.log 2) +
        mcmcOverheadReal m (n - (nGuess + nFft)) q beta s))

/-- Monotonicity of `provableDualFFTUniversalCostLowerReal` in the per-coordinate guessing
min-entropy lower bound (for direct composition with `jointMinEntropyBits_le_jointMinEntropyReal`). -/
theorem provableDualFFTUniversalCostLowerReal_mono_entropy
    {model : RedCostModel} {n q m beta nGuess nFft pMod : ℕ}
    {h1 h2 sigmaE s : ℝ} (hle : h1 ≤ h2) :
    provableDualFFTUniversalCostLowerReal model n q m beta nGuess nFft pMod h1 sigmaE s ≤
      provableDualFFTUniversalCostLowerReal model n q m beta nGuess nFft pMod h2 sigmaE s := by
  unfold provableDualFFTUniversalCostLowerReal
  apply max_le_max le_rfl
  apply max_le_max _ le_rfl
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg nGuess)
  linarith

/-- **Universal-`pMod` (`∀ pMod ≥ 2`), Min-Entropy-Backed, Boundary-Complete (`nGuess + nFft ≤ p.n`)
Soundness of `DualProvable.certifyProvableDualFFTUniversalUnbounded` (`ePrint 2026/2166` Thm 8)**: -/
theorem certifyProvableDualFFTUniversalUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m nGuess nFft pMod beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim →
      m ≤ mLim + (rawParams.normalize prec).n)
    (hsplit : nGuess + nFft ≤ (rawParams.normalize prec).n)
    (hpMod : 2 ≤ pMod)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTUniversalUnbounded
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTUniversalCostLowerReal model p.n p.q m beta nGuess nFft pMod (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) s := by
  set p := rawParams.normalize prec
  set mEff := DualProvable.provableDualMaxDim p
  set mMin := p.n + 1
  set mMidMax := match mEff with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
  set hasTail : Bool := DualProvable.dualHasTail mEff p.n
  unfold DualProvable.certifyProvableDualFFTUniversalUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : (p.n < 2 || (mMidMax < mMin && !hasTail) || decide (hMinBits ≤ 0) || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true
  · change (if (p.n < 2 || (mMidMax < mMin && !hasTail) || decide (hMinBits ≤ 0) || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hbad] at hcert; exact absurd hcert (by decide)
  change (if (p.n < 2 || (mMidMax < mMin && !hasTail) || decide (hMinBits ≤ 0) || p.q < 3 ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have hq3 : 3 ≤ p.q := hbad.1.2
  have hslope : 0 < model.linearSlopeLower := hbad.2
  set log2TwoI := Interval.log2 (Interval.ofNat 2) prec
  set minPerCoord : ℚ := min hMinBits log2TwoI.lo
  by_cases hminBad : minPerCoord ≤ 0
  · change (if minPerCoord ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hminBad] at hcert; exact absurd hcert (by decide)
  change (if minPerCoord ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hminBad] at hcert
  have hminPosQ : (0 : ℚ) < minPerCoord := not_le.mp hminBad
  set logQ := Interval.logRat (p.q : ℚ) prec
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogQC : logQ.Contains (Real.log (p.q : ℝ)) := logRat_contains (p.q : ℚ) hqPosQ prec
  set sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  by_cases hsigBad : sigmaEI.lo ≤ 0
  · change (if sigmaEI.lo ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hsigBad] at hcert; exact absurd hcert (by decide)
  change (if sigmaEI.lo ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hsigC : sigmaEI.Contains (p.xe.stddevReal (p.m.getD p.n)) :=
    stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
  set sig2I := Interval.mulRound sigmaEI sigmaEI prec
  set needExp : ℚ := targetBits - (Interval.point 5).hi
  set nSplitMax : ℕ := min p.n ((Interval.ratFloor (targetBits / minPerCoord)).toNat)
  set nDualMin : ℕ := p.n - nSplitMax
  set nSplit : ℕ := nGuess + nFft
  by_cases hgeCut : model.betaCutoff targetBits ≤ beta
  · have hbkz : (targetBits : ℝ) ≤ log2CostReal model beta m :=
      log2CostReal_ge_of_ge_betaCutoff hslope hgeCut m
    unfold provableDualFFTUniversalCostLowerReal
    exact le_trans hbkz (le_max_left _ _)
  have hltCut : beta < model.betaCutoff targetBits := not_le.mp hgeCut
  set bCut := model.betaCutoff targetBits
  rw [ite_eq_right (by omega : ¬ bCut ≤ 2)] at hcert
  set maxBeta := bCut - 1
  have hbetaLeMax : beta ≤ maxBeta := by omega
  have htwoPosQ : (0 : ℚ) < (Interval.ofNat 2).lo := by norm_num [Interval.ofNat, Interval.point]
  have hlog2TwoC : log2TwoI.Contains (Real.log (2 : ℝ) / Real.log 2) :=
    (ofNat_contains 2).log2 htwoPosQ prec
  by_cases hbigSplit : nSplitMax < nSplit
  · have hfgQ : targetBits ≤ (nSplit : ℚ) * minPerCoord := by
      have hfloorLt : (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := by
        have hlt1 : min p.n (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := hbigSplit
        have hspLe : nSplit ≤ p.n := hsplit
        omega
      have hfloorLe : targetBits / minPerCoord < ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) := by
        have hlt := Interval.lt_ratFloor_add_one (targetBits / minPerCoord)
        push_cast; exact hlt
      have hdivLe : targetBits / minPerCoord ≤ (nSplit : ℚ) := by
        have h1 : (Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) ≤ (nSplit : ℤ) := by omega
        have h2 : ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) ≤ (nSplit : ℚ) := by exact_mod_cast h1
        linarith
      exact (div_le_iff₀ hminPosQ).mp hdivLe
    have hminLeH : (minPerCoord : ℝ) ≤ (hMinBits : ℝ) := by
      exact_mod_cast min_le_left hMinBits log2TwoI.lo
    have hminLeP : (minPerCoord : ℝ) ≤ Real.log (pMod : ℝ) / Real.log 2 := by
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle2P : Real.log (2 : ℝ) / Real.log 2 ≤ Real.log (pMod : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by exact_mod_cast hpMod)) hln2.le
      exact le_trans (by exact_mod_cast min_le_right hMinBits log2TwoI.lo) (le_trans hlog2TwoC.1 hle2P)
    have hfgR : (targetBits : ℝ) ≤ ((nGuess : ℝ) + (nFft : ℝ)) * (minPerCoord : ℝ) := by
      have h1 : (targetBits : ℝ) ≤ (nSplit : ℝ) * (minPerCoord : ℝ) := by exact_mod_cast hfgQ
      simpa only [nSplit, Nat.cast_add] using h1
    have hcomb : ((nGuess : ℝ) + (nFft : ℝ)) * (minPerCoord : ℝ) ≤
        (nGuess : ℝ) * (hMinBits : ℝ) +
        (nFft : ℝ) * (Real.log (pMod : ℝ) / Real.log 2) := by
      have h0 := mul_le_mul_of_nonneg_left hminLeH (Nat.cast_nonneg nGuess)
      have h1 := mul_le_mul_of_nonneg_left hminLeP (Nat.cast_nonneg nFft)
      linarith
    unfold provableDualFFTUniversalCostLowerReal
    exact le_trans (le_trans hfgR hcomb) (le_max_of_le_right (le_max_left _ _))
  have hnSplitLe : nSplit ≤ nSplitMax := not_lt.mp hbigSplit
  have hnDualLe : nDualMin ≤ p.n - nSplit := by dsimp only [nDualMin, nSplit]; omega
  have hCheckAtSound : ∀ (mLo : ℕ) (volRatioLo : ℚ) (bLim : ℕ),
      1 ≤ mLo → mLo ≤ m → (0 : ℚ) ≤ volRatioLo →
      (volRatioLo : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) →
      beta ≤ bLim →
      (if needExp ≤ 0 then true
       else if bLim < 2 then true
       else
         let denom := Interval.scaleNonneg ((2 * mLo : ℕ) : ℚ) (Interval.mulRound Interval.pi sig2I prec)
         if denom.lo ≤ 0 then false
         else
           let sSplitSq := Interval.divPos
             (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denom prec
           if sSplitSq.lo ≤ 0 then false
           else
             let grid : List (ℚ × ℚ) :=
               List.ofFn fun (j : Fin 16) =>
                 let fracHi : ℚ := ((j.val + 1 : ℕ) : ℚ) / 16
                 let fracLo : ℚ := (j.val : ℚ) / 16
                 let sHiSqHi : ℚ := fracHi * sSplitSq.hi
                 let logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
                 let log2NLo : ℚ := (Interval.point 5).lo + fracLo * needExp
                 (log2NLo, logSHi)
             DualProvable.checkDualMcmcBetaRangeFrom2 model targetBits mLo volRatioLo logQ grid bLim prec) = true →
      (targetBits : ℝ) ≤ provableDualFFTUniversalCostLowerReal model p.n p.q m beta nGuess nFft pMod
        (hMinBits : ℝ) (p.xe.stddevReal (p.m.getD p.n)) s := by
    intro mLo volRatioLo bLim hmLo1 hmLoM hvolNn hvolLe hbetaLeBLim hmCheck
    by_cases hneed : needExp ≤ 0
    · have htLe5 : (targetBits : ℝ) ≤ 5 := by
        have h1 : (needExp : ℝ) ≤ 0 := by exact_mod_cast hneed
        have h2 : (needExp : ℝ) = (targetBits : ℝ) - 5 := by
          simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
        linarith
      have htermNn : 0 ≤ 2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
        have := Real.pi_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hmcmcNn := mcmcOverheadReal_nonneg m (p.n - nSplit) p.q beta s
      unfold provableDualFFTUniversalCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    rw [ite_eq_right hneed] at hmCheck
    have hneedPosR : (0 : ℝ) < (needExp : ℝ) := by exact_mod_cast (not_le.mp hneed)
    rw [ite_eq_right (by omega : ¬ bLim < 2)] at hmCheck
    dsimp only at hmCheck
    set denomI := Interval.scaleNonneg ((2 * mLo : ℕ) : ℚ) (Interval.mulRound Interval.pi sig2I prec)
    by_cases hden : denomI.lo ≤ 0
    · rw [ite_eq_left hden] at hmCheck; simp at hmCheck
    rw [ite_eq_right hden] at hmCheck
    have hdenPosQ : (0 : ℚ) < denomI.lo := not_le.mp hden
    set sSplitSqI := Interval.divPos (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denomI prec
    by_cases hsq : sSplitSqI.lo ≤ 0
    · rw [ite_eq_left hsq] at hmCheck; simp at hmCheck
    rw [ite_eq_right hsq] at hmCheck
    have hsqPosQ : (0 : ℚ) < sSplitSqI.lo := not_le.mp hsq
    have hsig2C : sig2I.Contains ((p.xe.stddevReal (p.m.getD p.n)) ^ 2) := by
      rw [sq]; exact hsigC.mulRound hsigC prec
    set denR : ℝ := 2 * (mLo : ℝ) * Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2
    have hdenC : denomI.Contains denR := by
      have h1 := (pi_contains.mulRound hsig2C prec).scaleNonneg (Nat.cast_nonneg (2 * mLo))
      rwa [show ((((2 * mLo : ℕ) : ℚ) : ℝ) * (Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2)) = denR by
        dsimp only [denR]; push_cast; ring] at h1
    have hdenPosR : 0 < denR := lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set sSplitSqR : ℝ := (needExp : ℝ) * Real.log 2 / denR
    have hdivC : sSplitSqI.Contains sSplitSqR :=
      ((point_contains needExp).mulRound ln2_contains prec).divPos hdenC hdenPosQ prec
    have hsSplitPosR : 0 < sSplitSqR := div_pos (mul_pos hneedPosR hln2Pos) hdenPosR
    have hsqHiPosQ : (0 : ℚ) < sSplitSqI.hi := by
      have hle : (sSplitSqI.lo : ℝ) ≤ (sSplitSqI.hi : ℝ) := le_trans hdivC.1 hdivC.2
      exact lt_of_lt_of_le hsqPosQ (by exact_mod_cast hle)
    have hneedEq : (needExp : ℝ) = (targetBits : ℝ) - 5 := by
      simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
    have hmLoLeM : (mLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLoM
    have hdenMono : denR ≤ 2 * (m : ℝ) * Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 := by
      dsimp only [denR]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
        (sq_nonneg (p.xe.stddevReal (p.m.getD p.n)))
    by_cases hsGe : sSplitSqR ≤ s ^ 2
    · have hmul : (needExp : ℝ) * Real.log 2 ≤ denR * s ^ 2 := by
        have := (div_le_iff₀ hdenPosR).mp hsGe; linarith
      have hexpGe : (needExp : ℝ) ≤ 2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
        rw [le_div_iff₀ hln2Pos]
        have := mul_le_mul_of_nonneg_right hdenMono (sq_nonneg s)
        linarith
      have hmcmcNn := mcmcOverheadReal_nonneg m (p.n - nSplit) p.q beta s
      unfold provableDualFFTUniversalCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    · have hsLt : s ^ 2 < sSplitSqR := not_le.mp hsGe
      set ratio : ℝ := 16 * s ^ 2 / sSplitSqR
      have hratioNn : 0 ≤ ratio := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hsSplitPosR.le
      have hratioLt : ratio < 16 := by dsimp only [ratio]; rw [div_lt_iff₀ hsSplitPosR]; linarith
      set j : ℕ := Nat.floor ratio
      have hjLt : j < 16 := (Nat.floor_lt hratioNn).mpr hratioLt
      have hjLe : (j : ℝ) ≤ ratio := Nat.floor_le hratioNn
      have hjGt : ratio < ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ratio
      rcases checkDualMcmcBetaRangeFrom2_sound (by omega) hslope hbetaLo hbetaLeBLim hmLoM hmCheck with hbkz | ⟨logDLo, hlogDC, hGrid⟩
      · unfold provableDualFFTUniversalCostLowerReal
        exact le_trans hbkz (le_max_left _ _)
      · set fracHi : ℚ := ((j + 1 : ℕ) : ℚ) / 16
        set fracLo : ℚ := (j : ℚ) / 16
        set sHiSqHi : ℚ := fracHi * sSplitSqI.hi
        set logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
        set log2NLo : ℚ := (Interval.point 5).lo + fracLo * needExp
        have hmem : (log2NLo, logSHi) ∈ List.ofFn (fun (idx : Fin 16) =>
            (((Interval.point 5).lo + ((idx.val : ℚ) / 16) * needExp),
             (1 / 2 : ℚ) * (Interval.logRat ((((idx.val + 1 : ℕ) : ℚ) / 16) * sSplitSqI.hi) prec).hi)) :=
          List.mem_ofFn.mpr ⟨⟨j, hjLt⟩, rfl⟩
        have hpair := hGrid (log2NLo, logSHi) hmem
        have hsHiPosQ : (0 : ℚ) < sHiSqHi := mul_pos (by positivity) hsqHiPosQ
        have hlogS : Real.log s ≤ (logSHi : ℝ) := by
          have hs2Lt : s ^ 2 < (fracHi : ℝ) * sSplitSqR := by
            have h1 : 16 * s ^ 2 < ((j + 1 : ℕ) : ℝ) * sSplitSqR := (div_lt_iff₀ hsSplitPosR).mp hjGt
            have hfEq : (fracHi : ℝ) = ((j + 1 : ℕ) : ℝ) / 16 := by
              simp only [fracHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
            rw [hfEq]; linarith
          have hs2Le : s ^ 2 ≤ (sHiSqHi : ℝ) := by
            calc s ^ 2 ≤ (fracHi : ℝ) * sSplitSqR := hs2Lt.le
              _ ≤ (fracHi : ℝ) * (sSplitSqI.hi : ℝ) :=
                mul_le_mul_of_nonneg_left hdivC.2 (by exact_mod_cast (show (0 : ℚ) ≤ fracHi by positivity))
              _ = (sHiSqHi : ℝ) := by simp [sHiSqHi]
          have hlogPow : 2 * Real.log s ≤ Real.log (sHiSqHi : ℝ) := by
            have h1 := Real.log_le_log (sq_pos_of_pos hsPos) hs2Le
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          have hlogRatC := (logRat_contains sHiSqHi hsHiPosQ prec).2
          simp only [logSHi, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
          linarith
        have hmcmcLe := mcmcPrefixClosedLog2_le_real hmLo1 hmLoM hvolNn hvolLe hlogDC (by omega) hlogQC hlogS
        have hexpLo : (fracLo : ℝ) * (needExp : ℝ) ≤
            2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
          have h1 : (j : ℝ) * sSplitSqR ≤ 16 * s ^ 2 := (le_div_iff₀ hsSplitPosR).mp hjLe
          have hfEq : (fracLo : ℝ) = (j : ℝ) / 16 := by
            simp only [fracLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          have h2 : (fracLo : ℝ) * sSplitSqR ≤ s ^ 2 := by rw [hfEq]; linarith
          have h3 : (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) ≤ denR * s ^ 2 := by
            have := mul_le_mul_of_nonneg_left h2 hdenPosR.le
            dsimp only [sSplitSqR] at this
            have hcancel : denR * ((fracLo : ℝ) * ((needExp : ℝ) * Real.log 2 / denR)) =
                (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) := by
              rw [mul_left_comm, mul_div_cancel₀ _ hdenPosR.ne']
            linarith
          have h4 := mul_le_mul_of_nonneg_right hdenMono (sq_nonneg s)
          rw [le_div_iff₀ hln2Pos]; linarith
        have hpairR : (targetBits : ℝ) ≤ (log2NLo : ℝ) +
            ((DualProvable.mcmcPrefixClosedLog2 mLo volRatioLo logDLo logQ logSHi : ℚ) : ℝ) := by
          exact_mod_cast hpair
        have hlog2NLoEq : (log2NLo : ℝ) = 5 + (fracLo : ℝ) * (needExp : ℝ) := by
          simp only [log2NLo, Interval.point, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        unfold provableDualFFTUniversalCostLowerReal
        exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  have ⟨hmidOk, htailOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hmInMid : m ≤ 2 * p.n
  · have hmLeMidMax : m ≤ mMidMax := by
      dsimp only [mMidMax, mEff, DualProvable.provableDualMaxDim]
      cases hpm : p.m with
      | none => exact hmInMid
      | some mLim =>
        dsimp only [Option.map]
        exact le_min (hmCap mLim hpm) hmInMid
    rcases allBlocksInRange_eq_true hmidOk hmMin hmLeMidMax with ⟨mLo, mHi, _, hmLoM, hmMHi, _, hmCheck⟩
    have hvolLe : (((nDualMin : ℚ) / (mHi : ℚ) : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) := by
      have hmPosR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      simp only [Rat.cast_div, Rat.cast_natCast]
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmPosR (by exact_mod_cast hmMHi))
        (div_le_div_of_nonneg_right (by exact_mod_cast hnDualLe) hmPosR.le)
    exact hCheckAtSound mLo ((nDualMin : ℚ) / (mHi : ℚ)) (min maxBeta mHi)
      (by omega) hmLoM (by positivity) hvolLe (by omega) hmCheck
  · have hmTail : 2 * p.n + 1 ≤ m := by omega
    have hhasTailTrue : DualProvable.dualHasTail (DualProvable.provableDualMaxDim (rawParams.normalize prec))
        (rawParams.normalize prec).n = true := by
      unfold DualProvable.dualHasTail DualProvable.provableDualMaxDim
      cases hpm : (rawParams.normalize prec).m with
      | none => rfl
      | some mLim =>
        dsimp only [Option.map]
        have hle := hmCap mLim hpm
        have hpn : p.n = (rawParams.normalize prec).n := rfl
        exact decide_eq_true (by omega)
    rw [hhasTailTrue] at htailOk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htailOk
    have hvol0 : ((0 : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) := by
      rw [Rat.cast_zero]; positivity
    exact hCheckAtSound (2 * p.n + 1) 0 maxBeta (by omega) hmTail le_rfl hvol0 hbetaLeMax htailOk

/-! ### Li & Zheng (`ePrint 2026/1048`) Covariance-Based Dual Analysis &
    Agrawal–Bagchi–Kumar (`ePrint 2026/1550`) Kikuchi Sparse-Matrix LWE Theorems -/

/-- **Li–Zheng (`ePrint 2026/1048`, Theorem 1) Covariance Variance Inflation**:
Whenever `W ≥ 1` and the pairwise covariance factor `c_cov = exp(2 Δ² ℓ⁴ / β_sieve) - 1 ≥ 0`,
the covariance-corrected score variance is ALWAYS at least the naive independent variance `V_indep`! -/
theorem cov_dual_variance_ge_indep {V_indep W rho c_cov : ℝ}
    (hW : 1 ≤ W) (hcov : 0 ≤ c_cov) :
    V_indep ≤ V_indep + W * (W - 1) * rho ^ 2 * c_cov := by
  have hterm : 0 ≤ W * (W - 1) * rho ^ 2 * c_cov := by
    have hWnn : 0 ≤ W := by linarith
    have hWm1 : 0 ≤ W - 1 := by linarith
    have hr2 : 0 ≤ rho ^ 2 := sq_nonneg rho
    positivity
  linarith

/-- **Li–Zheng (`ePrint 2026/1048`, Theorem 1) Unconditional Dual SNR Ceiling**:
For any non-negative independent variance `V_indep ≥ 0`, sample count `W ≥ 2`, cosine bias `ρ > 0`,
and positive covariance factor `c_cov > 0`, the true score SNR `E² / V_cov` is unconditionally
bounded above by `1 / ((1 - 1 / W) * c_cov)` — proving that correlated dual vectors hit a hard
SNR ceiling regardless of how large `W` grows! -/
theorem cov_dual_snr_ceiling {V_indep W rho c_cov : ℝ}
    (hV : 0 ≤ V_indep) (hW : 2 ≤ W) (hrho : 0 < rho) (hcov : 0 < c_cov) :
    (W * rho) ^ 2 / (V_indep + W * (W - 1) * rho ^ 2 * c_cov) ≤
      1 / ((1 - 1 / W) * c_cov) := by
  have hWpos : 0 < W := by linarith
  have h1mPos : 0 < 1 - 1 / W := by
    have hinv : 1 / W ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hW
    linarith
  have hEq : W * (W - 1) * rho ^ 2 * c_cov = (W * rho) ^ 2 * ((1 - 1 / W) * c_cov) := by
    field_simp [hWpos.ne']
  have hnumPos : 0 < (W * rho) ^ 2 := by positivity
  have hdenLo : (W * rho) ^ 2 * ((1 - 1 / W) * c_cov) ≤ V_indep + W * (W - 1) * rho ^ 2 * c_cov := by
    rw [hEq]; linarith
  have hdenLoPos : 0 < (W * rho) ^ 2 * ((1 - 1 / W) * c_cov) := by positivity
  calc (W * rho) ^ 2 / (V_indep + W * (W - 1) * rho ^ 2 * c_cov)
      ≤ (W * rho) ^ 2 / ((W * rho) ^ 2 * ((1 - 1 / W) * c_cov)) :=
        div_le_div_of_nonneg_left (le_of_lt hnumPos) hdenLoPos hdenLo
    _ = 1 / ((1 - 1 / W) * c_cov) := by
        field_simp [hnumPos.ne', h1mPos.ne', hcov.ne']

/-- **Agrawal–Bagchi–Kumar (`ePrint 2026/1550`, Theorem 1.1) Kikuchi Sample–Time Tradeoff**:
Increasing the Kikuchi walk parameter `0 < ℓ₁ ≤ ℓ₂` monotonically decreases the sample factor
`(n / ℓ)^k` while monotonically increasing the runtime factor `(B n)^{ℓ/2 + k}` (for `B n ≥ 1`)! -/
theorem kikuchi_sparse_lwe_sample_time_tradeoff {n Bn l1 l2 : ℝ} {k : ℕ}
    (hn : 0 ≤ n) (hBn : 1 ≤ Bn) (hl1 : 0 < l1) (hle : l1 ≤ l2) :
    (n / l2) ^ k ≤ (n / l1) ^ k ∧
      Bn ^ (l1 / 2 + (k : ℝ)) ≤ Bn ^ (l2 / 2 + (k : ℝ)) := by
  refine ⟨?_, ?_⟩
  · exact pow_le_pow_left₀ (div_nonneg hn (by linarith)) (div_le_div_of_nonneg_left hn hl1 hle) k
  · exact Real.rpow_le_rpow_of_exponent_le hBn (by linarith)

/-! ### Qu–Tian–Wang–Xu (`ePrint 2026/2117`): Projected Provable Dual Attack Theorems -/

/-- **Qu–Tian–Wang–Xu Improved Banaszczyk Distinguishing Ratio (`ePrint 2026/2117`, §3 Remark 1)**:
For any `c > 1` and lattice dimension `n ≥ 1`, the ratio of classical Banaszczyk's upper bound
`(c · √e · e^{-c²/2})^n` to the improved `λ₁`-conditioned bound `2 · (e^{1 - c²})^{n/2}` equals
`c^n / 2` — giving an exact exponential sharpening whenever `c^n > 2`! -/
theorem qtwx26_improved_banaszczyk_ratio {c : ℝ} {n : ℕ} (hc : 1 < c) :
    (c * Real.sqrt (Real.exp 1) * Real.exp (-(c ^ 2) / 2)) ^ n /
      (2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2)) = c ^ n / 2 ∧
      (2 < c ^ n →
        2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) <
          (c * Real.sqrt (Real.exp 1) * Real.exp (-(c ^ 2) / 2)) ^ n) := by
  have hexpPos : 0 < Real.exp (1 - c ^ 2) := Real.exp_pos _
  have hdenPos : 0 < 2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) := by positivity
  have hbase : Real.sqrt (Real.exp 1) * Real.exp (-(c ^ 2) / 2) = Real.exp ((1 - c ^ 2) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul, ← Real.exp_add]
    congr 1; ring
  have hpow : (Real.exp ((1 - c ^ 2) / 2)) ^ n = (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) := by
    rw [← Real.exp_nat_mul, ← Real.exp_mul]
    congr 1; ring
  have hnum : (c * Real.sqrt (Real.exp 1) * Real.exp (-(c ^ 2) / 2)) ^ n =
      c ^ n * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) := by
    rw [mul_assoc, hbase, mul_pow, hpow]
  have hratio : (c * Real.sqrt (Real.exp 1) * Real.exp (-(c ^ 2) / 2)) ^ n /
      (2 * (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2)) = c ^ n / 2 := by
    rw [hnum]
    have hne : (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hexpPos _).ne'
    field_simp [hne]
  refine ⟨hratio, fun hgt => ?_⟩
  rw [hnum]
  have hrpPos : 0 < (Real.exp (1 - c ^ 2)) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hexpPos _
  nlinarith

/-- **Qu–Tian–Wang–Xu Projected Sublattice Fourier Phase Preservation (`ePrint 2026/2117`, Lemma 10)**:
When `t = t_V + t_perp` is decomposed orthogonally relative to `V = span(L_t)` (`t_perp ⬝ᵥ u = 0`
for every `u ∈ L_t`), the Fourier phase `t ⬝ᵥ u = t_V ⬝ᵥ u` is identically preserved, so sampling
`u ← D_{L_t, s}` on the lower-dimensional sublattice `L_t` computes exact Fourier expectations
for the projected primal lattice `π_V(L) = (L_t)^*`! -/
theorem qtwx26_projected_dual_inner_product {d : ℕ} (tV tPerp u : Fin d → ℝ)
    (horth : dotProduct tPerp u = 0) :
    dotProduct (tV + tPerp) u = dotProduct tV u := by
  rw [add_dotProduct, horth, add_zero]

/-! ### Wave 16: Li–Wang–Wang (`ePrint 2026/2186`) General-Dual-Lattice Provable FFT Dual -/

/-- **Li–Wang–Wang General-Dual-Lattice FFT Norm Contraction & Eq. (11) Separation Condition
(`ePrint 2026/2186`, §4.1–4.2, Eq. (11))**:
1. Splitting the dual secret into `(s₁, s₂)` with mod-`γ` (`γ ≥ 2`) FFT scaling strictly shrinks
   the combined lattice error squared norm `m σ_e² + n₁ (σ_s / γ)² + n₂ σ_s²` below the unscaled
   norm `m σ_e² + (n₁ + n₂) σ_s²` whenever `n₁ ≥ 1, σ_s > 0`;
2. Any Gaussian width `s > s_min(c) = √(M / (2π)) / ((c - 2) e_lat)` (`c > 2`, `e_lat > 0`, `M ≥ 1`)
   rigorously satisfies the geometric separation inequality `τ = √(M / (2π)) / s < (c - 2) e_lat`;
3. For EVERY `m ≥ 1` (including `m ≤ n`, where orthogonal-lattice provable duals fail!), the
   general dual lattice `L_q^⊥(B_dual)` of dimension `M = m + n₁ + n₂` strictly exceeds its
   modulus-volume rank `n₁ + n₂`. -/
theorem lww26_general_dual_fft_separation_and_dim {m n₁ n₂ γ : ℕ} {σe σs c elat s : ℝ}
    (hm : 1 ≤ m) (hn1 : 1 ≤ n₁) (hγ : 2 ≤ γ) (hσs : 0 < σs)
    (hc : 2 < c) (helat : 0 < elat)
    (hs : Real.sqrt (((m + n₁ + n₂ : ℕ) : ℝ) / (2 * Real.pi)) / ((c - 2) * elat) < s) :
    (m : ℝ) * σe ^ 2 + (n₁ : ℝ) * (σs / (γ : ℝ)) ^ 2 + (n₂ : ℝ) * σs ^ 2 <
      (m : ℝ) * σe ^ 2 + ((n₁ + n₂ : ℕ) : ℝ) * σs ^ 2 ∧
    Real.sqrt (((m + n₁ + n₂ : ℕ) : ℝ) / (2 * Real.pi)) / s < (c - 2) * elat ∧
    n₁ + n₂ < m + n₁ + n₂ := by
  have hγR : (2 : ℝ) ≤ (γ : ℝ) := by exact_mod_cast hγ
  have hn1Pos : (0 : ℝ) < (n₁ : ℝ) := by exact_mod_cast (show 0 < n₁ by omega)
  have hMpos : (0 : ℝ) < ((m + n₁ + n₂ : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n₁ + n₂ by omega)
  have hsqrtPos : 0 < Real.sqrt (((m + n₁ + n₂ : ℕ) : ℝ) / (2 * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos hMpos (by positivity))
  have hdenPos : 0 < (c - 2) * elat := mul_pos (by linarith) helat
  have hsPos : 0 < s := lt_trans (div_pos hsqrtPos hdenPos) hs
  refine ⟨?_, ?_, by omega⟩
  · have hdivLt : (σs / (γ : ℝ)) ^ 2 < σs ^ 2 := by
      rw [div_pow, div_lt_iff₀ (by positivity)]
      have hsq : (4 : ℝ) ≤ (γ : ℝ) ^ 2 := by nlinarith
      nlinarith [sq_pos_of_pos hσs]
    have hmul : (n₁ : ℝ) * (σs / (γ : ℝ)) ^ 2 < (n₁ : ℝ) * σs ^ 2 :=
      mul_lt_mul_of_pos_left hdivLt hn1Pos
    push_cast
    linarith
  · rw [div_lt_iff₀ hsPos]
    have h1 := (div_lt_iff₀ hdenPos).mp hs
    linarith

/-! ### Wave 17: Globally Unbounded General-Dual-Lattice Provable FFT Certificate Soundness
    (`Li–Wang–Wang 2026`, `ePrint 2026/2186`, Algorithm 1 & Theorem 2) -/

/-- Exact real lower-bound cost model for the General-Dual-Lattice Provable FFT Dual Attack
(`ePrint 2026/2186`, Theorem 2) with exact real GSA MCMC overhead `mcmcOverheadReal`:
takes the maximum over BKZ reduction in `m + n₂`, guessing+FFT `n₀ H_min + n₁ log₂ γ`,
and sample+MCMC cost `6 + 2 π (m σ_e² + n₂ σ_s²) s² / ln 2 + mcmcOverheadReal (m + n₂) n₂ q beta s`! -/
noncomputable def provableDualGenFFTCostLowerReal (model : RedCostModel)
    (m n q gamma beta n0 n1 : ℕ) (hMinBits sigE sigS s : ℝ) : ℝ :=
  max (log2CostReal model beta (m + (n - (n0 + n1))))
    (max ((n0 : ℝ) * hMinBits + (n1 : ℝ) * (Real.log (gamma : ℝ) / Real.log 2))
      (6 + 2 * Real.pi * ((m : ℝ) * sigE ^ 2 + ((n - (n0 + n1) : ℕ) : ℝ) * sigS ^ 2) * s ^ 2 / Real.log 2 +
        mcmcOverheadReal (m + (n - (n0 + n1))) (n - (n0 + n1)) q beta s))

/-- Exact specification of `DualProvable.findLastBelowTarget`:
- If it returns `none`, EVERY `b ∈ [bLo, bHi]` satisfies `targetBits ≤ (model.log2Cost b d prec).lo`.
- If it returns `some bMax`, then `bLo ≤ bMax ≤ bHi` and EVERY `b ∈ [bMax + 1, bHi]` satisfies
  `targetBits ≤ (model.log2Cost b d prec).lo`. -/
private theorem findLastBelowTarget_spec (model : RedCostModel) (targetBits : ℚ) (d bLo prec : ℕ) :
    ∀ bHi : ℕ,
      match DualProvable.findLastBelowTarget model targetBits d bLo bHi prec with
      | none => ∀ b, bLo ≤ b → b ≤ bHi → targetBits ≤ (model.log2Cost b d prec).lo
      | some bMax =>
          bLo ≤ bMax ∧ bMax ≤ bHi ∧
          ∀ b, bMax < b → b ≤ bHi → targetBits ≤ (model.log2Cost b d prec).lo := by
  intro bHi
  induction bHi with
  | zero =>
    unfold DualProvable.findLastBelowTarget
    by_cases hlt : 0 < bLo
    · rw [ite_eq_left hlt]; intro b h1 h2; omega
    · rw [ite_eq_right hlt]
      by_cases hge : targetBits ≤ (model.log2Cost 0 d prec).lo
      · rw [ite_eq_left hge]
        simp only [↓reduceIte]
        intro b h1 h2
        have hb0 : b = 0 := by omega
        rw [hb0]
        exact hge
      · rw [ite_eq_right hge]
        exact ⟨by omega, le_rfl, fun b h1 h2 => by omega⟩
  | succ k ih =>
    unfold DualProvable.findLastBelowTarget
    by_cases hlt : k + 1 < bLo
    · rw [ite_eq_left hlt]; intro b h1 h2; omega
    · rw [ite_eq_right hlt]
      by_cases hge : targetBits ≤ (model.log2Cost (k + 1) d prec).lo
      · rw [ite_eq_left hge]
        have hne : ¬ k + 1 = 0 := by omega
        rw [ite_eq_right hne]
        simp only [Nat.add_sub_cancel]
        cases hrec : DualProvable.findLastBelowTarget model targetBits d bLo k prec with
        | none =>
          rw [hrec] at ih
          intro b h1 h2
          by_cases hEq : b = k + 1
          · subst hEq; exact hge
          · exact ih b h1 (by omega)
        | some bMax =>
          rw [hrec] at ih
          refine ⟨ih.1, by omega, fun b h1 h2 => ?_⟩
          by_cases hEq : b = k + 1
          · subst hEq; exact hge
          · exact ih.2.2 b h1 (by omega)
      · rw [ite_eq_right hge]
        exact ⟨by omega, le_rfl, fun b h1 h2 => by omega⟩

/-- **Unconditional Soundness of `DualProvable.certifyProvableDualGenFFTLowerBound`
(`ePrint 2026/2186` Thm 2, zero `hMcmc` assumption!)**:
Using a `K = 16` partition of `[0, sSplit²]` + `[mLo, mHi]` / `[bLo, bHi]` block intervals +
`mcmcPrefixClosedLog2`, unconditionally certifies over EVERY `m ∈ [n, mMax]` (including native `m = n`!),
EVERY split `(n₀, n₁)` with `n₀ + n₁ < n`, EVERY `40 ≤ β ≤ min maxBeta (m + n₂)`, and EVERY
Gaussian width `0 < s : ℝ` that `targetBits ≤ provableDualGenFFTCostLowerReal ...` over `ℝ`! -/
theorem certifyProvableDualGenFFTLowerBound_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {maxBeta prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n ≤ m)
    (hmMax : m ≤ match (rawParams.normalize prec).m with
      | none => 2 * (rawParams.normalize prec).n
      | some mLim => min mLim (2 * (rawParams.normalize prec).n))
    (hsplit : n0 + n1 < (rawParams.normalize prec).n)
    (hbetaLo : 40 ≤ beta)
    (hbetaHi : beta ≤ min maxBeta (m + ((rawParams.normalize prec).n - (n0 + n1))))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTLowerBound
      rawParams model targetBits maxBeta hMinBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
  set p := rawParams.normalize prec
  set gamma : ℕ := if p.q % 2 == 1 then 2 else 3
  set mMin := p.n
  set mMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
  have hgammaGe2 : 2 ≤ gamma := by dsimp only [gamma]; split_ifs <;> omega
  unfold DualProvable.certifyProvableDualGenFFTLowerBound at hcert
  dsimp only at hcert
  by_cases hbad : (p.n < 8 || p.q < 4 || maxBeta < 40 || mMax < mMin || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true
  · change (if (p.n < 8 || p.q < 4 || maxBeta < 40 || mMax < mMin || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hbad] at hcert; exact absurd hcert (by decide)
  change (if (p.n < 8 || p.q < 4 || maxBeta < 40 || mMax < mMin || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have hn8 : 8 ≤ p.n := hbad.1.1.1.1.1
  have hq4 : 4 ≤ p.q := hbad.1.1.1.1.2
  have hslope : 0 < model.linearSlopeLower := hbad.2
  set log2GammaI := Interval.log2 (Interval.ofNat gamma) prec
  set minPerCoord : ℚ := min hMinBits log2GammaI.lo
  by_cases hminBad : minPerCoord ≤ 0
  · change (if minPerCoord ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hminBad] at hcert; exact absurd hcert (by decide)
  change (if minPerCoord ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hminBad] at hcert
  have hminPosQ : (0 : ℚ) < minPerCoord := not_le.mp hminBad
  set logQ := Interval.logRat (p.q : ℚ) prec
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogQC : logQ.Contains (Real.log (p.q : ℝ)) := logRat_contains (p.q : ℚ) hqPosQ prec
  set sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set sigmaSI := p.xs.stddevInterval p.n prec
  by_cases hsigBad : (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true
  · change (if (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hsigBad] at hcert; exact absurd hcert (by decide)
  change (if (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hsigBad] at hcert
  set varEI := Interval.mulRound sigmaEI sigmaEI prec
  set varSI := Interval.mulRound sigmaSI sigmaSI prec
  set needExp : ℚ := targetBits - (Interval.point 6).hi
  set nSplitMax : ℕ := min (p.n - 1) ((Interval.ratFloor (targetBits / minPerCoord)).toNat)
  set n2Min : ℕ := p.n - nSplitMax
  set nSplit : ℕ := n0 + n1
  have hgammaPosQ : (0 : ℚ) < (Interval.ofNat gamma).lo := by
    simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < gamma by omega)
  have hlog2GammaC : log2GammaI.Contains (Real.log (gamma : ℝ) / Real.log 2) :=
    (ofNat_contains gamma).log2 hgammaPosQ prec
  by_cases hbigSplit : nSplitMax < nSplit
  · have hfgQ : targetBits ≤ (nSplit : ℚ) * minPerCoord := by
      have hfloorLt : (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := by
        have hlt1 : min (p.n - 1) (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := hbigSplit
        omega
      have hfloorLe : targetBits / minPerCoord < ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) := by
        have hlt := Interval.lt_ratFloor_add_one (targetBits / minPerCoord)
        push_cast; exact hlt
      have hdivLe : targetBits / minPerCoord ≤ (nSplit : ℚ) := by
        have h1 : (Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) ≤ (nSplit : ℤ) := by omega
        have h2 : ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) ≤ (nSplit : ℚ) := by exact_mod_cast h1
        linarith
      exact (div_le_iff₀ hminPosQ).mp hdivLe
    have hminLeH : (minPerCoord : ℝ) ≤ (hMinBits : ℝ) := by
      exact_mod_cast min_le_left hMinBits log2GammaI.lo
    have hminLeG : (minPerCoord : ℝ) ≤ Real.log (gamma : ℝ) / Real.log 2 :=
      le_trans (by exact_mod_cast min_le_right hMinBits log2GammaI.lo) hlog2GammaC.1
    have hfgR : (targetBits : ℝ) ≤ ((n0 : ℝ) + (n1 : ℝ)) * (minPerCoord : ℝ) := by
      have h1 : (targetBits : ℝ) ≤ (nSplit : ℝ) * (minPerCoord : ℝ) := by exact_mod_cast hfgQ
      simpa only [nSplit, Nat.cast_add] using h1
    have hcomb : ((n0 : ℝ) + (n1 : ℝ)) * (minPerCoord : ℝ) ≤
        (n0 : ℝ) * (hMinBits : ℝ) + (n1 : ℝ) * (Real.log (gamma : ℝ) / Real.log 2) := by
      have h0 := mul_le_mul_of_nonneg_left hminLeH (Nat.cast_nonneg n0)
      have h1 := mul_le_mul_of_nonneg_left hminLeG (Nat.cast_nonneg n1)
      linarith
    unfold provableDualGenFFTCostLowerReal
    exact le_trans (le_trans hfgR hcomb) (le_max_of_le_right (le_max_left _ _))
  have hnSplitLe : nSplit ≤ nSplitMax := not_lt.mp hbigSplit
  have hn2Le : n2Min ≤ p.n - nSplit := by dsimp only [n2Min, nSplit]; omega
  rcases allBlocksInRange_eq_true hcert hmMin hmMax with ⟨mLo, mHi, hmMinLo, hmLoM, hmMHi, _hmHiMax, hmCheck⟩
  by_cases hneed : needExp ≤ 0
  · have htLe6 : (targetBits : ℝ) ≤ 6 := by
      have h1 : (needExp : ℝ) ≤ 0 := by exact_mod_cast hneed
      have h2 : (needExp : ℝ) = (targetBits : ℝ) - 6 := by
        simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
      linarith
    have htermNn : 0 ≤ 2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
        ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
      have := Real.pi_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
    have hmcmcNn := mcmcOverheadReal_nonneg (m + (p.n - nSplit)) (p.n - nSplit) p.q beta s
    unfold provableDualGenFFTCostLowerReal
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  rw [ite_eq_right hneed] at hmCheck
  have hneedPosR : (0 : ℝ) < (needExp : ℝ) := by exact_mod_cast (not_le.mp hneed)
  set mMinDim := mLo + n2Min
  set mMaxDim := mHi + n2Min
  have hmDimLe : mMinDim ≤ m + (p.n - nSplit) := by omega
  set bLim := min maxBeta (mHi + p.n)
  have hbetaLeBLim : beta ≤ bLim := by dsimp only [bLim]; omega
  rw [ite_eq_right (by omega : ¬ bLim < 40)] at hmCheck
  set elatSqI := Interval.add (Interval.scaleNonneg (mLo : ℚ) varEI) (Interval.scaleNonneg (n2Min : ℚ) varSI)
  set denomI := Interval.scaleNonneg 2 (Interval.mulRound Interval.pi elatSqI prec)
  by_cases hden : denomI.lo ≤ 0
  · rw [ite_eq_left hden] at hmCheck; simp at hmCheck
  rw [ite_eq_right hden] at hmCheck
  have hdenPosQ : (0 : ℚ) < denomI.lo := not_le.mp hden
  set sSplitSqI := Interval.divPos (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denomI prec
  by_cases hsq : sSplitSqI.lo ≤ 0
  · rw [ite_eq_left hsq] at hmCheck; simp at hmCheck
  rw [ite_eq_right hsq] at hmCheck
  have hsqPosQ : (0 : ℚ) < sSplitSqI.lo := not_le.mp hsq
  have hsigEC : sigmaEI.Contains (p.xe.stddevReal (p.m.getD p.n)) :=
    stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
  have hsigSC : sigmaSI.Contains (p.xs.stddevReal p.n) :=
    stddevInterval_contains p.xs p.n prec hvarS
  have hvarEC : varEI.Contains ((p.xe.stddevReal (p.m.getD p.n)) ^ 2) := by
    rw [sq]; exact hsigEC.mulRound hsigEC prec
  have hvarSC : varSI.Contains ((p.xs.stddevReal p.n) ^ 2) := by
    rw [sq]; exact hsigSC.mulRound hsigSC prec
  set elatSqMinR : ℝ := (mLo : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
    (n2Min : ℝ) * (p.xs.stddevReal p.n) ^ 2
  have helatMono : elatSqMinR ≤ (m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
      ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2 := by
    have hmR : (mLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLoM
    have hn2R : (n2Min : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) := by exact_mod_cast hn2Le
    have hmul1 := mul_le_mul_of_nonneg_right hmR (sq_nonneg (p.xe.stddevReal (p.m.getD p.n)))
    have hmul2 := mul_le_mul_of_nonneg_right hn2R (sq_nonneg (p.xs.stddevReal p.n))
    dsimp only [elatSqMinR]; linarith
  have helatSqC : elatSqI.Contains elatSqMinR := by
    have h1 := hvarEC.scaleNonneg (Nat.cast_nonneg mLo)
    have h2 := hvarSC.scaleNonneg (Nat.cast_nonneg n2Min)
    simpa only [elatSqMinR, Rat.cast_natCast] using h1.add h2
  have hdenC : denomI.Contains (2 * Real.pi * elatSqMinR) := by
    have h1 := (pi_contains.mulRound helatSqC prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    simpa only [Rat.cast_ofNat, mul_assoc] using h1
  have hdenPosR : 0 < 2 * Real.pi * elatSqMinR :=
    lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set sSplitSqR : ℝ := (needExp : ℝ) * Real.log 2 / (2 * Real.pi * elatSqMinR)
  have hdivC : sSplitSqI.Contains sSplitSqR :=
    ((point_contains needExp).mulRound ln2_contains prec).divPos hdenC hdenPosQ prec
  have hsSplitPosR : 0 < sSplitSqR := div_pos (mul_pos hneedPosR hln2Pos) hdenPosR
  have hsqHiPosQ : (0 : ℚ) < sSplitSqI.hi := by
    have hle : (sSplitSqI.lo : ℝ) ≤ (sSplitSqI.hi : ℝ) := le_trans hdivC.1 hdivC.2
    exact lt_of_lt_of_le hsqPosQ (by exact_mod_cast hle)
  have hneedEq : (needExp : ℝ) = (targetBits : ℝ) - 6 := by
    simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
  by_cases hsGe : sSplitSqR ≤ s ^ 2
  · have hmul : (needExp : ℝ) * Real.log 2 ≤ 2 * Real.pi * elatSqMinR * s ^ 2 := by
      have := (div_le_iff₀ hdenPosR).mp hsGe; linarith
    have hexpGe : (needExp : ℝ) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 :=
      (le_div_iff₀ hln2Pos).mpr hmul
    have hexpMono : 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 ≤
        2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
          ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ hln2Pos.le
      have := Real.pi_pos
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helatMono (by positivity)) (sq_nonneg s)
    have hmcmcNn := mcmcOverheadReal_nonneg (m + (p.n - nSplit)) (p.n - nSplit) p.q beta s
    unfold provableDualGenFFTCostLowerReal
    exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  · have hsLt : s ^ 2 < sSplitSqR := not_le.mp hsGe
    set ratio : ℝ := 16 * s ^ 2 / sSplitSqR
    have hratioNn : 0 ≤ ratio := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hsSplitPosR.le
    have hratioLt : ratio < 16 := by dsimp only [ratio]; rw [div_lt_iff₀ hsSplitPosR]; linarith
    set j : ℕ := Nat.floor ratio
    have hjLt : j < 16 := (Nat.floor_lt hratioNn).mpr hratioLt
    have hjLe : (j : ℝ) ≤ ratio := Nat.floor_le hratioNn
    have hjGt : ratio < ((j + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ratio
    rcases checkDualMcmcBetaRange_sound hslope hbetaLo hbetaLeBLim hmDimLe hmCheck with hbkz | ⟨b0, b1, hbVal, hb0, hb1, hGrid⟩
    · unfold provableDualGenFFTCostLowerReal
      exact le_trans hbkz (le_max_left _ _)
    · set fracHi : ℚ := ((j + 1 : ℕ) : ℚ) / 16
      set fracLo : ℚ := (j : ℚ) / 16
      set sHiSqHi : ℚ := fracHi * sSplitSqI.hi
      set logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
      set log2NLo : ℚ := (Interval.point 6).lo + fracLo * needExp
      have hmem : (log2NLo, logSHi) ∈ List.ofFn (fun (idx : Fin 16) =>
          (((Interval.point 6).lo + ((idx.val : ℚ) / 16) * needExp),
           (1 / 2 : ℚ) * (Interval.logRat ((((idx.val + 1 : ℕ) : ℚ) / 16) * sSplitSqI.hi) prec).hi)) :=
        List.mem_ofFn.mpr ⟨⟨j, hjLt⟩, rfl⟩
      have hpair := hGrid (log2NLo, logSHi) hmem
      have hsHiPosQ : (0 : ℚ) < sHiSqHi := mul_pos (by positivity) hsqHiPosQ
      have hlogS : Real.log s ≤ (logSHi : ℝ) := by
        have hs2Lt : s ^ 2 < (fracHi : ℝ) * sSplitSqR := by
          have h1 : 16 * s ^ 2 < ((j + 1 : ℕ) : ℝ) * sSplitSqR := (div_lt_iff₀ hsSplitPosR).mp hjGt
          have hfEq : (fracHi : ℝ) = ((j + 1 : ℕ) : ℝ) / 16 := by
            simp only [fracHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          rw [hfEq]; linarith
        have hs2Le : s ^ 2 ≤ (sHiSqHi : ℝ) := by
          calc s ^ 2 ≤ (fracHi : ℝ) * sSplitSqR := hs2Lt.le
            _ ≤ (fracHi : ℝ) * (sSplitSqI.hi : ℝ) :=
              mul_le_mul_of_nonneg_left hdivC.2 (by exact_mod_cast (show (0 : ℚ) ≤ fracHi by positivity))
            _ = (sHiSqHi : ℝ) := by simp [sHiSqHi]
        have hlogPow : 2 * Real.log s ≤ Real.log (sHiSqHi : ℝ) := by
          have h1 := Real.log_le_log (sq_pos_of_pos hsPos) hs2Le
          rwa [Real.log_pow, Nat.cast_ofNat] at h1
        have hlogRatC := (logRat_contains sHiSqHi hsHiPosQ prec).2
        simp only [logSHi, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
        linarith
      -- Volume ratio monotonicity: `n2Min / (mHi + n2Min) ≤ n2Min / (m + n2Min) ≤ n2 / (m + n2)`!
      have hvolLe : (((n2Min : ℚ) / (mMaxDim : ℚ) : ℚ) : ℝ) ≤
          ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) := by
        set n2 := p.n - nSplit
        have hpos1 : (0 : ℝ) < ((m + n2Min : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n2Min by omega)
        have hpos2 : (0 : ℝ) < ((m + n2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n2 by omega)
        simp only [Rat.cast_div, Rat.cast_natCast]
        have hstep1 : (n2Min : ℝ) / (mMaxDim : ℝ) ≤ (n2Min : ℝ) / ((m + n2Min : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n2Min) hpos1 (by exact_mod_cast (show m + n2Min ≤ mMaxDim by omega))
        have hstep2 : (n2Min : ℝ) / ((m + n2Min : ℕ) : ℝ) ≤ (n2 : ℝ) / ((m + n2 : ℕ) : ℝ) := by
          rw [div_le_div_iff₀ hpos1 hpos2]
          have hn2R : (n2Min : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn2Le
          have hmNn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          push_cast
          nlinarith
        exact le_trans hstep1 hstep2
      have hlogDC := (logDeltaBlockInterval_contains hbVal hb0 hb1 (by omega : 8 ≤ prec)).1
      have hmcmcLe := mcmcPrefixClosedLog2_le_real (by omega : 1 ≤ mMinDim) hmDimLe
        (by positivity) hvolLe hlogDC (by omega) hlogQC hlogS
      have hexpLo : (fracLo : ℝ) * (needExp : ℝ) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 := by
        have h1 : (j : ℝ) * sSplitSqR ≤ 16 * s ^ 2 := (le_div_iff₀ hsSplitPosR).mp hjLe
        have hfEq : (fracLo : ℝ) = (j : ℝ) / 16 := by
          simp only [fracLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        have h2 : (fracLo : ℝ) * sSplitSqR ≤ s ^ 2 := by rw [hfEq]; linarith
        have h3 : (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 := by
          have := mul_le_mul_of_nonneg_left h2 hdenPosR.le
          dsimp only [sSplitSqR] at this
          have hcancel : 2 * Real.pi * elatSqMinR * ((fracLo : ℝ) * ((needExp : ℝ) * Real.log 2 / (2 * Real.pi * elatSqMinR))) =
              (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) := by
            rw [mul_left_comm, mul_div_cancel₀ _ hdenPosR.ne']
          linarith
        rw [le_div_iff₀ hln2Pos]; linarith
      have hexpMono : 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 ≤
          2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
            ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hln2Pos.le
        have := Real.pi_pos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helatMono (by positivity)) (sq_nonneg s)
      have hpairR : (targetBits : ℝ) ≤ (log2NLo : ℝ) +
          ((DualProvable.mcmcPrefixClosedLog2 mMinDim ((n2Min : ℚ) / (mMaxDim : ℚ))
            (logDeltaBlockInterval b0 b1 prec).lo logQ logSHi : ℚ) : ℝ) := by
        exact_mod_cast hpair
      have hlog2NLoEq : (log2NLo : ℝ) = 6 + (fracLo : ℝ) * (needExp : ℝ) := by
        simp only [log2NLo, Interval.point, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      unfold provableDualGenFFTCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))

/-- **Unconditional Globally Unbounded Soundness of
`DualProvable.certifyProvableDualGenFFTLowerBoundUnbounded`
(`∀ β ≥ 40`, `ePrint 2026/2186` Theorem 2, zero `hMcmc` assumption!)**: -/
theorem certifyProvableDualGenFFTLowerBoundUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n ≤ m)
    (hmMax : m ≤ match (rawParams.normalize prec).m with
      | none => 2 * (rawParams.normalize prec).n
      | some mLim => min mLim (2 * (rawParams.normalize prec).n))
    (hsplit : n0 + n1 < (rawParams.normalize prec).n)
    (hbetaLo : 40 ≤ beta)
    (hbetaM : beta ≤ m + ((rawParams.normalize prec).n - (n0 + n1)))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTLowerBoundUnbounded
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
  unfold DualProvable.certifyProvableDualGenFFTLowerBoundUnbounded at hcert
  by_cases hsl : model.linearSlopeLower ≤ 0
  · rw [ite_eq_left hsl] at hcert; simp at hcert
  rw [ite_eq_right hsl] at hcert
  have hslope : 0 < model.linearSlopeLower := not_le.mp hsl
  dsimp only at hcert
  by_cases hgeCut : model.betaCutoff targetBits ≤ beta
  · have hbkz : (targetBits : ℝ) ≤ log2CostReal model beta (m + ((rawParams.normalize prec).n - (n0 + n1))) :=
      log2CostReal_ge_of_ge_betaCutoff hslope hgeCut _
    unfold provableDualGenFFTCostLowerReal
    exact le_trans hbkz (le_max_left _ _)
  · have hltCut : beta < model.betaCutoff targetBits := not_le.mp hgeCut
    rw [ite_eq_right (by omega : ¬ model.betaCutoff targetBits ≤ 40)] at hcert
    exact certifyProvableDualGenFFTLowerBound_sound hprec hmMin hmMax hsplit hbetaLo
      (le_min (by omega) hbetaM) hvarE hvarS hsPos hcert

/-- **Truly Unbounded (`∀ β ≥ 2` and Unbounded `m ≥ n`) Soundness of
`DualProvable.certifyProvableDualGenFFTLowerBoundTrulyUnbounded`
(`ePrint 2026/2186` Theorem 2, zero `40 ≤ β` floor, zero `m ≤ 2n` cap, zero `hMcmc` assumption!)**: -/
theorem certifyProvableDualGenFFTLowerBoundTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim → m ≤ mLim)
    (hsplit : n0 + n1 < (rawParams.normalize prec).n)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m + ((rawParams.normalize prec).n - (n0 + n1)))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTLowerBoundTrulyUnbounded
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
  set p := rawParams.normalize prec
  set gamma : ℕ := if p.q % 2 == 1 then 2 else 3
  set mMin := p.n
  set mMidMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
  set hasTail : Bool := match p.m with | none => true | some mLim => decide (2 * p.n + 1 ≤ mLim)
  have hgammaGe2 : 2 ≤ gamma := by dsimp only [gamma]; split_ifs <;> omega
  unfold DualProvable.certifyProvableDualGenFFTLowerBoundTrulyUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4 || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true
  · change (if (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4 || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hbad] at hcert; exact absurd hcert (by decide)
  change (if (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4 || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have hn8 : 8 ≤ p.n := hbad.1.1.1.1
  have hq4 : 4 ≤ p.q := hbad.1.1.2
  have hslope : 0 < model.linearSlopeLower := hbad.2
  set log2GammaI := Interval.log2 (Interval.ofNat gamma) prec
  set minPerCoord : ℚ := min hMinBits log2GammaI.lo
  by_cases hminBad : minPerCoord ≤ 0
  · change (if minPerCoord ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hminBad] at hcert; exact absurd hcert (by decide)
  change (if minPerCoord ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hminBad] at hcert
  have hminPosQ : (0 : ℚ) < minPerCoord := not_le.mp hminBad
  set logQ := Interval.logRat (p.q : ℚ) prec
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogQC : logQ.Contains (Real.log (p.q : ℝ)) := logRat_contains (p.q : ℚ) hqPosQ prec
  set sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set sigmaSI := p.xs.stddevInterval p.n prec
  by_cases hsigBad : (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true
  · change (if (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hsigBad] at hcert; exact absurd hcert (by decide)
  change (if (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hsigBad] at hcert
  set varEI := Interval.mulRound sigmaEI sigmaEI prec
  set varSI := Interval.mulRound sigmaSI sigmaSI prec
  set needExp : ℚ := targetBits - (Interval.point 6).hi
  set nSplitMax : ℕ := min (p.n - 1) ((Interval.ratFloor (targetBits / minPerCoord)).toNat)
  set n2Min : ℕ := p.n - nSplitMax
  set nSplit : ℕ := n0 + n1
  by_cases hgeCut : model.betaCutoff targetBits ≤ beta
  · have hbkz : (targetBits : ℝ) ≤ log2CostReal model beta (m + (p.n - nSplit)) :=
      log2CostReal_ge_of_ge_betaCutoff hslope hgeCut _
    unfold provableDualGenFFTCostLowerReal
    exact le_trans hbkz (le_max_left _ _)
  have hltCut : beta < model.betaCutoff targetBits := not_le.mp hgeCut
  set bCut := model.betaCutoff targetBits
  rw [ite_eq_right (by omega : ¬ bCut ≤ 2)] at hcert
  set maxBeta := bCut - 1
  have hbetaLeMax : beta ≤ maxBeta := by omega
  have hgammaPosQ : (0 : ℚ) < (Interval.ofNat gamma).lo := by
    simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < gamma by omega)
  have hlog2GammaC : log2GammaI.Contains (Real.log (gamma : ℝ) / Real.log 2) :=
    (ofNat_contains gamma).log2 hgammaPosQ prec
  by_cases hbigSplit : nSplitMax < nSplit
  · have hfgQ : targetBits ≤ (nSplit : ℚ) * minPerCoord := by
      have hfloorLt : (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := by
        have hlt1 : min (p.n - 1) (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := hbigSplit
        omega
      have hfloorLe : targetBits / minPerCoord < ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) := by
        have hlt := Interval.lt_ratFloor_add_one (targetBits / minPerCoord)
        push_cast; exact hlt
      have hdivLe : targetBits / minPerCoord ≤ (nSplit : ℚ) := by
        have h1 : (Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) ≤ (nSplit : ℤ) := by omega
        have h2 : ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) ≤ (nSplit : ℚ) := by exact_mod_cast h1
        linarith
      exact (div_le_iff₀ hminPosQ).mp hdivLe
    have hminLeH : (minPerCoord : ℝ) ≤ (hMinBits : ℝ) := by
      exact_mod_cast min_le_left hMinBits log2GammaI.lo
    have hminLeG : (minPerCoord : ℝ) ≤ Real.log (gamma : ℝ) / Real.log 2 :=
      le_trans (by exact_mod_cast min_le_right hMinBits log2GammaI.lo) hlog2GammaC.1
    have hfgR : (targetBits : ℝ) ≤ ((n0 : ℝ) + (n1 : ℝ)) * (minPerCoord : ℝ) := by
      have h1 : (targetBits : ℝ) ≤ (nSplit : ℝ) * (minPerCoord : ℝ) := by exact_mod_cast hfgQ
      simpa only [nSplit, Nat.cast_add] using h1
    have hcomb : ((n0 : ℝ) + (n1 : ℝ)) * (minPerCoord : ℝ) ≤
        (n0 : ℝ) * (hMinBits : ℝ) + (n1 : ℝ) * (Real.log (gamma : ℝ) / Real.log 2) := by
      have h0 := mul_le_mul_of_nonneg_left hminLeH (Nat.cast_nonneg n0)
      have h1 := mul_le_mul_of_nonneg_left hminLeG (Nat.cast_nonneg n1)
      linarith
    unfold provableDualGenFFTCostLowerReal
    exact le_trans (le_trans hfgR hcomb) (le_max_of_le_right (le_max_left _ _))
  have hnSplitLe : nSplit ≤ nSplitMax := not_lt.mp hbigSplit
  have hn2Le : n2Min ≤ p.n - nSplit := by dsimp only [n2Min, nSplit]; omega
  have hCheckAtSound : ∀ (mLo : ℕ) (volRatioLo : ℚ) (bLim : ℕ),
      1 ≤ mLo + n2Min → mLo ≤ m → (0 : ℚ) ≤ volRatioLo →
      (volRatioLo : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) →
      beta ≤ bLim →
      (if needExp ≤ 0 then true
       else if bLim < 2 then true
       else
         let mMinDim := mLo + n2Min
         let elatSq := Interval.add (Interval.scaleNonneg (mLo : ℚ) varEI) (Interval.scaleNonneg (n2Min : ℚ) varSI)
         let denom := Interval.scaleNonneg 2 (Interval.mulRound Interval.pi elatSq prec)
         if denom.lo ≤ 0 then false
         else
           let sSplitSq := Interval.divPos
             (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denom prec
           if sSplitSq.lo ≤ 0 then false
           else
             let grid : List (ℚ × ℚ) :=
               List.ofFn fun (j : Fin 16) =>
                 let fracHi : ℚ := ((j.val + 1 : ℕ) : ℚ) / 16
                 let fracLo : ℚ := (j.val : ℚ) / 16
                 let sHiSqHi : ℚ := fracHi * sSplitSq.hi
                 let logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
                 let log2NLo : ℚ := (Interval.point 6).lo + fracLo * needExp
                 (log2NLo, logSHi)
             DualProvable.checkDualMcmcBetaRangeFrom2 model targetBits mMinDim volRatioLo logQ grid bLim prec) = true →
      (targetBits : ℝ) ≤ provableDualGenFFTCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
    intro mLo volRatioLo bLim hmDim1 hmLoM hvolNn hvolLe hbetaLeBLim hmCheck
    by_cases hneed : needExp ≤ 0
    · have htLe6 : (targetBits : ℝ) ≤ 6 := by
        have h1 : (needExp : ℝ) ≤ 0 := by exact_mod_cast hneed
        have h2 : (needExp : ℝ) = (targetBits : ℝ) - 6 := by
          simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
        linarith
      have htermNn : 0 ≤ 2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
          ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
        have := Real.pi_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hmcmcNn := mcmcOverheadReal_nonneg (m + (p.n - nSplit)) (p.n - nSplit) p.q beta s
      unfold provableDualGenFFTCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    rw [ite_eq_right hneed] at hmCheck
    have hneedPosR : (0 : ℝ) < (needExp : ℝ) := by exact_mod_cast (not_le.mp hneed)
    rw [ite_eq_right (by omega : ¬ bLim < 2)] at hmCheck
    dsimp only at hmCheck
    set mMinDim := mLo + n2Min
    have hmDimLe : mMinDim ≤ m + (p.n - nSplit) := by omega
    set elatSqI := Interval.add (Interval.scaleNonneg (mLo : ℚ) varEI) (Interval.scaleNonneg (n2Min : ℚ) varSI)
    set denomI := Interval.scaleNonneg 2 (Interval.mulRound Interval.pi elatSqI prec)
    by_cases hden : denomI.lo ≤ 0
    · rw [ite_eq_left hden] at hmCheck; simp at hmCheck
    rw [ite_eq_right hden] at hmCheck
    have hdenPosQ : (0 : ℚ) < denomI.lo := not_le.mp hden
    set sSplitSqI := Interval.divPos (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denomI prec
    by_cases hsq : sSplitSqI.lo ≤ 0
    · rw [ite_eq_left hsq] at hmCheck; simp at hmCheck
    rw [ite_eq_right hsq] at hmCheck
    have hsqPosQ : (0 : ℚ) < sSplitSqI.lo := not_le.mp hsq
    have hsigEC : sigmaEI.Contains (p.xe.stddevReal (p.m.getD p.n)) :=
      stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
    have hsigSC : sigmaSI.Contains (p.xs.stddevReal p.n) :=
      stddevInterval_contains p.xs p.n prec hvarS
    have hvarEC : varEI.Contains ((p.xe.stddevReal (p.m.getD p.n)) ^ 2) := by
      rw [sq]; exact hsigEC.mulRound hsigEC prec
    have hvarSC : varSI.Contains ((p.xs.stddevReal p.n) ^ 2) := by
      rw [sq]; exact hsigSC.mulRound hsigSC prec
    set elatSqMinR : ℝ := (mLo : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
      (n2Min : ℝ) * (p.xs.stddevReal p.n) ^ 2
    have helatMono : elatSqMinR ≤ (m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
        ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2 := by
      have hmR : (mLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLoM
      have hn2R : (n2Min : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) := by exact_mod_cast hn2Le
      have hmul1 := mul_le_mul_of_nonneg_right hmR (sq_nonneg (p.xe.stddevReal (p.m.getD p.n)))
      have hmul2 := mul_le_mul_of_nonneg_right hn2R (sq_nonneg (p.xs.stddevReal p.n))
      dsimp only [elatSqMinR]; linarith
    have helatSqC : elatSqI.Contains elatSqMinR := by
      have h1 := hvarEC.scaleNonneg (Nat.cast_nonneg mLo)
      have h2 := hvarSC.scaleNonneg (Nat.cast_nonneg n2Min)
      simpa only [elatSqMinR, Rat.cast_natCast] using h1.add h2
    have hdenC : denomI.Contains (2 * Real.pi * elatSqMinR) := by
      have h1 := (pi_contains.mulRound helatSqC prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      simpa only [Rat.cast_ofNat, mul_assoc] using h1
    have hdenPosR : 0 < 2 * Real.pi * elatSqMinR :=
      lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set sSplitSqR : ℝ := (needExp : ℝ) * Real.log 2 / (2 * Real.pi * elatSqMinR)
    have hdivC : sSplitSqI.Contains sSplitSqR :=
      ((point_contains needExp).mulRound ln2_contains prec).divPos hdenC hdenPosQ prec
    have hsSplitPosR : 0 < sSplitSqR := div_pos (mul_pos hneedPosR hln2Pos) hdenPosR
    have hsqHiPosQ : (0 : ℚ) < sSplitSqI.hi := by
      have hle : (sSplitSqI.lo : ℝ) ≤ (sSplitSqI.hi : ℝ) := le_trans hdivC.1 hdivC.2
      exact lt_of_lt_of_le hsqPosQ (by exact_mod_cast hle)
    have hneedEq : (needExp : ℝ) = (targetBits : ℝ) - 6 := by
      simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
    by_cases hsGe : sSplitSqR ≤ s ^ 2
    · have hmul : (needExp : ℝ) * Real.log 2 ≤ 2 * Real.pi * elatSqMinR * s ^ 2 := by
        have := (div_le_iff₀ hdenPosR).mp hsGe; linarith
      have hexpGe : (needExp : ℝ) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 :=
        (le_div_iff₀ hln2Pos).mpr hmul
      have hexpMono : 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 ≤
          2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
            ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hln2Pos.le
        have := Real.pi_pos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helatMono (by positivity)) (sq_nonneg s)
      have hmcmcNn := mcmcOverheadReal_nonneg (m + (p.n - nSplit)) (p.n - nSplit) p.q beta s
      unfold provableDualGenFFTCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    · have hsLt : s ^ 2 < sSplitSqR := not_le.mp hsGe
      set ratio : ℝ := 16 * s ^ 2 / sSplitSqR
      have hratioNn : 0 ≤ ratio := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hsSplitPosR.le
      have hratioLt : ratio < 16 := by dsimp only [ratio]; rw [div_lt_iff₀ hsSplitPosR]; linarith
      set j : ℕ := Nat.floor ratio
      have hjLt : j < 16 := (Nat.floor_lt hratioNn).mpr hratioLt
      have hjLe : (j : ℝ) ≤ ratio := Nat.floor_le hratioNn
      have hjGt : ratio < ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ratio
      rcases checkDualMcmcBetaRangeFrom2_sound (by omega) hslope hbetaLo hbetaLeBLim hmDimLe hmCheck with hbkz | ⟨logDLo, hlogDC, hGrid⟩
      · unfold provableDualGenFFTCostLowerReal
        exact le_trans hbkz (le_max_left _ _)
      · set fracHi : ℚ := ((j + 1 : ℕ) : ℚ) / 16
        set fracLo : ℚ := (j : ℚ) / 16
        set sHiSqHi : ℚ := fracHi * sSplitSqI.hi
        set logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
        set log2NLo : ℚ := (Interval.point 6).lo + fracLo * needExp
        have hmem : (log2NLo, logSHi) ∈ List.ofFn (fun (idx : Fin 16) =>
            (((Interval.point 6).lo + ((idx.val : ℚ) / 16) * needExp),
             (1 / 2 : ℚ) * (Interval.logRat ((((idx.val + 1 : ℕ) : ℚ) / 16) * sSplitSqI.hi) prec).hi)) :=
          List.mem_ofFn.mpr ⟨⟨j, hjLt⟩, rfl⟩
        have hpair := hGrid (log2NLo, logSHi) hmem
        have hsHiPosQ : (0 : ℚ) < sHiSqHi := mul_pos (by positivity) hsqHiPosQ
        have hlogS : Real.log s ≤ (logSHi : ℝ) := by
          have hs2Lt : s ^ 2 < (fracHi : ℝ) * sSplitSqR := by
            have h1 : 16 * s ^ 2 < ((j + 1 : ℕ) : ℝ) * sSplitSqR := (div_lt_iff₀ hsSplitPosR).mp hjGt
            have hfEq : (fracHi : ℝ) = ((j + 1 : ℕ) : ℝ) / 16 := by
              simp only [fracHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
            rw [hfEq]; linarith
          have hs2Le : s ^ 2 ≤ (sHiSqHi : ℝ) := by
            calc s ^ 2 ≤ (fracHi : ℝ) * sSplitSqR := hs2Lt.le
              _ ≤ (fracHi : ℝ) * (sSplitSqI.hi : ℝ) :=
                mul_le_mul_of_nonneg_left hdivC.2 (by exact_mod_cast (show (0 : ℚ) ≤ fracHi by positivity))
              _ = (sHiSqHi : ℝ) := by simp [sHiSqHi]
          have hlogPow : 2 * Real.log s ≤ Real.log (sHiSqHi : ℝ) := by
            have h1 := Real.log_le_log (sq_pos_of_pos hsPos) hs2Le
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          have hlogRatC := (logRat_contains sHiSqHi hsHiPosQ prec).2
          simp only [logSHi, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
          linarith
        have hmcmcLe := mcmcPrefixClosedLog2_le_real hmDim1 hmDimLe hvolNn hvolLe hlogDC (by omega) hlogQC hlogS
        have hexpLo : (fracLo : ℝ) * (needExp : ℝ) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 := by
          have h1 : (j : ℝ) * sSplitSqR ≤ 16 * s ^ 2 := (le_div_iff₀ hsSplitPosR).mp hjLe
          have hfEq : (fracLo : ℝ) = (j : ℝ) / 16 := by
            simp only [fracLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          have h2 : (fracLo : ℝ) * sSplitSqR ≤ s ^ 2 := by rw [hfEq]; linarith
          have h3 : (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 := by
            have := mul_le_mul_of_nonneg_left h2 hdenPosR.le
            dsimp only [sSplitSqR] at this
            have hcancel : 2 * Real.pi * elatSqMinR * ((fracLo : ℝ) * ((needExp : ℝ) * Real.log 2 / (2 * Real.pi * elatSqMinR))) =
                (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) := by
              rw [mul_left_comm, mul_div_cancel₀ _ hdenPosR.ne']
            linarith
          rw [le_div_iff₀ hln2Pos]; linarith
        have hexpMono : 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 ≤
            2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
              ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ hln2Pos.le
          have := Real.pi_pos
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helatMono (by positivity)) (sq_nonneg s)
        have hpairR : (targetBits : ℝ) ≤ (log2NLo : ℝ) +
            ((DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo logDLo logQ logSHi : ℚ) : ℝ) := by
          exact_mod_cast hpair
        have hlog2NLoEq : (log2NLo : ℝ) = 6 + (fracLo : ℝ) * (needExp : ℝ) := by
          simp only [log2NLo, Interval.point, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        unfold provableDualGenFFTCostLowerReal
        exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  have ⟨hmidOk, htailOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hmInMid : m ≤ 2 * p.n
  · have hmLeMidMax : m ≤ mMidMax := by
      dsimp only [mMidMax]
      cases hpm : p.m with
      | none => exact hmInMid
      | some mLim => exact le_min (hmCap mLim hpm) hmInMid
    rcases allBlocksInRange_eq_true hmidOk hmMin hmLeMidMax with ⟨mLo, mHi, hmMinLo, hmLoM, hmMHi, _, hmCheck⟩
    have hvolLe : (((n2Min : ℚ) / ((mHi + n2Min : ℕ) : ℚ) : ℚ) : ℝ) ≤
        ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) := by
      set n2 := p.n - nSplit
      have hpos1 : (0 : ℝ) < ((m + n2Min : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n2Min by omega)
      have hpos2 : (0 : ℝ) < ((m + n2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n2 by omega)
      simp only [Rat.cast_div, Rat.cast_natCast]
      have hstep1 : (n2Min : ℝ) / ((mHi + n2Min : ℕ) : ℝ) ≤ (n2Min : ℝ) / ((m + n2Min : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n2Min) hpos1 (by exact_mod_cast (show m + n2Min ≤ mHi + n2Min by omega))
      have hstep2 : (n2Min : ℝ) / ((m + n2Min : ℕ) : ℝ) ≤ (n2 : ℝ) / ((m + n2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpos1 hpos2]
        have hn2R : (n2Min : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn2Le
        have hmNn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast; nlinarith
      exact le_trans hstep1 hstep2
    exact hCheckAtSound mLo ((n2Min : ℚ) / ((mHi + n2Min : ℕ) : ℚ)) (min maxBeta (mHi + p.n))
      (by omega) hmLoM (by positivity) hvolLe (by omega) hmCheck
  · have hmTail : 2 * p.n + 1 ≤ m := by omega
    have hhasTailTrue : DualProvable.dualHasTail (rawParams.normalize prec).m (rawParams.normalize prec).n = true := by
      unfold DualProvable.dualHasTail
      cases hpm : (rawParams.normalize prec).m with
      | none => rfl
      | some mLim =>
        have hle := hmCap mLim hpm
        have hpn : p.n = (rawParams.normalize prec).n := rfl
        exact decide_eq_true (by omega)
    rw [hhasTailTrue] at htailOk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htailOk
    have hvol0 : ((0 : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) := by
      rw [Rat.cast_zero]; positivity
    exact hCheckAtSound (2 * p.n + 1) 0 maxBeta (by omega) hmTail le_rfl hvol0 hbetaLeMax htailOk

/-- Monotonicity of `provableDualGenFFTCostLowerReal` in the per-coordinate guessing min-entropy
lower bound (for direct composition with `jointMinEntropyBits_le_jointMinEntropyReal`). -/
theorem provableDualGenFFTCostLowerReal_mono_entropy
    {model : RedCostModel} {m n q gamma beta n0 n1 : ℕ}
    {h1 h2 sigE sigS s : ℝ} (hle : h1 ≤ h2) :
    provableDualGenFFTCostLowerReal model m n q gamma beta n0 n1 h1 sigE sigS s ≤
      provableDualGenFFTCostLowerReal model m n q gamma beta n0 n1 h2 sigE sigS s := by
  unfold provableDualGenFFTCostLowerReal
  apply max_le_max le_rfl
  apply max_le_max _ le_rfl
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n0)
  linarith

/-- **Boundary-Complete (`∀ m ≥ 1`, `∀ n0 n1` with `n0 + n1 ≤ p.n`, `∀ β ≥ 2`) Soundness of
`DualProvable.certifyProvableDualGenFFTComplete` (`ePrint 2026/2186` Theorem 2)**:
Covers all sample counts `1 ≤ m` (including `1 ≤ m < p.n`) and the full coordinate partition
`n0 + n1 ≤ p.n` (including `n0 + n1 = p.n`)! -/
theorem certifyProvableDualGenFFTComplete_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : 1 ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim → m ≤ mLim)
    (hsplit : n0 + n1 ≤ (rawParams.normalize prec).n)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m + ((rawParams.normalize prec).n - (n0 + n1)))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTComplete
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
  set p := rawParams.normalize prec
  set gamma : ℕ := if p.q % 2 == 1 then 2 else 3
  let mMin : ℕ := 1
  set mMidMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
  set hasTail : Bool := DualProvable.dualHasTail p.m p.n
  have hgammaGe2 : 2 ≤ gamma := by dsimp only [gamma]; split_ifs <;> omega
  unfold DualProvable.certifyProvableDualGenFFTComplete at hcert
  dsimp only at hcert
  by_cases hbad : (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4 || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true
  · change (if (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4 || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hbad] at hcert; exact absurd hcert (by decide)
  change (if (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4 || decide (hMinBits ≤ 0) ||
      decide (model.linearSlopeLower ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have hq4 : 4 ≤ p.q := hbad.1.1.2
  have hslope : 0 < model.linearSlopeLower := hbad.2
  set log2GammaI := Interval.log2 (Interval.ofNat gamma) prec
  set minPerCoord : ℚ := min hMinBits log2GammaI.lo
  by_cases hminBad : minPerCoord ≤ 0
  · change (if minPerCoord ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hminBad] at hcert; exact absurd hcert (by decide)
  change (if minPerCoord ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hminBad] at hcert
  have hminPosQ : (0 : ℚ) < minPerCoord := not_le.mp hminBad
  set logQ := Interval.logRat (p.q : ℚ) prec
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogQC : logQ.Contains (Real.log (p.q : ℝ)) := logRat_contains (p.q : ℚ) hqPosQ prec
  set sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set sigmaSI := p.xs.stddevInterval p.n prec
  by_cases hsigBad : (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true
  · change (if (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hsigBad] at hcert; exact absurd hcert (by decide)
  change (if (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hsigBad] at hcert
  set varEI := Interval.mulRound sigmaEI sigmaEI prec
  set varSI := Interval.mulRound sigmaSI sigmaSI prec
  set needExp : ℚ := targetBits - (Interval.point 6).hi
  set nSplitMax : ℕ := min p.n ((Interval.ratFloor (targetBits / minPerCoord)).toNat)
  set n2Min : ℕ := p.n - nSplitMax
  set nSplit : ℕ := n0 + n1
  by_cases hgeCut : model.betaCutoff targetBits ≤ beta
  · have hbkz : (targetBits : ℝ) ≤ log2CostReal model beta (m + (p.n - nSplit)) :=
      log2CostReal_ge_of_ge_betaCutoff hslope hgeCut _
    unfold provableDualGenFFTCostLowerReal
    exact le_trans hbkz (le_max_left _ _)
  have hltCut : beta < model.betaCutoff targetBits := not_le.mp hgeCut
  set bCut := model.betaCutoff targetBits
  rw [ite_eq_right (by omega : ¬ bCut ≤ 2)] at hcert
  set maxBeta := bCut - 1
  have hbetaLeMax : beta ≤ maxBeta := by omega
  have hgammaPosQ : (0 : ℚ) < (Interval.ofNat gamma).lo := by
    simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < gamma by omega)
  have hlog2GammaC : log2GammaI.Contains (Real.log (gamma : ℝ) / Real.log 2) :=
    (ofNat_contains gamma).log2 hgammaPosQ prec
  by_cases hbigSplit : nSplitMax < nSplit
  · have hfgQ : targetBits ≤ (nSplit : ℚ) * minPerCoord := by
      have hfloorLt : (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := by
        have hlt1 : min p.n (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := hbigSplit
        have hspLe : nSplit ≤ p.n := hsplit
        omega
      have hfloorLe : targetBits / minPerCoord < ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) := by
        have hlt := Interval.lt_ratFloor_add_one (targetBits / minPerCoord)
        push_cast; exact hlt
      have hdivLe : targetBits / minPerCoord ≤ (nSplit : ℚ) := by
        have h1 : (Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) ≤ (nSplit : ℤ) := by omega
        have h2 : ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) ≤ (nSplit : ℚ) := by exact_mod_cast h1
        linarith
      exact (div_le_iff₀ hminPosQ).mp hdivLe
    have hminLeH : (minPerCoord : ℝ) ≤ (hMinBits : ℝ) := by
      exact_mod_cast min_le_left hMinBits log2GammaI.lo
    have hminLeG : (minPerCoord : ℝ) ≤ Real.log (gamma : ℝ) / Real.log 2 :=
      le_trans (by exact_mod_cast min_le_right hMinBits log2GammaI.lo) hlog2GammaC.1
    have hfgR : (targetBits : ℝ) ≤ ((n0 : ℝ) + (n1 : ℝ)) * (minPerCoord : ℝ) := by
      have h1 : (targetBits : ℝ) ≤ (nSplit : ℝ) * (minPerCoord : ℝ) := by exact_mod_cast hfgQ
      simpa only [nSplit, Nat.cast_add] using h1
    have hcomb : ((n0 : ℝ) + (n1 : ℝ)) * (minPerCoord : ℝ) ≤
        (n0 : ℝ) * (hMinBits : ℝ) + (n1 : ℝ) * (Real.log (gamma : ℝ) / Real.log 2) := by
      have h0 := mul_le_mul_of_nonneg_left hminLeH (Nat.cast_nonneg n0)
      have h1 := mul_le_mul_of_nonneg_left hminLeG (Nat.cast_nonneg n1)
      linarith
    unfold provableDualGenFFTCostLowerReal
    exact le_trans (le_trans hfgR hcomb) (le_max_of_le_right (le_max_left _ _))
  have hnSplitLe : nSplit ≤ nSplitMax := not_lt.mp hbigSplit
  have hn2Le : n2Min ≤ p.n - nSplit := by dsimp only [n2Min, nSplit]; omega
  have hCheckAtSound : ∀ (mLo : ℕ) (volRatioLo : ℚ) (bLim : ℕ),
      1 ≤ mLo + n2Min → mLo ≤ m → (0 : ℚ) ≤ volRatioLo →
      (volRatioLo : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) →
      beta ≤ bLim →
      (if needExp ≤ 0 then true
       else if bLim < 2 then true
       else
         let mMinDim := mLo + n2Min
         let elatSq := Interval.add (Interval.scaleNonneg (mLo : ℚ) varEI) (Interval.scaleNonneg (n2Min : ℚ) varSI)
         let denom := Interval.scaleNonneg 2 (Interval.mulRound Interval.pi elatSq prec)
         if denom.lo ≤ 0 then false
         else
           let sSplitSq := Interval.divPos
             (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denom prec
           if sSplitSq.lo ≤ 0 then false
           else
             let grid : List (ℚ × ℚ) :=
               List.ofFn fun (j : Fin 16) =>
                 let fracHi : ℚ := ((j.val + 1 : ℕ) : ℚ) / 16
                 let fracLo : ℚ := (j.val : ℚ) / 16
                 let sHiSqHi : ℚ := fracHi * sSplitSq.hi
                 let logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
                 let log2NLo : ℚ := (Interval.point 6).lo + fracLo * needExp
                 (log2NLo, logSHi)
             DualProvable.checkDualMcmcBetaRangeFrom2 model targetBits mMinDim volRatioLo logQ grid bLim prec) = true →
      (targetBits : ℝ) ≤ provableDualGenFFTCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
    intro mLo volRatioLo bLim hmDim1 hmLoM hvolNn hvolLe hbetaLeBLim hmCheck
    by_cases hneed : needExp ≤ 0
    · have htLe6 : (targetBits : ℝ) ≤ 6 := by
        have h1 : (needExp : ℝ) ≤ 0 := by exact_mod_cast hneed
        have h2 : (needExp : ℝ) = (targetBits : ℝ) - 6 := by
          simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
        linarith
      have htermNn : 0 ≤ 2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
          ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
        have := Real.pi_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hmcmcNn := mcmcOverheadReal_nonneg (m + (p.n - nSplit)) (p.n - nSplit) p.q beta s
      unfold provableDualGenFFTCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    rw [ite_eq_right hneed] at hmCheck
    have hneedPosR : (0 : ℝ) < (needExp : ℝ) := by exact_mod_cast (not_le.mp hneed)
    rw [ite_eq_right (by omega : ¬ bLim < 2)] at hmCheck
    dsimp only at hmCheck
    set mMinDim := mLo + n2Min
    have hmDimLe : mMinDim ≤ m + (p.n - nSplit) := by omega
    set elatSqI := Interval.add (Interval.scaleNonneg (mLo : ℚ) varEI) (Interval.scaleNonneg (n2Min : ℚ) varSI)
    set denomI := Interval.scaleNonneg 2 (Interval.mulRound Interval.pi elatSqI prec)
    by_cases hden : denomI.lo ≤ 0
    · rw [ite_eq_left hden] at hmCheck; simp at hmCheck
    rw [ite_eq_right hden] at hmCheck
    have hdenPosQ : (0 : ℚ) < denomI.lo := not_le.mp hden
    set sSplitSqI := Interval.divPos (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denomI prec
    by_cases hsq : sSplitSqI.lo ≤ 0
    · rw [ite_eq_left hsq] at hmCheck; simp at hmCheck
    rw [ite_eq_right hsq] at hmCheck
    have hsqPosQ : (0 : ℚ) < sSplitSqI.lo := not_le.mp hsq
    have hsigEC : sigmaEI.Contains (p.xe.stddevReal (p.m.getD p.n)) :=
      stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
    have hsigSC : sigmaSI.Contains (p.xs.stddevReal p.n) :=
      stddevInterval_contains p.xs p.n prec hvarS
    have hvarEC : varEI.Contains ((p.xe.stddevReal (p.m.getD p.n)) ^ 2) := by
      rw [sq]; exact hsigEC.mulRound hsigEC prec
    have hvarSC : varSI.Contains ((p.xs.stddevReal p.n) ^ 2) := by
      rw [sq]; exact hsigSC.mulRound hsigSC prec
    set elatSqMinR : ℝ := (mLo : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
      (n2Min : ℝ) * (p.xs.stddevReal p.n) ^ 2
    have helatMono : elatSqMinR ≤ (m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
        ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2 := by
      have hmR : (mLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLoM
      have hn2R : (n2Min : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) := by exact_mod_cast hn2Le
      have hmul1 := mul_le_mul_of_nonneg_right hmR (sq_nonneg (p.xe.stddevReal (p.m.getD p.n)))
      have hmul2 := mul_le_mul_of_nonneg_right hn2R (sq_nonneg (p.xs.stddevReal p.n))
      dsimp only [elatSqMinR]; linarith
    have helatSqC : elatSqI.Contains elatSqMinR := by
      have h1 := hvarEC.scaleNonneg (Nat.cast_nonneg mLo)
      have h2 := hvarSC.scaleNonneg (Nat.cast_nonneg n2Min)
      simpa only [elatSqMinR, Rat.cast_natCast] using h1.add h2
    have hdenC : denomI.Contains (2 * Real.pi * elatSqMinR) := by
      have h1 := (pi_contains.mulRound helatSqC prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      simpa only [Rat.cast_ofNat, mul_assoc] using h1
    have hdenPosR : 0 < 2 * Real.pi * elatSqMinR :=
      lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set sSplitSqR : ℝ := (needExp : ℝ) * Real.log 2 / (2 * Real.pi * elatSqMinR)
    have hdivC : sSplitSqI.Contains sSplitSqR :=
      ((point_contains needExp).mulRound ln2_contains prec).divPos hdenC hdenPosQ prec
    have hsSplitPosR : 0 < sSplitSqR := div_pos (mul_pos hneedPosR hln2Pos) hdenPosR
    have hsqHiPosQ : (0 : ℚ) < sSplitSqI.hi := by
      have hle : (sSplitSqI.lo : ℝ) ≤ (sSplitSqI.hi : ℝ) := le_trans hdivC.1 hdivC.2
      exact lt_of_lt_of_le hsqPosQ (by exact_mod_cast hle)
    have hneedEq : (needExp : ℝ) = (targetBits : ℝ) - 6 := by
      simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
    by_cases hsGe : sSplitSqR ≤ s ^ 2
    · have hmul : (needExp : ℝ) * Real.log 2 ≤ 2 * Real.pi * elatSqMinR * s ^ 2 := by
        have := (div_le_iff₀ hdenPosR).mp hsGe; linarith
      have hexpGe : (needExp : ℝ) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 :=
        (le_div_iff₀ hln2Pos).mpr hmul
      have hexpMono : 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 ≤
          2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
            ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hln2Pos.le
        have := Real.pi_pos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helatMono (by positivity)) (sq_nonneg s)
      have hmcmcNn := mcmcOverheadReal_nonneg (m + (p.n - nSplit)) (p.n - nSplit) p.q beta s
      unfold provableDualGenFFTCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    · have hsLt : s ^ 2 < sSplitSqR := not_le.mp hsGe
      set ratio : ℝ := 16 * s ^ 2 / sSplitSqR
      have hratioNn : 0 ≤ ratio := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hsSplitPosR.le
      have hratioLt : ratio < 16 := by dsimp only [ratio]; rw [div_lt_iff₀ hsSplitPosR]; linarith
      set j : ℕ := Nat.floor ratio
      have hjLt : j < 16 := (Nat.floor_lt hratioNn).mpr hratioLt
      have hjLe : (j : ℝ) ≤ ratio := Nat.floor_le hratioNn
      have hjGt : ratio < ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ratio
      rcases checkDualMcmcBetaRangeFrom2_sound (by omega) hslope hbetaLo hbetaLeBLim hmDimLe hmCheck with hbkz | ⟨logDLo, hlogDC, hGrid⟩
      · unfold provableDualGenFFTCostLowerReal
        exact le_trans hbkz (le_max_left _ _)
      · set fracHi : ℚ := ((j + 1 : ℕ) : ℚ) / 16
        set fracLo : ℚ := (j : ℚ) / 16
        set sHiSqHi : ℚ := fracHi * sSplitSqI.hi
        set logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
        set log2NLo : ℚ := (Interval.point 6).lo + fracLo * needExp
        have hmem : (log2NLo, logSHi) ∈ List.ofFn (fun (idx : Fin 16) =>
            (((Interval.point 6).lo + ((idx.val : ℚ) / 16) * needExp),
             (1 / 2 : ℚ) * (Interval.logRat ((((idx.val + 1 : ℕ) : ℚ) / 16) * sSplitSqI.hi) prec).hi)) :=
          List.mem_ofFn.mpr ⟨⟨j, hjLt⟩, rfl⟩
        have hpair := hGrid (log2NLo, logSHi) hmem
        have hsHiPosQ : (0 : ℚ) < sHiSqHi := mul_pos (by positivity) hsqHiPosQ
        have hlogS : Real.log s ≤ (logSHi : ℝ) := by
          have hs2Lt : s ^ 2 < (fracHi : ℝ) * sSplitSqR := by
            have h1 : 16 * s ^ 2 < ((j + 1 : ℕ) : ℝ) * sSplitSqR := (div_lt_iff₀ hsSplitPosR).mp hjGt
            have hfEq : (fracHi : ℝ) = ((j + 1 : ℕ) : ℝ) / 16 := by
              simp only [fracHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
            rw [hfEq]; linarith
          have hs2Le : s ^ 2 ≤ (sHiSqHi : ℝ) := by
            calc s ^ 2 ≤ (fracHi : ℝ) * sSplitSqR := hs2Lt.le
              _ ≤ (fracHi : ℝ) * (sSplitSqI.hi : ℝ) :=
                mul_le_mul_of_nonneg_left hdivC.2 (by exact_mod_cast (show (0 : ℚ) ≤ fracHi by positivity))
              _ = (sHiSqHi : ℝ) := by simp [sHiSqHi]
          have hlogPow : 2 * Real.log s ≤ Real.log (sHiSqHi : ℝ) := by
            have h1 := Real.log_le_log (sq_pos_of_pos hsPos) hs2Le
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          have hlogRatC := (logRat_contains sHiSqHi hsHiPosQ prec).2
          simp only [logSHi, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
          linarith
        have hmcmcLe := mcmcPrefixClosedLog2_le_real hmDim1 hmDimLe hvolNn hvolLe hlogDC (by omega) hlogQC hlogS
        have hexpLo : (fracLo : ℝ) * (needExp : ℝ) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 := by
          have h1 : (j : ℝ) * sSplitSqR ≤ 16 * s ^ 2 := (le_div_iff₀ hsSplitPosR).mp hjLe
          have hfEq : (fracLo : ℝ) = (j : ℝ) / 16 := by
            simp only [fracLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          have h2 : (fracLo : ℝ) * sSplitSqR ≤ s ^ 2 := by rw [hfEq]; linarith
          have h3 : (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 := by
            have := mul_le_mul_of_nonneg_left h2 hdenPosR.le
            dsimp only [sSplitSqR] at this
            have hcancel : 2 * Real.pi * elatSqMinR * ((fracLo : ℝ) * ((needExp : ℝ) * Real.log 2 / (2 * Real.pi * elatSqMinR))) =
                (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) := by
              rw [mul_left_comm, mul_div_cancel₀ _ hdenPosR.ne']
            linarith
          rw [le_div_iff₀ hln2Pos]; linarith
        have hexpMono : 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 ≤
            2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
              ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ hln2Pos.le
          have := Real.pi_pos
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helatMono (by positivity)) (sq_nonneg s)
        have hpairR : (targetBits : ℝ) ≤ (log2NLo : ℝ) +
            ((DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo logDLo logQ logSHi : ℚ) : ℝ) := by
          exact_mod_cast hpair
        have hlog2NLoEq : (log2NLo : ℝ) = 6 + (fracLo : ℝ) * (needExp : ℝ) := by
          simp only [log2NLo, Interval.point, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        unfold provableDualGenFFTCostLowerReal
        exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  have ⟨hmidOk, htailOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hmInMid : m ≤ 2 * p.n
  · have hmLeMidMax : m ≤ mMidMax := by
      dsimp only [mMidMax]
      cases hpm : p.m with
      | none => exact hmInMid
      | some mLim => exact le_min (hmCap mLim hpm) hmInMid
    rcases allBlocksInRange_eq_true hmidOk hmMin hmLeMidMax with ⟨mLo, mHi, hmMinLo, hmLoM, hmMHi, _, hmCheck⟩
    have hvolLe : (((n2Min : ℚ) / ((mHi + n2Min : ℕ) : ℚ) : ℚ) : ℝ) ≤
        ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) := by
      set n2 := p.n - nSplit
      have hpos1 : (0 : ℝ) < ((m + n2Min : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n2Min by omega)
      have hpos2 : (0 : ℝ) < ((m + n2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n2 by omega)
      simp only [Rat.cast_div, Rat.cast_natCast]
      have hstep1 : (n2Min : ℝ) / ((mHi + n2Min : ℕ) : ℝ) ≤ (n2Min : ℝ) / ((m + n2Min : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n2Min) hpos1 (by exact_mod_cast (show m + n2Min ≤ mHi + n2Min by omega))
      have hstep2 : (n2Min : ℝ) / ((m + n2Min : ℕ) : ℝ) ≤ (n2 : ℝ) / ((m + n2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpos1 hpos2]
        have hn2R : (n2Min : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn2Le
        have hmNn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast; nlinarith
      exact le_trans hstep1 hstep2
    exact hCheckAtSound mLo ((n2Min : ℚ) / ((mHi + n2Min : ℕ) : ℚ)) (min maxBeta (mHi + p.n))
      (by omega) hmLoM (by positivity) hvolLe (by omega) hmCheck
  · have hmTail : 2 * p.n + 1 ≤ m := by omega
    have hhasTailTrue : DualProvable.dualHasTail (rawParams.normalize prec).m (rawParams.normalize prec).n = true := by
      unfold DualProvable.dualHasTail
      cases hpm : (rawParams.normalize prec).m with
      | none => rfl
      | some mLim =>
        have hle := hmCap mLim hpm
        have hpn : p.n = (rawParams.normalize prec).n := rfl
        exact decide_eq_true (by omega)
    rw [hhasTailTrue] at htailOk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htailOk
    have hvol0 : ((0 : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) := by
      rw [Rat.cast_zero]; positivity
    exact hCheckAtSound (2 * p.n + 1) 0 maxBeta (by omega) hmTail le_rfl hvol0 hbetaLeMax htailOk

/-! ### Wave 23 — All-31-Model Truly Unbounded `∀ m ≥ p.n + 1` Provable FFT Dual (`2026/2166`)
    & Sparse-Secret `k`-Subset Min-Entropy General-Dual-Lattice Provable FFT (`2026/2186`) Soundness -/

/-- **All-31-Model, Truly Unbounded Sample Count (`∀ m ≥ p.n + 1`, ZERO `m ≤ mLim + p.n` Upper Cap,
ZERO `0 < model.linearSlopeLower` Restriction) Soundness of
`DualProvable.certifyProvableDualFFTUniversalAllM` (`ePrint 2026/2166`, Theorem 8)**:
Covers sample-amplified Table 2 witnesses (`m = 1044` on `ML_KEM_512`, `m = 1544` on `ML_KEM_768`)
and arbitrary `m ≥ p.n + 1` across ALL 31 `RedCostModel`s! -/
theorem certifyProvableDualFFTUniversalAllM_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m nGuess nFft pMod beta : ℕ} {s : ℝ}
    {hMinReal : ℝ} (hMinLe : (hMinBits : ℝ) ≤ hMinReal)
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hsplit : nGuess + nFft ≤ (rawParams.normalize prec).n)
    (hpMod : 2 ≤ pMod)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTUniversalAllM
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTUniversalCostLowerReal model p.n p.q m beta nGuess nFft pMod hMinReal
        (p.xe.stddevReal (p.m.getD p.n)) s := by
  set p := rawParams.normalize prec
  refine le_trans ?_ (provableDualFFTUniversalCostLowerReal_mono_entropy hMinLe)
  set mMin := p.n + 1
  set mMidMax := 2 * p.n
  unfold DualProvable.certifyProvableDualFFTUniversalAllM at hcert
  dsimp only at hcert
  by_cases hbad : (p.n < 2 || decide (hMinBits ≤ 0) || p.q < 3) = true
  · change (if (p.n < 2 || decide (hMinBits ≤ 0) || p.q < 3) = true then false else _) = true at hcert
    rw [ite_eq_left hbad] at hcert; exact absurd hcert (by decide)
  change (if (p.n < 2 || decide (hMinBits ≤ 0) || p.q < 3) = true then false else _) = true at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have hq3 : 3 ≤ p.q := hbad.2
  set log2TwoI := Interval.log2 (Interval.ofNat 2) prec
  set minPerCoord : ℚ := min hMinBits log2TwoI.lo
  by_cases hminBad : minPerCoord ≤ 0
  · change (if minPerCoord ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hminBad] at hcert; exact absurd hcert (by decide)
  change (if minPerCoord ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hminBad] at hcert
  have hminPosQ : (0 : ℚ) < minPerCoord := not_le.mp hminBad
  set logQ := Interval.logRat (p.q : ℚ) prec
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogQC : logQ.Contains (Real.log (p.q : ℝ)) := logRat_contains (p.q : ℚ) hqPosQ prec
  set sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  by_cases hsigBad : sigmaEI.lo ≤ 0
  · change (if sigmaEI.lo ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hsigBad] at hcert; exact absurd hcert (by decide)
  change (if sigmaEI.lo ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hsigC : sigmaEI.Contains (p.xe.stddevReal (p.m.getD p.n)) :=
    stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
  set sig2I := Interval.mulRound sigmaEI sigmaEI prec
  set needExp : ℚ := targetBits - (Interval.point 5).hi
  set nSplitMax : ℕ := min p.n ((Interval.ratFloor (targetBits / minPerCoord)).toNat)
  set nDualMin : ℕ := p.n - nSplitMax
  set nSplit : ℕ := nGuess + nFft
  by_cases hgeCut : model.unboundedBetaCutoff targetBits ≤ beta
  · have hbkz : (targetBits : ℝ) ≤ log2CostReal model beta m :=
      log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut m
    unfold provableDualFFTUniversalCostLowerReal
    exact le_trans hbkz (le_max_left _ _)
  have hltCut : beta < model.unboundedBetaCutoff targetBits := not_le.mp hgeCut
  set bCut := model.unboundedBetaCutoff targetBits
  rw [ite_eq_right (by omega : ¬ bCut ≤ 2)] at hcert
  set maxBeta := bCut - 1
  have hbetaLeMax : beta ≤ maxBeta := by omega
  have htwoPosQ : (0 : ℚ) < (Interval.ofNat 2).lo := by norm_num [Interval.ofNat, Interval.point]
  have hlog2TwoC : log2TwoI.Contains (Real.log (2 : ℝ) / Real.log 2) :=
    (ofNat_contains 2).log2 htwoPosQ prec
  by_cases hbigSplit : nSplitMax < nSplit
  · have hfgQ : targetBits ≤ (nSplit : ℚ) * minPerCoord := by
      have hfloorLt : (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := by
        have hlt1 : min p.n (Interval.ratFloor (targetBits / minPerCoord)).toNat < nSplit := hbigSplit
        have hspLe : nSplit ≤ p.n := hsplit
        omega
      have hfloorLe : targetBits / minPerCoord < ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) := by
        have hlt := Interval.lt_ratFloor_add_one (targetBits / minPerCoord)
        push_cast; exact hlt
      have hdivLe : targetBits / minPerCoord ≤ (nSplit : ℚ) := by
        have h1 : (Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) ≤ (nSplit : ℤ) := by omega
        have h2 : ((Interval.ratFloor (targetBits / minPerCoord) + 1 : ℤ) : ℚ) ≤ (nSplit : ℚ) := by exact_mod_cast h1
        linarith
      exact (div_le_iff₀ hminPosQ).mp hdivLe
    have hminLeH : (minPerCoord : ℝ) ≤ (hMinBits : ℝ) := by
      exact_mod_cast min_le_left hMinBits log2TwoI.lo
    have hminLeP : (minPerCoord : ℝ) ≤ Real.log (pMod : ℝ) / Real.log 2 := by
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hle2P : Real.log (2 : ℝ) / Real.log 2 ≤ Real.log (pMod : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by exact_mod_cast hpMod)) hln2.le
      exact le_trans (by exact_mod_cast min_le_right hMinBits log2TwoI.lo) (le_trans hlog2TwoC.1 hle2P)
    have hfgR : (targetBits : ℝ) ≤ ((nGuess : ℝ) + (nFft : ℝ)) * (minPerCoord : ℝ) := by
      have h1 : (targetBits : ℝ) ≤ (nSplit : ℝ) * (minPerCoord : ℝ) := by exact_mod_cast hfgQ
      simpa only [nSplit, Nat.cast_add] using h1
    have hcomb : ((nGuess : ℝ) + (nFft : ℝ)) * (minPerCoord : ℝ) ≤
        (nGuess : ℝ) * (hMinBits : ℝ) +
        (nFft : ℝ) * (Real.log (pMod : ℝ) / Real.log 2) := by
      have h0 := mul_le_mul_of_nonneg_left hminLeH (Nat.cast_nonneg nGuess)
      have h1 := mul_le_mul_of_nonneg_left hminLeP (Nat.cast_nonneg nFft)
      linarith
    unfold provableDualFFTUniversalCostLowerReal
    exact le_trans (le_trans hfgR hcomb) (le_max_of_le_right (le_max_left _ _))
  have hnSplitLe : nSplit ≤ nSplitMax := not_lt.mp hbigSplit
  have hnDualLe : nDualMin ≤ p.n - nSplit := by dsimp only [nDualMin, nSplit]; omega
  have hCheckAtSound : ∀ (mLo : ℕ) (volRatioLo : ℚ) (bLim : ℕ),
      1 ≤ mLo → mLo ≤ m → (0 : ℚ) ≤ volRatioLo →
      (volRatioLo : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) →
      beta ≤ bLim →
      (if needExp ≤ 0 then true
       else if bLim < 2 then true
       else
         let denom := Interval.scaleNonneg ((2 * mLo : ℕ) : ℚ) (Interval.mulRound Interval.pi sig2I prec)
         if denom.lo ≤ 0 then false
         else
           let sSplitSq := Interval.divPos
             (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denom prec
           if sSplitSq.lo ≤ 0 then false
           else
             let grid : List (ℚ × ℚ) :=
               List.ofFn fun (j : Fin 16) =>
                 let fracHi : ℚ := ((j.val + 1 : ℕ) : ℚ) / 16
                 let fracLo : ℚ := (j.val : ℚ) / 16
                 let sHiSqHi : ℚ := fracHi * sSplitSq.hi
                 let logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
                 let log2NLo : ℚ := (Interval.point 5).lo + fracLo * needExp
                 (log2NLo, logSHi)
             DualProvable.checkDualMcmcBetaRangeFrom2 model targetBits mLo volRatioLo logQ grid bLim prec) = true →
      (targetBits : ℝ) ≤ provableDualFFTUniversalCostLowerReal model p.n p.q m beta nGuess nFft pMod
        (hMinBits : ℝ) (p.xe.stddevReal (p.m.getD p.n)) s := by
    intro mLo volRatioLo bLim hmLo1 hmLoM hvolNn hvolLe hbetaLeBLim hmCheck
    by_cases hneed : needExp ≤ 0
    · have htLe5 : (targetBits : ℝ) ≤ 5 := by
        have h1 : (needExp : ℝ) ≤ 0 := by exact_mod_cast hneed
        have h2 : (needExp : ℝ) = (targetBits : ℝ) - 5 := by
          simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
        linarith
      have htermNn : 0 ≤ 2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
        have := Real.pi_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hmcmcNn := mcmcOverheadReal_nonneg m (p.n - nSplit) p.q beta s
      unfold provableDualFFTUniversalCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    rw [ite_eq_right hneed] at hmCheck
    have hneedPosR : (0 : ℝ) < (needExp : ℝ) := by exact_mod_cast (not_le.mp hneed)
    rw [ite_eq_right (by omega : ¬ bLim < 2)] at hmCheck
    dsimp only at hmCheck
    set denomI := Interval.scaleNonneg ((2 * mLo : ℕ) : ℚ) (Interval.mulRound Interval.pi sig2I prec)
    by_cases hden : denomI.lo ≤ 0
    · rw [ite_eq_left hden] at hmCheck; simp at hmCheck
    rw [ite_eq_right hden] at hmCheck
    have hdenPosQ : (0 : ℚ) < denomI.lo := not_le.mp hden
    set sSplitSqI := Interval.divPos (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denomI prec
    by_cases hsq : sSplitSqI.lo ≤ 0
    · rw [ite_eq_left hsq] at hmCheck; simp at hmCheck
    rw [ite_eq_right hsq] at hmCheck
    have hsqPosQ : (0 : ℚ) < sSplitSqI.lo := not_le.mp hsq
    have hsig2C : sig2I.Contains ((p.xe.stddevReal (p.m.getD p.n)) ^ 2) := by
      rw [sq]; exact hsigC.mulRound hsigC prec
    set denR : ℝ := 2 * (mLo : ℝ) * Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2
    have hdenC : denomI.Contains denR := by
      have h1 := (pi_contains.mulRound hsig2C prec).scaleNonneg (Nat.cast_nonneg (2 * mLo))
      rwa [show ((((2 * mLo : ℕ) : ℚ) : ℝ) * (Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2)) = denR by
        dsimp only [denR]; push_cast; ring] at h1
    have hdenPosR : 0 < denR := lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set sSplitSqR : ℝ := (needExp : ℝ) * Real.log 2 / denR
    have hdivC : sSplitSqI.Contains sSplitSqR :=
      ((point_contains needExp).mulRound ln2_contains prec).divPos hdenC hdenPosQ prec
    have hsSplitPosR : 0 < sSplitSqR := div_pos (mul_pos hneedPosR hln2Pos) hdenPosR
    have hsqHiPosQ : (0 : ℚ) < sSplitSqI.hi := by
      have hle : (sSplitSqI.lo : ℝ) ≤ (sSplitSqI.hi : ℝ) := le_trans hdivC.1 hdivC.2
      exact lt_of_lt_of_le hsqPosQ (by exact_mod_cast hle)
    have hneedEq : (needExp : ℝ) = (targetBits : ℝ) - 5 := by
      simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
    have hmLoLeM : (mLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLoM
    have hdenMono : denR ≤ 2 * (m : ℝ) * Real.pi * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 := by
      dsimp only [denR]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) Real.pi_pos.le)
        (sq_nonneg (p.xe.stddevReal (p.m.getD p.n)))
    by_cases hsGe : sSplitSqR ≤ s ^ 2
    · have hmul : (needExp : ℝ) * Real.log 2 ≤ denR * s ^ 2 := by
        have := (div_le_iff₀ hdenPosR).mp hsGe; linarith
      have hexpGe : (needExp : ℝ) ≤ 2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
        rw [le_div_iff₀ hln2Pos]
        have := mul_le_mul_of_nonneg_right hdenMono (sq_nonneg s)
        linarith
      have hmcmcNn := mcmcOverheadReal_nonneg m (p.n - nSplit) p.q beta s
      unfold provableDualFFTUniversalCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    · have hsLt : s ^ 2 < sSplitSqR := not_le.mp hsGe
      set ratio : ℝ := 16 * s ^ 2 / sSplitSqR
      have hratioNn : 0 ≤ ratio := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hsSplitPosR.le
      have hratioLt : ratio < 16 := by dsimp only [ratio]; rw [div_lt_iff₀ hsSplitPosR]; linarith
      set j : ℕ := Nat.floor ratio
      have hjLt : j < 16 := (Nat.floor_lt hratioNn).mpr hratioLt
      have hjLe : (j : ℝ) ≤ ratio := Nat.floor_le hratioNn
      have hjGt : ratio < ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ratio
      rcases checkDualMcmcBetaRangeFrom2_allModels_sound (by omega) hbetaLo hbetaLeBLim hmLoM hmCheck with hbkz | ⟨logDLo, hlogDC, hGrid⟩
      · unfold provableDualFFTUniversalCostLowerReal
        exact le_trans hbkz (le_max_left _ _)
      · set fracHi : ℚ := ((j + 1 : ℕ) : ℚ) / 16
        set fracLo : ℚ := (j : ℚ) / 16
        set sHiSqHi : ℚ := fracHi * sSplitSqI.hi
        set logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
        set log2NLo : ℚ := (Interval.point 5).lo + fracLo * needExp
        have hmem : (log2NLo, logSHi) ∈ List.ofFn (fun (idx : Fin 16) =>
            (((Interval.point 5).lo + ((idx.val : ℚ) / 16) * needExp),
             (1 / 2 : ℚ) * (Interval.logRat ((((idx.val + 1 : ℕ) : ℚ) / 16) * sSplitSqI.hi) prec).hi)) :=
          List.mem_ofFn.mpr ⟨⟨j, hjLt⟩, rfl⟩
        have hpair := hGrid (log2NLo, logSHi) hmem
        have hsHiPosQ : (0 : ℚ) < sHiSqHi := mul_pos (by positivity) hsqHiPosQ
        have hlogS : Real.log s ≤ (logSHi : ℝ) := by
          have hs2Lt : s ^ 2 < (fracHi : ℝ) * sSplitSqR := by
            have h1 : 16 * s ^ 2 < ((j + 1 : ℕ) : ℝ) * sSplitSqR := (div_lt_iff₀ hsSplitPosR).mp hjGt
            have hfEq : (fracHi : ℝ) = ((j + 1 : ℕ) : ℝ) / 16 := by
              simp only [fracHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
            rw [hfEq]; linarith
          have hs2Le : s ^ 2 ≤ (sHiSqHi : ℝ) := by
            calc s ^ 2 ≤ (fracHi : ℝ) * sSplitSqR := hs2Lt.le
              _ ≤ (fracHi : ℝ) * (sSplitSqI.hi : ℝ) :=
                mul_le_mul_of_nonneg_left hdivC.2 (by exact_mod_cast (show (0 : ℚ) ≤ fracHi by positivity))
              _ = (sHiSqHi : ℝ) := by simp [sHiSqHi]
          have hlogPow : 2 * Real.log s ≤ Real.log (sHiSqHi : ℝ) := by
            have h1 := Real.log_le_log (sq_pos_of_pos hsPos) hs2Le
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          have hlogRatC := (logRat_contains sHiSqHi hsHiPosQ prec).2
          simp only [logSHi, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
          linarith
        have hmcmcLe := mcmcPrefixClosedLog2_le_real hmLo1 hmLoM hvolNn hvolLe hlogDC (by omega) hlogQC hlogS
        have hexpLo : (fracLo : ℝ) * (needExp : ℝ) ≤
            2 * (m : ℝ) * Real.pi * s ^ 2 * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 / Real.log 2 := by
          have h1 : (j : ℝ) * sSplitSqR ≤ 16 * s ^ 2 := (le_div_iff₀ hsSplitPosR).mp hjLe
          have hfEq : (fracLo : ℝ) = (j : ℝ) / 16 := by
            simp only [fracLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          have h2 : (fracLo : ℝ) * sSplitSqR ≤ s ^ 2 := by rw [hfEq]; linarith
          have h3 : (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) ≤ denR * s ^ 2 := by
            have := mul_le_mul_of_nonneg_left h2 hdenPosR.le
            dsimp only [sSplitSqR] at this
            have hcancel : denR * ((fracLo : ℝ) * ((needExp : ℝ) * Real.log 2 / denR)) =
                (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) := by
              rw [mul_left_comm, mul_div_cancel₀ _ hdenPosR.ne']
            linarith
          have h4 := mul_le_mul_of_nonneg_right hdenMono (sq_nonneg s)
          rw [le_div_iff₀ hln2Pos]; linarith
        have hpairR : (targetBits : ℝ) ≤ (log2NLo : ℝ) +
            ((DualProvable.mcmcPrefixClosedLog2 mLo volRatioLo logDLo logQ logSHi : ℚ) : ℝ) := by
          exact_mod_cast hpair
        have hlog2NLoEq : (log2NLo : ℝ) = 5 + (fracLo : ℝ) * (needExp : ℝ) := by
          simp only [log2NLo, Interval.point, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        unfold provableDualFFTUniversalCostLowerReal
        exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  have ⟨hmidOk, htailOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hmInMid : m ≤ 2 * p.n
  · rcases allBlocksInRange_eq_true hmidOk hmMin hmInMid with ⟨mLo, mHi, _, hmLoM, hmMHi, _, hmCheck⟩
    have hvolLe : (((nDualMin : ℚ) / (mHi : ℚ) : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) := by
      have hmPosR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      simp only [Rat.cast_div, Rat.cast_natCast]
      exact le_trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmPosR (by exact_mod_cast hmMHi))
        (div_le_div_of_nonneg_right (by exact_mod_cast hnDualLe) hmPosR.le)
    exact hCheckAtSound mLo ((nDualMin : ℚ) / (mHi : ℚ)) (min maxBeta mHi)
      (by omega) hmLoM (by positivity) hvolLe (by omega) hmCheck
  · have hmTail : 2 * p.n + 1 ≤ m := by omega
    have hvol0 : ((0 : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / (m : ℝ) := by
      rw [Rat.cast_zero]; positivity
    exact hCheckAtSound (2 * p.n + 1) 0 maxBeta (by omega) hmTail le_rfl hvol0 hbetaLeMax htailOk

/-- Exact real lower-bound cost model for the General-Dual-Lattice Provable FFT Dual Attack
(`ePrint 2026/2186`, Theorem 2) using `k`-subset secret min-entropy `xs.subsetMinEntropyLowerReal n n0`
(unlocking `n₂ > 0` on sparse FHE secrets instead of collapsing `nSplitMax` to `p.n`!): -/
noncomputable def provableDualGenFFTSubsetCostLowerReal (model : RedCostModel)
    (xs : NoiseDist) (m n q gamma beta n0 n1 : ℕ) (sigE sigS s : ℝ) : ℝ :=
  max (log2CostReal model beta (m + (n - (n0 + n1))))
    (max (xs.subsetMinEntropyLowerReal n n0 + (n1 : ℝ) * (Real.log (gamma : ℝ) / Real.log 2))
      (6 + 2 * Real.pi * ((m : ℝ) * sigE ^ 2 + ((n - (n0 + n1) : ℕ) : ℝ) * sigS ^ 2) * s ^ 2 / Real.log 2 +
        mcmcOverheadReal (m + (n - (n0 + n1))) (n - (n0 + n1)) q beta s))

private theorem updateMaxSubsetSplit_spec {n n0 n1 : ℕ} {targetBits log2GammaLo hSub : ℚ}
    (hlgPos : 0 < log2GammaLo) (hsplit : n0 + n1 ≤ n)
    (hBelow : hSub + (n1 : ℚ) * log2GammaLo < targetBits)
    (bestOpt : Option ℕ) :
    ∃ m : ℕ, DualProvable.updateMaxSubsetSplit n n0 targetBits log2GammaLo hSub bestOpt = some m ∧
      n0 + n1 ≤ m := by
  have hltTb : ¬ targetBits ≤ hSub := by
    have hn1Nn : (0 : ℚ) ≤ (n1 : ℚ) * log2GammaLo := mul_nonneg (Nat.cast_nonneg n1) hlgPos.le
    linarith
  unfold DualProvable.updateMaxSubsetSplit
  rw [ite_eq_right hltTb]
  dsimp only
  have hn1Lt : (n1 : ℚ) < (targetBits - hSub) / log2GammaLo :=
    (lt_div_iff₀ hlgPos).mpr (by linarith)
  have hn1LtFl : ((n1 : ℤ) : ℚ) < ((Interval.ratFloor ((targetBits - hSub) / log2GammaLo) + 1 : ℤ) : ℚ) := by
    push_cast
    exact lt_trans hn1Lt (Interval.lt_ratFloor_add_one _)
  have hn1LeZ : (n1 : ℤ) ≤ Interval.ratFloor ((targetBits - hSub) / log2GammaLo) := by
    have : (n1 : ℤ) < Interval.ratFloor ((targetBits - hSub) / log2GammaLo) + 1 := by
      exact_mod_cast hn1LtFl
    omega
  have hn1LeNat : n1 ≤ (Interval.ratFloor ((targetBits - hSub) / log2GammaLo)).toNat := by omega
  have hcandGe : n0 + n1 ≤ min n (n0 + (Interval.ratFloor ((targetBits - hSub) / log2GammaLo)).toNat) :=
    le_min hsplit (Nat.add_le_add_left hn1LeNat n0)
  cases bestOpt with
  | none => exact ⟨_, rfl, hcandGe⟩
  | some prev => exact ⟨_, rfl, le_trans hcandGe (le_max_right _ _)⟩

private theorem option_max_mono {n n0 : ℕ} {targetBits log2GammaLo hSub : ℚ}
    {bestOpt : Option ℕ} {m0 : ℕ} (h0 : bestOpt = some m0) :
    ∃ m1 : ℕ, DualProvable.updateMaxSubsetSplit n n0 targetBits log2GammaLo hSub bestOpt = some m1 ∧
      m0 ≤ m1 := by
  subst h0
  unfold DualProvable.updateMaxSubsetSplit
  split_ifs
  · exact ⟨m0, rfl, le_rfl⟩
  · exact ⟨_, rfl, le_max_left _ _⟩

private theorem maxSubsetSplitOpt_spec (xs : NoiseDist) (n prec : ℕ)
    {targetBits log2GammaLo : ℚ} (hlgPos : 0 < log2GammaLo)
    {n0 n1 : ℕ} (hsplit : n0 + n1 ≤ n)
    (hBelow : xs.subsetMinEntropyLowerBits n n0 prec + (n1 : ℚ) * log2GammaLo < targetBits) :
    ∃ nSplitMax : ℕ,
      DualProvable.maxSubsetSplitOpt xs n prec targetBits log2GammaLo = some nSplitMax ∧
      n0 + n1 ≤ nSplitMax := by
  have hn0Le : n0 ≤ n := by omega
  -- Helper for `scanLinearMaxSplit`
  have hlinPres : ∀ (hJ : ℚ) (fuel kCur m0 : ℕ) (bOpt : Option ℕ),
      bOpt = some m0 →
      ∃ m1 : ℕ, DualProvable.scanLinearMaxSplit n targetBits log2GammaLo hJ kCur bOpt fuel = some m1 ∧
        m0 ≤ m1 := by
    intro hJ fuel
    induction fuel with
    | zero => intro _ m0 bOpt hb; exact ⟨m0, hb, le_rfl⟩
    | succ f ih =>
      intro kCur m0 bOpt hb
      unfold DualProvable.scanLinearMaxSplit
      obtain ⟨mMid, hmid, hleMid⟩ := option_max_mono (n := n) (n0 := kCur)
        (targetBits := targetBits) (log2GammaLo := log2GammaLo)
        (hSub := if kCur == 0 then 0 else (kCur : ℚ) * hJ) hb
      obtain ⟨m1, h1, hle1⟩ := ih (kCur + 1) mMid _ hmid
      exact ⟨m1, h1, le_trans hleMid hle1⟩
  have hlinHit : ∀ (hJ : ℚ) (fuel kCur : ℕ) (bOpt : Option ℕ),
      kCur ≤ n0 → n0 < kCur + fuel →
      ((if n0 == 0 then (0 : ℚ) else (n0 : ℚ) * hJ) ≤ xs.subsetMinEntropyLowerBits n n0 prec) →
      ∃ m : ℕ, DualProvable.scanLinearMaxSplit n targetBits log2GammaLo hJ kCur bOpt fuel = some m ∧
        n0 + n1 ≤ m := by
    intro hJ fuel
    induction fuel with
    | zero => intro kCur _ h1 h2 _; omega
    | succ f ih =>
      intro kCur bOpt hk1 hk2 hLeSub
      unfold DualProvable.scanLinearMaxSplit
      by_cases heq : kCur = n0
      · subst heq
        have hBelow' := lt_of_le_of_lt (add_le_add hLeSub le_rfl) hBelow
        obtain ⟨mMid, hmid, hgeMid⟩ := updateMaxSubsetSplit_spec hlgPos hsplit hBelow' bOpt
        obtain ⟨m1, h1, hle1⟩ := hlinPres hJ f (kCur + 1) mMid _ hmid
        exact ⟨m1, h1, le_trans hgeMid hle1⟩
      · exact ih (kCur + 1) _ (by omega) (by omega) hLeSub
  -- Helper for `scanSparseTernaryMaxSplit`
  have hstPres : ∀ (hJ : ℚ) (fuel kCur rP rM rZ m0 : ℕ) (acc : ℚ) (bOpt : Option ℕ),
      bOpt = some m0 →
      ∃ m1 : ℕ, DualProvable.scanSparseTernaryMaxSplit n prec targetBits log2GammaLo hJ
        kCur rP rM rZ acc bOpt fuel = some m1 ∧ m0 ≤ m1 := by
    intro hJ fuel
    induction fuel with
    | zero => intro _ _ _ _ m0 _ bOpt hb; exact ⟨m0, hb, le_rfl⟩
    | succ f ih =>
      intro kCur rP rM rZ m0 acc bOpt hb
      unfold DualProvable.scanSparseTernaryMaxSplit
      obtain ⟨mMid, hmid, hleMid⟩ := option_max_mono (n := n) (n0 := kCur)
        (targetBits := targetBits) (log2GammaLo := log2GammaLo)
        (hSub := if kCur == 0 then 0 else max ((kCur : ℚ) * hJ) acc) hb
      obtain ⟨m1, h1, hle1⟩ := ih (kCur + 1) _ _ _ mMid _ _ hmid
      exact ⟨m1, h1, le_trans hleMid hle1⟩
  unfold DualProvable.maxSubsetSplitOpt
  cases hxs : xs with
  | sparseTernary pos neg =>
    dsimp only
    by_cases hdeg : (n == 0 || decide (pos + neg > n) || decide (max pos (max neg (n - (pos + neg))) ≥ n)) = true
    · rw [ite_eq_left hdeg]
      refine hlinHit 0 (n + 1) 0 none (Nat.zero_le n0) (by omega) ?_
      rw [hxs]
      unfold NoiseDist.subsetMinEntropyLowerBits
      by_cases hk0 : (n0 == 0) = true
      · rw [ite_eq_left hk0, ite_eq_left hk0]
      · rw [ite_eq_right hk0, ite_eq_right hk0]
        dsimp only
        have hdeg' : (n == 0 || decide (pos + neg > n) || decide (n0 > n) ||
            decide (max pos (max neg (n - (pos + neg))) ≥ n)) = true := by
          simp only [Bool.or_eq_true] at hdeg ⊢
          rcases hdeg with (h1 | h2) | h3
          · exact Or.inl (Or.inl (Or.inl h1))
          · exact Or.inl (Or.inl (Or.inr h2))
          · exact Or.inr h3
        rw [ite_eq_left hdeg']; simp
    · rw [ite_eq_right hdeg]
      set hJ : ℚ := (NoiseDist.sparseTernary pos neg).jointMinEntropyBits n prec
      have hstHit : ∀ (fuel kCur rP rM rZ : ℕ) (acc : ℚ) (bOpt : Option ℕ),
          kCur ≤ n0 → n0 < kCur + fuel →
          (∀ r : ℕ, NoiseDist.sparseTernarySubsetMinLoop prec (kCur + r) pos neg (n - (pos + neg)) 0 =
            NoiseDist.sparseTernarySubsetMinLoop prec r rP rM rZ acc) →
          ∃ m : ℕ, DualProvable.scanSparseTernaryMaxSplit n prec targetBits log2GammaLo hJ
            kCur rP rM rZ acc bOpt fuel = some m ∧ n0 + n1 ≤ m := by
        intro fuel
        induction fuel with
        | zero => intro kCur _ _ _ _ _ h1 h2 _; omega
        | succ f ih =>
          intro kCur rP rM rZ acc bOpt hk1 hk2 hinv
          unfold DualProvable.scanSparseTernaryMaxSplit
          by_cases heq : kCur = n0
          · subst heq
            have hEqSub : (if kCur == 0 then (0 : ℚ) else max ((kCur : ℚ) * hJ) acc) =
                (NoiseDist.sparseTernary pos neg).subsetMinEntropyLowerBits n kCur prec := by
              unfold NoiseDist.subsetMinEntropyLowerBits
              by_cases hk0 : (kCur == 0) = true
              · rw [ite_eq_left hk0, ite_eq_left hk0]
              · rw [ite_eq_right hk0, ite_eq_right hk0]
                dsimp only
                have hnotDeg : ¬ (n == 0 || decide (pos + neg > n) || decide (kCur > n) ||
                    decide (max pos (max neg (n - (pos + neg))) ≥ n)) = true := by
                  intro hc
                  apply hdeg
                  simp only [Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
                  rcases hc with ((h1 | h2) | h3) | h4
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inl (Or.inr h2)
                  · omega
                  · exact Or.inr h4
                rw [ite_eq_right hnotDeg]
                have hacc : NoiseDist.sparseTernarySubsetMinLoop prec kCur pos neg (n - (pos + neg)) 0 = acc := by
                  simpa [NoiseDist.sparseTernarySubsetMinLoop] using hinv 0
                rw [hacc]
            have hBelow' : (if kCur == 0 then (0 : ℚ) else max ((kCur : ℚ) * hJ) acc) +
                (n1 : ℚ) * log2GammaLo < targetBits := by
              rw [hEqSub, ← hxs]; exact hBelow
            obtain ⟨mMid, hmid, hgeMid⟩ := updateMaxSubsetSplit_spec hlgPos hsplit hBelow' bOpt
            obtain ⟨m1, h1, hle1⟩ := hstPres hJ f (kCur + 1) _ _ _ mMid _ _ hmid
            exact ⟨m1, h1, le_trans hgeMid hle1⟩
          · refine ih (kCur + 1) _ _ _ _ _ (by omega) (by omega) (fun r => ?_)
            have h1 := hinv (r + 1)
            rw [show kCur + (r + 1) = (kCur + 1) + r by omega] at h1
            rw [h1]
            rfl
      exact hstHit (n + 1) 0 pos neg (n - (pos + neg)) 0 none (Nat.zero_le n0) (by omega)
        (fun r => by simp)
  | discreteGaussian s μ =>
    exact hlinHit _ (n + 1) 0 none (Nat.zero_le n0) (by omega) (by rw [hxs]; exact le_rfl)
  | discreteGaussianAlpha α q μ =>
    exact hlinHit _ (n + 1) 0 none (Nat.zero_le n0) (by omega) (by rw [hxs]; exact le_rfl)
  | uniform a b =>
    exact hlinHit _ (n + 1) 0 none (Nat.zero_le n0) (by omega) (by rw [hxs]; exact le_rfl)
  | centeredBinomial η =>
    exact hlinHit _ (n + 1) 0 none (Nat.zero_le n0) (by omega) (by rw [hxs]; exact le_rfl)
  | tUniform b =>
    exact hlinHit _ (n + 1) 0 none (Nat.zero_le n0) (by omega) (by rw [hxs]; exact le_rfl)
  | sparseBinomial η hw =>
    refine hlinHit _ (n + 1) 0 none (Nat.zero_le n0) (by omega) ?_
    rw [hxs]
    by_cases hk0 : n0 = 0
    · subst hk0; simp [NoiseDist.subsetMinEntropyLowerBits]
    · simp only [NoiseDist.subsetMinEntropyLowerBits, beq_iff_eq, hk0, ↓reduceIte]
      have hnotGt : ¬ (n0 > n) := by omega
      by_cases hdeg : (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true
      · have hdeg' : (n == 0 || η == 0 || hw == 0 || decide (hw > n) || decide (n0 > n)) = true := by
          simp [hdeg]
        rw [ite_eq_left hdeg']
        unfold NoiseDist.jointMinEntropyBits; dsimp only
        rw [ite_eq_left hdeg]; simp
      · have hdeg' : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n) || decide (n0 > n)) = true := by
          simp [hdeg, hnotGt]
        rw [ite_eq_right hdeg']
        by_cases htc : 4 ^ η ≤ choose (2 * η) η
        · rw [ite_eq_left htc]
          unfold NoiseDist.jointMinEntropyBits; dsimp only
          rw [ite_eq_right hdeg, ite_eq_left htc]; simp
        · rw [ite_eq_right htc]
          by_cases hpk : (hw == n && decide (1 ≤ ((choose (2 * η) (η - 1) : ℕ) : ℚ) / ((4 ^ η - choose (2 * η) η : ℕ) : ℚ))) = true
          · rw [ite_eq_left hpk]
            unfold NoiseDist.jointMinEntropyBits; dsimp only
            rw [ite_eq_right hdeg, ite_eq_right htc, ite_eq_left hpk]; simp
          · rw [ite_eq_right hpk]
            exact le_max_left _ _
  | blockBinary nb bl =>
    refine hlinHit _ (n + 1) 0 none (Nat.zero_le n0) (by omega) ?_
    rw [hxs]
    by_cases hk0 : n0 = 0
    · subst hk0; simp [NoiseDist.subsetMinEntropyLowerBits]
    · simp only [NoiseDist.subsetMinEntropyLowerBits, beq_iff_eq, hk0, ↓reduceIte]
      have hnotGt : ¬ (n0 > n) := by omega
      by_cases hdeg : (n == 0 || nb == 0 || decide (bl ≤ 1) || nb * bl != n) = true
      · have hdeg' : (n == 0 || nb == 0 || decide (bl ≤ 1) || nb * bl != n || decide (n0 > n)) = true := by
          simp [hdeg]
        rw [ite_eq_left hdeg']
        unfold NoiseDist.jointMinEntropyBits; dsimp only
        rw [ite_eq_left hdeg]; simp
      · have hdeg' : ¬ (n == 0 || nb == 0 || decide (bl ≤ 1) || nb * bl != n || decide (n0 > n)) = true := by
          simp [hdeg, hnotGt]
        rw [ite_eq_right hdeg']
        exact le_max_left _ _
  | blockTernary nb bl =>
    refine hlinHit _ (n + 1) 0 none (Nat.zero_le n0) (by omega) ?_
    rw [hxs]
    by_cases hk0 : n0 = 0
    · subst hk0; simp [NoiseDist.subsetMinEntropyLowerBits]
    · simp only [NoiseDist.subsetMinEntropyLowerBits, beq_iff_eq, hk0, ↓reduceIte]
      have hnotGt : ¬ (n0 > n) := by omega
      by_cases hdeg : (n == 0 || nb == 0 || bl == 0 || nb * bl != n) = true
      · have hdeg' : (n == 0 || nb == 0 || bl == 0 || nb * bl != n || decide (n0 > n)) = true := by
          simp [hdeg]
        rw [ite_eq_left hdeg']
        unfold NoiseDist.jointMinEntropyBits; dsimp only
        rw [ite_eq_left hdeg]; simp
      · have hdeg' : ¬ (n == 0 || nb == 0 || bl == 0 || nb * bl != n || decide (n0 > n)) = true := by
          simp [hdeg, hnotGt]
        rw [ite_eq_right hdeg']
        exact le_max_left _ _

/-- **Sparse-Secret `k`-Subset Min-Entropy, All-31-Model, Boundary-Complete (`∀ m ≥ 1`,
`∀ n0 + n1 ≤ p.n`, `∀ β ≥ 2`) Soundness of `DualProvable.certifyProvableDualGenFFTSubsetComplete`
(`Li–Wang–Wang 2026`, `ePrint 2026/2186`, Theorem 2)**:
Uses `subsetMinEntropyLowerBits_le_subsetMinEntropyLowerReal` + `O(p.n)` exact `maxSubsetSplitOpt`
+ `unboundedBetaCutoff` / `unboundedCostBlockLower` across ALL 31 `RedCostModel`s! -/
theorem certifyProvableDualGenFFTSubsetComplete_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits : ℚ}
    {prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : 1 ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim → m ≤ mLim)
    (hsplit : n0 + n1 ≤ (rawParams.normalize prec).n)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m + ((rawParams.normalize prec).n - (n0 + n1)))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTSubsetComplete
      rawParams model targetBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTSubsetCostLowerReal model p.xs m p.n p.q gamma beta n0 n1
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
  set p := rawParams.normalize prec
  set gamma : ℕ := if p.q % 2 == 1 then 2 else 3
  let mMin : ℕ := 1
  set mMidMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
  set hasTail : Bool := DualProvable.dualHasTail p.m p.n
  have hgammaGe2 : 2 ≤ gamma := by dsimp only [gamma]; split_ifs <;> omega
  unfold DualProvable.certifyProvableDualGenFFTSubsetComplete at hcert
  dsimp only at hcert
  by_cases hbad : (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4) = true
  · change (if (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4) = true then false else _) = true at hcert
    rw [ite_eq_left hbad] at hcert; exact absurd hcert (by decide)
  change (if (p.n < 8 || (mMidMax < mMin && !hasTail) || p.q < 4) = true then false else _) = true at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
  have hq4 : 4 ≤ p.q := hbad.2
  set log2GammaI := Interval.log2 (Interval.ofNat gamma) prec
  by_cases hlgBad : log2GammaI.lo ≤ 0
  · change (if log2GammaI.lo ≤ 0 then false else _) = true at hcert
    rw [ite_eq_left hlgBad] at hcert; exact absurd hcert (by decide)
  change (if log2GammaI.lo ≤ 0 then false else _) = true at hcert
  rw [ite_eq_right hlgBad] at hcert
  have hlgPos : (0 : ℚ) < log2GammaI.lo := not_le.mp hlgBad
  set logQ := Interval.logRat (p.q : ℚ) prec
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogQC : logQ.Contains (Real.log (p.q : ℝ)) := logRat_contains (p.q : ℚ) hqPosQ prec
  set sigmaEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set sigmaSI := p.xs.stddevInterval p.n prec
  by_cases hsigBad : (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true
  · change (if (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true then false else _) = true at hcert
    rw [ite_eq_left hsigBad] at hcert; exact absurd hcert (by decide)
  change (if (decide (sigmaEI.lo ≤ 0) || decide (sigmaSI.lo ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hgammaPosQ : (0 : ℚ) < (Interval.ofNat gamma).lo := by
    simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < gamma by omega)
  have hlog2GammaC : log2GammaI.Contains (Real.log (gamma : ℝ) / Real.log 2) :=
    (ofNat_contains gamma).log2 hgammaPosQ prec
  -- If `subsetMinEntropyLowerBits + n1 * log2GammaI.lo ≥ targetBits`, discharge directly!
  by_cases hfgOk : targetBits ≤ p.xs.subsetMinEntropyLowerBits p.n n0 prec + (n1 : ℚ) * log2GammaI.lo
  · have hsubLe := subsetMinEntropyLowerBits_le_subsetMinEntropyLowerReal p.xs p.n n0 prec hvarS
    have hn1Le : (((n1 : ℚ) * log2GammaI.lo : ℚ) : ℝ) ≤ (n1 : ℝ) * (Real.log (gamma : ℝ) / Real.log 2) := by
      rw [Rat.cast_mul, Rat.cast_natCast]
      exact mul_le_mul_of_nonneg_left hlog2GammaC.1 (Nat.cast_nonneg n1)
    have hfgR : (targetBits : ℝ) ≤
        ((p.xs.subsetMinEntropyLowerBits p.n n0 prec + (n1 : ℚ) * log2GammaI.lo : ℚ) : ℝ) := by
      exact_mod_cast hfgOk
    rw [Rat.cast_add] at hfgR
    unfold provableDualGenFFTSubsetCostLowerReal
    exact le_trans (by linarith) (le_max_of_le_right (le_max_left _ _))
  -- Otherwise `maxSubsetSplitOpt` MUST return `some nSplitMax` with `n0 + n1 ≤ nSplitMax`!
  obtain ⟨nSplitMax, hmaxEq, hnSplitLe⟩ :=
    maxSubsetSplitOpt_spec p.xs p.n prec hlgPos hsplit (not_le.mp hfgOk)
  dsimp only [p] at hmaxEq
  rw [hmaxEq] at hcert
  dsimp only at hcert
  set varEI := Interval.mulRound sigmaEI sigmaEI prec
  set varSI := Interval.mulRound sigmaSI sigmaSI prec
  set needExp : ℚ := targetBits - (Interval.point 6).hi
  set n2Min : ℕ := p.n - nSplitMax
  set nSplit : ℕ := n0 + n1
  have hn2Le : n2Min ≤ p.n - nSplit := by dsimp only [n2Min, nSplit]; omega
  by_cases hgeCut : model.unboundedBetaCutoff targetBits ≤ beta
  · have hbkz : (targetBits : ℝ) ≤ log2CostReal model beta (m + (p.n - nSplit)) :=
      log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut _
    unfold provableDualGenFFTSubsetCostLowerReal
    exact le_trans hbkz (le_max_left _ _)
  have hltCut : beta < model.unboundedBetaCutoff targetBits := not_le.mp hgeCut
  set bCut := model.unboundedBetaCutoff targetBits
  rw [ite_eq_right (by omega : ¬ bCut ≤ 2)] at hcert
  set maxBeta := bCut - 1
  have hbetaLeMax : beta ≤ maxBeta := by omega
  have hCheckAtSound : ∀ (mLo : ℕ) (volRatioLo : ℚ) (bLim : ℕ),
      1 ≤ mLo + n2Min → mLo ≤ m → (0 : ℚ) ≤ volRatioLo →
      (volRatioLo : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) →
      beta ≤ bLim →
      (if needExp ≤ 0 then true
       else if bLim < 2 then true
       else
         let mMinDim := mLo + n2Min
         let elatSq := Interval.add (Interval.scaleNonneg (mLo : ℚ) varEI) (Interval.scaleNonneg (n2Min : ℚ) varSI)
         let denom := Interval.scaleNonneg 2 (Interval.mulRound Interval.pi elatSq prec)
         if denom.lo ≤ 0 then false
         else
           let sSplitSq := Interval.divPos
             (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denom prec
           if sSplitSq.lo ≤ 0 then false
           else
             let grid : List (ℚ × ℚ) :=
               List.ofFn fun (j : Fin 16) =>
                 let fracHi : ℚ := ((j.val + 1 : ℕ) : ℚ) / 16
                 let fracLo : ℚ := (j.val : ℚ) / 16
                 let sHiSqHi : ℚ := fracHi * sSplitSq.hi
                 let logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
                 let log2NLo : ℚ := (Interval.point 6).lo + fracLo * needExp
                 (log2NLo, logSHi)
             DualProvable.checkDualMcmcBetaRangeFrom2 model targetBits mMinDim volRatioLo logQ grid bLim prec) = true →
      (targetBits : ℝ) ≤ provableDualGenFFTSubsetCostLowerReal model p.xs m p.n p.q gamma beta n0 n1
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s := by
    intro mLo volRatioLo bLim hmDim1 hmLoM hvolNn hvolLe hbetaLeBLim hmCheck
    by_cases hneed : needExp ≤ 0
    · have htLe6 : (targetBits : ℝ) ≤ 6 := by
        have h1 : (needExp : ℝ) ≤ 0 := by exact_mod_cast hneed
        have h2 : (needExp : ℝ) = (targetBits : ℝ) - 6 := by
          simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
        linarith
      have htermNn : 0 ≤ 2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
          ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
        have := Real.pi_pos; have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
      have hmcmcNn := mcmcOverheadReal_nonneg (m + (p.n - nSplit)) (p.n - nSplit) p.q beta s
      unfold provableDualGenFFTSubsetCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    rw [ite_eq_right hneed] at hmCheck
    have hneedPosR : (0 : ℝ) < (needExp : ℝ) := by exact_mod_cast (not_le.mp hneed)
    rw [ite_eq_right (by omega : ¬ bLim < 2)] at hmCheck
    dsimp only at hmCheck
    set mMinDim := mLo + n2Min
    have hmDimLe : mMinDim ≤ m + (p.n - nSplit) := by omega
    set elatSqI := Interval.add (Interval.scaleNonneg (mLo : ℚ) varEI) (Interval.scaleNonneg (n2Min : ℚ) varSI)
    set denomI := Interval.scaleNonneg 2 (Interval.mulRound Interval.pi elatSqI prec)
    by_cases hden : denomI.lo ≤ 0
    · rw [ite_eq_left hden] at hmCheck; simp at hmCheck
    rw [ite_eq_right hden] at hmCheck
    have hdenPosQ : (0 : ℚ) < denomI.lo := not_le.mp hden
    set sSplitSqI := Interval.divPos (Interval.mulRound (Interval.point needExp) Interval.ln2 prec) denomI prec
    by_cases hsq : sSplitSqI.lo ≤ 0
    · rw [ite_eq_left hsq] at hmCheck; simp at hmCheck
    rw [ite_eq_right hsq] at hmCheck
    have hsqPosQ : (0 : ℚ) < sSplitSqI.lo := not_le.mp hsq
    have hsigEC : sigmaEI.Contains (p.xe.stddevReal (p.m.getD p.n)) :=
      stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
    have hsigSC : sigmaSI.Contains (p.xs.stddevReal p.n) :=
      stddevInterval_contains p.xs p.n prec hvarS
    have hvarEC : varEI.Contains ((p.xe.stddevReal (p.m.getD p.n)) ^ 2) := by
      rw [sq]; exact hsigEC.mulRound hsigEC prec
    have hvarSC : varSI.Contains ((p.xs.stddevReal p.n) ^ 2) := by
      rw [sq]; exact hsigSC.mulRound hsigSC prec
    set elatSqMinR : ℝ := (mLo : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
      (n2Min : ℝ) * (p.xs.stddevReal p.n) ^ 2
    have helatMono : elatSqMinR ≤ (m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
        ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2 := by
      have hmR : (mLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmLoM
      have hn2R : (n2Min : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) := by exact_mod_cast hn2Le
      have hmul1 := mul_le_mul_of_nonneg_right hmR (sq_nonneg (p.xe.stddevReal (p.m.getD p.n)))
      have hmul2 := mul_le_mul_of_nonneg_right hn2R (sq_nonneg (p.xs.stddevReal p.n))
      dsimp only [elatSqMinR]; linarith
    have helatSqC : elatSqI.Contains elatSqMinR := by
      have h1 := hvarEC.scaleNonneg (Nat.cast_nonneg mLo)
      have h2 := hvarSC.scaleNonneg (Nat.cast_nonneg n2Min)
      simpa only [elatSqMinR, Rat.cast_natCast] using h1.add h2
    have hdenC : denomI.Contains (2 * Real.pi * elatSqMinR) := by
      have h1 := (pi_contains.mulRound helatSqC prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      simpa only [Rat.cast_ofNat, mul_assoc] using h1
    have hdenPosR : 0 < 2 * Real.pi * elatSqMinR :=
      lt_of_lt_of_le (by exact_mod_cast hdenPosQ) hdenC.1
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set sSplitSqR : ℝ := (needExp : ℝ) * Real.log 2 / (2 * Real.pi * elatSqMinR)
    have hdivC : sSplitSqI.Contains sSplitSqR :=
      ((point_contains needExp).mulRound ln2_contains prec).divPos hdenC hdenPosQ prec
    have hsSplitPosR : 0 < sSplitSqR := div_pos (mul_pos hneedPosR hln2Pos) hdenPosR
    have hsqHiPosQ : (0 : ℚ) < sSplitSqI.hi := by
      have hle : (sSplitSqI.lo : ℝ) ≤ (sSplitSqI.hi : ℝ) := le_trans hdivC.1 hdivC.2
      exact lt_of_lt_of_le hsqPosQ (by exact_mod_cast hle)
    have hneedEq : (needExp : ℝ) = (targetBits : ℝ) - 6 := by
      simp only [needExp, Interval.point, Rat.cast_sub, Rat.cast_ofNat]
    by_cases hsGe : sSplitSqR ≤ s ^ 2
    · have hmul : (needExp : ℝ) * Real.log 2 ≤ 2 * Real.pi * elatSqMinR * s ^ 2 := by
        have := (div_le_iff₀ hdenPosR).mp hsGe; linarith
      have hexpGe : (needExp : ℝ) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 :=
        (le_div_iff₀ hln2Pos).mpr hmul
      have hexpMono : 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 ≤
          2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
            ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ hln2Pos.le
        have := Real.pi_pos
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helatMono (by positivity)) (sq_nonneg s)
      have hmcmcNn := mcmcOverheadReal_nonneg (m + (p.n - nSplit)) (p.n - nSplit) p.q beta s
      unfold provableDualGenFFTSubsetCostLowerReal
      exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
    · have hsLt : s ^ 2 < sSplitSqR := not_le.mp hsGe
      set ratio : ℝ := 16 * s ^ 2 / sSplitSqR
      have hratioNn : 0 ≤ ratio := div_nonneg (mul_nonneg (by norm_num) (sq_nonneg s)) hsSplitPosR.le
      have hratioLt : ratio < 16 := by dsimp only [ratio]; rw [div_lt_iff₀ hsSplitPosR]; linarith
      set j : ℕ := Nat.floor ratio
      have hjLt : j < 16 := (Nat.floor_lt hratioNn).mpr hratioLt
      have hjLe : (j : ℝ) ≤ ratio := Nat.floor_le hratioNn
      have hjGt : ratio < ((j + 1 : ℕ) : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ratio
      rcases checkDualMcmcBetaRangeFrom2_allModels_sound (by omega) hbetaLo hbetaLeBLim hmDimLe hmCheck with hbkz | ⟨logDLo, hlogDC, hGrid⟩
      · unfold provableDualGenFFTSubsetCostLowerReal
        exact le_trans hbkz (le_max_left _ _)
      · set fracHi : ℚ := ((j + 1 : ℕ) : ℚ) / 16
        set fracLo : ℚ := (j : ℚ) / 16
        set sHiSqHi : ℚ := fracHi * sSplitSqI.hi
        set logSHi : ℚ := (1 / 2 : ℚ) * (Interval.logRat sHiSqHi prec).hi
        set log2NLo : ℚ := (Interval.point 6).lo + fracLo * needExp
        have hmem : (log2NLo, logSHi) ∈ List.ofFn (fun (idx : Fin 16) =>
            (((Interval.point 6).lo + ((idx.val : ℚ) / 16) * needExp),
             (1 / 2 : ℚ) * (Interval.logRat ((((idx.val + 1 : ℕ) : ℚ) / 16) * sSplitSqI.hi) prec).hi)) :=
          List.mem_ofFn.mpr ⟨⟨j, hjLt⟩, rfl⟩
        have hpair := hGrid (log2NLo, logSHi) hmem
        have hsHiPosQ : (0 : ℚ) < sHiSqHi := mul_pos (by positivity) hsqHiPosQ
        have hlogS : Real.log s ≤ (logSHi : ℝ) := by
          have hs2Lt : s ^ 2 < (fracHi : ℝ) * sSplitSqR := by
            have h1 : 16 * s ^ 2 < ((j + 1 : ℕ) : ℝ) * sSplitSqR := (div_lt_iff₀ hsSplitPosR).mp hjGt
            have hfEq : (fracHi : ℝ) = ((j + 1 : ℕ) : ℝ) / 16 := by
              simp only [fracHi, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
            rw [hfEq]; linarith
          have hs2Le : s ^ 2 ≤ (sHiSqHi : ℝ) := by
            calc s ^ 2 ≤ (fracHi : ℝ) * sSplitSqR := hs2Lt.le
              _ ≤ (fracHi : ℝ) * (sSplitSqI.hi : ℝ) :=
                mul_le_mul_of_nonneg_left hdivC.2 (by exact_mod_cast (show (0 : ℚ) ≤ fracHi by positivity))
              _ = (sHiSqHi : ℝ) := by simp [sHiSqHi]
          have hlogPow : 2 * Real.log s ≤ Real.log (sHiSqHi : ℝ) := by
            have h1 := Real.log_le_log (sq_pos_of_pos hsPos) hs2Le
            rwa [Real.log_pow, Nat.cast_ofNat] at h1
          have hlogRatC := (logRat_contains sHiSqHi hsHiPosQ prec).2
          simp only [logSHi, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
          linarith
        have hmcmcLe := mcmcPrefixClosedLog2_le_real hmDim1 hmDimLe hvolNn hvolLe hlogDC (by omega) hlogQC hlogS
        have hexpLo : (fracLo : ℝ) * (needExp : ℝ) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 := by
          have h1 : (j : ℝ) * sSplitSqR ≤ 16 * s ^ 2 := (le_div_iff₀ hsSplitPosR).mp hjLe
          have hfEq : (fracLo : ℝ) = (j : ℝ) / 16 := by
            simp only [fracLo, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          have h2 : (fracLo : ℝ) * sSplitSqR ≤ s ^ 2 := by rw [hfEq]; linarith
          have h3 : (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) ≤ 2 * Real.pi * elatSqMinR * s ^ 2 := by
            have := mul_le_mul_of_nonneg_left h2 hdenPosR.le
            dsimp only [sSplitSqR] at this
            have hcancel : 2 * Real.pi * elatSqMinR * ((fracLo : ℝ) * ((needExp : ℝ) * Real.log 2 / (2 * Real.pi * elatSqMinR))) =
                (fracLo : ℝ) * ((needExp : ℝ) * Real.log 2) := by
              rw [mul_left_comm, mul_div_cancel₀ _ hdenPosR.ne']
            linarith
          rw [le_div_iff₀ hln2Pos]; linarith
        have hexpMono : 2 * Real.pi * elatSqMinR * s ^ 2 / Real.log 2 ≤
            2 * Real.pi * ((m : ℝ) * (p.xe.stddevReal (p.m.getD p.n)) ^ 2 +
              ((p.n - nSplit : ℕ) : ℝ) * (p.xs.stddevReal p.n) ^ 2) * s ^ 2 / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ hln2Pos.le
          have := Real.pi_pos
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left helatMono (by positivity)) (sq_nonneg s)
        have hpairR : (targetBits : ℝ) ≤ (log2NLo : ℝ) +
            ((DualProvable.mcmcPrefixClosedLog2 mMinDim volRatioLo logDLo logQ logSHi : ℚ) : ℝ) := by
          exact_mod_cast hpair
        have hlog2NLoEq : (log2NLo : ℝ) = 6 + (fracLo : ℝ) * (needExp : ℝ) := by
          simp only [log2NLo, Interval.point, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
        unfold provableDualGenFFTSubsetCostLowerReal
        exact le_trans (by linarith) (le_max_of_le_right (le_max_of_le_right le_rfl))
  have ⟨hmidOk, htailOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hmInMid : m ≤ 2 * p.n
  · have hmLeMidMax : m ≤ mMidMax := by
      dsimp only [mMidMax]
      cases hpm : p.m with
      | none => exact hmInMid
      | some mLim => exact le_min (hmCap mLim hpm) hmInMid
    rcases allBlocksInRange_eq_true hmidOk hmMin hmLeMidMax with ⟨mLo, mHi, _, hmLoM, hmMHi, _, hmCheck⟩
    have hvolLe : (((n2Min : ℚ) / ((mHi + n2Min : ℕ) : ℚ) : ℚ) : ℝ) ≤
        ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) := by
      set n2 := p.n - nSplit
      have hpos1 : (0 : ℝ) < ((m + n2Min : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n2Min by omega)
      have hpos2 : (0 : ℝ) < ((m + n2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n2 by omega)
      simp only [Rat.cast_div, Rat.cast_natCast]
      have hstep1 : (n2Min : ℝ) / ((mHi + n2Min : ℕ) : ℝ) ≤ (n2Min : ℝ) / ((m + n2Min : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n2Min) hpos1 (by exact_mod_cast (show m + n2Min ≤ mHi + n2Min by omega))
      have hstep2 : (n2Min : ℝ) / ((m + n2Min : ℕ) : ℝ) ≤ (n2 : ℝ) / ((m + n2 : ℕ) : ℝ) := by
        rw [div_le_div_iff₀ hpos1 hpos2]
        have hn2R : (n2Min : ℝ) ≤ (n2 : ℝ) := by exact_mod_cast hn2Le
        have hmNn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        push_cast; nlinarith
      exact le_trans hstep1 hstep2
    exact hCheckAtSound mLo ((n2Min : ℚ) / ((mHi + n2Min : ℕ) : ℚ)) (min maxBeta (mHi + p.n))
      (by omega) hmLoM (by positivity) hvolLe (by omega) hmCheck
  · have hmTail : 2 * p.n + 1 ≤ m := by omega
    have hhasTailTrue : DualProvable.dualHasTail (rawParams.normalize prec).m (rawParams.normalize prec).n = true := by
      unfold DualProvable.dualHasTail
      cases hpm : (rawParams.normalize prec).m with
      | none => rfl
      | some mLim =>
        have hle := hmCap mLim hpm
        have hpn : p.n = (rawParams.normalize prec).n := rfl
        exact decide_eq_true (by omega)
    rw [hhasTailTrue] at htailOk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at htailOk
    have hvol0 : ((0 : ℚ) : ℝ) ≤ ((p.n - nSplit : ℕ) : ℝ) / ((m + (p.n - nSplit) : ℕ) : ℝ) := by
      rw [Rat.cast_zero]; positivity
    exact hCheckAtSound (2 * p.n + 1) 0 maxBeta (by omega) hmTail le_rfl hvol0 hbetaLeMax htailOk

/-! ### Wave 26 — Exact Infinite-Theta (`ρ_r(ℤ) = ∑' k : ℤ, exp(-π (k / r)²)`) Corollaries -/

theorem provableDualCostLowerReal_mono_mcmc {p : LWEParams} {model : RedCostModel}
    {m nGuess beta guessMod : ℕ} {s m1 m2 : ℝ} (hle : m1 ≤ m2) :
    provableDualCostLowerReal p model m nGuess beta s guessMod m1 ≤
      provableDualCostLowerReal p model m nGuess beta s guessMod m2 := by
  unfold provableDualCostLowerReal
  exact max_le_max le_rfl (max_le_max le_rfl (max_le_max le_rfl (by linarith)))

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualLowerBound`**
(`Pouly–Shen 2023/1508` / `Qu–Xu 2025/859`): upgrades `certifyProvableDualLowerBound_sound`
from the 5-term `thetaZLowerReal` truncation to the full infinite discrete Gaussian theta series
`mcmcOverheadExactThetaReal` via `mcmcOverheadReal_le_exactTheta`. -/
theorem certifyProvableDualLowerBound_exactTheta_sound
    (rawParams : LWEParams) (model : RedCostModel) (targetBits : ℚ) (maxBeta : ℕ)
    (modSwitch : Bool) (smallSecretMod : Option ℕ) (prec : ℕ)
    (hprec : 10 ≤ prec)
    (hguard : model.progCGuard prec = true)
    (hcert : DualProvable.certifyProvableDualLowerBound
      rawParams model targetBits maxBeta modSwitch smallSecretMod prec = true) :
    let p := rawParams.normalize prec
    let mMin := p.n + 1
    let mMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
    let guessMod : ℕ :=
      if !modSwitch then p.q
      else match smallSecretMod with | some pMod => max 2 pMod | none => 2
    ∀ (m nGuess beta : ℕ) (s : ℝ),
      mMin ≤ m → m ≤ mMax →
      nGuess < p.n →
      40 ≤ beta → beta ≤ min maxBeta m →
      0 ≤ (p.xe.varianceInterval m prec).lo →
      1 ≤ p.q →
      0 < Real.exp ((((m - p.n : ℕ) : ℝ) / (m : ℝ)) * Real.log (p.q : ℝ)) -
          2 * Real.exp (1 / 2) * gaussianWidthSigmaEReal p m →
      provableDualSMinReal p m ≤ s →
      (targetBits : ℝ) ≤
        provableDualCostLowerReal p model m nGuess beta s guessMod
          (mcmcOverheadExactThetaReal m (p.n - nGuess) p.q beta s) := by
  intro p mMin mMax guessMod m nGuess beta s
    hmLo hmHi hng hbetaLo hbetaHi hvarE hq1 hgapPos hsGe
  exact le_trans
    (certifyProvableDualLowerBound_sound rawParams model targetBits maxBeta modSwitch
      smallSecretMod prec hprec hguard hcert m nGuess beta s
      hmLo hmHi hng hbetaLo hbetaHi hvarE hq1 hgapPos hsGe)
    (provableDualCostLowerReal_mono_mcmc
      (mcmcOverheadReal_le_exactTheta m (p.n - nGuess) p.q beta s))

/-- Exact infinite-theta cost lower bound for `ePrint 2026/2166` Theorem 8 using
`mcmcOverheadExactThetaReal` (`ρ_r(ℤ) = ∑' k : ℤ, exp(-π (k / r)²)`). -/
noncomputable def provableDualFFTUniversalExactThetaCostLowerReal (model : RedCostModel)
    (n q m beta nGuess nFft pMod : ℕ) (hMinPerCoord sigmaE s : ℝ) : ℝ :=
  max (log2CostReal model beta m)
    (max ((nGuess : ℝ) * hMinPerCoord +
          (nFft : ℝ) * (Real.log (pMod : ℝ) / Real.log 2))
      (5 + (2 * (m : ℝ) * Real.pi * s ^ 2 * sigmaE ^ 2 / Real.log 2) +
        mcmcOverheadExactThetaReal m (n - (nGuess + nFft)) q beta s))

theorem provableDualFFTUniversalCostLowerReal_le_exactTheta (model : RedCostModel)
    (n q m beta nGuess nFft pMod : ℕ) (hMinPerCoord sigmaE s : ℝ) :
    provableDualFFTUniversalCostLowerReal model n q m beta nGuess nFft pMod hMinPerCoord sigmaE s ≤
      provableDualFFTUniversalExactThetaCostLowerReal model n q m beta nGuess nFft pMod hMinPerCoord sigmaE s := by
  unfold provableDualFFTUniversalCostLowerReal provableDualFFTUniversalExactThetaCostLowerReal
  have hm := mcmcOverheadReal_le_exactTheta m (n - (nGuess + nFft)) q beta s
  exact max_le_max le_rfl (max_le_max le_rfl (by linarith))

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualFFTUniversalUnbounded`**
(`ePrint 2026/2166` Theorem 8): upgrades `certifyProvableDualFFTUniversalUnbounded_sound` to
the exact infinite discrete Gaussian theta series `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualFFTUniversalUnbounded_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m nGuess nFft pMod beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim →
      m ≤ mLim + (rawParams.normalize prec).n)
    (hsplit : nGuess + nFft ≤ (rawParams.normalize prec).n)
    (hpMod : 2 ≤ pMod)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTUniversalUnbounded
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTUniversalExactThetaCostLowerReal model p.n p.q m beta nGuess nFft pMod
        (hMinBits : ℝ) (p.xe.stddevReal (p.m.getD p.n)) s :=
  le_trans
    (certifyProvableDualFFTUniversalUnbounded_sound hprec hmMin hmCap hsplit hpMod hbetaLo
      hbetaM hvarE hsPos hcert)
    (provableDualFFTUniversalCostLowerReal_le_exactTheta model _ _ m beta nGuess nFft pMod _ _ s)

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualFFTUniversalAllM`**
(`ePrint 2026/2166` Theorem 8, all 31 models, unbounded `∀ m ≥ p.n + 1`): upgrades
`certifyProvableDualFFTUniversalAllM_sound` to `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualFFTUniversalAllM_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m nGuess nFft pMod beta : ℕ} {s : ℝ}
    {hMinReal : ℝ} (hMinLe : (hMinBits : ℝ) ≤ hMinReal)
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hsplit : nGuess + nFft ≤ (rawParams.normalize prec).n)
    (hpMod : 2 ≤ pMod)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTUniversalAllM
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTUniversalExactThetaCostLowerReal model p.n p.q m beta nGuess nFft pMod
        hMinReal (p.xe.stddevReal (p.m.getD p.n)) s :=
  le_trans
    (certifyProvableDualFFTUniversalAllM_sound hMinLe hprec hmMin hsplit hpMod hbetaLo
      hbetaM hvarE hsPos hcert)
    (provableDualFFTUniversalCostLowerReal_le_exactTheta model _ _ m beta nGuess nFft pMod _ _ s)

/-- Exact infinite-theta cost lower bound for General-Dual-Lattice Provable FFT
(`ePrint 2026/2186` Theorem 2) using `mcmcOverheadExactThetaReal`. -/
noncomputable def provableDualGenFFTExactThetaCostLowerReal (model : RedCostModel)
    (m n q gamma beta n0 n1 : ℕ) (hMinBits sigE sigS s : ℝ) : ℝ :=
  max (log2CostReal model beta (m + (n - (n0 + n1))))
    (max ((n0 : ℝ) * hMinBits + (n1 : ℝ) * (Real.log (gamma : ℝ) / Real.log 2))
      (6 + 2 * Real.pi * ((m : ℝ) * sigE ^ 2 + ((n - (n0 + n1) : ℕ) : ℝ) * sigS ^ 2) * s ^ 2 / Real.log 2 +
        mcmcOverheadExactThetaReal (m + (n - (n0 + n1))) (n - (n0 + n1)) q beta s))

theorem provableDualGenFFTCostLowerReal_le_exactTheta (model : RedCostModel)
    (m n q gamma beta n0 n1 : ℕ) (hMinBits sigE sigS s : ℝ) :
    provableDualGenFFTCostLowerReal model m n q gamma beta n0 n1 hMinBits sigE sigS s ≤
      provableDualGenFFTExactThetaCostLowerReal model m n q gamma beta n0 n1 hMinBits sigE sigS s := by
  unfold provableDualGenFFTCostLowerReal provableDualGenFFTExactThetaCostLowerReal
  have hm := mcmcOverheadReal_le_exactTheta (m + (n - (n0 + n1))) (n - (n0 + n1)) q beta s
  exact max_le_max le_rfl (max_le_max le_rfl (by linarith))

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualGenFFTComplete`**
(`ePrint 2026/2186` Theorem 2): upgrades `certifyProvableDualGenFFTComplete_sound` to the
full infinite discrete Gaussian theta series `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualGenFFTComplete_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : 1 ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim → m ≤ mLim)
    (hsplit : n0 + n1 ≤ (rawParams.normalize prec).n)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m + ((rawParams.normalize prec).n - (n0 + n1)))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTComplete
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTExactThetaCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s :=
  le_trans
    (certifyProvableDualGenFFTComplete_sound hprec hmMin hmCap hsplit hbetaLo hbetaM
      hvarE hvarS hsPos hcert)
    (provableDualGenFFTCostLowerReal_le_exactTheta model m _ _ _ beta n0 n1 _ _ _ s)

/-- Exact infinite-theta cost lower bound for the `k`-Subset Min-Entropy General-Dual-Lattice
Provable FFT Dual Attack (`ePrint 2026/2186` Theorem 2) using `mcmcOverheadExactThetaReal`. -/
noncomputable def provableDualGenFFTSubsetExactThetaCostLowerReal (model : RedCostModel)
    (xs : NoiseDist) (m n q gamma beta n0 n1 : ℕ) (sigE sigS s : ℝ) : ℝ :=
  max (log2CostReal model beta (m + (n - (n0 + n1))))
    (max (xs.subsetMinEntropyLowerReal n n0 + (n1 : ℝ) * (Real.log (gamma : ℝ) / Real.log 2))
      (6 + 2 * Real.pi * ((m : ℝ) * sigE ^ 2 + ((n - (n0 + n1) : ℕ) : ℝ) * sigS ^ 2) * s ^ 2 / Real.log 2 +
        mcmcOverheadExactThetaReal (m + (n - (n0 + n1))) (n - (n0 + n1)) q beta s))

theorem provableDualGenFFTSubsetCostLowerReal_le_exactTheta (model : RedCostModel)
    (xs : NoiseDist) (m n q gamma beta n0 n1 : ℕ) (sigE sigS s : ℝ) :
    provableDualGenFFTSubsetCostLowerReal model xs m n q gamma beta n0 n1 sigE sigS s ≤
      provableDualGenFFTSubsetExactThetaCostLowerReal model xs m n q gamma beta n0 n1 sigE sigS s := by
  unfold provableDualGenFFTSubsetCostLowerReal provableDualGenFFTSubsetExactThetaCostLowerReal
  have hm := mcmcOverheadReal_le_exactTheta (m + (n - (n0 + n1))) (n - (n0 + n1)) q beta s
  exact max_le_max le_rfl (max_le_max le_rfl (by linarith))

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualGenFFTSubsetComplete`**
(`ePrint 2026/2186` Theorem 2, all 31 models, sparse-secret `k`-subset min-entropy): upgrades
`certifyProvableDualGenFFTSubsetComplete_sound` to `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualGenFFTSubsetComplete_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits : ℚ}
    {prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : 1 ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim → m ≤ mLim)
    (hsplit : n0 + n1 ≤ (rawParams.normalize prec).n)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m + ((rawParams.normalize prec).n - (n0 + n1)))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTSubsetComplete
      rawParams model targetBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTSubsetExactThetaCostLowerReal model p.xs m p.n p.q gamma beta n0 n1
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s :=
  le_trans
    (certifyProvableDualGenFFTSubsetComplete_sound hprec hmMin hmCap hsplit hbetaLo hbetaM
      hvarE hvarS hsPos hcert)
    (provableDualGenFFTSubsetCostLowerReal_le_exactTheta model _ m _ _ _ beta n0 n1 _ _ s)

/-! ### Wave 27 — `noProg` & Complete Exact-Theta Corollaries for All Remaining `DualProvable` Certifiers -/

/-- **`hguard`-Free Soundness of `DualProvable.certifyProvableDualLowerBound`** (`prec ≥ 10`):
Automatically discharges `model.progCGuard prec = true` via `RedCostModel.progCGuard_eq_true`. -/
theorem certifyProvableDualLowerBound_noProg_sound
    (rawParams : LWEParams) (model : RedCostModel) (targetBits : ℚ) (maxBeta : ℕ)
    (modSwitch : Bool) (smallSecretMod : Option ℕ) (prec : ℕ)
    (hprec : 10 ≤ prec)
    (hcert : DualProvable.certifyProvableDualLowerBound
      rawParams model targetBits maxBeta modSwitch smallSecretMod prec = true) :
    let p := rawParams.normalize prec
    let mMin := p.n + 1
    let mMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
    let guessMod : ℕ :=
      if !modSwitch then p.q
      else match smallSecretMod with | some pMod => max 2 pMod | none => 2
    ∀ (m nGuess beta : ℕ) (s : ℝ),
      mMin ≤ m → m ≤ mMax →
      nGuess < p.n →
      40 ≤ beta → beta ≤ min maxBeta m →
      0 ≤ (p.xe.varianceInterval m prec).lo →
      1 ≤ p.q →
      0 < Real.exp ((((m - p.n : ℕ) : ℝ) / (m : ℝ)) * Real.log (p.q : ℝ)) -
          2 * Real.exp (1 / 2) * gaussianWidthSigmaEReal p m →
      provableDualSMinReal p m ≤ s →
      (targetBits : ℝ) ≤
        provableDualCostLowerReal p model m nGuess beta s guessMod
          (mcmcOverheadReal m (p.n - nGuess) p.q beta s) :=
  certifyProvableDualLowerBound_sound rawParams model targetBits maxBeta modSwitch
    smallSecretMod prec hprec (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hguard`-Free Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualLowerBound`**
(`prec ≥ 10`, `Pouly–Shen 2023/1508` / `Qu–Xu 2025/859`):
Automatically discharges `model.progCGuard prec = true` via `RedCostModel.progCGuard_eq_true`
and upgrades the MCMC overhead to the full infinite theta series `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualLowerBound_exactTheta_noProg_sound
    (rawParams : LWEParams) (model : RedCostModel) (targetBits : ℚ) (maxBeta : ℕ)
    (modSwitch : Bool) (smallSecretMod : Option ℕ) (prec : ℕ)
    (hprec : 10 ≤ prec)
    (hcert : DualProvable.certifyProvableDualLowerBound
      rawParams model targetBits maxBeta modSwitch smallSecretMod prec = true) :
    let p := rawParams.normalize prec
    let mMin := p.n + 1
    let mMax := match p.m with | none => 2 * p.n | some mLim => min mLim (2 * p.n)
    let guessMod : ℕ :=
      if !modSwitch then p.q
      else match smallSecretMod with | some pMod => max 2 pMod | none => 2
    ∀ (m nGuess beta : ℕ) (s : ℝ),
      mMin ≤ m → m ≤ mMax →
      nGuess < p.n →
      40 ≤ beta → beta ≤ min maxBeta m →
      0 ≤ (p.xe.varianceInterval m prec).lo →
      1 ≤ p.q →
      0 < Real.exp ((((m - p.n : ℕ) : ℝ) / (m : ℝ)) * Real.log (p.q : ℝ)) -
          2 * Real.exp (1 / 2) * gaussianWidthSigmaEReal p m →
      provableDualSMinReal p m ≤ s →
      (targetBits : ℝ) ≤
        provableDualCostLowerReal p model m nGuess beta s guessMod
          (mcmcOverheadExactThetaReal m (p.n - nGuess) p.q beta s) :=
  certifyProvableDualLowerBound_exactTheta_sound rawParams model targetBits maxBeta modSwitch
    smallSecretMod prec hprec (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- Exact infinite-theta cost lower bound for `ePrint 2026/2166` Theorem 8
(`provableDualFFTCostLowerReal`) using `mcmcOverheadExactThetaReal`
(`ρ_r(ℤ) = ∑' k : ℤ, exp(-π (k / r)²)`). -/
noncomputable def provableDualFFTExactThetaCostLowerReal (model : RedCostModel)
    (n q m beta nGuess nFft kSize pMod : ℕ) (sigmaE s : ℝ) : ℝ :=
  max (log2CostReal model beta m)
    (max ((nGuess : ℝ) * (Real.log (kSize : ℝ) / Real.log 2) +
          (nFft : ℝ) * (Real.log (pMod : ℝ) / Real.log 2))
      (5 + (2 * (m : ℝ) * Real.pi * s ^ 2 * sigmaE ^ 2 / Real.log 2) +
        mcmcOverheadExactThetaReal m (n - (nGuess + nFft)) q beta s))

theorem provableDualFFTCostLowerReal_le_exactTheta (model : RedCostModel)
    (n q m beta nGuess nFft kSize pMod : ℕ) (sigmaE s : ℝ) :
    provableDualFFTCostLowerReal model n q m beta nGuess nFft kSize pMod sigmaE s ≤
      provableDualFFTExactThetaCostLowerReal model n q m beta nGuess nFft kSize pMod sigmaE s := by
  unfold provableDualFFTCostLowerReal provableDualFFTExactThetaCostLowerReal
  have hm := mcmcOverheadReal_le_exactTheta m (n - (nGuess + nFft)) q beta s
  exact max_le_max le_rfl (max_le_max le_rfl (by linarith))

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualFFTLowerBound`**
(`ePrint 2026/2166` Theorem 8): upgrades `certifyProvableDualFFTLowerBound_sound` to
the full infinite discrete Gaussian theta series `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualFFTLowerBound_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits : ℚ}
    {maxBeta pMod kSize prec m nGuess nFft beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hmMax : m ≤ 2 * (rawParams.normalize prec).n)
    (hsplit : nGuess + nFft < (rawParams.normalize prec).n)
    (hbetaLo : 40 ≤ beta) (hbetaHi : beta ≤ min maxBeta m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTLowerBound
      rawParams model targetBits maxBeta pMod kSize prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTExactThetaCostLowerReal model p.n p.q m beta nGuess nFft kSize pMod
        (p.xe.stddevReal (p.m.getD p.n)) s :=
  le_trans
    (certifyProvableDualFFTLowerBound_sound hprec hmMin hmMax hsplit hbetaLo hbetaHi
      hvarE hsPos hcert)
    (provableDualFFTCostLowerReal_le_exactTheta model _ _ m beta nGuess nFft kSize pMod _ s)

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualFFTLowerBoundUnbounded`**
(`∀ β ≥ 40`, `ePrint 2026/2166` Theorem 8): upgrades `certifyProvableDualFFTLowerBoundUnbounded_sound`
to `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualFFTLowerBoundUnbounded_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits : ℚ}
    {pMod kSize prec m nGuess nFft beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hmMax : m ≤ 2 * (rawParams.normalize prec).n)
    (hsplit : nGuess + nFft < (rawParams.normalize prec).n)
    (hbetaLo : 40 ≤ beta)
    (hbetaM : beta ≤ m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTLowerBoundUnbounded
      rawParams model targetBits pMod kSize prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTExactThetaCostLowerReal model p.n p.q m beta nGuess nFft kSize pMod
        (p.xe.stddevReal (p.m.getD p.n)) s :=
  le_trans
    (certifyProvableDualFFTLowerBoundUnbounded_sound hprec hmMin hmMax hsplit hbetaLo hbetaM
      hvarE hsPos hcert)
    (provableDualFFTCostLowerReal_le_exactTheta model _ _ m beta nGuess nFft kSize pMod _ s)

/-- **Exact Infinite-Theta Truly Unbounded Soundness of
`DualProvable.certifyProvableDualFFTLowerBoundTrulyUnbounded`**
(`∀ β ≥ 2`, unbounded `m ≥ n + 1`, `ePrint 2026/2166` Theorem 8): upgrades
`certifyProvableDualFFTLowerBoundTrulyUnbounded_sound` to `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualFFTLowerBoundTrulyUnbounded_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits : ℚ}
    {pMod kSize prec m nGuess nFft beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n + 1 ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim →
      m ≤ mLim + (rawParams.normalize prec).n)
    (hsplit : nGuess + nFft < (rawParams.normalize prec).n)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m)
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualFFTLowerBoundTrulyUnbounded
      rawParams model targetBits pMod kSize prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      provableDualFFTExactThetaCostLowerReal model p.n p.q m beta nGuess nFft kSize pMod
        (p.xe.stddevReal (p.m.getD p.n)) s :=
  le_trans
    (certifyProvableDualFFTLowerBoundTrulyUnbounded_sound hprec hmMin hmCap hsplit hbetaLo hbetaM
      hvarE hsPos hcert)
    (provableDualFFTCostLowerReal_le_exactTheta model _ _ m beta nGuess nFft kSize pMod _ s)

theorem provableDualFFTUniversalExactThetaCostLowerReal_mono_entropy
    {model : RedCostModel} {n q m beta nGuess nFft pMod : ℕ}
    {h1 h2 sigmaE s : ℝ} (hle : h1 ≤ h2) :
    provableDualFFTUniversalExactThetaCostLowerReal model n q m beta nGuess nFft pMod h1 sigmaE s ≤
      provableDualFFTUniversalExactThetaCostLowerReal model n q m beta nGuess nFft pMod h2 sigmaE s := by
  unfold provableDualFFTUniversalExactThetaCostLowerReal
  apply max_le_max le_rfl
  apply max_le_max _ le_rfl
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg nGuess)
  linarith

theorem provableDualGenFFTExactThetaCostLowerReal_mono_entropy
    {model : RedCostModel} {m n q gamma beta n0 n1 : ℕ}
    {h1 h2 sigE sigS s : ℝ} (hle : h1 ≤ h2) :
    provableDualGenFFTExactThetaCostLowerReal model m n q gamma beta n0 n1 h1 sigE sigS s ≤
      provableDualGenFFTExactThetaCostLowerReal model m n q gamma beta n0 n1 h2 sigE sigS s := by
  unfold provableDualGenFFTExactThetaCostLowerReal
  apply max_le_max le_rfl
  apply max_le_max _ le_rfl
  have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n0)
  linarith

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualGenFFTLowerBound`**
(`ePrint 2026/2186` Theorem 2): upgrades `certifyProvableDualGenFFTLowerBound_sound` to
the full infinite discrete Gaussian theta series `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualGenFFTLowerBound_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {maxBeta prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n ≤ m)
    (hmMax : m ≤ match (rawParams.normalize prec).m with
      | none => 2 * (rawParams.normalize prec).n
      | some mLim => min mLim (2 * (rawParams.normalize prec).n))
    (hsplit : n0 + n1 < (rawParams.normalize prec).n)
    (hbetaLo : 40 ≤ beta)
    (hbetaHi : beta ≤ min maxBeta (m + ((rawParams.normalize prec).n - (n0 + n1))))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTLowerBound
      rawParams model targetBits maxBeta hMinBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTExactThetaCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s :=
  le_trans
    (certifyProvableDualGenFFTLowerBound_sound hprec hmMin hmMax hsplit hbetaLo hbetaHi
      hvarE hvarS hsPos hcert)
    (provableDualGenFFTCostLowerReal_le_exactTheta model m _ _ _ beta n0 n1 _ _ _ s)

/-- **Exact Infinite-Theta Soundness of `DualProvable.certifyProvableDualGenFFTLowerBoundUnbounded`**
(`∀ β ≥ 40`, `ePrint 2026/2186` Theorem 2): upgrades
`certifyProvableDualGenFFTLowerBoundUnbounded_sound` to `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualGenFFTLowerBoundUnbounded_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n ≤ m)
    (hmMax : m ≤ match (rawParams.normalize prec).m with
      | none => 2 * (rawParams.normalize prec).n
      | some mLim => min mLim (2 * (rawParams.normalize prec).n))
    (hsplit : n0 + n1 < (rawParams.normalize prec).n)
    (hbetaLo : 40 ≤ beta)
    (hbetaM : beta ≤ m + ((rawParams.normalize prec).n - (n0 + n1)))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTLowerBoundUnbounded
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTExactThetaCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s :=
  le_trans
    (certifyProvableDualGenFFTLowerBoundUnbounded_sound hprec hmMin hmMax hsplit hbetaLo hbetaM
      hvarE hvarS hsPos hcert)
    (provableDualGenFFTCostLowerReal_le_exactTheta model m _ _ _ beta n0 n1 _ _ _ s)

/-- **Exact Infinite-Theta Truly Unbounded Soundness of
`DualProvable.certifyProvableDualGenFFTLowerBoundTrulyUnbounded`**
(`∀ β ≥ 2`, unbounded `m ≥ n`, `ePrint 2026/2186` Theorem 2): upgrades
`certifyProvableDualGenFFTLowerBoundTrulyUnbounded_sound` to `mcmcOverheadExactThetaReal`. -/
theorem certifyProvableDualGenFFTLowerBoundTrulyUnbounded_exactTheta_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits hMinBits : ℚ}
    {prec m n0 n1 beta : ℕ} {s : ℝ}
    (hprec : 10 ≤ prec)
    (hmMin : (rawParams.normalize prec).n ≤ m)
    (hmCap : ∀ mLim : ℕ, (rawParams.normalize prec).m = some mLim → m ≤ mLim)
    (hsplit : n0 + n1 < (rawParams.normalize prec).n)
    (hbetaLo : 2 ≤ beta)
    (hbetaM : beta ≤ m + ((rawParams.normalize prec).n - (n0 + n1)))
    (hvarE : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval
      ((rawParams.normalize prec).m.getD (rawParams.normalize prec).n) prec).lo)
    (hvarS : 0 ≤ ((rawParams.normalize prec).xs.varianceInterval
      (rawParams.normalize prec).n prec).lo)
    (hsPos : 0 < s)
    (hcert : DualProvable.certifyProvableDualGenFFTLowerBoundTrulyUnbounded
      rawParams model targetBits hMinBits prec = true) :
    let p := rawParams.normalize prec
    let gamma : ℕ := if p.q % 2 == 1 then 2 else 3
    (targetBits : ℝ) ≤
      provableDualGenFFTExactThetaCostLowerReal model m p.n p.q gamma beta n0 n1 (hMinBits : ℝ)
        (p.xe.stddevReal (p.m.getD p.n)) (p.xs.stddevReal p.n) s :=
  le_trans
    (certifyProvableDualGenFFTLowerBoundTrulyUnbounded_sound hprec hmMin hmCap hsplit hbetaLo hbetaM
      hvarE hvarS hsPos hcert)
    (provableDualGenFFTCostLowerReal_le_exactTheta model m _ _ _ beta n0 n1 _ _ _ s)

end

end FormalProof4FHE.LWE.Estimator
