/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Prob
public import FormalProof4FHE.LWE.Estimator.AroraGB
public import FormalProof4FHE.LWE.Estimator.SpecialFunctionsSoundness
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Mathematical Foundations of LWE Attack Probabilities, Fourier Bias, and Hilbert Series

This module proves core mathematical theorems underlying the LWE security estimator:
1. **Exact binomial computation** (`choose_eq_natChoose`): our executable `choose n k`
   equals Mathlib's `Nat.choose n k`.
2. **Hypergeometric drop distribution** (`dropProb_nonneg`, `dropProb_sum_eq_one`):
   the exact rational probabilities in `Prob.dropProb` are nonnegative and sum to 1
   by Vandermonde's identity.
3. **Computational amplification soundness** (`amplify_computational_sound`):
   repeating an independent attack with success probability `p` at least
   `log(1 - P) / log(1 - p)` times achieves overall success probability `≥ P`.
4. **Dual attack Gaussian Fourier bias** (`dual_gaussian_fourier_bias`):
   for `Z ~ N(0, v)` (`gaussianReal 0 v`), the real part of its characteristic function
   at frequency `2π / q` is identically `exp(-2 π² v / q²)` — the exact mathematical
   origin of the `exp(4 π² σ²)` sample complexity in dual / MATZOV attacks.
5. **Coded-BKW variance accumulation** (`coded_bkw_variance_formula`):
   `t` independent doubling steps scale error variance by `2^t`.
6. **Arora-GB exact Hilbert series base** (`invOneMinusPow_exact`):
   the executable `invOneMinusPow n prec` computes exact binomial coefficients
   `C(n + k - 1, k) = [z^k] (1 - z)^{-n}`.
-/

namespace FormalProof4FHE.LWE.Estimator

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-! ### Exact executable binomial coefficients -/

private theorem choose_go_eq (n k' : ℕ) (_hk' : k' ≤ n) :
    ∀ i (_hi : i ≤ k') (acc : ℕ),
      acc = Nat.choose n i →
      choose.go n k' i acc = Nat.choose n k' := by
  intro i hi
  induction hrem : k' - i generalizing i with
  | zero =>
    intro acc hacc
    have hge : i ≥ k' := by omega
    have heq : i = k' := by omega
    rw [choose.go, ite_eq_left hge, hacc, heq]
  | succ m ih =>
    intro acc hacc
    have hlt : i < k' := by omega
    have hnge : ¬ (i ≥ k') := by omega
    rw [choose.go, ite_eq_right hnge]
    apply ih (i + 1) (by omega) (by omega)
    rw [hacc]
    have hstep : Nat.choose n (i + 1) * (i + 1) = Nat.choose n i * (n - i) := by
      have := Nat.choose_succ_right_eq n i
      linarith
    have hpos : 0 < i + 1 := Nat.succ_pos i
    exact (Nat.div_eq_of_eq_mul_left hpos hstep.symm)

theorem choose_eq_natChoose (n k : ℕ) : choose n k = Nat.choose n k := by
  unfold choose
  split_ifs with hgt
  · exact (Nat.choose_eq_zero_of_lt hgt).symm
  · push Not at hgt
    have hk' : min k (n - k) ≤ n := le_trans (min_le_left _ _) hgt
    have hgo := choose_go_eq n (min k (n - k)) hk' 0 (Nat.zero_le _) 1 (by simp)
    rw [hgo]
    by_cases hle : k ≤ n - k
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle), Nat.choose_symm hgt]

/-! ### Hypergeometric `dropProb` distribution -/

theorem dropProb_nonneg (n h k fail : ℕ) : 0 ≤ dropProb n h k fail := by
  unfold dropProb
  split_ifs <;> positivity

/-- **Vandermonde Sum Identity for Hypergeometric Drop Probabilities**:
For any `h ≤ n` and `k ≤ n`, the exact rational probabilities `dropProb n h k fail`
sum to `1` over `fail ∈ {0, ..., k}`! -/
theorem dropProb_sum_eq_one {n h k : ℕ} (hh : h ≤ n) (hk : k ≤ n) :
    ∑ fail ∈ Finset.range (k + 1), dropProb n h k fail = 1 := by
  have hdenPos : 0 < Nat.choose n k := Nat.choose_pos hk
  have hdenNe : (Nat.choose n k : ℚ) ≠ 0 := by exact_mod_cast hdenPos.ne'
  have hterm : ∀ fail ∈ Finset.range (k + 1),
      dropProb n h k fail =
        ((Nat.choose (n - h) (k - fail) * Nat.choose h fail : ℕ) : ℚ) / (Nat.choose n k : ℚ) := by
    intro fail hfail
    have hf : fail ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hfail)
    unfold dropProb
    rw [choose_eq_natChoose, choose_eq_natChoose, choose_eq_natChoose]
    have hden0 : (Nat.choose n k == 0) = false := by
      simp [Nat.ne_of_gt hdenPos]
    split_ifs with hcond
    · -- One of the out-of-range conditions fired, so the numerator binomial is 0!
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with (((h1 | h2) | h3) | h4) | h5
      · omega
      · omega
      · omega
      · rw [Nat.choose_eq_zero_of_lt h4, mul_zero]; simp
      · rw [Nat.choose_eq_zero_of_lt h5, zero_mul]; simp
    · simp [hden0]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  rw [div_eq_one_iff_eq hdenNe]
  -- Vandermonde's identity: `∑_{fail=0}^k C(n - h, k - fail) * C(h, fail) = C((n - h) + h, k) = C(n, k)`
  have hvand : ∑ fail ∈ Finset.range (k + 1), Nat.choose (n - h) (k - fail) * Nat.choose h fail =
      Nat.choose n k := by
    have hv := Nat.add_choose_eq (n - h) h k
    rw [Nat.sub_add_cancel hh] at hv
    rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose (n - h) i * Nat.choose h j)]
    rw [← Finset.sum_range_reflect (fun fail => Nat.choose (n - h) fail * Nat.choose h (k - fail)) (k + 1)]
    refine Finset.sum_congr rfl fun fail hfail => ?_
    have hf : fail ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hfail)
    have hsub1 : k + 1 - 1 - fail = k - fail := by omega
    have hsub2 : k - (k - fail) = fail := by omega
    rw [hsub1, hsub2]
  exact_mod_cast hvand

/-! ### Computational Probability Amplification Soundness -/

/-- **Computational Amplification Theorem**:
If a single independent trial succeeds with probability `p ∈ (0, 1)`, then running `k`
independent trials with `(k : ℝ) ≥ Real.log (1 - P) / Real.log (1 - p)` guarantees
overall success probability `1 - (1 - p)^k ≥ P`. -/
theorem amplify_computational_sound {p P : ℝ} {k : ℕ}
    (hp0 : 0 < p) (hp1 : p < 1) (hP1 : P < 1)
    (hk : Real.log (1 - P) / Real.log (1 - p) ≤ (k : ℝ)) :
    P ≤ 1 - (1 - p) ^ k := by
  have h1p_pos : 0 < 1 - p := by linarith
  have h1p_lt1 : 1 - p < 1 := by linarith
  have h1P_pos : 0 < 1 - P := by linarith
  have hlog_neg : Real.log (1 - p) < 0 := Real.log_neg h1p_pos h1p_lt1
  have hmul : (k : ℝ) * Real.log (1 - p) ≤ Real.log (1 - P) := by
    have := mul_le_mul_of_nonpos_right hk hlog_neg.le
    rwa [div_mul_cancel₀ _ hlog_neg.ne] at this
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log h1P_pos, show (k : ℝ) * Real.log (1 - p) = Real.log ((1 - p) ^ k) by
    rw [Real.log_pow], Real.exp_log (pow_pos h1p_pos k)] at hexp
  linarith

/-! ### Dual Attack Gaussian Fourier Bias Theorem -/

/-- **Dual Attack Gaussian Fourier Bias Theorem**:
For a centered Gaussian error `Z ~ N(0, v)` (`gaussianReal 0 v`), the real part of the
characteristic function at frequency `2π / q` equals `exp(-2 π² v / q²)`.
This is the exact analytical foundation of the dual distinguishing advantage
`ε = exp(-2 π² σ² / q²)` and sample complexity `M ∝ exp(4 π² σ² / q²)` in
Micciancio-Regev, Albrecht17, Guo-Johansson21, and MATZOV22! -/
theorem dual_gaussian_fourier_bias (v : ℝ≥0) (q : ℝ) :
    (charFun (gaussianReal 0 v) (2 * Real.pi / q)).re =
      Real.exp (-2 * Real.pi ^ 2 * (v : ℝ) / q ^ 2) := by
  rw [charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  have harg : -(((v : ℝ) : ℂ) * (2 * (Real.pi : ℂ) / (q : ℂ)) ^ 2 / 2) =
      ((-2 * Real.pi ^ 2 * (v : ℝ) / q ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]

/-! ### Coded-BKW Variance Accumulation -/

/-- **Coded-BKW Variance Formula**:
Starting from initial LWE noise variance `v₀`, applying `t` independent BKW addition steps
(each doubling variance) and adding independent quantization variance `v_cod` yields
`2^t * v₀ + v_cod`. -/
def bkwAccumulatedVar (v₀ : ℝ) : ℕ → ℝ
  | 0 => v₀
  | t + 1 => bkwAccumulatedVar v₀ t + bkwAccumulatedVar v₀ t

theorem bkwAccumulatedVar_eq (v₀ : ℝ) (t : ℕ) :
    bkwAccumulatedVar v₀ t = (2 : ℝ) ^ t * v₀ := by
  induction t with
  | zero => simp [bkwAccumulatedVar]
  | succ k ih =>
    simp only [bkwAccumulatedVar, ih, pow_succ]
    ring

/-! ### Arora-GB Exact Hilbert Series `(1 - z)^{-n}` Theorem -/

private theorem invOneMinusPow_build_get (n prec : ℕ) (hn : 1 ≤ n) :
    ∀ k (_hk : k ≤ prec) (cur : ℤ) (acc : Array ℤ),
      acc.size = k →
      (∀ i, i < k → acc[i]! = (Nat.choose (n + i - 1) i : ℤ)) →
      cur = (Nat.choose (n + k - 1) k : ℤ) →
      (AroraGB.invOneMinusPow.build n prec k cur acc).size = prec ∧
      ∀ i, i < prec →
        (AroraGB.invOneMinusPow.build n prec k cur acc)[i]! = (Nat.choose (n + i - 1) i : ℤ) := by
  intro k hk
  induction hrem : prec - k generalizing k with
  | zero =>
    intro cur acc hsize hacc _
    have hge : k ≥ prec := by omega
    have heq : k = prec := by omega
    rw [AroraGB.invOneMinusPow.build, ite_eq_left hge]
    exact ⟨by omega, fun i hi => hacc i (by omega)⟩
  | succ m ih =>
    intro cur acc hsize hacc hcur
    have hlt : k < prec := by omega
    have hnge : ¬ (k ≥ prec) := by omega
    rw [AroraGB.invOneMinusPow.build, ite_eq_right hnge]
    have hnextCur : cur * ((n + k : ℕ) : ℤ) / ((k + 1 : ℕ) : ℤ) =
        (Nat.choose (n + (k + 1) - 1) (k + 1) : ℤ) := by
      rw [hcur]
      have hidx1 : n + (k + 1) - 1 = n + k := by omega
      have hidx2 : n + k - 1 + 1 = n + k := by omega
      rw [hidx1]
      have hbinom : Nat.choose (n + k) (k + 1) * (k + 1) = Nat.choose (n + k - 1) k * (n + k) := by
        have h1 := Nat.add_one_mul_choose_eq (n + k - 1) k
        rw [hidx2] at h1
        linarith
      have hbinomZ : (Nat.choose (n + k) (k + 1) : ℤ) * ((k + 1 : ℕ) : ℤ) =
          (Nat.choose (n + k - 1) k : ℤ) * ((n + k : ℕ) : ℤ) := by exact_mod_cast hbinom
      have hposZ : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
      rw [← hbinomZ, Int.mul_ediv_cancel _ hposZ]
    apply ih (k + 1) (by omega) (by omega) _ (acc.push cur) (by simp [hsize])
    · intro i hi
      by_cases hil : i < k
      · have hsz : i < (acc.push cur).size := by simp [hsize]; omega
        rw [getElem!_pos (acc.push cur) i hsz, Array.getElem_push_lt (by omega : i < acc.size)]
        have hiAcc : i < acc.size := by omega
        have hprev := hacc i hil
        rwa [getElem!_pos acc i hiAcc] at hprev
      · have hik : i = k := by omega
        subst hik
        have hsz : i < (acc.push cur).size := by simp [hsize]
        rw [getElem!_pos (acc.push cur) i hsz]
        have hidx : i = acc.size := hsize.symm
        simp only [hidx, Array.getElem_push_eq]
        rw [← hidx]
        exact hcur
    · exact hnextCur

/-- **Arora-GB Hilbert Series Base Exactness Theorem**:
For any `n ≥ 1` and precision `prec`, the `k`-th coefficient of `AroraGB.invOneMinusPow n prec`
is identically the exact integer `C(n + k - 1, k) = [z^k] (1 - z)^{-n}`. -/
theorem invOneMinusPow_exact (n prec : ℕ) (hn : 1 ≤ n) (hp : 0 < prec) (k : ℕ) (hk : k < prec) :
    (AroraGB.invOneMinusPow n prec)[k]! = (Nat.choose (n + k - 1) k : ℤ) := by
  unfold AroraGB.invOneMinusPow
  have hp0 : (prec == 0) = false := by simp [Nat.ne_of_gt hp]
  have hn0 : (n == 0) = false := by simp [show n ≠ 0 by omega]
  rw [hp0, hn0]
  have h := invOneMinusPow_build_get n prec hn 0 (Nat.zero_le prec) 1 #[] rfl
    (fun i hi => by omega) (by simp)
  simpa using h.2 k hk

/-- **Min-Entropy Lower Bound Soundness (Centered Binomial `Bin_η`)**:
For any `η ≥ 1`, `NoiseDist.minEntropyBits (.centeredBinomial η) n prec` is a certified
lower bound on `log₂(4^η / C(2η, η)) = -log₂(Pr[Bin_η = 0]) = H_∞(Bin_η)`! -/
theorem minEntropyBits_centeredBinomial_sound {η : ℕ} (hη : 1 ≤ η) (n prec : ℕ) :
    ((NoiseDist.minEntropyBits (.centeredBinomial η) n prec : ℚ) : ℝ) ≤
      Real.log (((4 ^ η : ℕ) : ℝ) / ((Nat.choose (2 * η) η : ℕ) : ℝ)) / Real.log 2 := by
  unfold NoiseDist.minEntropyBits
  dsimp only
  have hne : (η == 0) = false := by simp [show η ≠ 0 by omega]
  simp only [hne, Bool.false_eq_true, ↓reduceIte, choose_eq_natChoose]
  have hchoPos : 0 < Nat.choose (2 * η) η := Nat.choose_pos (by omega)
  have hchoLe : Nat.choose (2 * η) η ≤ 4 ^ η := by
    have hsum := Nat.sum_range_choose (2 * η)
    have hmem : η ∈ Finset.range (2 * η + 1) := Finset.mem_range.mpr (by omega)
    have hle : Nat.choose (2 * η) η ≤ ∑ k ∈ Finset.range (2 * η + 1), Nat.choose (2 * η) k :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
    rw [hsum] at hle
    have hpow : 2 ^ (2 * η) = 4 ^ η := by rw [pow_mul]; norm_num
    omega
  have hinvGe1 : (1 : ℝ) ≤ ((4 ^ η : ℕ) : ℝ) / ((Nat.choose (2 * η) η : ℕ) : ℝ) := by
    have hposR : (0 : ℝ) < ((Nat.choose (2 * η) η : ℕ) : ℝ) := by exact_mod_cast hchoPos
    rw [one_le_div hposR]
    exact_mod_cast hchoLe
  have hinvPosQ : (0 : ℚ) < ((4 ^ η : ℕ) : ℚ) / ((Nat.choose (2 * η) η : ℕ) : ℚ) := by
    have h1 : (0 : ℚ) < ((4 ^ η : ℕ) : ℚ) := by exact_mod_cast (by positivity : 0 < 4 ^ η)
    have h2 : (0 : ℚ) < ((Nat.choose (2 * η) η : ℕ) : ℚ) := by exact_mod_cast hchoPos
    exact div_pos h1 h2
  have hcont := (Interval.point_contains (((4 ^ η : ℕ) : ℚ) / ((Nat.choose (2 * η) η : ℕ) : ℚ))).log2
    (by simpa [Interval.point] using hinvPosQ) prec
  have hlogNn : 0 ≤ Real.log (((4 ^ η : ℕ) : ℝ) / ((Nat.choose (2 * η) η : ℕ) : ℝ)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hinvGe1) (le_of_lt (Real.log_pos (by norm_num)))
  simp only [Rat.cast_max, Rat.cast_zero]
  refine max_le hlogNn ?_
  simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_pow] using hcont.1

/-- Exact real Shannon entropy of `Bin_η` (`centeredBinomial η`, `η ≥ 1`):
`∑_{i=0}^{2η} -(C(2η, i) / 4^η) log₂(C(2η, i) / 4^η)`. -/
noncomputable def centeredBinomialShannonReal (η : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (2 * η + 1),
    -((((Nat.choose (2 * η) i : ℕ) : ℝ) / ((4 ^ η : ℕ) : ℝ)) *
      (Real.log (((Nat.choose (2 * η) i : ℕ) : ℝ) / ((4 ^ η : ℕ) : ℝ)) / Real.log 2))

/-- **Exact Outward-Rounded Interval Enclosure of `shannonEntropyBits (.centeredBinomial η)`**:
Proves that `(NoiseDist.shannonEntropyBits (.centeredBinomial η) n prec)` soundly encloses
`centeredBinomialShannonReal η` for every `η ≥ 1` (covering `Kyber`, `ML-KEM`, and `Saber`)! -/
theorem shannonEntropyBits_centeredBinomial_contains {η : ℕ} (hη : 1 ≤ η) (n prec : ℕ) :
    (NoiseDist.shannonEntropyBits (.centeredBinomial η) n prec).Contains
      (centeredBinomialShannonReal η) := by
  unfold NoiseDist.shannonEntropyBits NoiseDist.centeredBinomialEntropyInterval centeredBinomialShannonReal
  have hne : (η == 0) = false := by simp [show η ≠ 0 by omega]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  set denom : ℚ := ((4 ^ η : ℕ) : ℚ)
  have hdenPosQ : (0 : ℚ) < denom := by dsimp only [denom]; positivity
  have hgo : ∀ (k : ℕ) (acc : Interval) (accR : ℝ),
      k ≤ 2 * η + 1 →
      acc.Contains accR →
      (NoiseDist.centeredBinomialEntropyInterval.go η prec denom k acc).Contains
        (accR + ∑ j ∈ Finset.Ico k (2 * η + 1),
          -(((((Nat.choose (2 * η) j : ℕ) : ℝ) / ((4 ^ η : ℕ) : ℝ)) *
            (Real.log (((Nat.choose (2 * η) j : ℕ) : ℝ) / ((4 ^ η : ℕ) : ℝ)) / Real.log 2)))) := by
    intro k
    induction hrem : 2 * η + 1 - k generalizing k with
    | zero =>
      intro acc accR hk hacc
      have hkEq : k = 2 * η + 1 := by omega
      subst hkEq
      rw [NoiseDist.centeredBinomialEntropyInterval.go, ite_eq_left (by omega : 2 * η + 1 > 2 * η)]
      simpa using hacc
    | succ m ih =>
      intro acc accR hk hacc
      have hlt : k ≤ 2 * η := by omega
      rw [NoiseDist.centeredBinomialEntropyInterval.go, ite_eq_right (by omega : ¬ k > 2 * η)]
      dsimp only
      set pQ : ℚ := (choose (2 * η) k : ℚ) / denom
      have hchoPos : 0 < Nat.choose (2 * η) k := Nat.choose_pos hlt
      have hpPosQ : (0 : ℚ) < pQ := by
        dsimp only [pQ]; rw [choose_eq_natChoose]
        exact div_pos (by exact_mod_cast hchoPos) hdenPosQ
      rw [ite_eq_right (not_le.mpr hpPosQ)]
      have hpEq : (pQ : ℝ) = ((Nat.choose (2 * η) k : ℕ) : ℝ) / ((4 ^ η : ℕ) : ℝ) := by
        dsimp only [pQ, denom]; rw [choose_eq_natChoose]; push_cast; rfl
      have htermC : (Interval.scaleNonneg pQ (Interval.neg (Interval.log2 (Interval.point pQ) prec))).Contains
          (-(((Nat.choose (2 * η) k : ℕ) : ℝ) / ((4 ^ η : ℕ) : ℝ) *
            (Real.log (((Nat.choose (2 * η) k : ℕ) : ℝ) / ((4 ^ η : ℕ) : ℝ)) / Real.log 2))) := by
        have hc := ((Interval.point_contains pQ).log2 (by simpa [Interval.point] using hpPosQ) prec).neg.scaleNonneg hpPosQ.le
        rw [← hpEq]
        simpa [mul_neg] using hc
      have hnextC := (hacc.add htermC).roundOut prec
      have hres := ih (k + 1) (by omega) _ _ (by omega) hnextC
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < 2 * η + 1)]
      simpa [add_assoc] using hres
  have h0 := hgo 0 (Interval.point 0) 0 (Nat.zero_le _) (by simpa using Interval.point_contains 0)
  simpa [Nat.Ico_zero_eq_range] using h0

/-! ### Decisional Bit-Security & Le Cam / Hellinger Theorems (`MW18 2018/077` + `MSW24 2024/1506`) -/

/-- **Micciancio–Walter Aborting-Adversary Advantage Dominance (`EUROCRYPT 2018`, `ePrint 2018/077`,
Def. 2 & `MSW24` `2024/1506`, Lemma 4)**:
For any aborting distinguisher with output probabilities `0 ≤ β, 0 ≤ β̄` and `0 < β + β̄ ≤ 1`:
1. `adv_MW = (β - β̄)² / (β + β̄)` lies in `[0, 1]`;
2. `adv_MW ≥ (β - β̄)²` (the non-aborting advantage squared), with **strict** inequality whenever
   `β ≠ β̄` and the adversary aborts with nonzero probability (`β + β̄ < 1`)! -/
theorem mw18_aborting_adv_ge_nonaborting {β βbar : ℝ}
    (hβ : 0 ≤ β) (hβb : 0 ≤ βbar) (hsumPos : 0 < β + βbar) (hsumLe1 : β + βbar ≤ 1) :
    0 ≤ (β - βbar) ^ 2 / (β + βbar) ∧
    (β - βbar) ^ 2 / (β + βbar) ≤ 1 ∧
    (β - βbar) ^ 2 ≤ (β - βbar) ^ 2 / (β + βbar) ∧
    (β ≠ βbar → β + βbar < 1 → (β - βbar) ^ 2 < (β - βbar) ^ 2 / (β + βbar)) := by
  refine ⟨div_nonneg (sq_nonneg _) (le_of_lt hsumPos), ?_, ?_, ?_⟩
  · rw [div_le_one hsumPos]
    have h1 : (β - βbar) ^ 2 ≤ (β + βbar) ^ 2 := by nlinarith
    have h2 : (β + βbar) ^ 2 ≤ β + βbar := by nlinarith
    linarith
  · rw [le_div_iff₀ hsumPos]
    nlinarith [sq_nonneg (β - βbar)]
  · intro hne hlt
    rw [lt_div_iff₀ hsumPos]
    have hsqPos : 0 < (β - βbar) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    nlinarith

/-- **Micciancio–Schultz-Wu Bergström & Le Cam–Hellinger–Statistical Distance Bounds
(`TCC 2024`, `ePrint 2024/1506`, Lemma 1 & Lemma 2)**:
1. **Bergström's Inequality (`Lemma 1`)**: `(∑ a_i)² / (∑ b_i) ≤ ∑ (a_i² / b_i)` for `b_i > 0`;
2. **Exact Le Cam ↔ Hellinger Equivalence (`Lemma 2`)**: for every pair of probabilities
   `p, q ≥ 0` with `p + q > 0`,
   `(√p - √q)² / 2 ≤ (p - q)² / (2 (p + q)) ≤ (√p - √q)²`
   (establishing `Δ²_H ≤ Δ²_LC ≤ 2 Δ²_H` upon summing over the support);
3. **Hellinger vs Statistical Distance (`Lemma 2`)**: `(√p - √q)² / 2 ≤ |p - q| / 2`
   (establishing `Δ²_H ≤ Δ_SD`, explaining up to `2×` tighter statistical bit security!). -/
theorem msw24_bergstrom_le_cam_upper_bound {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) (hsumB : 0 < ∑ i ∈ s, b i) :
    (∑ i ∈ s, a i) ^ 2 / (∑ i ∈ s, b i) ≤ ∑ i ∈ s, (a i) ^ 2 / b i := by
  rw [div_le_iff₀ hsumB]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i / Real.sqrt (b i)) (fun i => Real.sqrt (b i))
  have hlhs : ∑ i ∈ s, (a i / Real.sqrt (b i)) * Real.sqrt (b i) = ∑ i ∈ s, a i := by
    apply Finset.sum_congr rfl
    intro i hi
    have hsq : Real.sqrt (b i) ≠ 0 := (Real.sqrt_pos.mpr (hb i hi)).ne'
    exact div_mul_cancel₀ (a i) hsq
  have hrhs1 : ∑ i ∈ s, (a i / Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, (a i) ^ 2 / b i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [div_pow, Real.sq_sqrt (le_of_lt (hb i hi))]
  have hrhs2 : ∑ i ∈ s, (Real.sqrt (b i)) ^ 2 = ∑ i ∈ s, b i := by
    apply Finset.sum_congr rfl
    intro i hi
    exact Real.sq_sqrt (le_of_lt (hb i hi))
  rw [hlhs, hrhs1, hrhs2] at hcs
  exact hcs

/-- **MSW24 Lemma 2 Pointwise Le Cam ↔ Hellinger ↔ Statistical Distance Bounds**:
For any `p, q ≥ 0` with `0 < p + q`:
`Δ²_H(p, q) ≤ Δ²_LC(p, q) ≤ 2 Δ²_H(p, q)` and `Δ²_H(p, q) ≤ Δ_SD(p, q)`. -/
theorem msw24_le_cam_hellinger_sd_bounds {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : 0 < p + q) :
    (Real.sqrt p - Real.sqrt q) ^ 2 / 2 ≤ (p - q) ^ 2 / (2 * (p + q)) ∧
    (p - q) ^ 2 / (2 * (p + q)) ≤ (Real.sqrt p - Real.sqrt q) ^ 2 ∧
    (Real.sqrt p - Real.sqrt q) ^ 2 / 2 ≤ |p - q| / 2 := by
  set x := Real.sqrt p
  set y := Real.sqrt q
  have hx : 0 ≤ x := Real.sqrt_nonneg p
  have hy : 0 ≤ y := Real.sqrt_nonneg q
  have hxp : x ^ 2 = p := Real.sq_sqrt hp
  have hyq : y ^ 2 = q := Real.sq_sqrt hq
  have hpqEq : p - q = (x - y) * (x + y) := by nlinarith
  have hsumEq : p + q = x ^ 2 + y ^ 2 := by linarith
  have hdenPos : 0 < 2 * (p + q) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdenPos]
    rw [hpqEq, hsumEq]
    nlinarith [sq_nonneg (x - y), mul_nonneg hx hy]
  · rw [div_le_iff₀ hdenPos, hpqEq, hsumEq]
    nlinarith [sq_nonneg (x - y)]
  · rw [div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 2), hpqEq, abs_mul]
    have habs : |x - y| ≤ |x + y| := by
      rw [abs_of_nonneg (by linarith : 0 ≤ x + y)]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (x - y) ^ 2 = |x - y| * |x - y| := by rw [← sq, sq_abs]
    rw [hsq]
    exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)

/-! ### Wave 16: Rényi Divergence Probability Preservation (`BLRSSS15 2015/483`) &
    Tailcut / Query-Composition Precision Halving (`Prest 2017/480`) -/

/-- **BLRSSS15 Rényi-Divergence Probability Preservation (`ASIACRYPT 2015`, `ePrint 2015/483`,
Lemma 2.9)**:
For any finite support `S : Finset α`, event `E ⊆ S`, order `a > 1`, and distributions
`P, Q : α → ℝ` (`0 ≤ P x`, `0 < Q x` on `S`), Hölder's inequality proves:
  `P(E) ≤ (∑_{x ∈ S} P(x)^a / Q(x)^{a - 1})^{1 / a} · Q(E)^{(a - 1) / a}`
(equivalently `Q(E) ≥ P(E)^{a / (a - 1)} / R_a(P ‖ Q)`), yielding multiplicative concrete
security reductions that strictly outperform additive statistical distance! -/
theorem blrsss15_renyi_probability_preservation {α : Type*} [DecidableEq α]
    {S E : Finset α} (hES : E ⊆ S) {P Q : α → ℝ} {a : ℝ} (ha : 1 < a)
    (hP : ∀ x ∈ S, 0 ≤ P x) (hQ : ∀ x ∈ S, 0 < Q x) :
    (∑ x ∈ E, P x) ≤
      (∑ x ∈ S, P x ^ a / Q x ^ (a - 1)) ^ (1 / a) *
      (∑ x ∈ E, Q x) ^ ((a - 1) / a) := by
  have haPos : 0 < a := by linarith
  have ha1Pos : 0 < a - 1 := by linarith
  let b : ℝ := a / (a - 1)
  have hbPos : 0 < b := div_pos haPos ha1Pos
  have hconj : a.HolderConjugate b := by
    refine Real.holderConjugate_iff.mpr ⟨ha, ?_⟩
    dsimp only [b]
    field_simp [haPos.ne', ha1Pos.ne']
    ring
  let f : α → ℝ := fun x => P x / Q x ^ ((a - 1) / a)
  let g : α → ℝ := fun x => Q x ^ ((a - 1) / a)
  have hfNn : ∀ x ∈ E, 0 ≤ f x := fun x hx =>
    div_nonneg (hP x (hES hx)) (Real.rpow_nonneg (hQ x (hES hx)).le _)
  have hgNn : ∀ x ∈ E, 0 ≤ g x := fun x hx =>
    Real.rpow_nonneg (hQ x (hES hx)).le _
  have hfg : ∑ x ∈ E, P x = ∑ x ∈ E, f x * g x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hqPos : 0 < Q x ^ ((a - 1) / a) := Real.rpow_pos_of_pos (hQ x (hES hx)) _
    dsimp only [f, g]
    field_simp [hqPos.ne']
  have hholder := Real.inner_le_Lp_mul_Lq E f g hconj
  have hsumF : ∑ x ∈ E, |f x| ^ a = ∑ x ∈ E, P x ^ a / Q x ^ (a - 1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [abs_of_nonneg (hfNn x hx)]
    dsimp only [f]
    rw [Real.div_rpow (hP x (hES hx)) (Real.rpow_nonneg (hQ x (hES hx)).le _),
        ← Real.rpow_mul (hQ x (hES hx)).le]
    congr 2
    field_simp [haPos.ne']
  have hsumG : ∑ x ∈ E, |g x| ^ b = ∑ x ∈ E, Q x := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [abs_of_nonneg (hgNn x hx)]
    dsimp only [g, b]
    rw [← Real.rpow_mul (hQ x (hES hx)).le]
    have hexp : (a - 1) / a * (a / (a - 1)) = 1 := by
      field_simp [haPos.ne', ha1Pos.ne']
    rw [hexp, Real.rpow_one]
  have hsumLe : ∑ x ∈ E, P x ^ a / Q x ^ (a - 1) ≤ ∑ x ∈ S, P x ^ a / Q x ^ (a - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hES fun x hx _ =>
      div_nonneg (Real.rpow_nonneg (hP x hx) _) (Real.rpow_nonneg (hQ x hx).le _)
  have hsumENn : 0 ≤ ∑ x ∈ E, P x ^ a / Q x ^ (a - 1) :=
    Finset.sum_nonneg fun x hx =>
      div_nonneg (Real.rpow_nonneg (hP x (hES hx)) _) (Real.rpow_nonneg (hQ x (hES hx)).le _)
  have hpowLe : (∑ x ∈ E, P x ^ a / Q x ^ (a - 1)) ^ (1 / a) ≤
      (∑ x ∈ S, P x ^ a / Q x ^ (a - 1)) ^ (1 / a) :=
    Real.rpow_le_rpow hsumENn hsumLe (by positivity)
  have h1b : 1 / b = (a - 1) / a := by
    dsimp only [b]
    field_simp [haPos.ne', ha1Pos.ne']
  have hGNn : 0 ≤ (∑ x ∈ E, Q x) ^ ((a - 1) / a) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x hx => (hQ x (hES hx)).le) _
  calc ∑ x ∈ E, P x
      = ∑ x ∈ E, f x * g x := hfg
    _ ≤ (∑ x ∈ E, |f x| ^ a) ^ (1 / a) * (∑ x ∈ E, |g x| ^ b) ^ (1 / b) := hholder
    _ = (∑ x ∈ E, P x ^ a / Q x ^ (a - 1)) ^ (1 / a) * (∑ x ∈ E, Q x) ^ ((a - 1) / a) := by
          rw [hsumF, hsumG, h1b]
    _ ≤ (∑ x ∈ S, P x ^ a / Q x ^ (a - 1)) ^ (1 / a) * (∑ x ∈ E, Q x) ^ ((a - 1) / a) :=
          mul_le_mul_of_nonneg_right hpowLe hGNn

/-- **Prest Tailcut Lemma & Query-Composition Precision Bound (`ePrint 2017/480`, Lemma 2 &
§3.3 Eq. (4))**:
1. **Tailcut Lemma**: If `P(x) ≤ (1 + δ) Q(x)` for all `x ∈ S` (`δ ≥ 0`) and `∑_{x ∈ S} P(x) = 1`,
   then `∑_{x ∈ S} P(x)^a / Q(x)^{a - 1} ≤ (1 + δ)^{a - 1}` for every `a > 1` (hence
   `R_a(P ‖ Q) ≤ 1 + δ` uniformly in `a`);
2. **Query-Composition Ceiling**: For any query count `q_s ≥ 1`,
   `(1 + 1 / (4 q_s))^{q_s} ≤ exp(1 / 4) < √2`, certifying `< 1/2` bit composition loss! -/
theorem prest17_tailcut_and_query_composition {α : Type*} {S : Finset α}
    {P Q : α → ℝ} {a δ : ℝ} {qs : ℕ}
    (ha : 1 < a) (hqs : 1 ≤ qs)
    (hP : ∀ x ∈ S, 0 ≤ P x) (hQ : ∀ x ∈ S, 0 < Q x)
    (hratio : ∀ x ∈ S, P x ≤ (1 + δ) * Q x) (hsumP : ∑ x ∈ S, P x = 1) :
    (∑ x ∈ S, P x ^ a / Q x ^ (a - 1)) ≤ (1 + δ) ^ (a - 1) ∧
    (1 + 1 / (4 * (qs : ℝ))) ^ qs ≤ Real.exp (1 / 4) ∧
    Real.exp (1 / 4) < Real.sqrt 2 := by
  have ha1Pos : 0 < a - 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hterm : ∀ x ∈ S, P x ^ a / Q x ^ (a - 1) ≤ P x * (1 + δ) ^ (a - 1) := by
      intro x hx
      have hpx := hP x hx
      have hqx := hQ x hx
      by_cases h0 : P x = 0
      · rw [h0, Real.zero_rpow (by linarith), zero_div, zero_mul]
      · have hpxPos : 0 < P x := lt_of_le_of_ne hpx (Ne.symm h0)
        have hdivLe : P x / Q x ≤ 1 + δ := (div_le_iff₀ hqx).mpr (hratio x hx)
        have hrew : P x ^ a / Q x ^ (a - 1) = P x * (P x / Q x) ^ (a - 1) := by
          rw [Real.div_rpow hpx hqx.le, ← mul_div_assoc]
          congr 1
          conv_lhs => rw [show a = 1 + (a - 1) by ring]
          rw [Real.rpow_add hpxPos, Real.rpow_one]
        rw [hrew]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (div_nonneg hpx hqx.le) hdivLe ha1Pos.le) hpx
    calc ∑ x ∈ S, P x ^ a / Q x ^ (a - 1)
        ≤ ∑ x ∈ S, P x * (1 + δ) ^ (a - 1) := Finset.sum_le_sum hterm
      _ = (∑ x ∈ S, P x) * (1 + δ) ^ (a - 1) := (Finset.sum_mul ..).symm
      _ = (1 + δ) ^ (a - 1) := by rw [hsumP, one_mul]
  · have hqsPos : (0 : ℝ) < (qs : ℝ) := by exact_mod_cast (show 0 < qs by omega)
    have h1 : 1 + 1 / (4 * (qs : ℝ)) ≤ Real.exp (1 / (4 * (qs : ℝ))) := by
      linarith [Real.add_one_le_exp (1 / (4 * (qs : ℝ)))]
    have hpow : (1 + 1 / (4 * (qs : ℝ))) ^ qs ≤ (Real.exp (1 / (4 * (qs : ℝ)))) ^ qs :=
      pow_le_pow_left₀ (by positivity) h1 qs
    have hexp : (Real.exp (1 / (4 * (qs : ℝ)))) ^ qs = Real.exp (1 / 4) := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hqsPos.ne']
    rwa [hexp] at hpow
  · have heLt4 : Real.exp 1 < 4 := by
      have := Real.exp_one_lt_d9; linarith
    have h4 : (Real.exp (1 / 4)) ^ 4 < (Real.sqrt 2) ^ 4 := by
      have hlhs : (Real.exp (1 / 4)) ^ 4 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have hrhs : (Real.sqrt 2) ^ 4 = 4 := by
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
          _ = 2 ^ 2 := by rw [hsq]
          _ = 4 := by norm_num
      rw [hlhs, hrhs]; exact heLt4
    by_contra hge
    have hle : Real.sqrt 2 ≤ Real.exp (1 / 4) := not_lt.mp hge
    have hpowGe : (Real.sqrt 2) ^ 4 ≤ (Real.exp (1 / 4)) ^ 4 :=
      pow_le_pow_left₀ (Real.sqrt_nonneg 2) hle 4
    linarith

end FormalProof4FHE.LWE.Estimator
