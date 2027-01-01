/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.LPN
public import FormalProof4FHE.LWE.Estimator.IntervalSoundness
public import FormalProof4FHE.LWE.Estimator.SpecialFunctionsSoundness
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Formal Soundness & Core Theorems for LPN and Syndrome Decoding Concrete Security

This module proves the mathematical foundations and end-to-end globally unbounded security
certificate soundness theorems over `ℝ` for `FormalProof4FHE.LWE.Estimator.LPN`, with **ZERO
`sorry`**, **ZERO warnings**, and strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`:

1. **Core Algebraic, Combinatorial & Information-Theoretic Theorems**:
   - `lpn_binary_entropy_bounds`: `0 < binaryEntropyReal x ≤ 1` for `x ∈ (0, 1)`, plus
     `binaryEntropyInterval_contains`.
   - `stirling_log_fact_bounds` & `lpn_log2Binom_stirling_bounds`: exact non-asymptotic
     Robbins–Stirling bounds on `ln(n!)` and `log₂ C(n, k)` over `ℝ`, plus
     `logFactInterval_contains` and `log2BinomInterval_contains`.
   - `lpn_regular_weight_le_exact_weight`: `(N / t)^t ≤ Nat.choose N t` for all `1 ≤ t`.
   - `lpn_ring_halving_bias_identity`: exact `LWYY24` (`2022/712` Theorem 3) mod-2 projection
     identity showing that uniform nonzero noise in `ℤ_{2^λ}` (`λ ≥ 2`) stays nonzero mod 2
     with exact probability `2^{λ - 1} / (2^λ - 1) ∈ (1/2, 2/3]`.
   - `lpn_prange_bernoulli_prob_eq` & `lpn_prange_ratio_anti`: exact Bernoulli Prange cost
     identity and finite-sample hypergeometric antitonicity in code length `N'`.
   - `lpn_bkw_bias_decay_pow2`: exact exponential bias squaring `1 - 2 τ_a = (1 - 2 τ)^{2^a}`.
2. **Kernel-Certified Unbounded Lower-Bound Soundness Theorems (All 5 Certifiers)**:
   - `certifyInfoTheoreticLowerBound_sound`
   - `certifyPrangeUnbounded_sound`
   - `certifyISDUnbounded_sound`
   - `certifyLPNBKWUnbounded_sound`
   - `certifySD2Unbounded_sound`.
-/

namespace FormalProof4FHE.LWE.Estimator.LPN

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.Interval

noncomputable section

/-! ### 1. Core Algebraic, Combinatorial & Information-Theoretic Theorems -/

/-- Exact real-valued binary entropy `H₂(x) = -x log₂ x - (1 - x) log₂(1 - x)` on `(0, 1)`,
extended by `0` outside `(0, 1)`. -/
def binaryEntropyReal (x : ℝ) : ℝ :=
  if x ≤ 0 ∨ 1 ≤ x then 0
  else -(x * (Real.log x / Real.log 2) + (1 - x) * (Real.log (1 - x) / Real.log 2))

/-- **Binary Entropy Bounds (`lpn_binary_entropy_bounds`)**:
For every `x ∈ (0, 1)`, `0 < H₂(x) ≤ 1` (by concavity of `log` / Gibbs' inequality). -/
theorem lpn_binary_entropy_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < binaryEntropyReal x ∧ binaryEntropyReal x ≤ 1 := by
  have h1mx : 0 < 1 - x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcond : ¬ (x ≤ 0 ∨ 1 ≤ x) := by push Not; exact ⟨hx0, hx1⟩
  rw [binaryEntropyReal, ite_eq_right hcond]
  constructor
  · have hlogx : Real.log x < 0 := Real.log_neg hx0 hx1
    have hlog1mx : Real.log (1 - x) < 0 := Real.log_neg h1mx (by linarith)
    have h1 : x * (Real.log x / Real.log 2) < 0 :=
      mul_neg_of_pos_of_neg hx0 (div_neg_of_neg_of_pos hlogx hlog2)
    have h2 : (1 - x) * (Real.log (1 - x) / Real.log 2) < 0 :=
      mul_neg_of_pos_of_neg h1mx (div_neg_of_neg_of_pos hlog1mx hlog2)
    linarith
  · -- Gibbs' inequality: `x ln(1/(2x)) + (1 - x) ln(1/(2(1-x))) ≤ 0`
    have hA : Real.log (1 / (2 * x)) ≤ 1 / (2 * x) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hB : Real.log (1 / (2 * (1 - x))) ≤ 1 / (2 * (1 - x)) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hmulA : x * Real.log (1 / (2 * x)) ≤ x * (1 / (2 * x) - 1) :=
      mul_le_mul_of_nonneg_left hA hx0.le
    have hmulB : (1 - x) * Real.log (1 / (2 * (1 - x))) ≤ (1 - x) * (1 / (2 * (1 - x)) - 1) :=
      mul_le_mul_of_nonneg_left hB h1mx.le
    have hsumRhs : x * (1 / (2 * x) - 1) + (1 - x) * (1 / (2 * (1 - x)) - 1) = 0 := by
      field_simp [hx0.ne', h1mx.ne']
      ring
    have hlogA : Real.log (1 / (2 * x)) = -(Real.log 2 + Real.log x) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) hx0.ne']
    have hlogB : Real.log (1 / (2 * (1 - x))) = -(Real.log 2 + Real.log (1 - x)) := by
      rw [one_div, Real.log_inv, Real.log_mul (by norm_num) h1mx.ne']
    have hsumLog : -(x * Real.log x + (1 - x) * Real.log (1 - x)) ≤ Real.log 2 := by
      rw [hlogA] at hmulA
      rw [hlogB] at hmulB
      linarith
    have hdiv : -(x * (Real.log x / Real.log 2) + (1 - x) * (Real.log (1 - x) / Real.log 2)) =
        (-(x * Real.log x + (1 - x) * Real.log (1 - x))) / Real.log 2 := by
      ring
    rw [hdiv, div_le_one hlog2]
    exact hsumLog

/-- Soundness of `binaryEntropyInterval` over `ℝ`. -/
theorem binaryEntropyInterval_contains (x : ℚ) (prec : ℕ := defaultPrec) :
    (binaryEntropyInterval x prec).Contains (binaryEntropyReal (x : ℝ)) := by
  unfold binaryEntropyInterval binaryEntropyReal
  by_cases h : x ≤ 0 ∨ x ≥ 1
  · have hcondB : (x ≤ 0 || x ≥ 1) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact h
    have hcondR : (x : ℝ) ≤ 0 ∨ 1 ≤ (x : ℝ) := by
      rcases h with h1 | h2
      · left; exact_mod_cast h1
      · right; exact_mod_cast h2
    rw [ite_eq_left hcondB, ite_eq_left hcondR]
    simpa using Interval.point_contains 0
  · push Not at h
    rcases h with ⟨hx0, hx1⟩
    have hcondB : (x ≤ 0 || x ≥ 1) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
      exact ⟨hx0, hx1⟩
    have hx0R : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx0
    have hx1R : (x : ℝ) < 1 := by exact_mod_cast hx1
    have hcondR : ¬ ((x : ℝ) ≤ 0 ∨ 1 ≤ (x : ℝ)) := by push Not; exact ⟨hx0R, hx1R⟩
    rw [ite_eq_right (by simp [hcondB]), ite_eq_right hcondR]
    have h1mxQ : 0 < 1 - x := by linarith
    have ht1 : (Interval.scaleNonneg x (Interval.neg (Interval.log2 (Interval.point x) prec))).Contains
        ((x : ℝ) * -(Real.log (x : ℝ) / Real.log 2)) :=
      ((Interval.point_contains x).log2 hx0 prec).neg.scaleNonneg hx0.le
    have ht2 : (Interval.scaleNonneg (1 - x) (Interval.neg (Interval.log2 (Interval.point (1 - x)) prec))).Contains
        (((1 - x : ℚ) : ℝ) * -(Real.log ((1 - x : ℚ) : ℝ) / Real.log 2)) :=
      ((Interval.point_contains (1 - x)).log2 h1mxQ prec).neg.scaleNonneg h1mxQ.le
    have hsum := (ht1.add ht2).roundOut prec
    have heq : (x : ℝ) * -(Real.log (x : ℝ) / Real.log 2) +
        ((1 - x : ℚ) : ℝ) * -(Real.log ((1 - x : ℚ) : ℝ) / Real.log 2) =
        -((x : ℝ) * (Real.log (x : ℝ) / Real.log 2) +
          (1 - (x : ℝ)) * (Real.log (1 - (x : ℝ)) / Real.log 2)) := by
      push_cast; ring
    rw [heq] at hsum
    have hb := lpn_binary_entropy_bounds hx0R hx1R
    rw [binaryEntropyReal, ite_eq_right hcondR] at hb
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hb.1.le hsum.1
    · simp only [Rat.cast_min, Rat.cast_one]
      exact le_min hb.2 hsum.2

/-! #### Exact Non-Asymptotic Robbins–Stirling Bounds on `ln(n!)` and `log₂ C(n, k)` -/

/-- Elementary sharp log-atanh upper bound: for `0 ≤ u < 1`,
`log((1 + u) / (1 - u)) ≤ 2 u + 2 u³ / (3 (1 - u²))`. -/
private lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  let f : ℝ → ℝ := fun t => 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) - Real.log ((1 + t) / (1 - t))
  have hf0 : f 0 = 0 := by simp [f]
  suffices hmono : MonotoneOn f (Set.Icc 0 u) by
    have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    dsimp only [f] at hle hf0
    linarith
  apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
  · -- Continuity on `[0, u]`
    have h1 : ContinuousOn (fun t : ℝ => 2 * t) (Set.Icc 0 u) := continuous_const.continuousOn.mul continuousOn_id
    have h2 : ContinuousOn (fun t : ℝ => 2 * t ^ 3 / (3 * (1 - t ^ 2))) (Set.Icc 0 u) := by
      refine ContinuousOn.div (continuousOn_const.mul (continuousOn_pow 3))
        (continuousOn_const.mul (continuousOn_const.sub (continuousOn_pow 2))) ?_
      intro t ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
      have hsq : t ^ 2 < 1 := by nlinarith [ht.1]
      linarith
    have h3 : ContinuousOn (fun t : ℝ => Real.log ((1 + t) / (1 - t))) (Set.Icc 0 u) := by
      refine ContinuousOn.log ?_ ?_
      · refine ContinuousOn.div (continuousOn_const.add continuousOn_id)
          (continuousOn_const.sub continuousOn_id) ?_
        intro t ht; linarith [ht.2]
      · intro t ht
        have hp : 0 < (1 + t) / (1 - t) := div_pos (by linarith [ht.1]) (by linarith [ht.2])
        exact hp.ne'
    exact (h1.add h2).sub h3
  · -- Differentiability on `(0, u)`
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hu1.le
    have hden : 1 - t ^ 2 ≠ 0 := by nlinarith
    have h1pt : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / (3 * (1 - x ^ 2)))
        ((6 * t ^ 2 * (3 * (1 - t ^ 2)) - 2 * t ^ 3 * (-6 * t)) / (3 * (1 - t ^ 2)) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul (2 : ℝ) using 1; ring
      have hdenD : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2)) (-6 * t) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).const_mul (3 : ℝ) using 1; ring
      exact hnum.div hdenD (by positivity : (3 : ℝ) * (1 - t ^ 2) ≠ 0)
    have hd3 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t := by
        have hA : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have hB : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        convert hA.div hB h1mt.ne' using 1; ring
      have hpos : (1 + t) / (1 - t) ≠ 0 := (div_pos h1pt h1mt).ne'
      convert hq.log hpos using 1
      field_simp [h1pt.ne', h1mt.ne', hden]
      ring
    exact ((hd1.add hd2).sub hd3).differentiableAt.differentiableWithinAt
  · -- Nonnegative derivative on `(0, u)`
    intro t ht
    rw [interior_Icc] at ht
    have ht0 : 0 ≤ t := ht.1.le
    have ht1 : t < 1 := lt_of_lt_of_le ht.2 hu1.le
    have hdenPos : 0 < 1 - t ^ 2 := by nlinarith
    have h1pt : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3 / (3 * (1 - x ^ 2)))
        ((6 * t ^ 2 * (3 * (1 - t ^ 2)) - 2 * t ^ 3 * (-6 * t)) / (3 * (1 - t ^ 2)) ^ 2) t := by
      have hnum : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * t ^ 2) t := by
        convert (hasDerivAt_pow 3 t).const_mul (2 : ℝ) using 1; ring
      have hdenD : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2)) (-6 * t) t := by
        convert ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).const_mul (3 : ℝ) using 1; ring
      exact hnum.div hdenD (by positivity : (3 : ℝ) * (1 - t ^ 2) ≠ 0)
    have hd3 : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) (2 / (1 - t ^ 2)) t := by
      have hq : HasDerivAt (fun x : ℝ => (1 + x) / (1 - x)) (2 / (1 - t) ^ 2) t := by
        have hA : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
          simpa using (hasDerivAt_id t).const_add (1 : ℝ)
        have hB : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        convert hA.div hB h1mt.ne' using 1; ring
      have hpos : (1 + t) / (1 - t) ≠ 0 := (div_pos h1pt h1mt).ne'
      convert hq.log hpos using 1
      field_simp [h1pt.ne', h1mt.ne', hdenPos.ne']
      ring
    have hderivF : HasDerivAt f
        (2 + (6 * t ^ 2 * (3 * (1 - t ^ 2)) - 2 * t ^ 3 * (-6 * t)) / (3 * (1 - t ^ 2)) ^ 2 -
          2 / (1 - t ^ 2)) t := (hd1.add hd2).sub hd3
    rw [hderivF.deriv]
    have heq : 2 + (6 * t ^ 2 * (3 * (1 - t ^ 2)) - 2 * t ^ 3 * (-6 * t)) /
        (3 * (1 - t ^ 2)) ^ 2 - 2 / (1 - t ^ 2) =
        4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2) := by
      field_simp [hdenPos.ne']
      ring
    rw [heq]
    positivity

private lemma log_stirlingSeq_eq {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) =
      Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) +
        (n : ℝ) - (1 / 2 : ℝ) * Real.log 2 := by
  unfold Stirling.stirlingSeq
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfacPos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hsqPos : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hpowPos : 0 < ((n : ℝ) / Real.exp 1) ^ n := by positivity
  rw [Real.log_div hfacPos.ne' (mul_pos hsqPos hpowPos).ne',
      Real.log_mul hsqPos.ne' hpowPos.ne',
      Real.log_sqrt (by positivity),
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hnPos.ne',
      Real.log_pow, Real.log_div hnPos.ne' (Real.exp_pos 1).ne', Real.log_exp]
  ring

private lemma log_stirlingSeq_sub_succ_le {n : ℕ} (hn : 1 ≤ n) :
    Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + 1)) ≤
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) + 1)) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1Pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hfacPos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [log_stirlingSeq_eq hn, log_stirlingSeq_eq (by omega : 1 ≤ n + 1)]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hn1Pos.ne' hfacPos.ne']
  have hdiff :
      Real.log (n.factorial : ℝ) - ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) + (n : ℝ) -
          1 / 2 * Real.log 2 -
        (Real.log ((n : ℝ) + 1) + Real.log (n.factorial : ℝ) -
          ((n : ℝ) + 1 + 1 / 2) * Real.log ((n : ℝ) + 1) + ((n : ℝ) + 1) -
          1 / 2 * Real.log 2) =
      ((n : ℝ) + 1 / 2) * Real.log (((n : ℝ) + 1) / (n : ℝ)) - 1 := by
    rw [Real.log_div hn1Pos.ne' hnPos.ne']
    ring
  rw [hdiff]
  set u : ℝ := 1 / (2 * (n : ℝ) + 1)
  have h2np1 : 0 < 2 * (n : ℝ) + 1 := by linarith
  have hu0 : 0 < u := one_div_pos.mpr h2np1
  have hu1 : u < 1 := (div_lt_one h2np1).mpr (by linarith)
  have hratio : ((n : ℝ) + 1) / (n : ℝ) = (1 + u) / (1 - u) := by
    dsimp only [u]; field_simp [hnPos.ne', h2np1.ne']; ring
  have hbound := log_one_add_div_one_sub_le hu0.le hu1
  rw [← hratio] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1 / 2)
  have hrhs : ((n : ℝ) + 1 / 2) * (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) - 1 =
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n : ℝ) + 1)) := by
    have h1mu2 : 1 - u ^ 2 = 4 * (n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ 2 := by
      dsimp only [u]; field_simp [h2np1.ne']; ring
    rw [h1mu2]
    dsimp only [u]
    field_simp [hnPos.ne', hn1Pos.ne', h2np1.ne']
    ring
  linarith

/-- **Exact Non-Asymptotic Robbins–Stirling Factorial Bounds (`stirling_log_fact_bounds`)**:
For EVERY `n ≥ 1`:
`(n + 1/2) ln n - n + (1/2) ln(2π) ≤ ln(n!) ≤ (n + 1/2) ln n - n + (1/2) ln(2π) + 1 / (12 n)`. -/
theorem stirling_log_fact_bounds {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi) ≤
      Real.log (n.factorial : ℝ) ∧
    Real.log (n.factorial : ℝ) ≤
      ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi) +
        1 / (12 * (n : ℝ)) := by
  have hnNe : n ≠ 0 := by omega
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hsqPiPos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpiPos
  have hlogEq := log_stirlingSeq_eq hn
  have hlog2Pi : (1 / 2 : ℝ) * Real.log (2 * Real.pi) =
      (1 / 2 : ℝ) * Real.log 2 + Real.log (Real.sqrt Real.pi) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hpiPos.ne', Real.log_sqrt hpiPos.le]
    ring
  constructor
  · have hle : Real.sqrt Real.pi ≤ Stirling.stirlingSeq n := Stirling.sqrt_pi_le_stirlingSeq hnNe
    have hlogLe : Real.log (Real.sqrt Real.pi) ≤ Real.log (Stirling.stirlingSeq n) :=
      Real.log_le_log hsqPiPos hle
    linarith
  · -- Telescope `log(stirlingSeq n) - 1/(12 n) ≤ log(stirlingSeq (n + m))` and take `m → ∞`
    have htele : ∀ m : ℕ,
        Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤
          Real.log (Stirling.stirlingSeq (n + m)) := by
      intro m
      have hmono : ∀ k : ℕ,
          Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤
            Real.log (Stirling.stirlingSeq (n + k)) - 1 / (12 * ((n + k : ℕ) : ℝ)) := by
        intro k
        induction k with
        | zero => simp
        | succ j ih =>
          have hstep := log_stirlingSeq_sub_succ_le (n := n + j) (by omega)
          have hcast : ((n + j + 1 : ℕ) : ℝ) = ((n + j : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [show n + (j + 1) = (n + j) + 1 by omega, hcast]
          linarith
      have hm := hmono m
      have hpos : (0 : ℝ) ≤ 1 / (12 * ((n + m : ℕ) : ℝ)) := by positivity
      linarith
    have htend : Filter.Tendsto (fun m : ℕ => Real.log (Stirling.stirlingSeq (n + m)))
        Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
      have hshift : Filter.Tendsto (fun m : ℕ => n + m) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by omega⟩
      exact (Real.continuousAt_log hsqPiPos.ne').tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift)
    have hlim : Real.log (Stirling.stirlingSeq n) - 1 / (12 * (n : ℝ)) ≤
        Real.log (Real.sqrt Real.pi) :=
      ge_of_tendsto htend (Filter.Eventually.of_forall htele)
    linarith

/-- Soundness of `logFactInterval n prec` over `ℝ` for ALL `n : ℕ`. -/
theorem logFactInterval_contains (n : ℕ) (prec : ℕ := defaultPrec) :
    (logFactInterval n prec).Contains (Real.log (n.factorial : ℝ)) := by
  unfold logFactInterval
  split_ifs with hle1
  · have hfac1 : n.factorial = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with rfl | rfl <;> rfl
    rw [hfac1, Nat.cast_one, Real.log_one]
    simpa using Interval.point_contains 0
  · push Not at hle1
    have hn1 : 1 ≤ n := by omega
    have hnPosQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn1
    set effPrec := prec + Nat.log2 n + 4
    have hlogN : (Interval.logRat (n : ℚ) effPrec).Contains (Real.log (n : ℝ)) := by
      simpa using Interval.logRat_contains (n : ℚ) hnPosQ effPrec
    have h2piPos : (0 : ℚ) < (Interval.mulRound (Interval.ofNat 2) Interval.pi effPrec).lo := by
      have hraw : (6 : ℚ) ≤ ((Interval.ofNat 2).mul Interval.pi).lo := by
        unfold Interval.ofNat Interval.point Interval.pi Interval.mul
        norm_num
      have hfl : (5 : ℚ) < Interval.floorDyadic effPrec ((Interval.ofNat 2).mul Interval.pi).lo := by
        have hlt := Interval.sub_inv_twoPow_lt_floorDyadic effPrec ((Interval.ofNat 2).mul Interval.pi).lo
        have hpow : (1 : ℚ) ≤ ((2 ^ effPrec : ℕ) : ℚ) := by
          exact_mod_cast Nat.one_le_pow effPrec 2 (by omega)
        have hinv : 1 / ((2 ^ effPrec : ℕ) : ℚ) ≤ 1 := (div_le_one (by positivity)).mpr hpow
        linarith
      unfold Interval.mulRound Interval.roundOut
      dsimp only
      linarith
    have h2piC : (Interval.mulRound (Interval.ofNat 2) Interval.pi effPrec).Contains (2 * Real.pi) :=
      (by simpa [Interval.ofNat] using Interval.point_contains (2 : ℚ) : (Interval.ofNat 2).Contains (2 : ℝ)).mulRound
        Interval.pi_contains effPrec
    have hhalf2pi : (Interval.scaleNonneg (1 / 2)
        (Interval.log (Interval.mulRound (Interval.ofNat 2) Interval.pi effPrec) effPrec)).Contains
        ((1 / 2 : ℝ) * Real.log (2 * Real.pi)) := by
      have h := (h2piC.log h2piPos effPrec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
      simpa using h
    have hnHalfNn : (0 : ℚ) ≤ (n : ℚ) + 1 / 2 := by positivity
    have hterm1 : (Interval.scaleNonneg ((n : ℚ) + 1 / 2) (Interval.logRat (n : ℚ) effPrec)).Contains
        (((n : ℝ) + 1 / 2) * Real.log (n : ℝ)) := by
      have h := hlogN.scaleNonneg hnHalfNn
      simpa using h
    have hterm2 : (Interval.ofNat n).Contains (n : ℝ) := by
      simpa [Interval.ofNat] using Interval.point_contains (n : ℚ)
    have hbase := (hterm1.sub hterm2).add hhalf2pi
    set baseReal : ℝ := ((n : ℝ) + 1 / 2) * Real.log (n : ℝ) - (n : ℝ) +
      (1 / 2 : ℝ) * Real.log (2 * Real.pi)
    have hst := stirling_log_fact_bounds hn1
    have hremC : (⟨0, 1 / ((12 * n : ℕ) : ℚ)⟩ : Interval).Contains (Real.log (n.factorial : ℝ) - baseReal) := by
      refine ⟨?_, ?_⟩
      · simp only [Rat.cast_zero]; dsimp only [baseReal]; linarith [hst.1]
      · dsimp only [baseReal]; push_cast; linarith [hst.2]
    have hadd := (hbase.add hremC).roundOut prec
    have hsumEq : baseReal + (Real.log (n.factorial : ℝ) - baseReal) = Real.log (n.factorial : ℝ) := by ring
    rw [hsumEq] at hadd
    have hfacGe1 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hlogNn : 0 ≤ Real.log (n.factorial : ℝ) := Real.log_nonneg hfacGe1
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hlogNn hadd.1
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact le_max_of_le_right hadd.2

/-- **Exact Robbins–Stirling Binomial Bounds (`lpn_log2Binom_stirling_bounds`)**:
For `0 < k < n`, `log₂ C(n, k)` is bracketed within `O(1/k + 1/(n - k))` of its exact Stirling
expression over `ℝ`. -/
theorem lpn_log2Binom_stirling_bounds {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    let stir (m : ℕ) : ℝ :=
      ((m : ℝ) + 1 / 2) * Real.log (m : ℝ) - (m : ℝ) + (1 / 2 : ℝ) * Real.log (2 * Real.pi)
    (stir n - stir k - stir (n - k) - 1 / (12 * (k : ℝ)) - 1 / (12 * ((n - k : ℕ) : ℝ))) / Real.log 2 ≤
      Real.log (Nat.choose n k : ℝ) / Real.log 2 ∧
    Real.log (Nat.choose n k : ℝ) / Real.log 2 ≤
      (stir n - stir k - stir (n - k) + 1 / (12 * (n : ℝ))) / Real.log 2 := by
  intro stir
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hchooseId : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
  have hchPos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  have hkFacPos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hnkFacPos : (0 : ℝ) < ((n - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - k)
  have hlogCh : Real.log (Nat.choose n k : ℝ) =
      Real.log (n.factorial : ℝ) - Real.log (k.factorial : ℝ) - Real.log ((n - k).factorial : ℝ) := by
    have h1 := congrArg Real.log hchooseId
    rw [Real.log_mul (mul_pos hchPos hkFacPos).ne' hnkFacPos.ne',
        Real.log_mul hchPos.ne' hkFacPos.ne'] at h1
    linarith
  have hsn := stirling_log_fact_bounds (by omega : 1 ≤ n)
  have hsk := stirling_log_fact_bounds (by omega : 1 ≤ k)
  have hsnk := stirling_log_fact_bounds (by omega : 1 ≤ n - k)
  constructor
  · apply div_le_div_of_nonneg_right _ hlog2.le
    dsimp only [stir]; linarith [hsn.1, hsk.2, hsnk.2]
  · apply div_le_div_of_nonneg_right _ hlog2.le
    dsimp only [stir]; linarith [hsn.2, hsk.1, hsnk.1]

/-- Soundness of `log2BinomInterval n k prec` over `ℝ` for ALL `k ≤ n`. -/
theorem log2BinomInterval_contains {n k : ℕ} (hkn : k ≤ n) (prec : ℕ := defaultPrec) :
    (log2BinomInterval n k prec).Contains (Real.log (Nat.choose n k : ℝ) / Real.log 2) := by
  unfold log2BinomInterval
  by_cases htriv : k == 0 || k ≥ n
  · rw [ite_eq_left htriv]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at htriv
    have hch1 : Nat.choose n k = 1 := by
      rcases htriv with rfl | hge
      · exact Nat.choose_zero_right n
      · have hEq : k = n := le_antisymm hkn hge
        rw [hEq, Nat.choose_self]
    rw [hch1, Nat.cast_one, Real.log_one, zero_div]
    simpa using Interval.point_contains 0
  · rw [ite_eq_right htriv]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at htriv
    have hchPos : (0 : ℝ) < (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hchGe1 : (1 : ℝ) ≤ (Nat.choose n k : ℝ) := by exact_mod_cast Nat.choose_pos hkn
    have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogNn : 0 ≤ Real.log (Nat.choose n k : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg hchGe1) hlog2Pos.le
    have hchooseId : (Nat.choose n k : ℝ) * (k.factorial : ℝ) * ((n - k).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hkFacPos : (0 : ℝ) < (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hnkFacPos : (0 : ℝ) < ((n - k).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n - k)
    have hlogCh : Real.log (Nat.choose n k : ℝ) =
        Real.log (n.factorial : ℝ) - (Real.log (k.factorial : ℝ) + Real.log ((n - k).factorial : ℝ)) := by
      have h1 := congrArg Real.log hchooseId
      rw [Real.log_mul (mul_pos hchPos hkFacPos).ne' hnkFacPos.ne',
          Real.log_mul hchPos.ne' hkFacPos.ne'] at h1
      linarith
    have hnum := (logFactInterval_contains n prec).sub
      ((logFactInterval_contains k prec).add (logFactInterval_contains (n - k) prec))
    rw [← hlogCh] at hnum
    have hln2Lo : (0 : ℚ) < Interval.ln2.lo := by unfold Interval.ln2; norm_num
    have hdiv := hnum.divPos Interval.ln2_contains hln2Lo prec
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hlogNn hdiv.1
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact le_max_of_le_right hdiv.2

/-! #### Regular vs Exact Weight Inequality (`lpn_regular_weight_le_exact_weight`) -/

private lemma pow_le_choose_mul (b t : ℕ) : b ^ t ≤ Nat.choose (b * t) t := by
  induction t with
  | zero => simp
  | succ k ih =>
    have hmul : b * (k + 1) = b + b * k := by ring
    rw [hmul, Nat.add_choose_eq b (b * k) (k + 1)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => Nat.choose b i * Nat.choose (b * k) j)]
    have hmem : 1 ∈ Finset.range (k + 2) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => Nat.choose b i * Nat.choose (b * k) (k + 1 - i))
      (fun _ _ => Nat.zero_le _) hmem
    simp only [Nat.choose_one_right, Nat.add_sub_cancel] at hle
    calc b ^ (k + 1) = b * b ^ k := by rw [pow_succ, mul_comm]
      _ ≤ b * Nat.choose (b * k) k := Nat.mul_le_mul_left b ih
      _ ≤ _ := hle

/-- **Regular vs Exact Weight Combinatorial Inequality (`lpn_regular_weight_le_exact_weight`)**:
Every regular noise vector chooses 1 index from each of `t` disjoint blocks of length `⌊N/t⌋`,
so `(N / t)^t ≤ C(N, t)` for all `N, t : ℕ` (and in particular `(N / t)^t ≤ C(N, t)` for `1 ≤ t`). -/
theorem lpn_regular_weight_le_exact_weight {N t : ℕ} (_ht : 1 ≤ t) :
    (N / t) ^ t ≤ Nat.choose N t :=
  le_trans (pow_le_choose_mul (N / t) t) (Nat.choose_le_choose t (Nat.div_mul_le_self N t))

/-! #### `LWYY24` Ring-Halving Mod-2 Projection Identity (`lpn_ring_halving_bias_identity`) -/

/-- **Ring-Halving Mod-2 Projection Identity (`lpn_ring_halving_bias_identity`, `LWYY24` Theorem 3)**:
For any `λ ≥ 2`, among the `2^λ - 1` nonzero elements of `ℤ_{2^λ}`, exactly `2^{λ - 1}` are odd
(nonzero mod 2). Consequently, projecting uniform nonzero `ℤ_{2^λ}` noise of rate `τ` modulo 2
yields `𝔽₂` noise of exact rate `(2^{λ - 1} / (2^λ - 1)) · τ`, with halving factor strictly in
`(1/2, 2/3]` and converging exponentially to `1/2`! -/
theorem lpn_ring_halving_bias_identity {lam : ℕ} (hlam : 2 ≤ lam) (tau : ℝ) :
    let half : ℕ := 2 ^ (lam - 1)
    (((Finset.univ.filter (fun x : Fin (2 ^ lam) => x.val ≠ 0 ∧ x.val % 2 = 1)).card : ℝ) /
      ((Finset.univ.filter (fun x : Fin (2 ^ lam) => x.val ≠ 0)).card : ℝ)) * tau =
      ((half : ℝ) / ((2 * half - 1 : ℕ) : ℝ)) * tau ∧
    (1 / 2 : ℝ) < (half : ℝ) / ((2 * half - 1 : ℕ) : ℝ) ∧
    (half : ℝ) / ((2 * half - 1 : ℕ) : ℝ) ≤ 2 / 3 := by
  intro half
  have hpow : 2 ^ lam = 2 * half := by
    dsimp only [half]
    have h1 : lam = (lam - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ, mul_comm]
  have hhalfGe2 : 2 ≤ half := by
    dsimp only [half]
    have h1 : 1 ≤ lam - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (lam - 1) := Nat.pow_le_pow_right (by omega) h1
  -- Bijection `k ∈ Fin half ↦ ⟨2 * k + 1, _⟩` onto odd nonzero elements of `Fin (2 ^ lam)`
  have hoddCard : (Finset.univ.filter (fun x : Fin (2 ^ lam) => x.val ≠ 0 ∧ x.val % 2 = 1)).card = half := by
    rw [← Fintype.card_fin half]
    refine Finset.card_bij (fun (x : Fin (2 ^ lam)) _ => (⟨x.val / 2, by omega⟩ : Fin half)) ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro a ha b hb heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      have hval : a.val / 2 = b.val / 2 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    · intro k _
      refine ⟨⟨2 * k.val + 1, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · ext; dsimp only; omega
  -- Nonzero elements of `Fin (2 ^ lam)` = everything except `⟨0, _⟩`
  have hnzCard : (Finset.univ.filter (fun x : Fin (2 ^ lam) => x.val ≠ 0)).card = 2 * half - 1 := by
    have h0 : (⟨0, by omega⟩ : Fin (2 ^ lam)) ∈ (Finset.univ : Finset (Fin (2 ^ lam))) := Finset.mem_univ _
    have hfilt : Finset.univ.filter (fun x : Fin (2 ^ lam) => x.val ≠ 0) =
        Finset.univ.erase ⟨0, by omega⟩ := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, and_true]
    rw [hfilt, Finset.card_erase_of_mem h0, Finset.card_univ, Fintype.card_fin, hpow]
  have hhalfR : (2 : ℝ) ≤ (half : ℝ) := by exact_mod_cast hhalfGe2
  have hdenR : ((2 * half - 1 : ℕ) : ℝ) = 2 * (half : ℝ) - 1 := by
    have : 1 ≤ 2 * half := by omega
    rw [Nat.cast_sub this, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hdenPos : (0 : ℝ) < ((2 * half - 1 : ℕ) : ℝ) := by rw [hdenR]; linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [hoddCard, hnzCard]
  · rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) hdenPos, hdenR]; linarith
  · rw [div_le_div_iff₀ hdenPos (by norm_num : (0 : ℝ) < 3), hdenR]; linarith

/-! #### Prange Bernoulli Identity & Finite-Sample Antitonicity -/

/-- **Bernoulli Prange Probability Identity (`lpn_prange_bernoulli_prob_eq`)**:
For `n` i.i.d. Bernoulli(`τ`) noise coordinates (`τ ∈ (0, 1)`), the exact `log₂` expected
number of Prange iterations is `log₂(1 / (1 - τ)^n) = n · (-log₂(1 - τ))`. -/
theorem lpn_prange_bernoulli_prob_eq {n : ℕ} {tau : ℝ} (_ht0 : 0 < tau) (ht1 : tau < 1) :
    Real.log (1 / (1 - tau) ^ n) / Real.log 2 =
      (n : ℝ) * (-(Real.log (1 - tau) / Real.log 2)) := by
  have h1mt : 0 < 1 - tau := by linarith
  have hpow : 0 < (1 - tau) ^ n := pow_pos h1mt n
  rw [one_div, Real.log_inv, Real.log_pow]
  ring

private lemma choose_mul_sub_eq (m t : ℕ) (ht : t ≤ m) :
    (m + 1 - t) * Nat.choose (m + 1) t = (m + 1) * Nat.choose m t := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : t ≤ m + 1)
  have h2 := Nat.choose_mul_factorial_mul_factorial ht
  have hfac1 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have hfac2 : (m + 1 - t).factorial = (m + 1 - t) * (m - t).factorial := by
    have : m + 1 - t = (m - t) + 1 := by omega
    rw [this, Nat.factorial_succ]
  have hprod : ((m + 1 - t) * Nat.choose (m + 1) t) * (t.factorial * (m - t).factorial) =
      ((m + 1) * Nat.choose m t) * (t.factorial * (m - t).factorial) := by
    calc ((m + 1 - t) * Nat.choose (m + 1) t) * (t.factorial * (m - t).factorial)
        = Nat.choose (m + 1) t * t.factorial * ((m + 1 - t) * (m - t).factorial) := by ring
      _ = Nat.choose (m + 1) t * t.factorial * (m + 1 - t).factorial := by rw [← hfac2]
      _ = (m + 1).factorial := h1
      _ = (m + 1) * m.factorial := hfac1
      _ = (m + 1) * (Nat.choose m t * t.factorial * (m - t).factorial) := by rw [← h2]
      _ = ((m + 1) * Nat.choose m t) * (t.factorial * (m - t).factorial) := by ring
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.factorial_pos t) (Nat.factorial_pos (m - t))) hprod

/-- **Finite-Sample Prange Ratio Antitonicity (`lpn_prange_ratio_anti`)**:
For EVERY `n + t ≤ N₁ ≤ N₂`, `C(N₂, t) / C(N₂ - n, t) ≤ C(N₁, t) / C(N₁ - n, t)`!
This proves that Prange's cost is minimized at the largest available sample count `N' = m`. -/
theorem lpn_prange_ratio_anti {n t N1 N2 : ℕ} (h1 : n + t ≤ N1) (h12 : N1 ≤ N2) :
    (Nat.choose N2 t : ℝ) / (Nat.choose (N2 - n) t : ℝ) ≤
      (Nat.choose N1 t : ℝ) / (Nat.choose (N1 - n) t : ℝ) := by
  induction h12 with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans ?_ ih
    have hm' : n + t ≤ m := le_trans h1 hm
    have hd1 : (0 : ℝ) < (Nat.choose (m + 1 - n) t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ m + 1 - n)
    have hd2 : (0 : ℝ) < (Nat.choose (m - n) t : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : t ≤ m - n)
    rw [div_le_div_iff₀ hd1 hd2]
    suffices hnat : Nat.choose (m + 1) t * Nat.choose (m - n) t ≤
        Nat.choose m t * Nat.choose (m + 1 - n) t by exact_mod_cast hnat
    have ha := choose_mul_sub_eq m t (by omega)
    have hb := choose_mul_sub_eq (m - n) t (by omega)
    have hsubEq : m - n + 1 = m + 1 - n := by omega
    rw [hsubEq] at hb
    have hpos : 0 < (m + 1 - t) * (m + 1 - n - t) :=
      Nat.mul_pos (by omega) (by omega)
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hL : (m + 1 - t) * (m + 1 - n - t) * (Nat.choose (m + 1) t * Nat.choose (m - n) t) =
        (m + 1) * (m + 1 - n - t) * (Nat.choose m t * Nat.choose (m - n) t) := by
      calc (m + 1 - t) * (m + 1 - n - t) * (Nat.choose (m + 1) t * Nat.choose (m - n) t)
          = ((m + 1 - t) * Nat.choose (m + 1) t) * ((m + 1 - n - t) * Nat.choose (m - n) t) := by ring
        _ = ((m + 1) * Nat.choose m t) * ((m + 1 - n - t) * Nat.choose (m - n) t) := by rw [ha]
        _ = (m + 1) * (m + 1 - n - t) * (Nat.choose m t * Nat.choose (m - n) t) := by ring
    have hR : (m + 1 - t) * (m + 1 - n - t) * (Nat.choose m t * Nat.choose (m + 1 - n) t) =
        (m + 1 - t) * (m + 1 - n) * (Nat.choose m t * Nat.choose (m - n) t) := by
      calc (m + 1 - t) * (m + 1 - n - t) * (Nat.choose m t * Nat.choose (m + 1 - n) t)
          = (m + 1 - t) * Nat.choose m t * ((m + 1 - n - t) * Nat.choose (m + 1 - n) t) := by ring
        _ = (m + 1 - t) * Nat.choose m t * ((m + 1 - n) * Nat.choose (m - n) t) := by rw [hb]
        _ = (m + 1 - t) * (m + 1 - n) * (Nat.choose m t * Nat.choose (m - n) t) := by ring
    rw [hL, hR]
    apply Nat.mul_le_mul_right
    zify [show t ≤ m + 1 by omega, show n ≤ m + 1 by omega, show t ≤ m + 1 - n by omega]
    nlinarith

/-! #### BKW Exponential Bias Decay Identity (`lpn_bkw_bias_decay_pow2`) -/

/-- Noise rate of the XOR of two independent Bernoulli(`τ₁`), Bernoulli(`τ₂`) bits. -/
def bkwXorErrorRate (tau1 tau2 : ℝ) : ℝ :=
  tau1 * (1 - tau2) + (1 - tau1) * tau2

/-- Noise rate after `a` BKW pairwise-XOR reduction steps starting from Bernoulli(`τ`). -/
def bkwIterNoiseRate (tau : ℝ) : ℕ → ℝ
  | 0 => tau
  | a + 1 => bkwXorErrorRate (bkwIterNoiseRate tau a) (bkwIterNoiseRate tau a)

/-- **BKW Bias Decay Identity (`lpn_bkw_bias_decay_pow2`)**:
After `a` BKW reduction steps (XORing `2^a` independent samples), the error bias decays
identically as `1 - 2 τ_a = (1 - 2 τ)^{2^a}`. -/
theorem lpn_bkw_bias_decay_pow2 (tau : ℝ) (a : ℕ) :
    1 - 2 * bkwIterNoiseRate tau a = (1 - 2 * tau) ^ (2 ^ a) := by
  induction a with
  | zero => simp [bkwIterNoiseRate]
  | succ k ih =>
    unfold bkwIterNoiseRate bkwXorErrorRate
    have hsq : 1 - 2 * (bkwIterNoiseRate tau k * (1 - bkwIterNoiseRate tau k) +
        (1 - bkwIterNoiseRate tau k) * bkwIterNoiseRate tau k) =
        (1 - 2 * bkwIterNoiseRate tau k) ^ 2 := by ring
    rw [hsq, ih, ← pow_mul, ← pow_succ]

/-! ### 2. Exact Real-Valued Helper Enclosures for `LPNModulus` and `multiSolLog2Interval` -/

private lemma log2ModulusInterval_contains (mod : LPNModulus) (hq : 2 ≤ mod.modulusSize) (prec : ℕ) :
    (mod.log2ModulusInterval prec).Contains (Real.log (mod.modulusSize : ℝ) / Real.log 2) := by
  cases mod with
  | f2 =>
    simp only [LPNModulus.log2ModulusInterval, LPNModulus.modulusSize, Nat.cast_ofNat]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [div_self hlog2]
    simpa using Interval.point_contains 1
  | pow2Ring bits =>
    simp only [LPNModulus.log2ModulusInterval, LPNModulus.modulusSize, Nat.cast_pow, Nat.cast_ofNat]
    have hlog2 : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [Real.log_pow, mul_div_cancel_right₀ _ hlog2]
    simpa [Interval.ofNat] using Interval.point_contains (bits : ℚ)
  | primeField p =>
    simp only [LPNModulus.modulusSize] at hq
    simp only [LPNModulus.log2ModulusInterval, LPNModulus.modulusSize]
    rw [ite_eq_right (by omega)]
    have hp : (0 : ℚ) < (p : ℚ) := by exact_mod_cast (show 0 < p by omega)
    simpa [Interval.ofNat] using (Interval.point_contains (p : ℚ)).log2 hp prec
  | generalMod q =>
    simp only [LPNModulus.modulusSize] at hq
    simp only [LPNModulus.log2ModulusInterval, LPNModulus.modulusSize]
    rw [ite_eq_right (by omega)]
    have hqPos : (0 : ℚ) < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
    simpa [Interval.ofNat] using (Interval.point_contains (q : ℚ)).log2 hqPos prec

private lemma log2NonzeroInterval_contains (mod : LPNModulus) (hq : 2 ≤ mod.modulusSize) (prec : ℕ) :
    (mod.log2NonzeroInterval prec).Contains (Real.log ((mod.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) := by
  unfold LPNModulus.log2NonzeroInterval
  dsimp only
  split_ifs with hle2
  · have hEq : mod.modulusSize = 2 := by omega
    rw [hEq]
    norm_num
    simpa using Interval.point_contains 0
  · have hpos : (0 : ℚ) < ((mod.modulusSize - 1 : ℕ) : ℚ) := by
      exact_mod_cast (show 0 < mod.modulusSize - 1 by omega)
    simpa [Interval.ofNat] using (Interval.point_contains ((mod.modulusSize - 1 : ℕ) : ℚ)).log2 hpos prec

/-- Exact real-valued multi-solution log₂ factor `log₂ S = max(0, H_noise - (N - k) log₂ q)`. -/
def multiSolLog2Real (p : LPNParams) (effT : ℕ) : ℝ :=
  if p.m ≤ p.n ∨ effT = 0 ∨ effT > p.m then 0
  else
    let log2Q := Real.log (p.modulus.modulusSize : ℝ) / Real.log 2
    let log2Qm1 := Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2
    let hNoise :=
      if p.isRegular && !p.modulus.isRing then
        let b := p.m / effT
        if b ≤ 1 then (effT : ℝ) * log2Qm1
        else (effT : ℝ) * (Real.log (b : ℝ) / Real.log 2) + (effT : ℝ) * log2Qm1
      else
        Real.log (Nat.choose p.m effT : ℝ) / Real.log 2 + (effT : ℝ) * log2Qm1
    max 0 (hNoise - ((p.m - p.n : ℕ) : ℝ) * log2Q)

private lemma multiSolLog2Interval_contains (p : LPNParams) (effT : ℕ)
    (hq : 2 ≤ p.modulus.modulusSize) (prec : ℕ) :
    (multiSolLog2Interval p effT prec).Contains (multiSolLog2Real p effT) := by
  unfold multiSolLog2Interval multiSolLog2Real
  by_cases hbad : p.m ≤ p.n ∨ effT = 0 ∨ effT > p.m
  · have hB : (p.m ≤ p.n || effT == 0 || effT > p.m) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      rcases hbad with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    rw [ite_eq_left hB, ite_eq_left hbad]
    simpa using Interval.point_contains 0
  · have hB : (p.m ≤ p.n || effT == 0 || effT > p.m) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      push Not at hbad
      exact ⟨⟨by omega, hbad.2.1⟩, by omega⟩
    rw [ite_eq_right (by simp [hB]), ite_eq_right hbad]
    push Not at hbad
    have hlog2Q := log2ModulusInterval_contains p.modulus hq prec
    have hlog2Qm1 := log2NonzeroInterval_contains p.modulus hq prec
    have hhNoise :
        (if (p.isRegular && !p.modulus.isRing) = true then
          let b := p.m / effT
          if b ≤ 1 then Interval.scaleNonneg (effT : ℚ) (p.modulus.log2NonzeroInterval prec)
          else Interval.add
            (Interval.scaleNonneg (effT : ℚ) (Interval.log2 (Interval.ofNat b) prec))
            (Interval.scaleNonneg (effT : ℚ) (p.modulus.log2NonzeroInterval prec))
        else Interval.add (log2BinomInterval p.m effT prec)
          (Interval.scaleNonneg (effT : ℚ) (p.modulus.log2NonzeroInterval prec))).Contains
        (if (p.isRegular && !p.modulus.isRing) = true then
          let b := p.m / effT
          if b ≤ 1 then (effT : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
          else (effT : ℝ) * (Real.log (b : ℝ) / Real.log 2) +
            (effT : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
        else Real.log (Nat.choose p.m effT : ℝ) / Real.log 2 +
          (effT : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)) := by
      dsimp only
      by_cases hreg : (p.isRegular && !p.modulus.isRing) = true
      · rw [ite_eq_left hreg, ite_eq_left hreg]
        by_cases hb : p.m / effT ≤ 1
        · rw [ite_eq_left hb, ite_eq_left hb]
          simpa using hlog2Qm1.scaleNonneg (Nat.cast_nonneg effT)
        · rw [ite_eq_right hb, ite_eq_right hb]
          have hbPos : (0 : ℚ) < ((p.m / effT : ℕ) : ℚ) := by
            exact_mod_cast (show 0 < p.m / effT by omega)
          have h1 : (Interval.scaleNonneg (effT : ℚ)
              (Interval.log2 (Interval.ofNat (p.m / effT)) prec)).Contains
              ((effT : ℝ) * (Real.log ((p.m / effT : ℕ) : ℝ) / Real.log 2)) := by
            simpa [Interval.ofNat] using ((Interval.point_contains ((p.m / effT : ℕ) : ℚ)).log2 hbPos prec).scaleNonneg
              (Nat.cast_nonneg effT)
          have h2 : (Interval.scaleNonneg (effT : ℚ) (p.modulus.log2NonzeroInterval prec)).Contains
              ((effT : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)) := by
            simpa using hlog2Qm1.scaleNonneg (Nat.cast_nonneg effT)
          exact h1.add h2
      · rw [ite_eq_right hreg, ite_eq_right hreg]
        have h1 := log2BinomInterval_contains hbad.2.2 prec
        have h2 : (Interval.scaleNonneg (effT : ℚ) (p.modulus.log2NonzeroInterval prec)).Contains
            ((effT : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)) := by
          simpa using hlog2Qm1.scaleNonneg (Nat.cast_nonneg effT)
        exact h1.add h2
    have hsyn : (Interval.scaleNonneg ((p.m - p.n : ℕ) : ℚ) (p.modulus.log2ModulusInterval prec)).Contains
        (((p.m - p.n : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2)) := by
      simpa using hlog2Q.scaleNonneg (Nat.cast_nonneg (p.m - p.n))
    have hdiff := (hhNoise.sub hsyn).roundOut prec
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le_max le_rfl hdiff.1
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le_max le_rfl hdiff.2

/-! ### 3. Soundness Theorems for All 5 Unbounded LPN Certifiers -/

/-! #### 3A. Information-Theoretic Entropy Floor (`certifyInfoTheoreticLowerBound_sound`) -/

/-- Exact real-valued information-theoretic entropy of an LPN / Syndrome Decoding instance
(in bits, halved for quantum Grover search). -/
def infoTheoreticEntropyReal (p : LPNParams) (quantum : Bool) : ℝ :=
  let log2Q := Real.log (p.modulus.modulusSize : ℝ) / Real.log 2
  let log2Qm1 := Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2
  let raw : ℝ :=
    if p.m = 0 then (p.n : ℝ) * log2Q
    else if p.m ≤ p.n then 0
    else
      let synCap := ((p.m - p.n : ℕ) : ℝ) * log2Q
      let noiseH :=
        match p.noise with
        | .exactWeight t =>
          if t = 0 ∨ t > p.m then 0
          else Real.log (Nat.choose p.m t : ℝ) / Real.log 2 + (t : ℝ) * log2Qm1
        | .regularWeight t =>
          let b := if t = 0 then 0 else p.m / t
          if t = 0 ∨ b ≤ 1 then 0
          else (t : ℝ) * (Real.log (b : ℝ) / Real.log 2) + (t : ℝ) * log2Qm1
        | .bernoulli tau =>
          if (tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ) then 0
          else (p.m : ℝ) * (binaryEntropyReal (tau : ℝ) + (tau : ℝ) * log2Qm1)
      min noiseH synCap
  let clamped := max 0 raw
  if quantum then clamped / 2 else clamped

/-- **Soundness of `certifyInfoTheoreticLowerBound`**:
Whenever `certifyInfoTheoreticLowerBound p targetBits quantum prec = true`, the exact real
information-theoretic entropy `infoTheoreticEntropyReal p quantum` is `≥ targetBits`. -/
theorem certifyInfoTheoreticLowerBound_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyInfoTheoreticLowerBound p targetBits quantum prec = true) :
    (targetBits : ℝ) ≤ infoTheoreticEntropyReal p quantum := by
  unfold certifyInfoTheoreticLowerBound at hcert
  by_cases hbad : (p.n == 0 || p.modulus.modulusSize < 2 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    have hbad' := hbad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad'
    rcases hbad' with ⟨⟨hnNe, hqGe2⟩, hprecGe⟩
    have hleQ : targetBits ≤ infoTheoreticLowerBoundRat p quantum prec := of_decide_eq_true hcert
    have hleR : (targetBits : ℝ) ≤ (infoTheoreticLowerBoundRat p quantum prec : ℝ) := by
      exact_mod_cast hleQ
    refine le_trans hleR ?_
    unfold infoTheoreticLowerBoundRat infoTheoreticEntropyReal
    dsimp only
    rw [ite_eq_right hbad]
    have hlog2Q := log2ModulusInterval_contains p.modulus hqGe2 prec
    have hlog2Qm1 := log2NonzeroInterval_contains p.modulus hqGe2 prec
    suffices hraw :
        ((if p.m == 0 then (p.n : ℚ) * (p.modulus.log2ModulusInterval prec).lo
          else if p.m ≤ p.n then 0
          else
            let synCapLo : ℚ := ((p.m - p.n : ℕ) : ℚ) * (p.modulus.log2ModulusInterval prec).lo
            let noiseLo : ℚ :=
              match p.noise with
              | .exactWeight t =>
                if t == 0 || t > p.m then 0
                else (log2BinomInterval p.m t prec).lo + (t : ℚ) * (p.modulus.log2NonzeroInterval prec).lo
              | .regularWeight t =>
                let b := if t == 0 then 0 else p.m / t
                if t == 0 || b ≤ 1 then 0
                else (t : ℚ) * (Interval.log2 (Interval.ofNat b) prec).lo +
                  (t : ℚ) * (p.modulus.log2NonzeroInterval prec).lo
              | .bernoulli tau =>
                if tau ≤ 0 || tau ≥ 1 then 0
                else (p.m : ℚ) * ((binaryEntropyInterval tau prec).lo +
                  tau * (p.modulus.log2NonzeroInterval prec).lo)
            min noiseLo synCapLo : ℚ) : ℝ) ≤
        (if p.m = 0 then (p.n : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2)
         else if p.m ≤ p.n then 0
         else
           let synCap := ((p.m - p.n : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2)
           let noiseH :=
             match p.noise with
             | .exactWeight t =>
               if t = 0 ∨ t > p.m then 0
               else Real.log (Nat.choose p.m t : ℝ) / Real.log 2 +
                 (t : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
             | .regularWeight t =>
               let b := if t = 0 then 0 else p.m / t
               if t = 0 ∨ b ≤ 1 then 0
               else (t : ℝ) * (Real.log (b : ℝ) / Real.log 2) +
                 (t : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
             | .bernoulli tau =>
               if (tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ) then 0
               else (p.m : ℝ) * (binaryEntropyReal (tau : ℝ) +
                 (tau : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))
           min noiseH synCap) by
      cases quantum
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_max, Rat.cast_zero]
        exact max_le_max le_rfl hraw
      · simp only [↓reduceIte, Rat.cast_div, Rat.cast_max, Rat.cast_zero, Rat.cast_ofNat]
        apply div_le_div_of_nonneg_right (max_le_max le_rfl hraw) (by norm_num)
    by_cases hm0 : p.m = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte, Rat.cast_mul, Rat.cast_natCast]
      exact mul_le_mul_of_nonneg_left hlog2Q.1 (Nat.cast_nonneg p.n)
    · have hm0B : (p.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0B, Bool.false_eq_true, ↓reduceIte, hm0]
      by_cases hmn : p.m ≤ p.n
      · simp [hmn]
      · simp only [hmn, ↓reduceIte, Rat.cast_min, Rat.cast_mul, Rat.cast_natCast]
        apply min_le_min _ (mul_le_mul_of_nonneg_left hlog2Q.1 (Nat.cast_nonneg (p.m - p.n)))
        cases hnoise : p.noise with
        | exactWeight t =>
          by_cases htbad : t = 0 ∨ t > p.m
          · have htB : (t == 0 || t > p.m) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact htbad
            simp [htB, htbad]
          · have htB : (t == 0 || t > p.m) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
              push Not at htbad; exact ⟨htbad.1, by omega⟩
            simp only [htB, Bool.false_eq_true, ↓reduceIte, htbad, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
            push Not at htbad
            exact add_le_add (log2BinomInterval_contains htbad.2 prec).1
              (mul_le_mul_of_nonneg_left hlog2Qm1.1 (Nat.cast_nonneg t))
        | regularWeight t =>
          by_cases ht0 : t = 0
          · simp [ht0]
          · have ht0B : (t == 0) = false := beq_false_of_ne ht0
            simp only [ht0B, Bool.false_eq_true, ↓reduceIte, ht0, false_or]
            by_cases hb1 : p.m / t ≤ 1
            · simp [hb1]
            · have hb1B : (decide (p.m / t ≤ 1)) = false := decide_eq_false hb1
              rw [ite_eq_right (by simp [hb1B]), ite_eq_right hb1]
              simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
              have hbPos : (0 : ℚ) < ((p.m / t : ℕ) : ℚ) := by
                exact_mod_cast (show 0 < p.m / t by omega)
              have hlogB := (Interval.point_contains ((p.m / t : ℕ) : ℚ)).log2 hbPos prec
              exact add_le_add
                (mul_le_mul_of_nonneg_left (by simpa [Interval.ofNat] using hlogB.1) (Nat.cast_nonneg t))
                (mul_le_mul_of_nonneg_left hlog2Qm1.1 (Nat.cast_nonneg t))
        | bernoulli tau =>
          by_cases htau : tau ≤ 0 ∨ tau ≥ 1
          · have htauB : (tau ≤ 0 || tau ≥ 1) = true := by
              simp only [Bool.or_eq_true, decide_eq_true_eq]; exact htau
            have htauR : (tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ) := by
              rcases htau with h1 | h2
              · left; exact_mod_cast h1
              · right; exact_mod_cast h2
            dsimp only
            rw [ite_eq_left htauB, ite_eq_left htauR, Rat.cast_zero]
          · push Not at htau
            have htauB : (tau ≤ 0 || tau ≥ 1) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact htau
            have htauR : ¬ ((tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ)) := by
              push Not; exact ⟨by exact_mod_cast htau.1, by exact_mod_cast htau.2⟩
            simp only [htauB, Bool.false_eq_true, ↓reduceIte, htauR, Rat.cast_mul, Rat.cast_add,
              Rat.cast_natCast]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg p.m)
            exact add_le_add (binaryEntropyInterval_contains tau prec).1
              (mul_le_mul_of_nonneg_left hlog2Qm1.1 (by exact_mod_cast htau.1.le))

/-! #### 3B. Unbounded Prange / Regular-Prange Soundness (`certifyPrangeUnbounded_sound`) -/

/-- Exact real-valued Prange / Regular-Prange ISD `log₂` cost at effective code length `N'`
(ring-halving-safe: uses `effectiveWeightRing` / `halvedNoiseRate` on composite rings, and
Esser–Santini regular parity elimination `k' = n - t` on regular `𝔽₂` instances). -/
def prangeLog2CostReal (p : LPNParams) (N' : ℕ) (quantum : Bool) : ℝ :=
  let raw : ℝ :=
    if p.m = 0 then
      let tau : ℝ := (p.halvedNoiseRate : ℝ)
      if tau ≤ 0 ∨ 1 ≤ tau then 0
      else Real.log (1 / (1 - tau) ^ p.n) / Real.log 2
    else
      let effT := p.effectiveWeightRing
      let logS := multiSolLog2Real p effT
      if p.isRegular && p.isBinary then
        if effT ≥ p.n ∨ N' ≤ p.n - effT then 0
        else
          let k' := p.n - effT
          (effT : ℝ) * (-(Real.log (1 - (k' : ℝ) / (N' : ℝ)) / Real.log 2)) - logS
      else
        if N' < p.n + effT then 0
        else
          Real.log ((Nat.choose N' effT : ℝ) / (Nat.choose (N' - p.n) effT : ℝ)) / Real.log 2 - logS
  let clamped := max 0 raw
  if quantum then clamped / 2 else clamped

/-- **Globally Unbounded Prange / Regular-Prange Soundness Theorem (`certifyPrangeUnbounded_sound`)**:
Whenever `certifyPrangeUnbounded p targetBits quantum prec = true`, for **EVERY** valid effective
code length `N'`:
- If `p.m = 0` (unlimited samples): `∀ N' > p.n`, `targetBits ≤ prangeLog2CostReal p N' quantum`.
- If `p.m > 0` (finite samples): `∀ N' ∈ [p.n + p.effectiveWeightRing, p.m]`,
  `targetBits ≤ prangeLog2CostReal p N' quantum`! -/
theorem certifyPrangeUnbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyPrangeUnbounded p targetBits quantum prec = true) :
    ∀ N' : ℕ,
      (if p.m = 0 then p.n < N' else p.n + p.effectiveWeightRing ≤ N' ∧ N' ≤ p.m) →
      (targetBits : ℝ) ≤ prangeLog2CostReal p N' quantum := by
  intro N' hN'
  unfold certifyPrangeUnbounded at hcert
  by_cases hbad : (p.n == 0 || p.modulus.modulusSize < 2 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    have hbad' := hbad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad'
    rcases hbad' with ⟨⟨hnNe, hqGe2⟩, hprecGe⟩
    have hleR : (targetBits : ℝ) ≤ (prangeUnboundedLowerBoundRat p quantum prec : ℝ) := by
      exact_mod_cast of_decide_eq_true hcert
    refine le_trans hleR ?_
    unfold prangeUnboundedLowerBoundRat prangeLog2CostReal
    dsimp only
    rw [ite_eq_right hbad]
    have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    suffices hraw :
        ((if p.m == 0 then
            let tau := p.halvedNoiseRate
            if tau ≤ 0 || tau ≥ 1 then 0
            else (p.n : ℚ) * (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec)).lo
          else if p.m ≤ p.n then 0
          else
            let effT := p.effectiveWeightRing
            if effT == 0 || effT > p.m - p.n then 0
            else
              let logSHi : ℚ := (multiSolLog2Interval p effT prec).hi
              if p.isRegular && p.isBinary then
                if effT ≥ p.n then 0
                else
                  let k' : ℕ := p.n - effT
                  let oneMinus : ℚ := 1 - (k' : ℚ) / (p.m : ℚ)
                  if oneMinus ≤ 0 || oneMinus ≥ 1 then 0
                  else (effT : ℚ) * (Interval.neg (Interval.log2 (Interval.point oneMinus) prec)).lo - logSHi
              else
                (log2BinomInterval p.m effT prec).lo -
                  (log2BinomInterval (p.m - p.n) effT prec).hi - logSHi : ℚ) : ℝ) ≤
        (if p.m = 0 then
           let tau : ℝ := (p.halvedNoiseRate : ℝ)
           if tau ≤ 0 ∨ 1 ≤ tau then 0
           else Real.log (1 / (1 - tau) ^ p.n) / Real.log 2
         else
           let effT := p.effectiveWeightRing
           let logS := multiSolLog2Real p effT
           if p.isRegular && p.isBinary then
             if effT ≥ p.n ∨ N' ≤ p.n - effT then 0
             else
               let k' := p.n - effT
               (effT : ℝ) * (-(Real.log (1 - (k' : ℝ) / (N' : ℝ)) / Real.log 2)) - logS
           else
             if N' < p.n + effT then 0
             else
               Real.log ((Nat.choose N' effT : ℝ) / (Nat.choose (N' - p.n) effT : ℝ)) / Real.log 2 - logS) by
      cases quantum
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_max, Rat.cast_zero]
        exact max_le_max le_rfl hraw
      · simp only [↓reduceIte, Rat.cast_div, Rat.cast_max, Rat.cast_zero, Rat.cast_ofNat]
        apply div_le_div_of_nonneg_right (max_le_max le_rfl hraw) (by norm_num)
    by_cases hm0 : p.m = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte]
      set tau := p.halvedNoiseRate
      by_cases htau : tau ≤ 0 ∨ tau ≥ 1
      · have htauB : (tau ≤ 0 || tau ≥ 1) = true := by
          simp only [Bool.or_eq_true, decide_eq_true_eq]; exact htau
        have htauR : (tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ) := by
          rcases htau with h1 | h2
          · left; exact_mod_cast h1
          · right; exact_mod_cast h2
        rw [ite_eq_left htauB, ite_eq_left htauR, Rat.cast_zero]
      · push Not at htau
        have htauB : (tau ≤ 0 || tau ≥ 1) = false := by
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact htau
        have htau0R : (0 : ℝ) < (tau : ℝ) := by exact_mod_cast htau.1
        have htau1R : (tau : ℝ) < 1 := by exact_mod_cast htau.2
        have htauR : ¬ ((tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ)) := by push Not; exact ⟨htau0R, htau1R⟩
        simp only [htauB, Bool.false_eq_true, ↓reduceIte, htauR, Rat.cast_mul, Rat.cast_natCast]
        rw [lpn_prange_bernoulli_prob_eq htau0R htau1R]
        have h1mtQ : 0 < 1 - tau := by linarith
        have hc := ((Interval.point_contains (1 - tau)).log2 h1mtQ prec).neg
        have hlo : ((Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec)).lo : ℝ) ≤
            -(Real.log (1 - (tau : ℝ)) / Real.log 2) := by
          simpa using hc.1
        exact mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg p.n)
    · have hm0B : (p.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0B, Bool.false_eq_true, ↓reduceIte, hm0] at hN' ⊢
      rcases hN' with ⟨hN'Lo, hN'Hi⟩
      set effT := p.effectiveWeightRing
      by_cases hmn : p.m ≤ p.n
      · -- Then `p.n + effT ≤ N' ≤ p.m ≤ p.n` so `effT = 0`; LHS is 0, RHS ≥ 0
        have heff0 : effT = 0 := by omega
        rw [ite_eq_left hmn, Rat.cast_zero]
        by_cases hreg : (p.isRegular && p.isBinary) = true
        · rw [ite_eq_left hreg]
          split_ifs
          · exact le_rfl
          · simp [heff0, multiSolLog2Real]
        · rw [ite_eq_right hreg]
          split_ifs
          · exact le_rfl
          · simp [heff0, multiSolLog2Real]
      · rw [ite_eq_right hmn]
        by_cases htBad : effT = 0 ∨ effT > p.m - p.n
        · have htB : (effT == 0 || effT > p.m - p.n) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact htBad
          rw [ite_eq_left htB, Rat.cast_zero]
          rcases htBad with he0 | hgt
          · by_cases hreg : (p.isRegular && p.isBinary) = true
            · rw [ite_eq_left hreg]; split_ifs <;> simp [he0, multiSolLog2Real]
            · rw [ite_eq_right hreg]; split_ifs <;> simp [he0, multiSolLog2Real]
          · omega
        · have htB : (effT == 0 || effT > p.m - p.n) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
            push Not at htBad; exact ⟨htBad.1, by omega⟩
          rw [ite_eq_right (by simp [htB])]
          push Not at htBad
          have hlogSC := multiSolLog2Interval_contains p effT hqGe2 prec
          by_cases hreg : (p.isRegular && p.isBinary) = true
          · rw [ite_eq_left hreg, ite_eq_left hreg]
            by_cases htn : effT ≥ p.n
            · rw [ite_eq_left htn, ite_eq_left (Or.inl htn), Rat.cast_zero]
            · rw [ite_eq_right htn]
              have hk'Lt : p.n - effT < N' := by omega
              rw [ite_eq_right (by omega : ¬ (effT ≥ p.n ∨ N' ≤ p.n - effT))]
              set k' : ℕ := p.n - effT
              set oneMinus : ℚ := 1 - (k' : ℚ) / (p.m : ℚ)
              by_cases hom : oneMinus ≤ 0 ∨ oneMinus ≥ 1
              · exfalso
                have hk'Pos : (0 : ℚ) < (k' : ℚ) := by exact_mod_cast (show 0 < k' by omega)
                have hmPosQ : (0 : ℚ) < (p.m : ℚ) := by exact_mod_cast (show 0 < p.m by omega)
                have hk'LtM : (k' : ℚ) < (p.m : ℚ) := by exact_mod_cast (show k' < p.m by omega)
                have hdiv0 : 0 < (k' : ℚ) / (p.m : ℚ) := div_pos hk'Pos hmPosQ
                have hdiv1 : (k' : ℚ) / (p.m : ℚ) < 1 := (div_lt_one hmPosQ).mpr hk'LtM
                rcases hom with h1 | h2 <;> linarith
              · push Not at hom
                have homB : (oneMinus ≤ 0 || oneMinus ≥ 1) = false := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]; exact hom
                rw [ite_eq_right (by simp [homB])]
                simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
                have hc := ((Interval.point_contains oneMinus).log2 hom.1 prec).neg
                -- Antitonicity: `N' ≤ p.m ⇒ 1 - k'/N' ≤ 1 - k'/p.m ⇒ -log₂(1 - k'/p.m) ≤ -log₂(1 - k'/N')`
                have hN'Pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (show 0 < N' by omega)
                have hmPosR : (0 : ℝ) < (p.m : ℝ) := by exact_mod_cast (show 0 < p.m by omega)
                have h1mN'Pos : 0 < 1 - (k' : ℝ) / (N' : ℝ) := by
                  rw [sub_pos, div_lt_one hN'Pos]; exact_mod_cast hk'Lt
                have h1mLe : 1 - (k' : ℝ) / (N' : ℝ) ≤ (oneMinus : ℝ) := by
                  have hcast : (oneMinus : ℝ) = 1 - (k' : ℝ) / (p.m : ℝ) := by
                    simp [oneMinus]
                  rw [hcast]
                  have hfrac : (k' : ℝ) / (p.m : ℝ) ≤ (k' : ℝ) / (N' : ℝ) :=
                    div_le_div_of_nonneg_left (Nat.cast_nonneg k') hN'Pos (by exact_mod_cast hN'Hi)
                  linarith
                have hlogLe : -(Real.log (oneMinus : ℝ) / Real.log 2) ≤
                    -(Real.log (1 - (k' : ℝ) / (N' : ℝ)) / Real.log 2) := by
                  have := Real.log_le_log h1mN'Pos h1mLe
                  have := div_le_div_of_nonneg_right this hlog2Pos.le
                  linarith
                have hterm1 : (effT : ℝ) * ((Interval.neg (Interval.log2 (Interval.point oneMinus) prec)).lo : ℝ) ≤
                    (effT : ℝ) * (-(Real.log (1 - (k' : ℝ) / (N' : ℝ)) / Real.log 2)) :=
                  mul_le_mul_of_nonneg_left (le_trans hc.1 hlogLe) (Nat.cast_nonneg effT)
                linarith [hlogSC.2]
          · rw [ite_eq_right hreg, ite_eq_right hreg, ite_eq_right (by omega : ¬ N' < p.n + effT)]
            simp only [Rat.cast_sub]
            have hanti := lpn_prange_ratio_anti (n := p.n) (t := effT) hN'Lo hN'Hi
            have hchMPos : (0 : ℝ) < (Nat.choose p.m effT : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : effT ≤ p.m)
            have hchMnPos : (0 : ℝ) < (Nat.choose (p.m - p.n) effT : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : effT ≤ p.m - p.n)
            have hlogAnti : Real.log ((Nat.choose p.m effT : ℝ) / (Nat.choose (p.m - p.n) effT : ℝ)) / Real.log 2 ≤
                Real.log ((Nat.choose N' effT : ℝ) / (Nat.choose (N' - p.n) effT : ℝ)) / Real.log 2 :=
              div_le_div_of_nonneg_right (Real.log_le_log (div_pos hchMPos hchMnPos) hanti) hlog2Pos.le
            have hsplit : Real.log ((Nat.choose p.m effT : ℝ) / (Nat.choose (p.m - p.n) effT : ℝ)) / Real.log 2 =
                Real.log (Nat.choose p.m effT : ℝ) / Real.log 2 -
                Real.log (Nat.choose (p.m - p.n) effT : ℝ) / Real.log 2 := by
              rw [Real.log_div hchMPos.ne' hchMnPos.ne']; ring
            have hb1 := log2BinomInterval_contains (by omega : effT ≤ p.m) prec
            have hb2 := log2BinomInterval_contains (by omega : effT ≤ p.m - p.n) prec
            linarith [hb1.1, hb2.2, hlogSC.2]

/-! #### 3C. Unbounded Generalized ISD Soundness (`certifyISDUnbounded_sound`) -/

/-- Exact real-valued universal Stern/Dumer/BJMM ISD `log₂` lower-bound cost at weight split `pw`
and collision window `ell`:
- Unlimited `m = 0` (Bernoulli `τ_eff`):
  `max(0, (1/2) log₂ C(n, pw) + (pw/2) log₂(q - 1), (n - pw)(-log₂(1 - τ)) + pw(-log₂ τ) - (1/2) log₂ C(n, pw) + (pw/2) log₂(q - 1))`
- Finite `m = N > n`:
  combines hit probability `C(n + ell, pw) C(N - n - ell, t - pw) / C(N, t)` with birthday/collision
  work floor `max(√(C(n + ell, pw)(q - 1)^pw), C(n + ell, pw)(q - 1)^pw / q^ell)`.
Adjusted by `1/2` when `quantum = true`. -/
def isdLog2CostReal (p : LPNParams) (pw ell : ℕ) (quantum : Bool) : ℝ :=
  let log2Q := Real.log (p.modulus.modulusSize : ℝ) / Real.log 2
  let log2Qm1 := Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2
  let cls : ℝ :=
    if p.m = 0 then
      let tau : ℝ := (p.halvedNoiseRate : ℝ)
      if tau ≤ 0 ∨ 1 ≤ tau ∨ pw > p.n then 0
      else
        let logBin := Real.log (Nat.choose p.n pw : ℝ) / Real.log 2
        let f1 := logBin / 2 + ((pw : ℝ) / 2) * log2Qm1
        let f2 := ((p.n - pw : ℕ) : ℝ) * (-(Real.log (1 - tau) / Real.log 2)) +
          (pw : ℝ) * (-(Real.log tau / Real.log 2)) - logBin / 2 + ((pw : ℝ) / 2) * log2Qm1
        max 0 (max f1 f2)
    else
      let effT := p.effectiveWeightRing
      let r := p.m - p.n
      let tp := effT - pw
      if p.m ≤ p.n ∨ pw > min effT p.n ∨ ell + tp > r then 0
      else
        let logBinNt := Real.log (Nat.choose p.m effT : ℝ) / Real.log 2
        let logBinWin := Real.log (Nat.choose (p.n + ell) pw : ℝ) / Real.log 2
        let logBinRem := Real.log (Nat.choose (r - ell) tp : ℝ) / Real.log 2
        let logS := multiSolLog2Real p effT
        let f1 := logBinNt - logBinWin / 2 - logBinRem + ((pw : ℝ) / 2) * log2Qm1 - logS
        let f2 := logBinNt - logBinRem + (pw : ℝ) * log2Qm1 - (ell : ℝ) * log2Q - logS
        let f3 := logBinWin / 2 + ((pw : ℝ) / 2) * log2Qm1 - logS
        max 0 (max f1 (max f2 f3))
  if quantum then cls / 2 else cls

/-- Monotonicity of `Nat.choose n k` on `[0, n / 2]` and antitonicity on `[n / 2, n]`. -/
private lemma choose_le_choose_of_le_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    Nat.choose n a ≤ Nat.choose n b := by
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih =>
    refine le_trans (ih (by omega)) ?_
    have hstep := Nat.choose_succ_right_eq n m
    have hle : m + 1 ≤ n - m := by omega
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos m)
    calc Nat.choose n m * (m + 1) ≤ Nat.choose n m * (n - m) := Nat.mul_le_mul_left _ hle
      _ = Nat.choose n (m + 1) * (m + 1) := by linarith

private lemma choose_le_choose_of_half_le {n a b : ℕ} (ha : n / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    Nat.choose n b ≤ Nat.choose n a := by
  by_cases haEq : a = n / 2
  · subst haEq
    by_cases hbEq : b = n / 2
    · subst hbEq; exact le_rfl
    · rw [← Nat.choose_symm hb]
      exact choose_le_choose_of_le_half (by omega) le_rfl
  · rw [← Nat.choose_symm hb, ← Nat.choose_symm (le_trans hab hb)]
    exact choose_le_choose_of_le_half (by omega) (by omega)

private lemma choose_le_choose_half (n k : ℕ) : Nat.choose n k ≤ Nat.choose n (n / 2) := by
  by_cases hkn : k ≤ n
  · by_cases hhalf : k ≤ n / 2
    · exact choose_le_choose_of_le_half hhalf le_rfl
    · exact choose_le_choose_of_half_le (by omega) (by omega) hkn
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private lemma log2_choose_mono_n {n1 n2 k : ℕ} (h12 : n1 ≤ n2) (hk : k ≤ n1) :
    Real.log (Nat.choose n1 k : ℝ) / Real.log 2 ≤ Real.log (Nat.choose n2 k : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < (Nat.choose n1 k : ℝ) := by exact_mod_cast Nat.choose_pos hk
  exact div_le_div_of_nonneg_right
    (Real.log_le_log hpos (by exact_mod_cast Nat.choose_le_choose k h12)) hlog2.le

private lemma log2_choose_mono_k_half {n a b : ℕ} (hab : a ≤ b) (hb : b ≤ n / 2) :
    Real.log (Nat.choose n a : ℝ) / Real.log 2 ≤ Real.log (Nat.choose n b : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < (Nat.choose n a : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  exact div_le_div_of_nonneg_right
    (Real.log_le_log hpos (by exact_mod_cast choose_le_choose_of_le_half hab hb)) hlog2.le

private lemma log2_choose_anti_k_half {n a b : ℕ} (ha : n / 2 ≤ a) (hab : a ≤ b) (hb : b ≤ n) :
    Real.log (Nat.choose n b : ℝ) / Real.log 2 ≤ Real.log (Nat.choose n a : ℝ) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : (0 : ℝ) < (Nat.choose n b : ℝ) := by exact_mod_cast Nat.choose_pos hb
  exact div_le_div_of_nonneg_right
    (Real.log_le_log hpos (by exact_mod_cast choose_le_choose_of_half_le ha hab hb)) hlog2.le

private lemma isdFiniteBlockLower_sound {p : LPNParams} {pw ellLo ellHi ell : ℕ}
    {logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi : ℚ} {quantum : Bool} {prec : ℕ}
    (hmn : p.n < p.m) (hq : 2 ≤ p.modulus.modulusSize)
    (hpw : pw ≤ min p.effectiveWeightRing p.n)
    (hellLo : ellLo ≤ ell) (hellHi : ell ≤ ellHi)
    (hellValid : ellHi + (p.effectiveWeightRing - pw) ≤ p.m - p.n)
    (hNt : (logBinNtLo : ℝ) ≤ Real.log (Nat.choose p.m p.effectiveWeightRing : ℝ) / Real.log 2)
    (hQHi : Real.log (p.modulus.modulusSize : ℝ) / Real.log 2 ≤ (log2QHi : ℝ))
    (hQm1Lo : (log2Qm1Lo : ℝ) ≤ Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
    (hSHi : multiSolLog2Real p p.effectiveWeightRing ≤ (logSHi : ℝ)) :
    (isdFiniteBlockLower p.m p.n p.effectiveWeightRing pw ellLo ellHi
      logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi quantum prec : ℝ) ≤
      isdLog2CostReal p pw ell quantum := by
  unfold isdFiniteBlockLower isdLog2CostReal
  dsimp only
  have hm0 : p.m ≠ 0 := by omega
  have hnotBadB : (ellLo > ellHi || ellHi + (p.effectiveWeightRing - pw) > p.m - p.n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega
  rw [ite_eq_right (by simp [hnotBadB]), ite_eq_right hm0,
      ite_eq_right (by omega : ¬ (p.m ≤ p.n ∨ pw > min p.effectiveWeightRing p.n ∨ ell + (p.effectiveWeightRing - pw) > p.m - p.n))]
  have hwinHi : Real.log (Nat.choose (p.n + ell) pw : ℝ) / Real.log 2 ≤
      ((log2BinomInterval (p.n + ellHi) pw prec).hi : ℝ) :=
    le_trans (log2_choose_mono_n (by omega) (by omega))
      (log2BinomInterval_contains (by omega : pw ≤ p.n + ellHi) prec).2
  have hwinLo : ((log2BinomInterval (p.n + ellLo) pw prec).lo : ℝ) ≤
      Real.log (Nat.choose (p.n + ell) pw : ℝ) / Real.log 2 :=
    le_trans (log2BinomInterval_contains (by omega : pw ≤ p.n + ellLo) prec).1
      (log2_choose_mono_n (by omega) (by omega))
  have hremHi : Real.log (Nat.choose (p.m - p.n - ell) (p.effectiveWeightRing - pw) : ℝ) / Real.log 2 ≤
      ((log2BinomInterval (p.m - p.n - ellLo) (p.effectiveWeightRing - pw) prec).hi : ℝ) :=
    le_trans (log2_choose_mono_n (by omega) (by omega))
      (log2BinomInterval_contains (by omega : p.effectiveWeightRing - pw ≤ p.m - p.n - ellLo) prec).2
  have hqPos : (0 : ℝ) ≤ Real.log (p.modulus.modulusSize : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.modulus.modulusSize by omega)))
      (Real.log_pos (by norm_num)).le
  have hellMul : (ell : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) ≤
      (ellHi : ℝ) * (log2QHi : ℝ) :=
    mul_le_mul (by exact_mod_cast hellHi) hQHi hqPos (Nat.cast_nonneg ellHi)
  have hpwQm1 : (pw : ℝ) * (log2Qm1Lo : ℝ) ≤
      (pw : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
    mul_le_mul_of_nonneg_left hQm1Lo (Nat.cast_nonneg pw)
  have hf1 : (logBinNtLo : ℝ) - ((log2BinomInterval (p.n + ellHi) pw prec).hi : ℝ) / 2 -
      ((log2BinomInterval (p.m - p.n - ellLo) (p.effectiveWeightRing - pw) prec).hi : ℝ) +
      ((pw : ℝ) / 2) * (log2Qm1Lo : ℝ) - (logSHi : ℝ) ≤
      Real.log (Nat.choose p.m p.effectiveWeightRing : ℝ) / Real.log 2 -
      (Real.log (Nat.choose (p.n + ell) pw : ℝ) / Real.log 2) / 2 -
      Real.log (Nat.choose (p.m - p.n - ell) (p.effectiveWeightRing - pw) : ℝ) / Real.log 2 +
      ((pw : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
      multiSolLog2Real p p.effectiveWeightRing := by linarith
  have hf2 : (logBinNtLo : ℝ) -
      ((log2BinomInterval (p.m - p.n - ellLo) (p.effectiveWeightRing - pw) prec).hi : ℝ) +
      (pw : ℝ) * (log2Qm1Lo : ℝ) - (ellHi : ℝ) * (log2QHi : ℝ) - (logSHi : ℝ) ≤
      Real.log (Nat.choose p.m p.effectiveWeightRing : ℝ) / Real.log 2 -
      Real.log (Nat.choose (p.m - p.n - ell) (p.effectiveWeightRing - pw) : ℝ) / Real.log 2 +
      (pw : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
      (ell : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) -
      multiSolLog2Real p p.effectiveWeightRing := by linarith
  have hf3 : ((log2BinomInterval (p.n + ellLo) pw prec).lo : ℝ) / 2 +
      ((pw : ℝ) / 2) * (log2Qm1Lo : ℝ) - (logSHi : ℝ) ≤
      (Real.log (Nat.choose (p.n + ell) pw : ℝ) / Real.log 2) / 2 +
      ((pw : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
      multiSolLog2Real p p.effectiveWeightRing := by linarith
  have hmax : max (0 : ℝ) (max _ (max _ _)) ≤ max (0 : ℝ) (max _ (max _ _)) :=
    max_le_max le_rfl (max_le_max hf1 (max_le_max hf2 hf3))
  cases quantum
  · simpa using hmax
  · simpa using div_le_div_of_nonneg_right hmax (by norm_num : (0 : ℝ) ≤ 2)

private lemma isdCheckEllRange_sound {p : LPNParams} {pw ellLo ellHi : ℕ}
    {logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi targetBits : ℚ} {quantum : Bool} {prec : ℕ}
    (hmn : p.n < p.m) (hq : 2 ≤ p.modulus.modulusSize)
    (hpw : pw ≤ min p.effectiveWeightRing p.n)
    (hellValid : ellHi + (p.effectiveWeightRing - pw) ≤ p.m - p.n)
    (hNt : (logBinNtLo : ℝ) ≤ Real.log (Nat.choose p.m p.effectiveWeightRing : ℝ) / Real.log 2)
    (hQHi : Real.log (p.modulus.modulusSize : ℝ) / Real.log 2 ≤ (log2QHi : ℝ))
    (hQm1Lo : (log2Qm1Lo : ℝ) ≤ Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
    (hSHi : multiSolLog2Real p p.effectiveWeightRing ≤ (logSHi : ℝ))
    (hok : isdCheckEllRange p.m p.n p.effectiveWeightRing pw logBinNtLo log2QLo log2QHi
      log2Qm1Lo logSHi targetBits quantum prec ellLo ellHi = true) :
    ∀ ell : ℕ, ellLo ≤ ell → ell ≤ ellHi → (targetBits : ℝ) ≤ isdLog2CostReal p pw ell quantum := by
  unfold isdCheckEllRange at hok
  suffices ∀ (d : ℕ) (lo hi : ℕ), hi - lo = d →
      hi + (p.effectiveWeightRing - pw) ≤ p.m - p.n →
      isdCheckEllRange.go p.m p.n p.effectiveWeightRing pw logBinNtLo log2QLo log2QHi
        log2Qm1Lo logSHi targetBits quantum prec lo hi = true →
      ∀ ell : ℕ, lo ≤ ell → ell ≤ hi → (targetBits : ℝ) ≤ isdLog2CostReal p pw ell quantum by
    exact this (ellHi - ellLo) ellLo ellHi rfl hellValid hok
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hhiV hgo ell hlo hhi
    rw [isdCheckEllRange.go] at hgo
    dsimp only at hgo
    by_cases hgt : lo > hi
    · omega
    · rw [ite_eq_right hgt] at hgo
      by_cases hle : targetBits ≤ isdFiniteBlockLower p.m p.n p.effectiveWeightRing pw lo hi
          logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi quantum prec
      · have hleR : (targetBits : ℝ) ≤
            (isdFiniteBlockLower p.m p.n p.effectiveWeightRing pw lo hi
              logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi quantum prec : ℝ) := by exact_mod_cast hle
        exact le_trans hleR (isdFiniteBlockLower_sound hmn hq hpw hlo hhi hhiV hNt hQHi hQm1Lo hSHi)
      · rw [ite_eq_right hle] at hgo
        by_cases heq : lo = hi
        · rw [ite_eq_left heq] at hgo; cases hgo
        · rw [ite_eq_right heq] at hgo
          simp only [Bool.and_eq_true] at hgo
          set mid := (lo + hi) / 2
          by_cases hleft : ell ≤ mid
          · exact ih (mid - lo) (by omega) lo mid rfl (by omega) hgo.1 ell hlo hleft
          · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl hhiV hgo.2 ell (by omega) hhi

private lemma isdBernoulliBlockLower_sound {p : LPNParams} {pLo pHi pw : ℕ}
    {negLog1mTauLo negLogTauLo log2Qm1Lo : ℚ} {quantum : Bool} {prec : ℕ}
    (hm0 : p.m = 0)
    (htau0 : 0 < (p.halvedNoiseRate : ℝ)) (htau1 : (p.halvedNoiseRate : ℝ) < 1)
    (hpLo : pLo ≤ pw) (hpHi : pw ≤ pHi) (hpHiN : pHi ≤ p.n)
    (h1mt : (negLog1mTauLo : ℝ) ≤ -(Real.log (1 - (p.halvedNoiseRate : ℝ)) / Real.log 2))
    (h1mtNn : 0 ≤ (negLog1mTauLo : ℝ))
    (ht : (negLogTauLo : ℝ) ≤ -(Real.log (p.halvedNoiseRate : ℝ) / Real.log 2))
    (htNn : 0 ≤ (negLogTauLo : ℝ))
    (hQm1Lo : (log2Qm1Lo : ℝ) ≤ Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
    (hQm1Nn : 0 ≤ (log2Qm1Lo : ℝ)) :
    (isdBernoulliBlockLower p.n negLog1mTauLo negLogTauLo log2Qm1Lo quantum prec pLo pHi : ℝ) ≤
      isdLog2CostReal p pw 0 quantum := by
  unfold isdBernoulliBlockLower isdLog2CostReal
  dsimp only
  have hnotBad : (pLo > pHi || pHi > p.n) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega
  have hcondR : ¬ ((p.halvedNoiseRate : ℝ) ≤ 0 ∨ 1 ≤ (p.halvedNoiseRate : ℝ) ∨ pw > p.n) := by
    push Not; exact ⟨htau0, htau1, by omega⟩
  rw [ite_eq_right (by simp [hnotBad]), ite_eq_left hm0, ite_eq_right hcondR]
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbinHi : Real.log (Nat.choose p.n pw : ℝ) / Real.log 2 ≤
      ((if pHi ≤ p.n / 2 then (log2BinomInterval p.n pHi prec).hi
        else if pLo ≥ p.n / 2 then (log2BinomInterval p.n pLo prec).hi
        else (log2BinomInterval p.n (p.n / 2) prec).hi : ℚ) : ℝ) := by
    split_ifs with h1 h2
    · exact le_trans (log2_choose_mono_k_half hpHi h1) (log2BinomInterval_contains hpHiN prec).2
    · exact le_trans (log2_choose_anti_k_half h2 hpLo (by omega))
        (log2BinomInterval_contains (by omega : pLo ≤ p.n) prec).2
    · have hchPos : (0 : ℝ) < (Nat.choose p.n pw : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
      have hle : Real.log (Nat.choose p.n pw : ℝ) / Real.log 2 ≤
          Real.log (Nat.choose p.n (p.n / 2) : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right
          (Real.log_le_log hchPos (by exact_mod_cast choose_le_choose_half p.n pw)) hlog2Pos.le
      exact le_trans hle (log2BinomInterval_contains (Nat.div_le_self p.n 2) prec).2
  have hbinLo : (min (log2BinomInterval p.n pLo prec).lo (log2BinomInterval p.n pHi prec).lo : ℝ) ≤
      Real.log (Nat.choose p.n pw : ℝ) / Real.log 2 := by
    by_cases hhalf : pw ≤ p.n / 2
    · exact le_trans (by exact_mod_cast min_le_left _ _)
        (le_trans (log2BinomInterval_contains (by omega : pLo ≤ p.n) prec).1
          (log2_choose_mono_k_half hpLo hhalf))
    · exact le_trans (by exact_mod_cast min_le_right _ _)
        (le_trans (log2BinomInterval_contains hpHiN prec).1
          (log2_choose_anti_k_half (by omega) hpHi hpHiN))
  have hqm : ((pLo : ℝ) / 2) * (log2Qm1Lo : ℝ) ≤
      ((pw : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
    mul_le_mul (by have hle : (pLo : ℝ) ≤ (pw : ℝ) := (by exact_mod_cast hpLo); linarith)
      hQm1Lo hQm1Nn (by positivity)
  have hterm1 : ((p.n - pHi : ℕ) : ℝ) * (negLog1mTauLo : ℝ) ≤
      ((p.n - pw : ℕ) : ℝ) * (-(Real.log (1 - (p.halvedNoiseRate : ℝ)) / Real.log 2)) :=
    mul_le_mul (by exact_mod_cast (show p.n - pHi ≤ p.n - pw by omega)) h1mt h1mtNn (Nat.cast_nonneg _)
  have hterm2 : (pLo : ℝ) * (negLogTauLo : ℝ) ≤
      (pw : ℝ) * (-(Real.log (p.halvedNoiseRate : ℝ) / Real.log 2)) :=
    mul_le_mul (by exact_mod_cast hpLo) ht htNn (Nat.cast_nonneg _)
  have hcls :
      max (0 : ℝ) (max
        ((min (log2BinomInterval p.n pLo prec).lo (log2BinomInterval p.n pHi prec).lo : ℝ) / 2 +
          ((pLo : ℝ) / 2) * (log2Qm1Lo : ℝ))
        (((p.n - pHi : ℕ) : ℝ) * (negLog1mTauLo : ℝ) + (pLo : ℝ) * (negLogTauLo : ℝ) -
          ((if pHi ≤ p.n / 2 then (log2BinomInterval p.n pHi prec).hi
            else if pLo ≥ p.n / 2 then (log2BinomInterval p.n pLo prec).hi
            else (log2BinomInterval p.n (p.n / 2) prec).hi : ℚ) : ℝ) / 2 +
          ((pLo : ℝ) / 2) * (log2Qm1Lo : ℝ))) ≤
      max (0 : ℝ) (max
        ((Real.log (Nat.choose p.n pw : ℝ) / Real.log 2) / 2 +
          ((pw : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))
        (((p.n - pw : ℕ) : ℝ) * (-(Real.log (1 - (p.halvedNoiseRate : ℝ)) / Real.log 2)) +
          (pw : ℝ) * (-(Real.log (p.halvedNoiseRate : ℝ) / Real.log 2)) -
          (Real.log (Nat.choose p.n pw : ℝ) / Real.log 2) / 2 +
          ((pw : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))) :=
    max_le_max le_rfl (max_le_max (by linarith) (by linarith))
  cases quantum
  · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; exact hcls
  · simp only [↓reduceIte]; push_cast; exact div_le_div_of_nonneg_right hcls (by norm_num : (0 : ℝ) ≤ 2)

private lemma isdCheckBernoulliPRange_sound {p : LPNParams} {pLo pHi : ℕ}
    {negLog1mTauLo negLogTauLo log2Qm1Lo targetBits : ℚ} {quantum : Bool} {prec : ℕ}
    (hm0 : p.m = 0) (hpHiN : pHi ≤ p.n)
    (htau0 : 0 < (p.halvedNoiseRate : ℝ)) (htau1 : (p.halvedNoiseRate : ℝ) < 1)
    (h1mt : (negLog1mTauLo : ℝ) ≤ -(Real.log (1 - (p.halvedNoiseRate : ℝ)) / Real.log 2))
    (h1mtNn : 0 ≤ (negLog1mTauLo : ℝ))
    (ht : (negLogTauLo : ℝ) ≤ -(Real.log (p.halvedNoiseRate : ℝ) / Real.log 2))
    (htNn : 0 ≤ (negLogTauLo : ℝ))
    (hQm1Lo : (log2Qm1Lo : ℝ) ≤ Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
    (hQm1Nn : 0 ≤ (log2Qm1Lo : ℝ))
    (hok : isdCheckBernoulliPRange p.n negLog1mTauLo negLogTauLo log2Qm1Lo targetBits quantum prec pLo pHi = true) :
    ∀ pw : ℕ, pLo ≤ pw → pw ≤ pHi → (targetBits : ℝ) ≤ isdLog2CostReal p pw 0 quantum := by
  unfold isdCheckBernoulliPRange at hok
  suffices ∀ (d : ℕ) (lo hi : ℕ), hi - lo = d → hi ≤ p.n →
      isdCheckBernoulliPRange.go p.n negLog1mTauLo negLogTauLo log2Qm1Lo targetBits quantum prec lo hi = true →
      ∀ pw : ℕ, lo ≤ pw → pw ≤ hi → (targetBits : ℝ) ≤ isdLog2CostReal p pw 0 quantum by
    exact this (pHi - pLo) pLo pHi rfl hpHiN hok
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hhiN hgo pw hlo hhi
    rw [isdCheckBernoulliPRange.go] at hgo
    dsimp only at hgo
    by_cases hgt : lo > hi
    · omega
    · rw [ite_eq_right hgt] at hgo
      by_cases hle : targetBits ≤ isdBernoulliBlockLower p.n negLog1mTauLo negLogTauLo log2Qm1Lo quantum prec lo hi
      · have hleR : (targetBits : ℝ) ≤
            (isdBernoulliBlockLower p.n negLog1mTauLo negLogTauLo log2Qm1Lo quantum prec lo hi : ℝ) := by
          exact_mod_cast hle
        exact le_trans hleR
          (isdBernoulliBlockLower_sound hm0 htau0 htau1 hlo hhi hhiN h1mt h1mtNn ht htNn hQm1Lo hQm1Nn)
      · rw [ite_eq_right hle] at hgo
        by_cases heq : lo = hi
        · rw [ite_eq_left heq] at hgo; cases hgo
        · rw [ite_eq_right heq] at hgo
          simp only [Bool.and_eq_true] at hgo
          set mid := (lo + hi) / 2
          by_cases hleft : pw ≤ mid
          · exact ih (mid - lo) (by omega) lo mid rfl (by omega) hgo.1 pw hlo hleft
          · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl hhiN hgo.2 pw (by omega) hhi

/-- **Globally Unbounded Generalized ISD Soundness Theorem (`certifyISDUnbounded_sound`)**:
Whenever `certifyISDUnbounded p targetBits quantum prec = true`:
- For unlimited `m = 0`: `∀ pw ≤ p.n`, `targetBits ≤ isdLog2CostReal p pw 0 quantum`.
- For finite `m > n`: `∀ pw ≤ min p.effectiveWeightRing p.n, ∀ ell ≤ p.m - p.n`,
  `p.effectiveWeightRing - pw ≤ p.m - p.n - ell → targetBits ≤ isdLog2CostReal p pw ell quantum`! -/
theorem certifyISDUnbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyISDUnbounded p targetBits quantum prec = true) :
    ∀ pw ell : ℕ,
      (if p.m = 0 then pw ≤ p.n ∧ ell = 0
       else pw ≤ min p.effectiveWeightRing p.n ∧ ell + (p.effectiveWeightRing - pw) ≤ p.m - p.n) →
      (targetBits : ℝ) ≤ isdLog2CostReal p pw ell quantum := by
  intro pw ell hvalid
  unfold certifyISDUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : (p.n == 0 || p.modulus.modulusSize < 2 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    by_cases htb0 : targetBits ≤ 0
    · -- `targetBits ≤ 0`, while `isdLog2CostReal ≥ 0`
      have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
      refine le_trans htbR ?_
      unfold isdLog2CostReal
      dsimp only
      cases quantum
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> first | exact le_rfl | exact le_max_left 0 _
      · simp only [↓reduceIte]
        apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)
        split_ifs <;> first | exact le_rfl | exact le_max_left 0 _
    · rw [ite_eq_right htb0] at hcert
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad
      rcases hbad with ⟨⟨hnNe, hqGe2⟩, hprecGe⟩
      have hlog2Qm1 := log2NonzeroInterval_contains p.modulus hqGe2 prec
      have hQm1LoNn : (0 : ℝ) ≤ ((p.modulus.log2NonzeroInterval prec).lo : ℝ) := by
        unfold LPNModulus.log2NonzeroInterval
        dsimp only
        split_ifs with hle2
        · simp [Interval.point]
        · have hlogNn : (0 : ℚ) ≤ (Interval.log (Interval.ofNat (p.modulus.modulusSize - 1)) prec).lo := by
            unfold Interval.log Interval.ofNat Interval.point Interval.logRat
            dsimp only
            have hposQ : (0 : ℚ) < ((p.modulus.modulusSize - 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < p.modulus.modulusSize - 1)
            rw [ite_eq_right (not_le.mpr hposQ), ite_eq_right (not_le.mpr hposQ)]
            have hk0 : (0 : ℤ) ≤ Interval.frexpExp ((p.modulus.modulusSize - 1 : ℕ) : ℚ) := by
              unfold Interval.frexpExp
              dsimp only
              have hden : ((p.modulus.modulusSize - 1 : ℕ) : ℚ).den = 1 := Rat.den_natCast _
              have hnum : ((p.modulus.modulusSize - 1 : ℕ) : ℚ).num.toNat = p.modulus.modulusSize - 1 := by
                simp
              rw [hden, hnum]
              have hlog1 : Nat.log2 1 = 0 := rfl
              rw [hlog1]
              simp only [Nat.cast_zero, sub_zero]
              have hlogGe1 : 1 ≤ Nat.log2 (p.modulus.modulusSize - 1) := by
                rw [Nat.le_log2 (by omega)]; omega
              split_ifs <;> omega
            set mLo : ℚ := max 1 (Interval.floorDyadic (prec + 4) (((p.modulus.modulusSize - 1 : ℕ) : ℚ) *
                Interval.twoPowInt (-Interval.frexpExp ((p.modulus.modulusSize - 1 : ℕ) : ℚ))))
            have hmLoGe1 : (1 : ℚ) ≤ mLo := le_max_left 1 _
            have hunitNn : (0 : ℚ) ≤ (Interval.logUnitRat mLo (Interval.seriesOrder prec) prec).lo := by
              unfold Interval.logUnitRat
              dsimp only
              split_ifs
              · simp [Interval.point]
              · apply Interval.floorDyadic_nonneg
                have htNn : (0 : ℚ) ≤ (mLo - 1) / (mLo + 1) :=
                  div_nonneg (by linarith) (by linarith)
                unfold Interval.logAtanhSum
                suffices ∀ (n j : ℕ) (t tpow acc : ℚ), 0 ≤ t → 0 ≤ tpow → 0 ≤ acc →
                    0 ≤ Interval.logAtanhSum.go (t * t) j tpow acc n by
                  exact this _ 0 _ _ 0 htNn htNn le_rfl
                intro m
                induction m with
                | zero =>
                  intro _ _ _ _ _ _ hacc
                  unfold Interval.logAtanhSum.go
                  exact mul_nonneg (by norm_num) hacc
                | succ r ih =>
                  intro j t tpow acc ht htp hacc
                  unfold Interval.logAtanhSum.go
                  exact ih (j + 1) t (tpow * (t * t)) (acc + tpow / ((2 * j + 1 : ℕ) : ℚ))
                    ht (mul_nonneg htp (mul_nonneg ht ht)) (add_nonneg hacc (div_nonneg htp (Nat.cast_nonneg _)))
            apply Interval.floorDyadic_nonneg
            simp only [Interval.add, hk0, ↓reduceIte, Interval.scaleNonneg]
            have hln2LoNn : (0 : ℚ) ≤ Interval.ln2.lo := by unfold Interval.ln2; norm_num
            exact add_nonneg (mul_nonneg (by exact_mod_cast hk0) hln2LoNn) hunitNn
          have hln2Pos : (0 : ℚ) < Interval.ln2.lo := by unfold Interval.ln2; norm_num
          have hinvNn : (0 : ℚ) ≤ (Interval.invPos Interval.ln2 prec).lo := by
            unfold Interval.invPos
            dsimp only
            rw [ite_eq_left hln2Pos]
            apply Interval.floorDyadic_nonneg
            have hln2Hi : (0 : ℚ) < Interval.ln2.hi := by unfold Interval.ln2; norm_num
            exact div_nonneg (by norm_num) hln2Hi.le
          have hmulNn : (0 : ℚ) ≤ (Interval.divPos (Interval.log (Interval.ofNat (p.modulus.modulusSize - 1)) prec) Interval.ln2 prec).lo := by
            unfold Interval.divPos Interval.mulRound Interval.roundOut
            apply Interval.floorDyadic_nonneg
            unfold Interval.mul
            rw [ite_eq_left hlogNn, ite_eq_left hinvNn]
            exact mul_nonneg hlogNn hinvNn
          exact_mod_cast hmulNn
      by_cases hm0 : p.m = 0
      · simp only [hm0, beq_self_eq_true, ↓reduceIte] at hcert hvalid
        rcases hvalid with ⟨hpwN, rfl⟩
        by_cases htau : (p.halvedNoiseRate ≤ 0 || p.halvedNoiseRate ≥ 1) = true
        · rw [ite_eq_left htau] at hcert; cases hcert
        · rw [ite_eq_right htau] at hcert
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at htau
          have htau0R : (0 : ℝ) < (p.halvedNoiseRate : ℝ) := by exact_mod_cast htau.1
          have htau1R : (p.halvedNoiseRate : ℝ) < 1 := by exact_mod_cast htau.2
          have h1mtQ : 0 < 1 - p.halvedNoiseRate := by linarith
          have h1mtC := ((Interval.point_contains (1 - p.halvedNoiseRate)).log2 h1mtQ prec).neg
          have htC := ((Interval.point_contains p.halvedNoiseRate).log2 htau.1 prec).neg
          have h1mtLe : ∀ a b : ℕ, a ≤ b →
              (a : ℝ) * ((Interval.neg (Interval.log2 (Interval.point (1 - p.halvedNoiseRate)) prec)).lo : ℝ) ≤
              (b : ℝ) * (-(Real.log (1 - (p.halvedNoiseRate : ℝ)) / Real.log 2)) := by
            intro a b hab
            have hrNn : 0 ≤ -(Real.log (1 - (p.halvedNoiseRate : ℝ)) / Real.log 2) := by
              have h1 := Real.log_neg (by linarith : 0 < 1 - (p.halvedNoiseRate : ℝ)) (by linarith)
              have h2 := div_neg_of_neg_of_pos h1 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
              linarith
            by_cases hsign : (0 : ℝ) ≤ ((Interval.neg (Interval.log2 (Interval.point (1 - p.halvedNoiseRate)) prec)).lo : ℝ)
            · exact mul_le_mul (by exact_mod_cast hab) (by simpa using h1mtC.1) hsign (Nat.cast_nonneg b)
            · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) (le_of_not_ge hsign))
                (mul_nonneg (Nat.cast_nonneg b) hrNn)
          have htLe : ∀ a b : ℕ, a ≤ b →
              (a : ℝ) * ((Interval.neg (Interval.log2 (Interval.point p.halvedNoiseRate) prec)).lo : ℝ) ≤
              (b : ℝ) * (-(Real.log (p.halvedNoiseRate : ℝ) / Real.log 2)) := by
            intro a b hab
            have hrNn : 0 ≤ -(Real.log (p.halvedNoiseRate : ℝ) / Real.log 2) := by
              have h1 := Real.log_neg htau0R htau1R
              have h2 := div_neg_of_neg_of_pos h1 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
              linarith
            by_cases hsign : (0 : ℝ) ≤ ((Interval.neg (Interval.log2 (Interval.point p.halvedNoiseRate) prec)).lo : ℝ)
            · exact mul_le_mul (by exact_mod_cast hab) (by simpa using htC.1) hsign (Nat.cast_nonneg b)
            · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) (le_of_not_ge hsign))
                (mul_nonneg (Nat.cast_nonneg b) hrNn)
          unfold isdCheckBernoulliPRange at hcert
          suffices ∀ (d : ℕ) (lo hi : ℕ), hi - lo = d → hi ≤ p.n →
              isdCheckBernoulliPRange.go p.n
                (Interval.neg (Interval.log2 (Interval.point (1 - p.halvedNoiseRate)) prec)).lo
                (Interval.neg (Interval.log2 (Interval.point p.halvedNoiseRate) prec)).lo
                (p.modulus.log2NonzeroInterval prec).lo targetBits quantum prec lo hi = true →
              ∀ w : ℕ, lo ≤ w → w ≤ hi → (targetBits : ℝ) ≤ isdLog2CostReal p w 0 quantum by
            exact this (p.n - 0) 0 p.n rfl le_rfl hcert pw (Nat.zero_le _) hpwN
          intro d
          induction d using Nat.strongRecOn with
          | ind d ih =>
            intro lo hi hd hhiN hgo w hlo hhi
            rw [isdCheckBernoulliPRange.go] at hgo
            dsimp only at hgo
            by_cases hgt : lo > hi
            · omega
            · rw [ite_eq_right hgt] at hgo
              by_cases hle : targetBits ≤ isdBernoulliBlockLower p.n
                  (Interval.neg (Interval.log2 (Interval.point (1 - p.halvedNoiseRate)) prec)).lo
                  (Interval.neg (Interval.log2 (Interval.point p.halvedNoiseRate) prec)).lo
                  (p.modulus.log2NonzeroInterval prec).lo quantum prec lo hi
              · have hleR : (targetBits : ℝ) ≤
                    (isdBernoulliBlockLower p.n
                      (Interval.neg (Interval.log2 (Interval.point (1 - p.halvedNoiseRate)) prec)).lo
                      (Interval.neg (Interval.log2 (Interval.point p.halvedNoiseRate) prec)).lo
                      (p.modulus.log2NonzeroInterval prec).lo quantum prec lo hi : ℝ) := by exact_mod_cast hle
                refine le_trans hleR ?_
                unfold isdBernoulliBlockLower isdLog2CostReal
                dsimp only
                have hnb : (lo > hi || hi > p.n) = false := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega
                have hcR : ¬ ((p.halvedNoiseRate : ℝ) ≤ 0 ∨ 1 ≤ (p.halvedNoiseRate : ℝ) ∨ w > p.n) := by
                  push Not; exact ⟨htau0R, htau1R, by omega⟩
                rw [ite_eq_right (by simp [hnb]), ite_eq_left hm0, ite_eq_right hcR]
                have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
                have hbinHi : Real.log (Nat.choose p.n w : ℝ) / Real.log 2 ≤
                    ((if hi ≤ p.n / 2 then (log2BinomInterval p.n hi prec).hi
                      else if lo ≥ p.n / 2 then (log2BinomInterval p.n lo prec).hi
                      else (log2BinomInterval p.n (p.n / 2) prec).hi : ℚ) : ℝ) := by
                  split_ifs with h1 h2
                  · exact le_trans (log2_choose_mono_k_half hhi h1) (log2BinomInterval_contains hhiN prec).2
                  · exact le_trans (log2_choose_anti_k_half h2 hlo (by omega))
                      (log2BinomInterval_contains (by omega : lo ≤ p.n) prec).2
                  · have hchPos : (0 : ℝ) < (Nat.choose p.n w : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
                    exact le_trans (div_le_div_of_nonneg_right
                      (Real.log_le_log hchPos (by exact_mod_cast choose_le_choose_half p.n w)) hlog2Pos.le)
                      (log2BinomInterval_contains (Nat.div_le_self p.n 2) prec).2
                have hbinLo : (min (log2BinomInterval p.n lo prec).lo (log2BinomInterval p.n hi prec).lo : ℝ) ≤
                    Real.log (Nat.choose p.n w : ℝ) / Real.log 2 := by
                  by_cases hhalf : w ≤ p.n / 2
                  · exact le_trans (by exact_mod_cast min_le_left _ _)
                      (le_trans (log2BinomInterval_contains (by omega : lo ≤ p.n) prec).1
                        (log2_choose_mono_k_half hlo hhalf))
                  · exact le_trans (by exact_mod_cast min_le_right _ _)
                      (le_trans (log2BinomInterval_contains hhiN prec).1
                        (log2_choose_anti_k_half (by omega) hhi hhiN))
                have hqm : ((lo : ℝ) / 2) * ((p.modulus.log2NonzeroInterval prec).lo : ℝ) ≤
                    ((w : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
                  mul_le_mul (by have hle : (lo : ℝ) ≤ (w : ℝ) := (by exact_mod_cast hlo); linarith)
                    hlog2Qm1.1 hQm1LoNn (by positivity)
                have ht1 := h1mtLe (p.n - hi) (p.n - w) (by omega)
                have ht2 := htLe lo w hlo
                have hcls :
                    max (0 : ℝ) (max
                      ((min (log2BinomInterval p.n lo prec).lo (log2BinomInterval p.n hi prec).lo : ℝ) / 2 +
                        ((lo : ℝ) / 2) * ((p.modulus.log2NonzeroInterval prec).lo : ℝ))
                      (((p.n - hi : ℕ) : ℝ) * ((Interval.neg (Interval.log2 (Interval.point (1 - p.halvedNoiseRate)) prec)).lo : ℝ) +
                        (lo : ℝ) * ((Interval.neg (Interval.log2 (Interval.point p.halvedNoiseRate) prec)).lo : ℝ) -
                        ((if hi ≤ p.n / 2 then (log2BinomInterval p.n hi prec).hi
                          else if lo ≥ p.n / 2 then (log2BinomInterval p.n lo prec).hi
                          else (log2BinomInterval p.n (p.n / 2) prec).hi : ℚ) : ℝ) / 2 +
                        ((lo : ℝ) / 2) * ((p.modulus.log2NonzeroInterval prec).lo : ℝ))) ≤
                    max (0 : ℝ) (max
                      ((Real.log (Nat.choose p.n w : ℝ) / Real.log 2) / 2 +
                        ((w : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))
                      (((p.n - w : ℕ) : ℝ) * (-(Real.log (1 - (p.halvedNoiseRate : ℝ)) / Real.log 2)) +
                        (w : ℝ) * (-(Real.log (p.halvedNoiseRate : ℝ) / Real.log 2)) -
                        (Real.log (Nat.choose p.n w : ℝ) / Real.log 2) / 2 +
                        ((w : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))) :=
                  max_le_max le_rfl (max_le_max (by linarith) (by linarith))
                cases quantum
                · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; exact hcls
                · simp only [↓reduceIte]; push_cast; exact div_le_div_of_nonneg_right hcls (by norm_num : (0 : ℝ) ≤ 2)
              · rw [ite_eq_right hle] at hgo
                by_cases heq : lo = hi
                · rw [ite_eq_left heq] at hgo; cases hgo
                · rw [ite_eq_right heq] at hgo
                  simp only [Bool.and_eq_true] at hgo
                  set mid := (lo + hi) / 2
                  by_cases hleft : w ≤ mid
                  · exact ih (mid - lo) (by omega) lo mid rfl (by omega) hgo.1 w hlo hleft
                  · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl hhiN hgo.2 w (by omega) hhi
      · have hm0B : (p.m == 0) = false := beq_false_of_ne hm0
        simp only [hm0B, Bool.false_eq_true, ↓reduceIte, hm0] at hcert hvalid
        rcases hvalid with ⟨hpwMax, hellValid⟩
        by_cases hmn : p.m ≤ p.n
        · rw [ite_eq_left hmn] at hcert; cases hcert
        · rw [ite_eq_right hmn] at hcert
          by_cases htBad : (p.effectiveWeightRing == 0 || p.effectiveWeightRing > p.m) = true
          · rw [ite_eq_left htBad] at hcert; cases hcert
          · rw [ite_eq_right htBad] at hcert
            push Not at hmn
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at htBad
            have hNtC := log2BinomInterval_contains htBad.2 prec
            have hQC := log2ModulusInterval_contains p.modulus hqGe2 prec
            have hSC := multiSolLog2Interval_contains p p.effectiveWeightRing hqGe2 prec
            set pMax := min p.effectiveWeightRing p.n
            suffices ∀ (rem cur : ℕ), pMax + 1 - cur = rem →
                cur ≤ pw → pw ≤ pMax →
                certifyISDUnbounded.sweepP p targetBits quantum prec
                  (p.modulus.log2NonzeroInterval prec).lo p.effectiveWeightRing pMax
                  (log2BinomInterval p.m p.effectiveWeightRing prec).lo
                  (p.modulus.log2ModulusInterval prec)
                  (multiSolLog2Interval p p.effectiveWeightRing prec).hi
                  (p.m - p.n) (p.n / 2)
                  (fun w =>
                    let cls := (log2BinomInterval p.n w prec).lo / 2 +
                      ((w : ℚ) / 2) * (p.modulus.log2NonzeroInterval prec).lo -
                      (multiSolLog2Interval p p.effectiveWeightRing prec).hi
                    if quantum then max 0 cls / 2 else max 0 cls) cur = true →
                (targetBits : ℝ) ≤ isdLog2CostReal p pw ell quantum by
              exact this (pMax + 1) 0 rfl (Nat.zero_le _) hpwMax hcert
            intro rem
            induction rem with
            | zero => intro cur hrem hle hpw; omega
            | succ k ih =>
              intro cur hrem hcurPw hpwLe hsw
              rw [certifyISDUnbounded.sweepP] at hsw
              dsimp only at hsw
              by_cases hgt : cur > pMax
              · omega
              · rw [ite_eq_right hgt] at hsw
                by_cases htail : (pMax ≤ p.n / 2 &&
                    decide (targetBits ≤
                      (if quantum then
                        max 0 ((log2BinomInterval p.n cur prec).lo / 2 +
                          ((cur : ℚ) / 2) * (p.modulus.log2NonzeroInterval prec).lo -
                          (multiSolLog2Interval p p.effectiveWeightRing prec).hi) / 2
                      else
                        max 0 ((log2BinomInterval p.n cur prec).lo / 2 +
                          ((cur : ℚ) / 2) * (p.modulus.log2NonzeroInterval prec).lo -
                          (multiSolLog2Interval p p.effectiveWeightRing prec).hi)))) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
                  rcases htail with ⟨hpMaxHalf, htbFloor⟩
                  have hleR : (targetBits : ℝ) ≤
                      ((if quantum then
                          max 0 ((log2BinomInterval p.n cur prec).lo / 2 +
                            ((cur : ℚ) / 2) * (p.modulus.log2NonzeroInterval prec).lo -
                            (multiSolLog2Interval p p.effectiveWeightRing prec).hi) / 2
                        else
                          max 0 ((log2BinomInterval p.n cur prec).lo / 2 +
                            ((cur : ℚ) / 2) * (p.modulus.log2NonzeroInterval prec).lo -
                            (multiSolLog2Interval p p.effectiveWeightRing prec).hi) : ℚ) : ℝ) := by
                    exact_mod_cast htbFloor
                  refine le_trans hleR ?_
                  unfold isdLog2CostReal
                  dsimp only
                  rw [ite_eq_right hm0, ite_eq_right (by omega : ¬ (p.m ≤ p.n ∨ pw > min p.effectiveWeightRing p.n ∨
                    ell + (p.effectiveWeightRing - pw) > p.m - p.n))]
                  have hbinCur : ((log2BinomInterval p.n cur prec).lo : ℝ) ≤
                      Real.log (Nat.choose (p.n + ell) pw : ℝ) / Real.log 2 :=
                    le_trans (log2BinomInterval_contains (by omega : cur ≤ p.n) prec).1
                      (le_trans (log2_choose_mono_k_half hcurPw (le_trans hpwLe hpMaxHalf))
                        (log2_choose_mono_n (by omega) (by omega)))
                  have hqm : ((cur : ℝ) / 2) * ((p.modulus.log2NonzeroInterval prec).lo : ℝ) ≤
                      ((pw : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
                    mul_le_mul (by have hle : (cur : ℝ) ≤ (pw : ℝ) := (by exact_mod_cast hcurPw); linarith)
                      hlog2Qm1.1 hQm1LoNn (by positivity)
                  have hf3 : ((log2BinomInterval p.n cur prec).lo : ℝ) / 2 +
                      ((cur : ℝ) / 2) * ((p.modulus.log2NonzeroInterval prec).lo : ℝ) -
                      ((multiSolLog2Interval p p.effectiveWeightRing prec).hi : ℝ) ≤
                      (Real.log (Nat.choose (p.n + ell) pw : ℝ) / Real.log 2) / 2 +
                      ((pw : ℝ) / 2) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
                      multiSolLog2Real p p.effectiveWeightRing := by linarith [hSC.2]
                  cases quantum
                  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_max, Rat.cast_zero,
                      Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast,
                      Rat.cast_ofNat]
                    exact max_le_max le_rfl (le_trans hf3 (le_trans (le_max_right _ _) (le_max_right _ _)))
                  · simp only [↓reduceIte, Rat.cast_div, Rat.cast_max, Rat.cast_zero,
                      Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
                    exact div_le_div_of_nonneg_right
                      (max_le_max le_rfl (le_trans hf3 (le_trans (le_max_right _ _) (le_max_right _ _))))
                      (by norm_num : (0 : ℝ) ≤ 2)
                · rw [ite_eq_right htail] at hsw
                  set ellOk := if p.effectiveWeightRing - cur > p.m - p.n then true
                    else isdCheckEllRange p.m p.n p.effectiveWeightRing cur
                      (log2BinomInterval p.m p.effectiveWeightRing prec).lo
                      (p.modulus.log2ModulusInterval prec).lo
                      (p.modulus.log2ModulusInterval prec).hi
                      (p.modulus.log2NonzeroInterval prec).lo
                      (multiSolLog2Interval p p.effectiveWeightRing prec).hi
                      targetBits quantum prec 0 (p.m - p.n - (p.effectiveWeightRing - cur))
                  by_cases hfail : (!ellOk) = true
                  · rw [ite_eq_left hfail] at hsw; cases hsw
                  · rw [ite_eq_right hfail] at hsw
                    by_cases hcurEq : cur = pw
                    · subst hcurEq
                      have hEllOk : isdCheckEllRange p.m p.n p.effectiveWeightRing cur
                          (log2BinomInterval p.m p.effectiveWeightRing prec).lo
                          (p.modulus.log2ModulusInterval prec).lo
                          (p.modulus.log2ModulusInterval prec).hi
                          (p.modulus.log2NonzeroInterval prec).lo
                          (multiSolLog2Interval p p.effectiveWeightRing prec).hi
                          targetBits quantum prec 0 (p.m - p.n - (p.effectiveWeightRing - cur)) = true := by
                        have he : ellOk = true := by cases h : ellOk <;> simp [h] at hfail ⊢
                        dsimp only [ellOk] at he
                        rw [ite_eq_right (by omega : ¬ p.effectiveWeightRing - cur > p.m - p.n)] at he
                        exact he
                      exact isdCheckEllRange_sound hmn hqGe2 hpwMax (by omega)
                        hNtC.1 hQC.2 hlog2Qm1.1 hSC.2 hEllOk ell (Nat.zero_le _) (by omega)
                    · exact ih (cur + 1) (by omega) (by omega) hpwLe hsw

/-! #### 3D. Unbounded LPN-BKW Soundness (`certifyLPNBKWUnbounded_sound`) -/

/-- Exact real-valued LPN-BKW `log₂` cost for `a ≥ 1` reduction steps and block width `b ≥ 1`:
`c_Q · log₂(|R|^b + |δ|^{-2^{a+1}})` (halved for quantum Grover/BHT). -/
def bkwLog2CostReal (p : LPNParams) (a b : ℕ) (quantum : Bool) : ℝ :=
  let q : ℝ := (p.modulus.modulusSize : ℝ)
  let delta : ℝ := (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ)
  if q < 2 ∨ delta ≤ 0 ∨ 1 ≤ delta then 0
  else
    let cls := Real.log (q ^ b + delta ^ (-(2 ^ (a + 1) : ℤ))) / Real.log 2
    if quantum then cls / 2 else cls

private lemma bkwFindACut_sound {negLog2DeltaLo targetBits : ℚ} {quantum : Bool} {maxA aCut : ℕ}
    (hfind : bkwFindACut negLog2DeltaLo targetBits quantum maxA = some aCut) :
    1 ≤ aCut ∧ targetBits ≤
      (if quantum then ((2 ^ (aCut + 1) : ℕ) : ℚ) * negLog2DeltaLo / 2
       else ((2 ^ (aCut + 1) : ℕ) : ℚ) * negLog2DeltaLo) := by
  unfold bkwFindACut at hfind
  suffices ∀ (d a pow2 : ℕ), maxA + 1 - a = d → 1 ≤ a → pow2 = 2 ^ (a + 1) →
      bkwFindACut.go negLog2DeltaLo targetBits quantum maxA a pow2 = some aCut →
      1 ≤ aCut ∧ targetBits ≤
        (if quantum then ((2 ^ (aCut + 1) : ℕ) : ℚ) * negLog2DeltaLo / 2
         else ((2 ^ (aCut + 1) : ℕ) : ℚ) * negLog2DeltaLo) by
    exact this maxA 1 4 (by omega) le_rfl (by norm_num) hfind
  intro d
  induction d with
  | zero =>
    intro a pow2 hd _ _ hgo
    rw [bkwFindACut.go, ite_eq_left (by omega)] at hgo
    cases hgo
  | succ k ih =>
    intro a pow2 hd ha hpow hgo
    rw [bkwFindACut.go] at hgo
    dsimp only at hgo
    by_cases hgt : a > maxA
    · omega
    · rw [ite_eq_right hgt] at hgo
      by_cases hle : targetBits ≤ (if quantum then (pow2 : ℚ) * negLog2DeltaLo / 2 else (pow2 : ℚ) * negLog2DeltaLo)
      · rw [ite_eq_left hle] at hgo
        cases hgo
        refine ⟨ha, ?_⟩
        rw [hpow] at hle
        exact hle
      · rw [ite_eq_right hle] at hgo
        exact ih (a + 1) (2 * pow2) (by omega) (by omega)
          (by rw [hpow, pow_succ]; ring) hgo

/-- **Globally Unbounded LPN-BKW Soundness Theorem (`certifyLPNBKWUnbounded_sound`)**:
Whenever `certifyLPNBKWUnbounded p targetBits quantum prec = true`, for **EVERY** BKW step count
`a ≥ 1` and **EVERY** block width `b ≥ 1` covering `n` coordinates (`p.n ≤ (a + 1) * b`),
`targetBits ≤ bkwLog2CostReal p a b quantum`! -/
theorem certifyLPNBKWUnbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyLPNBKWUnbounded p targetBits quantum prec = true) :
    ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → p.n ≤ (a + 1) * b →
      (targetBits : ℝ) ≤ bkwLog2CostReal p a b quantum := by
  intro a b ha _hb hcov
  unfold certifyLPNBKWUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : (p.n == 0 || p.modulus.modulusSize < 2 || p.halvedNoiseRate ≤ 0 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    by_cases htb0 : targetBits ≤ 0
    · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
      refine le_trans htbR ?_
      unfold bkwLog2CostReal
      dsimp only
      by_cases h1 : (p.modulus.modulusSize : ℝ) < 2 ∨
          (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) ≤ 0 ∨
          1 ≤ (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ)
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        push Not at h1
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hge1 : (1 : ℝ) ≤ (p.modulus.modulusSize : ℝ) ^ b +
            (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) ^ (-(2 ^ (a + 1) : ℤ)) := by
          have h1' : (1 : ℝ) ≤ (p.modulus.modulusSize : ℝ) ^ b := one_le_pow₀ (by linarith)
          have h2' : 0 ≤ (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) ^ (-(2 ^ (a + 1) : ℤ)) :=
            zpow_nonneg h1.2.1.le _
          linarith
        have hnn : 0 ≤ Real.log ((p.modulus.modulusSize : ℝ) ^ b +
            (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) / Real.log 2 :=
          div_nonneg (Real.log_nonneg hge1) hlog2.le
        cases quantum
        · simpa using hnn
        · simpa using div_nonneg hnn (by norm_num : (0 : ℝ) ≤ 2)
    · rw [ite_eq_right htb0] at hcert
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
      rcases hbad with ⟨⟨⟨hnNe, hqGe2⟩, htauPos⟩, hprecGe⟩
      set delta := lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate
      by_cases hdelBad : (delta ≤ 0 || delta ≥ 1) = true
      · rw [ite_eq_left hdelBad] at hcert; cases hcert
      · rw [ite_eq_right hdelBad] at hcert
        by_cases hlogBad : ((p.modulus.log2ModulusInterval prec).lo ≤ 0 ||
            (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo ≤ 0) = true
        · rw [ite_eq_left hlogBad] at hcert; cases hcert
        · rw [ite_eq_right hlogBad] at hcert
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdelBad hlogBad
          rcases hdelBad with ⟨hdel0, hdel1⟩
          rcases hlogBad with ⟨hlog2QLoPos, hnegDelPos⟩
          cases hfind : bkwFindACut (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
              targetBits quantum 60 with
          | none => rw [hfind] at hcert; cases hcert
          | some aCut =>
            rw [hfind] at hcert
            have ⟨haCut1, haCutBound⟩ := bkwFindACut_sound hfind
            have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hqPos : (0 : ℝ) < (p.modulus.modulusSize : ℝ) := by exact_mod_cast (show 0 < p.modulus.modulusSize by omega)
            have hdel0R : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hdel0
            have hdel1R : (delta : ℝ) < 1 := by exact_mod_cast hdel1
            have hlog2QC := log2ModulusInterval_contains p.modulus hqGe2 prec
            have hnegDelC := ((Interval.point_contains delta).log2 hdel0 prec).neg
            have hcore :
                max ((b : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2))
                  (((2 ^ (a + 1) : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2))) ≤
                Real.log ((p.modulus.modulusSize : ℝ) ^ b + (delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) / Real.log 2 := by
              have hqbPos : 0 < (p.modulus.modulusSize : ℝ) ^ b := pow_pos hqPos b
              have hdelPowPos : 0 < (delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ)) := zpow_pos hdel0R _
              apply max_le
              · have h1 : Real.log ((p.modulus.modulusSize : ℝ) ^ b) ≤
                    Real.log ((p.modulus.modulusSize : ℝ) ^ b + (delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) :=
                  Real.log_le_log hqbPos (by linarith)
                rw [Real.log_pow] at h1
                have h2 := div_le_div_of_nonneg_right h1 hlog2Pos.le
                simpa [mul_div_assoc] using h2
              · have h1 : Real.log ((delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) ≤
                    Real.log ((p.modulus.modulusSize : ℝ) ^ b + (delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) :=
                  Real.log_le_log hdelPowPos (by linarith)
                rw [Real.log_zpow, Int.cast_neg] at h1
                have h2 := div_le_div_of_nonneg_right h1 hlog2Pos.le
                have hEq : ((2 ^ (a + 1) : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2)) =
                    -((2 ^ (a + 1) : ℤ) : ℝ) * Real.log (delta : ℝ) / Real.log 2 := by
                  push_cast; ring
                linarith
            unfold bkwLog2CostReal
            dsimp only
            have hnotB : ¬ ((p.modulus.modulusSize : ℝ) < 2 ∨ (delta : ℝ) ≤ 0 ∨ 1 ≤ (delta : ℝ)) := by
              push Not; exact ⟨by exact_mod_cast hqGe2, hdel0R, hdel1R⟩
            rw [ite_eq_right hnotB]
            by_cases haGe : aCut ≤ a
            · have hpowLe : (2 ^ (aCut + 1) : ℕ) ≤ 2 ^ (a + 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have hleR : (targetBits : ℝ) ≤
                  (if quantum then
                    ((2 ^ (aCut + 1) : ℕ) : ℝ) *
                      ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ) / 2
                  else
                    ((2 ^ (aCut + 1) : ℕ) : ℝ) *
                      ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ)) := by
                cases quantum <;> simpa using (show (targetBits : ℝ) ≤ _ by exact_mod_cast haCutBound)
              have hterm : ((2 ^ (aCut + 1) : ℕ) : ℝ) *
                  ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ) ≤
                  ((2 ^ (a + 1) : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2)) :=
                mul_le_mul (by exact_mod_cast hpowLe) (by simpa using hnegDelC.1)
                  (by exact_mod_cast hnegDelPos.le) (Nat.cast_nonneg _)
              have hcomb := le_trans hterm (le_trans (le_max_right _ _) hcore)
              cases quantum
              · simpa using le_trans hleR hcomb
              · simpa using le_trans hleR (div_le_div_of_nonneg_right hcomb (by norm_num : (0 : ℝ) ≤ 2))
            · push Not at haGe
              have hbMinLe : (p.n + a) / (a + 1) ≤ b := by
                rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
                have : (a + 1) * b + a = b * (a + 1) + a := by ring
                omega
              suffices hsmall : ∀ (d cur pow2 : ℕ), aCut - cur = d →
                  cur ≤ a → a < aCut → pow2 = 2 ^ (cur + 1) →
                  certifyLPNBKWUnbounded.checkSmallA p targetBits quantum
                    (p.modulus.log2ModulusInterval prec).lo
                    (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
                    aCut cur pow2 = true →
                  targetBits ≤
                    (if quantum then
                      max ((((p.n + a) / (a + 1) : ℕ) : ℚ) * (p.modulus.log2ModulusInterval prec).lo)
                        (((2 ^ (a + 1) : ℕ) : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo) / 2
                    else
                      max ((((p.n + a) / (a + 1) : ℕ) : ℚ) * (p.modulus.log2ModulusInterval prec).lo)
                        (((2 ^ (a + 1) : ℕ) : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo)) by
                have hqB := hsmall (aCut - 1) 1 4 rfl ha haGe (by norm_num) hcert
                have h1 : ((((p.n + a) / (a + 1) : ℕ) : ℝ)) * ((p.modulus.log2ModulusInterval prec).lo : ℝ) ≤
                    (b : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) :=
                  mul_le_mul (by exact_mod_cast hbMinLe) hlog2QC.1
                    (by exact_mod_cast hlog2QLoPos.le) (Nat.cast_nonneg b)
                have h2 : ((2 ^ (a + 1) : ℕ) : ℝ) *
                    ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ) ≤
                    ((2 ^ (a + 1) : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2)) :=
                  mul_le_mul_of_nonneg_left (by simpa using hnegDelC.1) (Nat.cast_nonneg _)
                have hcomb := le_trans (max_le_max h1 h2) hcore
                cases quantum
                · simp only [Bool.false_eq_true, ↓reduceIte] at hqB ⊢
                  have hqBR : (targetBits : ℝ) ≤
                      max ((((p.n + a) / (a + 1) : ℕ) : ℝ) * ((p.modulus.log2ModulusInterval prec).lo : ℝ))
                        (((2 ^ (a + 1) : ℕ) : ℝ) * ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ)) := by
                    exact_mod_cast hqB
                  exact le_trans hqBR hcomb
                · simp only [↓reduceIte] at hqB ⊢
                  have hqBR : (targetBits : ℝ) ≤
                      max ((((p.n + a) / (a + 1) : ℕ) : ℝ) * ((p.modulus.log2ModulusInterval prec).lo : ℝ))
                        (((2 ^ (a + 1) : ℕ) : ℝ) * ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ)) / 2 := by
                    exact_mod_cast hqB
                  exact le_trans hqBR (div_le_div_of_nonneg_right hcomb (by norm_num : (0 : ℝ) ≤ 2))
              intro d
              induction d with
              | zero => intro cur _ hd hca haCut; omega
              | succ k ih =>
                intro cur pow2 hd hca haCut hpow hchk
                rw [certifyLPNBKWUnbounded.checkSmallA] at hchk
                dsimp only at hchk
                by_cases hge : cur ≥ aCut
                · omega
                · rw [ite_eq_right hge] at hchk
                  by_cases hle : targetBits ≤
                      (if quantum then
                        max ((((p.n + cur) / (cur + 1) : ℕ) : ℚ) * (p.modulus.log2ModulusInterval prec).lo)
                          ((pow2 : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo) / 2
                      else
                        max ((((p.n + cur) / (cur + 1) : ℕ) : ℚ) * (p.modulus.log2ModulusInterval prec).lo)
                          ((pow2 : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo))
                  · rw [ite_eq_left hle] at hchk
                    by_cases heq : cur = a
                    · subst heq; rw [hpow] at hle; exact hle
                    · exact ih (cur + 1) (2 * pow2) (by omega) (by omega) haCut
                        (by rw [hpow, pow_succ]; ring) hchk
                  · rw [ite_eq_right hle] at hchk; cases hchk

/-! #### 3E. Unbounded Statistical Decoding 2.0 Soundness (`certifySD2Unbounded_sound`) -/

/-- Exact real-valued Statistical Decoding 2.0 `log₂` cost at FFT split `u ∈ [0, n]` and
parity-check weight `w ≥ 1` (ring-halving-safe; halved for quantum Grover + QAE). -/
def sd2Log2CostReal (p : LPNParams) (u w : ℕ) (quantum : Bool) : ℝ :=
  let q : ℝ := (p.modulus.modulusSize : ℝ)
  let delta : ℝ := (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ)
  if q < 2 ∨ delta ≤ 0 ∨ 1 ≤ delta ∨ u > p.n ∨ w = 0 then 0
  else
    let log2Q := Real.log q / Real.log 2
    let log2Qm1 := Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2
    let negLog2Delta := -(Real.log delta / Real.log 2)
    let cGen : ℝ :=
      if p.m = 0 then
        ((p.n - u : ℕ) : ℝ) * log2Q / ((1 + Nat.log2 w : ℕ) : ℝ)
      else if p.m ≤ p.n then 0
      else
        max 0 (((p.n - u : ℕ) : ℝ) * log2Q -
          Real.log (Nat.choose (p.m - u) w : ℝ) / Real.log 2 - (w : ℝ) * log2Qm1)
    let cDist : ℝ := max ((u : ℝ) * log2Q) (((2 * w : ℕ) : ℝ) * negLog2Delta)
    let cls := cGen + cDist
    if quantum then cls / 2 else cls

private lemma log2_choose_le_n (m w : ℕ) :
    Real.log (Nat.choose m w : ℝ) / Real.log 2 ≤ (m : ℝ) := by
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hw : w ≤ m
  · have hsum : Nat.choose m w ≤ 2 ^ m := by
      have h1 := Nat.sum_range_choose m
      rw [← h1]
      exact Finset.single_le_sum (f := fun i => Nat.choose m i)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
    have hchPos : (0 : ℝ) < (Nat.choose m w : ℝ) := by exact_mod_cast Nat.choose_pos hw
    have hlogLe : Real.log (Nat.choose m w : ℝ) ≤ Real.log ((2 : ℝ) ^ m) :=
      Real.log_le_log hchPos (by exact_mod_cast hsum)
    rw [Real.log_pow] at hlogLe
    calc Real.log (Nat.choose m w : ℝ) / Real.log 2
        ≤ (m : ℝ) * Real.log 2 / Real.log 2 := div_le_div_of_nonneg_right hlogLe hlog2Pos.le
      _ = (m : ℝ) := mul_div_cancel_right₀ _ hlog2Pos.ne'
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Real.log_zero, zero_div]
    exact Nat.cast_nonneg m

private lemma nat_log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · rw [Nat.le_log2 (by omega)]
    exact le_trans (Nat.log2_self_le ha) hab

private lemma sd2BoxCostLower_sound {p : LPNParams} {uLo uHi wLo wHi u w : ℕ}
    {log2QLo log2Qm1Hi negLog2DeltaLo : ℚ} {quantum : Bool} {prec : ℕ}
    (hq : 2 ≤ p.modulus.modulusSize) (hmn : p.m = 0 ∨ p.n < p.m)
    (hdel0 : 0 < (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ))
    (hdel1 : (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) < 1)
    (huLo : uLo ≤ u) (huHi : u ≤ uHi) (huHiN : uHi ≤ p.n)
    (hwLo : wLo ≤ w) (hwHi : w ≤ wHi) (hwLoPos : 1 ≤ wLo)
    (hQLo : (log2QLo : ℝ) ≤ Real.log (p.modulus.modulusSize : ℝ) / Real.log 2)
    (hQLoNn : 0 ≤ (log2QLo : ℝ))
    (hQm1Hi : Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2 ≤ (log2Qm1Hi : ℝ))
    (hDelLo : (negLog2DeltaLo : ℝ) ≤ -(Real.log (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) / Real.log 2))
    (hDelLoNn : 0 ≤ (negLog2DeltaLo : ℝ)) :
    (sd2BoxCostLower p log2QLo log2Qm1Hi negLog2DeltaLo quantum prec uLo uHi wLo wHi : ℝ) ≤
      sd2Log2CostReal p u w quantum := by
  unfold sd2BoxCostLower sd2Log2CostReal
  dsimp only
  have hnb : (uLo > uHi || wLo > wHi || uHi > p.n || wLo == 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, not_lt]
    omega
  have hcondR : ¬ ((p.modulus.modulusSize : ℝ) < 2 ∨
      (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) ≤ 0 ∨
      1 ≤ (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) ∨ u > p.n ∨ w = 0) := by
    push Not; exact ⟨by exact_mod_cast hq, hdel0, hdel1, by omega, by omega⟩
  rw [ite_eq_right (by simp [hnb]), ite_eq_right hcondR]
  have hdist1 : (uLo : ℝ) * (log2QLo : ℝ) ≤
      (u : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) :=
    mul_le_mul (by exact_mod_cast huLo) hQLo hQLoNn (Nat.cast_nonneg u)
  have hdist2 : ((2 * wLo : ℕ) : ℝ) * (negLog2DeltaLo : ℝ) ≤
      ((2 * w : ℕ) : ℝ) * (-(Real.log (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) / Real.log 2)) :=
    mul_le_mul (by exact_mod_cast (show 2 * wLo ≤ 2 * w by omega)) hDelLo hDelLoNn (Nat.cast_nonneg _)
  have hdist : max ((uLo : ℝ) * (log2QLo : ℝ)) (((2 * wLo : ℕ) : ℝ) * (negLog2DeltaLo : ℝ)) ≤
      max ((u : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2))
        (((2 * w : ℕ) : ℝ) * (-(Real.log (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) / Real.log 2))) :=
    max_le_max hdist1 hdist2
  have hgen :
      ((if p.m == 0 then
          ((p.n - uHi : ℕ) : ℚ) * log2QLo / ((1 + Nat.log2 wHi : ℕ) : ℚ)
        else if p.m ≤ p.n then 0
        else
          let nMax := p.m - uLo
          let halfNMax := nMax / 2
          let binHi : ℚ :=
            if wHi ≤ halfNMax then (log2BinomInterval nMax wHi prec).hi
            else if wLo ≥ halfNMax && wLo ≤ nMax then (log2BinomInterval nMax wLo prec).hi
            else (nMax : ℚ)
          max 0 (((p.n - uHi : ℕ) : ℚ) * log2QLo - binHi - (wHi : ℚ) * log2Qm1Hi) : ℚ) : ℝ) ≤
      (if p.m = 0 then
         ((p.n - u : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) /
           ((1 + Nat.log2 w : ℕ) : ℝ)
       else if p.m ≤ p.n then 0
       else
         max 0 (((p.n - u : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) -
           Real.log (Nat.choose (p.m - u) w : ℝ) / Real.log 2 -
           (w : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))) := by
    by_cases hm0 : p.m = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
      have hnum : ((p.n - uHi : ℕ) : ℝ) * (log2QLo : ℝ) ≤
          ((p.n - u : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) :=
        mul_le_mul (by exact_mod_cast (show p.n - uHi ≤ p.n - u by omega)) hQLo hQLoNn (Nat.cast_nonneg _)
      have hlogW : Nat.log2 w ≤ Nat.log2 wHi := nat_log2_mono hwHi
      have hdenPos : (0 : ℝ) < ((1 + Nat.log2 w : ℕ) : ℝ) := by exact_mod_cast (show 0 < 1 + Nat.log2 w by omega)
      have hdenLe : ((1 + Nat.log2 w : ℕ) : ℝ) ≤ ((1 + Nat.log2 wHi : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_left hlogW 1
      exact div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (le_trans hQLoNn hQLo)) hnum hdenPos hdenLe
    · have hm0B : (p.m == 0) = false := beq_false_of_ne hm0
      have hlt : p.n < p.m := by rcases hmn with h | h; exact absurd h hm0; exact h
      have hnotLe : ¬ p.m ≤ p.n := by omega
      simp only [hm0B, Bool.false_eq_true, ↓reduceIte, hm0, hnotLe, Rat.cast_max, Rat.cast_zero,
        Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      apply max_le_max le_rfl
      have hnum : ((p.n - uHi : ℕ) : ℝ) * (log2QLo : ℝ) ≤
          ((p.n - u : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) :=
        mul_le_mul (by exact_mod_cast (show p.n - uHi ≤ p.n - u by omega)) hQLo hQLoNn (Nat.cast_nonneg _)
      have hqm1Nn : 0 ≤ Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.modulus.modulusSize - 1 by omega)))
          (Real.log_pos (by norm_num)).le
      have hqm : (w : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) ≤
          (wHi : ℝ) * (log2Qm1Hi : ℝ) :=
        mul_le_mul (by exact_mod_cast hwHi) hQm1Hi hqm1Nn (Nat.cast_nonneg wHi)
      have hbin : Real.log (Nat.choose (p.m - u) w : ℝ) / Real.log 2 ≤
          ((if wHi ≤ (p.m - uLo) / 2 then (log2BinomInterval (p.m - uLo) wHi prec).hi
            else if (wLo ≥ (p.m - uLo) / 2 && wLo ≤ p.m - uLo) = true then
              (log2BinomInterval (p.m - uLo) wLo prec).hi
            else ((p.m - uLo : ℕ) : ℚ) : ℚ) : ℝ) := by
        split_ifs with h1 h2
        · by_cases hwmu : w ≤ p.m - u
          · exact le_trans (log2_choose_mono_n (by omega) hwmu)
              (le_trans (log2_choose_mono_k_half hwHi h1)
                (log2BinomInterval_contains (by omega : wHi ≤ p.m - uLo) prec).2)
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Real.log_zero, zero_div]
            have h0 := (log2BinomInterval_contains (by omega : wHi ≤ p.m - uLo) prec).2
            have hnn : 0 ≤ Real.log (Nat.choose (p.m - uLo) wHi : ℝ) / Real.log 2 :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.choose_pos (by omega : wHi ≤ p.m - uLo)))
                (Real.log_pos (by norm_num)).le
            linarith
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          by_cases hwmu : w ≤ p.m - u
          · exact le_trans (log2_choose_mono_n (by omega) hwmu)
              (le_trans (log2_choose_anti_k_half h2.1 hwLo (by omega))
                (log2BinomInterval_contains h2.2 prec).2)
          · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, Real.log_zero, zero_div]
            have h0 := (log2BinomInterval_contains h2.2 prec).2
            have hnn : 0 ≤ Real.log (Nat.choose (p.m - uLo) wLo : ℝ) / Real.log 2 :=
              div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.choose_pos h2.2))
                (Real.log_pos (by norm_num)).le
            linarith
        · calc Real.log (Nat.choose (p.m - u) w : ℝ) / Real.log 2
              ≤ ((p.m - u : ℕ) : ℝ) := log2_choose_le_n (p.m - u) w
            _ ≤ ((p.m - uLo : ℕ) : ℝ) := by exact_mod_cast (show p.m - u ≤ p.m - uLo by omega)
            _ = (((p.m - uLo : ℕ) : ℚ) : ℝ) := by simp
      linarith
  have hsum : _ ≤ _ := add_le_add hgen hdist
  cases quantum
  · simpa using hsum
  · simpa using div_le_div_of_nonneg_right hsum (by norm_num : (0 : ℝ) ≤ 2)

private lemma sd2Check2DBox_sound {p : LPNParams} {uLo uHi wLo wHi : ℕ}
    {log2QLo log2Qm1Hi negLog2DeltaLo targetBits : ℚ} {quantum : Bool} {prec : ℕ}
    (hq : 2 ≤ p.modulus.modulusSize) (hmn : p.m = 0 ∨ p.n < p.m)
    (hdel0 : 0 < (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ))
    (hdel1 : (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) < 1)
    (huHiN : uHi ≤ p.n) (hwLoPos : 1 ≤ wLo)
    (hQLo : (log2QLo : ℝ) ≤ Real.log (p.modulus.modulusSize : ℝ) / Real.log 2)
    (hQLoNn : 0 ≤ (log2QLo : ℝ))
    (hQm1Hi : Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2 ≤ (log2Qm1Hi : ℝ))
    (hDelLo : (negLog2DeltaLo : ℝ) ≤ -(Real.log (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) / Real.log 2))
    (hDelLoNn : 0 ≤ (negLog2DeltaLo : ℝ))
    (hok : sd2Check2DBox p log2QLo log2Qm1Hi negLog2DeltaLo targetBits quantum prec uLo uHi wLo wHi = true) :
    ∀ u w : ℕ, uLo ≤ u → u ≤ uHi → wLo ≤ w → w ≤ wHi →
      (targetBits : ℝ) ≤ sd2Log2CostReal p u w quantum := by
  unfold sd2Check2DBox at hok
  suffices ∀ (d loU hiU loW hiW : ℕ), (hiU - loU) + (hiW - loW) = d →
      hiU ≤ p.n → 1 ≤ loW →
      sd2Check2DBox.go p log2QLo log2Qm1Hi negLog2DeltaLo targetBits quantum prec loU hiU loW hiW = true →
      ∀ u w : ℕ, loU ≤ u → u ≤ hiU → loW ≤ w → w ≤ hiW →
        (targetBits : ℝ) ≤ sd2Log2CostReal p u w quantum by
    exact this ((uHi - uLo) + (wHi - wLo)) uLo uHi wLo wHi rfl huHiN hwLoPos hok
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro loU hiU loW hiW hd hhiU hloW hgo u w hu1 hu2 hw1 hw2
    rw [sd2Check2DBox.go] at hgo
    dsimp only at hgo
    by_cases hgt : loU > hiU ∨ loW > hiW
    · omega
    · rw [ite_eq_right hgt] at hgo
      by_cases hle : targetBits ≤ sd2BoxCostLower p log2QLo log2Qm1Hi negLog2DeltaLo quantum prec loU hiU loW hiW
      · have hleR : (targetBits : ℝ) ≤
            (sd2BoxCostLower p log2QLo log2Qm1Hi negLog2DeltaLo quantum prec loU hiU loW hiW : ℝ) := by
          exact_mod_cast hle
        exact le_trans hleR
          (sd2BoxCostLower_sound hq hmn hdel0 hdel1 hu1 hu2 hhiU hw1 hw2 hloW hQLo hQLoNn hQm1Hi hDelLo hDelLoNn)
      · rw [ite_eq_right hle] at hgo
        by_cases hsplit : hiU - loU ≥ hiW - loW
        · rw [ite_eq_left hsplit] at hgo
          by_cases heqU : loU = hiU
          · rw [ite_eq_left heqU] at hgo; cases hgo
          · rw [ite_eq_right heqU] at hgo
            simp only [Bool.and_eq_true] at hgo
            set midU := (loU + hiU) / 2
            by_cases hleft : u ≤ midU
            · exact ih ((midU - loU) + (hiW - loW)) (by omega) loU midU loW hiW rfl (by omega) hloW hgo.1 u w hu1 hleft hw1 hw2
            · exact ih ((hiU - (midU + 1)) + (hiW - loW)) (by omega) (midU + 1) hiU loW hiW rfl hhiU hloW hgo.2 u w (by omega) hu2 hw1 hw2
        · rw [ite_eq_right hsplit] at hgo
          simp only [Bool.and_eq_true] at hgo
          set midW := (loW + hiW) / 2
          by_cases hleft : w ≤ midW
          · exact ih ((hiU - loU) + (midW - loW)) (by omega) loU hiU loW midW rfl hhiU hloW hgo.1 u w hu1 hu2 hw1 hleft
          · exact ih ((hiU - loU) + (hiW - (midW + 1))) (by omega) loU hiU (midW + 1) hiW rfl hhiU (by omega) hgo.2 u w hu1 hu2 (by omega) hw2

/-- **Globally Unbounded Statistical Decoding 2.0 Soundness Theorem (`certifySD2Unbounded_sound`)**:
Whenever `certifySD2Unbounded p targetBits quantum prec = true`, for **EVERY** FFT split
dimension `u ∈ [0, p.n]` and **EVERY** parity-check weight `w ≥ 1`,
`targetBits ≤ sd2Log2CostReal p u w quantum`! -/
theorem certifySD2Unbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifySD2Unbounded p targetBits quantum prec = true) :
    ∀ u w : ℕ, u ≤ p.n → 1 ≤ w →
      (targetBits : ℝ) ≤ sd2Log2CostReal p u w quantum := by
  intro u w hu hw
  unfold certifySD2Unbounded at hcert
  dsimp only at hcert
  by_cases hbad : (p.n == 0 || p.modulus.modulusSize < 2 || p.halvedNoiseRate ≤ 0 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    by_cases hmnBad : (p.m > 0 && p.m ≤ p.n) = true
    · rw [ite_eq_left hmnBad] at hcert; cases hcert
    · rw [ite_eq_right hmnBad] at hcert
      by_cases htb0 : targetBits ≤ 0
      · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
        refine le_trans htbR ?_
        unfold sd2Log2CostReal
        dsimp only
        by_cases h1 : (p.modulus.modulusSize : ℝ) < 2 ∨
            (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) ≤ 0 ∨
            1 ≤ (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) ∨ u > p.n ∨ w = 0
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
          push Not at h1
          have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlogQ : 0 ≤ Real.log (p.modulus.modulusSize : ℝ) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by linarith)) hlog2Pos.le
          have hgenNn : (0 : ℝ) ≤
              (if p.m = 0 then ((p.n - u : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) /
                  ((1 + Nat.log2 w : ℕ) : ℝ)
               else if p.m ≤ p.n then 0
               else max 0 (((p.n - u : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) -
                 Real.log (Nat.choose (p.m - u) w : ℝ) / Real.log 2 -
                 (w : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))) := by
            split_ifs
            · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogQ) (Nat.cast_nonneg _)
            · exact le_rfl
            · exact le_max_left 0 _
          have hdistNn : (0 : ℝ) ≤ max ((u : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2))
              (((2 * w : ℕ) : ℝ) * (-(Real.log (lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate : ℝ) / Real.log 2))) :=
            le_max_of_le_left (mul_nonneg (Nat.cast_nonneg _) hlogQ)
          cases quantum
          · simpa using add_nonneg hgenNn hdistNn
          · simpa using div_nonneg (add_nonneg hgenNn hdistNn) (by norm_num : (0 : ℝ) ≤ 2)
      · rw [ite_eq_right htb0] at hcert
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
        rcases hbad with ⟨⟨⟨hnNe, hqGe2⟩, htauPos⟩, hprecGe⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at hmnBad
        have hmn : p.m = 0 ∨ p.n < p.m := by
          by_cases hm0 : p.m = 0
          · exact Or.inl hm0
          · exact Or.inr (hmnBad (by omega))
        push Not at htb0
        set delta := lpnBiasRat p.modulus.modulusSize p.halvedNoiseRate
        by_cases hdelBad : (delta ≤ 0 || delta ≥ 1) = true
        · rw [ite_eq_left hdelBad] at hcert; cases hcert
        · rw [ite_eq_right hdelBad] at hcert
          by_cases hlogBad : ((p.modulus.log2ModulusInterval prec).lo ≤ 0 ||
              (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo ≤ 0) = true
          · rw [ite_eq_left hlogBad] at hcert; cases hcert
          · rw [ite_eq_right hlogBad] at hcert
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdelBad hlogBad
            rcases hdelBad with ⟨hdel0, hdel1⟩
            rcases hlogBad with ⟨hlog2QLoPos, hnegDelPos⟩
            have hdel0R : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hdel0
            have hdel1R : (delta : ℝ) < 1 := by exact_mod_cast hdel1
            have hlog2QC := log2ModulusInterval_contains p.modulus hqGe2 prec
            have hlog2Qm1C := log2NonzeroInterval_contains p.modulus hqGe2 prec
            have hnegDelC := ((Interval.point_contains delta).log2 hdel0 prec).neg
            set effTarget : ℚ := if quantum then 2 * targetBits else targetBits
            set uCut : ℕ := (Interval.ratCeil (effTarget / (p.modulus.log2ModulusInterval prec).lo)).toNat
            set wCut : ℕ := (Interval.ratCeil (effTarget / (2 * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo))).toNat
            have heffPos : (0 : ℚ) < effTarget := by
              dsimp only [effTarget]; cases quantum <;> simp <;> linarith
            have huCutPos : 1 ≤ uCut := by
              have h1 : (0 : ℚ) < effTarget / (p.modulus.log2ModulusInterval prec).lo :=
                div_pos heffPos hlog2QLoPos
              have h2 : (0 : ℚ) < (Interval.ratCeil (effTarget / (p.modulus.log2ModulusInterval prec).lo) : ℚ) :=
                lt_of_lt_of_le h1 (Interval.le_ratCeil _)
              have h3 : (0 : ℤ) < Interval.ratCeil (effTarget / (p.modulus.log2ModulusInterval prec).lo) := by
                exact_mod_cast h2
              dsimp only [uCut]; omega
            have huCutBound : effTarget ≤ (uCut : ℚ) * (p.modulus.log2ModulusInterval prec).lo := by
              have hceil := Interval.le_ratCeil (effTarget / (p.modulus.log2ModulusInterval prec).lo)
              have htoNat : (Interval.ratCeil (effTarget / (p.modulus.log2ModulusInterval prec).lo) : ℚ) ≤ (uCut : ℚ) := by
                have h1 : (0 : ℤ) ≤ Interval.ratCeil (effTarget / (p.modulus.log2ModulusInterval prec).lo) := by
                  have : (0 : ℚ) < effTarget / (p.modulus.log2ModulusInterval prec).lo := div_pos heffPos hlog2QLoPos
                  exact_mod_cast (lt_of_lt_of_le this hceil).le
                dsimp only [uCut]
                exact_mod_cast (Int.toNat_of_nonneg h1).ge
              exact (div_le_iff₀ hlog2QLoPos).mp (le_trans hceil htoNat)
            have hwCutBound : effTarget ≤ ((2 * wCut : ℕ) : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo := by
              have h2pos : (0 : ℚ) < 2 * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo := by linarith
              have hceil := Interval.le_ratCeil (effTarget / (2 * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo))
              have htoNat : (Interval.ratCeil (effTarget / (2 * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo)) : ℚ) ≤ (wCut : ℚ) := by
                have h1 : (0 : ℤ) ≤ Interval.ratCeil (effTarget / (2 * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo)) := by
                  have : (0 : ℚ) < effTarget / (2 * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo) := div_pos heffPos h2pos
                  exact_mod_cast (lt_of_lt_of_le this hceil).le
                dsimp only [wCut]
                exact_mod_cast (Int.toNat_of_nonneg h1).ge
              have hle := (div_le_iff₀ h2pos).mp (le_trans hceil htoNat)
              push_cast; linarith
            have hdistFinish : (effTarget : ℝ) ≤
                max ((u : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2))
                  (((2 * w : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2))) →
                (targetBits : ℝ) ≤ sd2Log2CostReal p u w quantum := by
              intro hd
              unfold sd2Log2CostReal
              dsimp only
              have hcondR : ¬ ((p.modulus.modulusSize : ℝ) < 2 ∨ (delta : ℝ) ≤ 0 ∨ 1 ≤ (delta : ℝ) ∨ u > p.n ∨ w = 0) := by
                push Not; exact ⟨by exact_mod_cast hqGe2, hdel0R, hdel1R, hu, by omega⟩
              rw [ite_eq_right hcondR]
              have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
              have hlogQ : 0 ≤ Real.log (p.modulus.modulusSize : ℝ) / Real.log 2 :=
                div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ p.modulus.modulusSize by omega))) hlog2Pos.le
              have hgenNn : (0 : ℝ) ≤
                  (if p.m = 0 then ((p.n - u : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) /
                      ((1 + Nat.log2 w : ℕ) : ℝ)
                   else if p.m ≤ p.n then 0
                   else max 0 (((p.n - u : ℕ) : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) -
                     Real.log (Nat.choose (p.m - u) w : ℝ) / Real.log 2 -
                     (w : ℝ) * (Real.log ((p.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))) := by
                split_ifs
                · exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogQ) (Nat.cast_nonneg _)
                · exact le_rfl
                · exact le_max_left 0 _
              cases quantum
              · dsimp only [effTarget] at hd
                simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
                linarith [hgenNn, hd]
              · dsimp only [effTarget] at hd
                simp only [↓reduceIte, Rat.cast_mul, Rat.cast_ofNat] at hd ⊢
                linarith [hgenNn, hd]
            by_cases huBig : uCut ≤ u
            · apply hdistFinish
              refine le_max_of_le_left ?_
              calc (effTarget : ℝ)
                  ≤ (uCut : ℝ) * ((p.modulus.log2ModulusInterval prec).lo : ℝ) := by exact_mod_cast huCutBound
                _ ≤ (u : ℝ) * (Real.log (p.modulus.modulusSize : ℝ) / Real.log 2) :=
                    mul_le_mul (by exact_mod_cast huBig) hlog2QC.1 (by exact_mod_cast hlog2QLoPos.le) (Nat.cast_nonneg u)
            · by_cases hwBig : wCut ≤ w
              · apply hdistFinish
                refine le_max_of_le_right ?_
                calc (effTarget : ℝ)
                    ≤ ((2 * wCut : ℕ) : ℝ) * ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ) := by
                      exact_mod_cast hwCutBound
                  _ ≤ ((2 * w : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2)) :=
                      mul_le_mul (by exact_mod_cast (show 2 * wCut ≤ 2 * w by omega))
                        (by simpa using hnegDelC.1) (by exact_mod_cast hnegDelPos.le) (Nat.cast_nonneg _)
              · have hnotTriv : (uCut == 0 || wCut ≤ 1) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le]
                  omega
                rw [ite_eq_right (by simp [hnotTriv])] at hcert
                exact sd2Check2DBox_sound hqGe2 hmn hdel0R hdel1R (min_le_left _ _) le_rfl
                  hlog2QC.1 (by exact_mod_cast hlog2QLoPos.le) hlog2Qm1C.2
                  (by simpa using hnegDelC.1) (by exact_mod_cast hnegDelPos.le) hcert
                  u w (Nat.zero_le _) (le_min hu (by omega)) hw (by omega)

end

end FormalProof4FHE.LWE.Estimator.LPN
