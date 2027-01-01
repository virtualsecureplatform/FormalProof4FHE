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
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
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
2. **Kernel-Certified Unbounded Lower-Bound Soundness Theorems (All 7 Certifiers)**:
   - `certifyInfoTheoreticLowerBound_sound`
   - `certifyPrangeUnbounded_sound`
   - `certifyISDUnbounded_sound` (2-list Stern/Dumer/Peters ISD model)
   - `certifyISDRepSafeUnbounded_sound` (representation-safe universal ISD, no `√W` assumption)
   - `certifyLPNBKWUnbounded_sound` (plain/LF1/LF2 BKW, `a ≥ 0`)
   - `certifyLPNCoveringBKWUnbounded_sound` (`BV16` covering-code BKW across all `a, b, ρ ≥ 0`)
   - `certifySD2Unbounded_sound` (Statistical Decoding 2.0 with `max` cost model & `w ≤ m - u`).
   All certifiers and `*Real` specs canonically project composite/power-of-two rings onto `𝔽_{p_min}`
   via `LPNParams.effectiveCertParams` and apply regular `𝔽₂` parity elimination (`regularElimDim`).
   Random-weight (Bernoulli / projected ring) finite-sample certificates condition on `wt(e) ≥ effT`
   using the conservative weight floor `Interval.ratFloor`.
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

private lemma regularElimDim_le_n (p : LPNParams) : p.regularElimDim ≤ p.n := by
  unfold LPNParams.regularElimDim
  dsimp only
  split_ifs <;> omega

/-- Exact real-valued multi-solution log₂ factor on an already-projected `pEff`. -/
def multiSolLog2RealEff (pEff : LPNParams) (effT : ℕ) : ℝ :=
  if pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m then 0
  else
    let log2Q := Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2
    let log2Qm1 := Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2
    let hNoise :=
      if pEff.isRegular then
        let b := pEff.m / effT
        if b ≤ 1 then (effT : ℝ) * log2Qm1
        else (effT : ℝ) * (Real.log (b : ℝ) / Real.log 2) + (effT : ℝ) * log2Qm1
      else
        Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2 + (effT : ℝ) * log2Qm1
    max 0 (hNoise - ((pEff.m - pEff.n : ℕ) : ℝ) * log2Q)

/-- Exact real-valued multi-solution log₂ factor `log₂ S = max(0, H_noise - (N - k) log₂ q)`,
canonically evaluated on `p.effectiveCertParams`. -/
def multiSolLog2Real (p : LPNParams) (effT : ℕ) : ℝ :=
  multiSolLog2RealEff p.effectiveCertParams effT

private lemma multiSolLog2IntervalEff_contains (pEff : LPNParams) (effT : ℕ)
    (hq : 2 ≤ pEff.modulus.modulusSize) (prec : ℕ) :
    (multiSolLog2IntervalEff pEff effT prec).Contains (multiSolLog2RealEff pEff effT) := by
  unfold multiSolLog2IntervalEff multiSolLog2RealEff
  by_cases hbad : pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m
  · have hB : (pEff.m ≤ pEff.n || effT == 0 || effT > pEff.m) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
      rcases hbad with h1 | h2 | h3
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr h3
    rw [ite_eq_left hB, ite_eq_left hbad]
    simpa using Interval.point_contains 0
  · have hB : (pEff.m ≤ pEff.n || effT == 0 || effT > pEff.m) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      push Not at hbad
      exact ⟨⟨by omega, hbad.2.1⟩, by omega⟩
    rw [ite_eq_right (by simp [hB]), ite_eq_right hbad]
    push Not at hbad
    have hlog2Q := log2ModulusInterval_contains pEff.modulus hq prec
    have hlog2Qm1 := log2NonzeroInterval_contains pEff.modulus hq prec
    have hhNoise :
        (if pEff.isRegular = true then
          let b := pEff.m / effT
          if b ≤ 1 then Interval.scaleNonneg (effT : ℚ) (pEff.modulus.log2NonzeroInterval prec)
          else Interval.add
            (Interval.scaleNonneg (effT : ℚ) (Interval.log2 (Interval.ofNat b) prec))
            (Interval.scaleNonneg (effT : ℚ) (pEff.modulus.log2NonzeroInterval prec))
        else Interval.add (log2BinomInterval pEff.m effT prec)
          (Interval.scaleNonneg (effT : ℚ) (pEff.modulus.log2NonzeroInterval prec))).Contains
        (if pEff.isRegular = true then
          let b := pEff.m / effT
          if b ≤ 1 then (effT : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
          else (effT : ℝ) * (Real.log (b : ℝ) / Real.log 2) +
            (effT : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
        else Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2 +
          (effT : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)) := by
      dsimp only
      by_cases hreg : pEff.isRegular = true
      · rw [ite_eq_left hreg, ite_eq_left hreg]
        by_cases hb : pEff.m / effT ≤ 1
        · rw [ite_eq_left hb, ite_eq_left hb]
          simpa using hlog2Qm1.scaleNonneg (Nat.cast_nonneg effT)
        · rw [ite_eq_right hb, ite_eq_right hb]
          have hbPos : (0 : ℚ) < ((pEff.m / effT : ℕ) : ℚ) := by
            exact_mod_cast (show 0 < pEff.m / effT by omega)
          have h1 : (Interval.scaleNonneg (effT : ℚ)
              (Interval.log2 (Interval.ofNat (pEff.m / effT)) prec)).Contains
              ((effT : ℝ) * (Real.log ((pEff.m / effT : ℕ) : ℝ) / Real.log 2)) := by
            simpa [Interval.ofNat] using ((Interval.point_contains ((pEff.m / effT : ℕ) : ℚ)).log2 hbPos prec).scaleNonneg
              (Nat.cast_nonneg effT)
          have h2 : (Interval.scaleNonneg (effT : ℚ) (pEff.modulus.log2NonzeroInterval prec)).Contains
              ((effT : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)) := by
            simpa using hlog2Qm1.scaleNonneg (Nat.cast_nonneg effT)
          exact h1.add h2
      · rw [ite_eq_right hreg, ite_eq_right hreg]
        have h1 := log2BinomInterval_contains hbad.2.2 prec
        have h2 : (Interval.scaleNonneg (effT : ℚ) (pEff.modulus.log2NonzeroInterval prec)).Contains
            ((effT : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)) := by
          simpa using hlog2Qm1.scaleNonneg (Nat.cast_nonneg effT)
        exact h1.add h2
    have hsyn : (Interval.scaleNonneg ((pEff.m - pEff.n : ℕ) : ℚ) (pEff.modulus.log2ModulusInterval prec)).Contains
        (((pEff.m - pEff.n : ℕ) : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2)) := by
      simpa using hlog2Q.scaleNonneg (Nat.cast_nonneg (pEff.m - pEff.n))
    have hdiff := (hhNoise.sub hsyn).roundOut prec
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le_max le_rfl hdiff.1
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le_max le_rfl hdiff.2

private lemma log2NonzeroInterval_lo_nonneg (mod : LPNModulus) (_hq : 2 ≤ mod.modulusSize) (prec : ℕ) :
    (0 : ℝ) ≤ ((mod.log2NonzeroInterval prec).lo : ℝ) := by
  unfold LPNModulus.log2NonzeroInterval
  dsimp only
  split_ifs with hle2
  · simp [Interval.point]
  · have hlogNn : (0 : ℚ) ≤ (Interval.log (Interval.ofNat (mod.modulusSize - 1)) prec).lo := by
      unfold Interval.log Interval.ofNat Interval.point Interval.logRat
      dsimp only
      have hposQ : (0 : ℚ) < ((mod.modulusSize - 1 : ℕ) : ℚ) := by
        exact_mod_cast (by omega : 0 < mod.modulusSize - 1)
      rw [ite_eq_right (not_le.mpr hposQ), ite_eq_right (not_le.mpr hposQ)]
      have hk0 : (0 : ℤ) ≤ Interval.frexpExp ((mod.modulusSize - 1 : ℕ) : ℚ) := by
        unfold Interval.frexpExp
        dsimp only
        have hden : ((mod.modulusSize - 1 : ℕ) : ℚ).den = 1 := Rat.den_natCast _
        have hnum : ((mod.modulusSize - 1 : ℕ) : ℚ).num.toNat = mod.modulusSize - 1 := by simp
        rw [hden, hnum]
        have hlog1 : Nat.log2 1 = 0 := rfl
        rw [hlog1]
        simp only [Nat.cast_zero, sub_zero]
        have hlogGe1 : 1 ≤ Nat.log2 (mod.modulusSize - 1) := by
          rw [Nat.le_log2 (by omega)]; omega
        split_ifs <;> omega
      set mLo : ℚ := max 1 (Interval.floorDyadic (prec + 4) (((mod.modulusSize - 1 : ℕ) : ℚ) *
          Interval.twoPowInt (-Interval.frexpExp ((mod.modulusSize - 1 : ℕ) : ℚ))))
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
              ht (mul_nonneg htp (mul_nonneg ht ht))
              (add_nonneg hacc (div_nonneg htp (Nat.cast_nonneg _)))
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
    have hmulNn : (0 : ℚ) ≤ (Interval.divPos (Interval.log (Interval.ofNat (mod.modulusSize - 1)) prec) Interval.ln2 prec).lo := by
      unfold Interval.divPos Interval.mulRound Interval.roundOut
      apply Interval.floorDyadic_nonneg
      unfold Interval.mul
      rw [ite_eq_left hlogNn, ite_eq_left hinvNn]
      exact mul_nonneg hlogNn hinvNn
    exact_mod_cast hmulNn

/-! ### 3. Soundness Theorems for All 7 Unbounded LPN Certifiers -/

/-! #### 3A. Information-Theoretic Entropy Floor (`certifyInfoTheoreticLowerBound_sound`) -/

/-- Exact real-valued information-theoretic entropy of an LPN / Syndrome Decoding instance
(in bits, halved for quantum Grover search), canonically evaluated on `pEff := p.effectiveCertParams`
with regular `𝔽₂` parity-eliminated dimension `kEff := pEff.regularElimDim`:
- Unlimited `pEff.m = 0`: `kEff · log₂ |R_eff|` only for valid `.bernoulli tau` (`0 < tau < 1`), else `0`.
- Finite `pEff.m > pEff.n`: `min (kEff · log₂ |R_eff|) (min noiseH synCap)`. -/
def infoTheoreticEntropyReal (p : LPNParams) (quantum : Bool) : ℝ :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  if kEff = 0 ∨ q < 2 then 0
  else
    let log2Q := Real.log (q : ℝ) / Real.log 2
    let log2Qm1 := Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2
    let secretH : ℝ := (kEff : ℝ) * log2Q
    let raw : ℝ :=
      if pEff.m = 0 then
        match pEff.noise with
        | .bernoulli tau =>
          if (tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ) then 0
          else secretH
        | _ => 0
      else if pEff.m ≤ pEff.n then 0
      else
        let synCap := ((pEff.m - pEff.n : ℕ) : ℝ) * log2Q
        let noiseH :=
          match pEff.noise with
          | .exactWeight t =>
            if t = 0 ∨ t > pEff.m then 0
            else Real.log (Nat.choose pEff.m t : ℝ) / Real.log 2 + (t : ℝ) * log2Qm1
          | .regularWeight t =>
            if t = 0 ∨ t > pEff.m then 0
            else
              let b := pEff.m / t
              if b ≤ 1 then (t : ℝ) * log2Qm1
              else (t : ℝ) * (Real.log (b : ℝ) / Real.log 2) + (t : ℝ) * log2Qm1
          | .bernoulli tau =>
            if (tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ) then 0
            else (pEff.m : ℝ) * (binaryEntropyReal (tau : ℝ) + (tau : ℝ) * log2Qm1)
        min secretH (min noiseH synCap)
    let clamped := max 0 raw
    if quantum then clamped / 2 else clamped

/-- **Soundness of `certifyInfoTheoreticLowerBound`**:
Whenever `certifyInfoTheoreticLowerBound p targetBits quantum prec = true`, the exact real
information-theoretic entropy `infoTheoreticEntropyReal p quantum` (on the projected prime-field
instance `p.effectiveCertParams` with `regularElimDim`) is `≥ targetBits`. -/
theorem certifyInfoTheoreticLowerBound_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyInfoTheoreticLowerBound p targetBits quantum prec = true) :
    (targetBits : ℝ) ≤ infoTheoreticEntropyReal p quantum := by
  unfold certifyInfoTheoreticLowerBound at hcert
  dsimp only at hcert
  set pEff := p.effectiveCertParams
  set kEff := pEff.regularElimDim
  by_cases hbad : (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    have hbad' := hbad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad'
    rcases hbad' with ⟨⟨hkNe, hqGe2⟩, hprecGe⟩
    have hleQ : targetBits ≤ infoTheoreticLowerBoundRat p quantum prec := of_decide_eq_true hcert
    have hleR : (targetBits : ℝ) ≤ (infoTheoreticLowerBoundRat p quantum prec : ℝ) := by
      exact_mod_cast hleQ
    refine le_trans hleR ?_
    unfold infoTheoreticLowerBoundRat infoTheoreticEntropyReal
    dsimp only
    change ((if (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true then (0 : ℚ) else _ : ℚ) : ℝ) ≤ _
    rw [ite_eq_right hbad]
    have hnotBadR : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2) := by omega
    rw [ite_eq_right hnotBadR]
    have hlog2Q := log2ModulusInterval_contains pEff.modulus hqGe2 prec
    have hlog2Qm1 := log2NonzeroInterval_contains pEff.modulus hqGe2 prec
    have hsecLe : ((kEff : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo : ℝ) ≤
        (kEff : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) := by
      push_cast; exact mul_le_mul_of_nonneg_left hlog2Q.1 (Nat.cast_nonneg kEff)
    suffices hraw :
        ((if pEff.m == 0 then
            match pEff.noise with
            | .bernoulli tau =>
              if tau ≤ 0 || tau ≥ 1 then 0
              else (kEff : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo
            | _ => 0
          else if pEff.m ≤ pEff.n then 0
          else
            let secretLo : ℚ := (kEff : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo
            let synCapLo : ℚ := ((pEff.m - pEff.n : ℕ) : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo
            let noiseLo : ℚ :=
              match pEff.noise with
              | .exactWeight t =>
                if t == 0 || t > pEff.m then 0
                else (log2BinomInterval pEff.m t prec).lo + (t : ℚ) * (pEff.modulus.log2NonzeroInterval prec).lo
              | .regularWeight t =>
                if t == 0 || t > pEff.m then 0
                else
                  let b := pEff.m / t
                  if b ≤ 1 then (t : ℚ) * (pEff.modulus.log2NonzeroInterval prec).lo
                  else (t : ℚ) * (Interval.log2 (Interval.ofNat b) prec).lo +
                    (t : ℚ) * (pEff.modulus.log2NonzeroInterval prec).lo
              | .bernoulli tau =>
                if tau ≤ 0 || tau ≥ 1 then 0
                else (pEff.m : ℚ) * ((binaryEntropyInterval tau prec).lo +
                  tau * (pEff.modulus.log2NonzeroInterval prec).lo)
            min secretLo (min noiseLo synCapLo) : ℚ) : ℝ) ≤
        (if pEff.m = 0 then
           match pEff.noise with
           | .bernoulli tau =>
             if (tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ) then 0
             else (kEff : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2)
           | _ => 0
         else if pEff.m ≤ pEff.n then 0
         else
           let secretH := (kEff : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2)
           let synCap := ((pEff.m - pEff.n : ℕ) : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2)
           let noiseH :=
             match pEff.noise with
             | .exactWeight t =>
               if t = 0 ∨ t > pEff.m then 0
               else Real.log (Nat.choose pEff.m t : ℝ) / Real.log 2 +
                 (t : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
             | .regularWeight t =>
               if t = 0 ∨ t > pEff.m then 0
               else
                 let b := pEff.m / t
                 if b ≤ 1 then (t : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
                 else (t : ℝ) * (Real.log (b : ℝ) / Real.log 2) +
                   (t : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
             | .bernoulli tau =>
               if (tau : ℝ) ≤ 0 ∨ 1 ≤ (tau : ℝ) then 0
               else (pEff.m : ℝ) * (binaryEntropyReal (tau : ℝ) +
                 (tau : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))
           min secretH (min noiseH synCap)) by
      cases quantum
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_max, Rat.cast_zero]
        exact max_le_max le_rfl hraw
      · simp only [↓reduceIte, Rat.cast_div, Rat.cast_max, Rat.cast_zero, Rat.cast_ofNat]
        apply div_le_div_of_nonneg_right (max_le_max le_rfl hraw) (by norm_num)
    by_cases hm0 : pEff.m = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte]
      cases hnoise : pEff.noise with
      | exactWeight t => simp
      | regularWeight t => simp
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
          simp only [htauB, Bool.false_eq_true, ↓reduceIte, htauR]
          simpa using hsecLe
    · have hm0B : (pEff.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0B, Bool.false_eq_true, ↓reduceIte, hm0]
      by_cases hmn : pEff.m ≤ pEff.n
      · simp [hmn]
      · simp only [hmn, ↓reduceIte, Rat.cast_min, Rat.cast_mul, Rat.cast_natCast]
        apply min_le_min (mul_le_mul_of_nonneg_left hlog2Q.1 (Nat.cast_nonneg kEff))
        apply min_le_min _ (mul_le_mul_of_nonneg_left hlog2Q.1 (Nat.cast_nonneg (pEff.m - pEff.n)))
        cases hnoise : pEff.noise with
        | exactWeight t =>
          by_cases htbad : t = 0 ∨ t > pEff.m
          · have htB : (t == 0 || t > pEff.m) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact htbad
            simp [htB, htbad]
          · have htB : (t == 0 || t > pEff.m) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
              push Not at htbad; exact ⟨htbad.1, by omega⟩
            simp only [htB, Bool.false_eq_true, ↓reduceIte, htbad, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
            push Not at htbad
            exact add_le_add (log2BinomInterval_contains htbad.2 prec).1
              (mul_le_mul_of_nonneg_left hlog2Qm1.1 (Nat.cast_nonneg t))
        | regularWeight t =>
          by_cases htbad : t = 0 ∨ t > pEff.m
          · have htB : (t == 0 || t > pEff.m) = true := by
              simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact htbad
            simp [htB, htbad]
          · have htB : (t == 0 || t > pEff.m) = false := by
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
              push Not at htbad; exact ⟨htbad.1, by omega⟩
            simp only [htB, Bool.false_eq_true, ↓reduceIte, htbad]
            push Not at htbad
            by_cases hb1 : pEff.m / t ≤ 1
            · simp only [hb1, ↓reduceIte, Rat.cast_mul, Rat.cast_natCast]
              exact mul_le_mul_of_nonneg_left hlog2Qm1.1 (Nat.cast_nonneg t)
            · simp only [hb1, ↓reduceIte, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
              have hbPos : (0 : ℚ) < ((pEff.m / t : ℕ) : ℚ) := by
                exact_mod_cast (show 0 < pEff.m / t by omega)
              have hlogB := (Interval.point_contains ((pEff.m / t : ℕ) : ℚ)).log2 hbPos prec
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
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg pEff.m)
            exact add_le_add (binaryEntropyInterval_contains tau prec).1
              (mul_le_mul_of_nonneg_left hlog2Qm1.1 (by exact_mod_cast htau.1.le))

/-! #### 3B. Unbounded Prange / Regular-Prange Soundness (`certifyPrangeUnbounded_sound`) -/

/-- Exact real-valued Prange / Regular-Prange ISD `log₂` cost at effective code length `N'`,
canonically evaluated on `pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim`:
- Applies Regular-Prange `-effT · log₂(1 - kEff / N') - log₂ S` whenever `pEff.isRegular` holds
  over **ANY** prime field (`𝔽₂` with `kEff = n - t`, or `𝔽_p` with `kEff = n`).
- Applies exact-weight hypergeometric Prange otherwise, using conservative `ratFloor` weight `effT`
  (random-weight instances are conditioned on `wt(e) ≥ effT`). -/
def prangeLog2CostReal (p : LPNParams) (N' : ℕ) (quantum : Bool) : ℝ :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  let raw : ℝ :=
    if kEff = 0 ∨ q < 2 then 0
    else if pEff.m = 0 then
      let tau : ℝ := (pEff.noiseRate : ℝ)
      if tau ≤ 0 ∨ 1 ≤ tau then 0
      else Real.log (1 / (1 - tau) ^ kEff) / Real.log 2
    else
      let effT := pEff.expectedWeight
      let logS := multiSolLog2RealEff pEff effT
      if pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m then 0
      else if pEff.isRegular then
        if N' ≤ kEff then 0
        else (effT : ℝ) * (-(Real.log (1 - (kEff : ℝ) / (N' : ℝ)) / Real.log 2)) - logS
      else
        if N' < kEff + effT then 0
        else
          Real.log ((Nat.choose N' effT : ℝ) / (Nat.choose (N' - kEff) effT : ℝ)) / Real.log 2 - logS
  let clamped := max 0 raw
  if quantum then clamped / 2 else clamped

/-- **Globally Unbounded Prange / Regular-Prange Soundness Theorem (`certifyPrangeUnbounded_sound`)**:
Whenever `certifyPrangeUnbounded p targetBits quantum prec = true`, for **EVERY** valid effective
code length `N'` on `pEff := p.effectiveCertParams` (`kEff := pEff.regularElimDim`):
- If `pEff.m = 0` (unlimited samples): `∀ N' > kEff`.
- If `pEff.m > 0` and `pEff.isRegular` (over **ANY** prime field `𝔽₂` or `𝔽_p`): `∀ N' ∈ (kEff, pEff.m]`.
- If `pEff.m > 0` and non-regular: `∀ N' ∈ [kEff + pEff.expectedWeight, pEff.m]`.
Random-weight instances (Bernoulli / projected ring) are conditioned on `wt(e) ≥ pEff.expectedWeight`
via conservative `ratFloor`. -/
theorem certifyPrangeUnbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyPrangeUnbounded p targetBits quantum prec = true) :
    let pEff := p.effectiveCertParams
    let kEff := pEff.regularElimDim
    ∀ N' : ℕ,
      (if pEff.m = 0 then kEff < N'
       else if pEff.isRegular then kEff < N' ∧ N' ≤ pEff.m
       else kEff + pEff.expectedWeight ≤ N' ∧ N' ≤ pEff.m) →
      (targetBits : ℝ) ≤ prangeLog2CostReal p N' quantum := by
  intro pEff kEff N' hN'
  unfold certifyPrangeUnbounded at hcert
  dsimp only at hcert
  change (if (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true then false else _) = true at hcert
  by_cases hbad : (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    have hbad' := hbad
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad'
    rcases hbad' with ⟨⟨hkNe, hqGe2⟩, hprecGe⟩
    have hleR : (targetBits : ℝ) ≤ (prangeUnboundedLowerBoundRat p quantum prec : ℝ) := by
      exact_mod_cast of_decide_eq_true hcert
    refine le_trans hleR ?_
    unfold prangeUnboundedLowerBoundRat prangeLog2CostReal
    dsimp only
    change ((if (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true then (0 : ℚ) else _ : ℚ) : ℝ) ≤ _
    rw [ite_eq_right hbad]
    have hnotBadR : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2) := by omega
    have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    suffices hraw :
        ((if pEff.m == 0 then
            let tau := pEff.noiseRate
            if tau ≤ 0 || tau ≥ 1 then 0
            else (kEff : ℚ) * (Interval.neg (Interval.log2 (Interval.point (1 - tau)) prec)).lo
          else if pEff.m ≤ pEff.n then 0
          else
            let effT := pEff.expectedWeight
            if effT == 0 || effT > pEff.m then 0
            else
              let logSHi : ℚ := (multiSolLog2IntervalEff pEff effT prec).hi
              if pEff.isRegular then
                let oneMinus : ℚ := 1 - (kEff : ℚ) / (pEff.m : ℚ)
                if oneMinus ≤ 0 || oneMinus ≥ 1 then 0
                else (effT : ℚ) * (Interval.neg (Interval.log2 (Interval.point oneMinus) prec)).lo - logSHi
              else if effT > pEff.m - kEff then 0
              else
                (log2BinomInterval pEff.m effT prec).lo -
                  (log2BinomInterval (pEff.m - kEff) effT prec).hi - logSHi : ℚ) : ℝ) ≤
        (if kEff = 0 ∨ pEff.modulus.modulusSize < 2 then 0
         else if pEff.m = 0 then
           let tau : ℝ := (pEff.noiseRate : ℝ)
           if tau ≤ 0 ∨ 1 ≤ tau then 0
           else Real.log (1 / (1 - tau) ^ kEff) / Real.log 2
         else
           let effT := pEff.expectedWeight
           let logS := multiSolLog2RealEff pEff effT
           if pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m then 0
           else if pEff.isRegular then
             if N' ≤ kEff then 0
             else (effT : ℝ) * (-(Real.log (1 - (kEff : ℝ) / (N' : ℝ)) / Real.log 2)) - logS
           else
             if N' < kEff + effT then 0
             else
               Real.log ((Nat.choose N' effT : ℝ) / (Nat.choose (N' - kEff) effT : ℝ)) / Real.log 2 - logS) by
      cases quantum
      · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_max, Rat.cast_zero]
        exact max_le_max le_rfl hraw
      · simp only [↓reduceIte, Rat.cast_div, Rat.cast_max, Rat.cast_zero, Rat.cast_ofNat]
        apply div_le_div_of_nonneg_right (max_le_max le_rfl hraw) (by norm_num)
    rw [ite_eq_right hnotBadR]
    by_cases hm0 : pEff.m = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte]
      set tau := pEff.noiseRate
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
        exact mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg kEff)
    · have hm0B : (pEff.m == 0) = false := beq_false_of_ne hm0
      simp only [hm0B, Bool.false_eq_true, ↓reduceIte, hm0] at hN' ⊢
      set effT := pEff.expectedWeight
      by_cases hmn : pEff.m ≤ pEff.n
      · rw [ite_eq_left hmn, ite_eq_left (Or.inl hmn), Rat.cast_zero]
      · rw [ite_eq_right hmn]
        by_cases htBad : effT = 0 ∨ effT > pEff.m
        · have htB : (effT == 0 || effT > pEff.m) = true := by
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact htBad
          rw [ite_eq_left htB, ite_eq_left (Or.inr htBad), Rat.cast_zero]
        · have htB : (effT == 0 || effT > pEff.m) = false := by
            simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
            push Not at htBad; exact ⟨htBad.1, by omega⟩
          push Not at hmn htBad
          rw [ite_eq_right (by simp [htB]), ite_eq_right (by omega : ¬ (pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m))]
          have hkLeN : kEff ≤ pEff.n := regularElimDim_le_n pEff
          have hlogSC := multiSolLog2IntervalEff_contains pEff effT hqGe2 prec
          by_cases hreg : pEff.isRegular = true
          · simp only [hreg, ↓reduceIte] at hN' ⊢
            rcases hN' with ⟨hN'Gt, hN'Le⟩
            rw [ite_eq_right (by omega : ¬ N' ≤ kEff)]
            set oneMinus : ℚ := 1 - (kEff : ℚ) / (pEff.m : ℚ)
            have hkPosQ : (0 : ℚ) < (kEff : ℚ) := by exact_mod_cast (show 0 < kEff by omega)
            have hmPosQ : (0 : ℚ) < (pEff.m : ℚ) := by exact_mod_cast (show 0 < pEff.m by omega)
            have hkLtM : (kEff : ℚ) < (pEff.m : ℚ) := by exact_mod_cast (lt_of_le_of_lt hkLeN hmn)
            have hdiv0 : 0 < (kEff : ℚ) / (pEff.m : ℚ) := div_pos hkPosQ hmPosQ
            have hdiv1 : (kEff : ℚ) / (pEff.m : ℚ) < 1 := (div_lt_one hmPosQ).mpr hkLtM
            have homB : (oneMinus ≤ 0 || oneMinus ≥ 1) = false := by
              simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_le]
              dsimp only [oneMinus]; exact ⟨by linarith, by linarith⟩
            rw [ite_eq_right (by simp [homB])]
            simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
            have hom0 : (0 : ℚ) < oneMinus := by dsimp only [oneMinus]; linarith
            have hc := ((Interval.point_contains oneMinus).log2 hom0 prec).neg
            have hN'Pos : (0 : ℝ) < (N' : ℝ) := by exact_mod_cast (show 0 < N' by omega)
            have h1mN'Pos : 0 < 1 - (kEff : ℝ) / (N' : ℝ) := by
              rw [sub_pos, div_lt_one hN'Pos]; exact_mod_cast hN'Gt
            have h1mLe : 1 - (kEff : ℝ) / (N' : ℝ) ≤ (oneMinus : ℝ) := by
              have hcast : (oneMinus : ℝ) = 1 - (kEff : ℝ) / (pEff.m : ℝ) := by
                dsimp only [oneMinus]; push_cast; rfl
              rw [hcast]
              have hfrac : (kEff : ℝ) / (pEff.m : ℝ) ≤ (kEff : ℝ) / (N' : ℝ) :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg kEff) hN'Pos (by exact_mod_cast hN'Le)
              linarith
            have hlogLe : -(Real.log (oneMinus : ℝ) / Real.log 2) ≤
                -(Real.log (1 - (kEff : ℝ) / (N' : ℝ)) / Real.log 2) := by
              have := Real.log_le_log h1mN'Pos h1mLe
              have := div_le_div_of_nonneg_right this hlog2Pos.le
              linarith
            have hterm1 : (effT : ℝ) * ((Interval.neg (Interval.log2 (Interval.point oneMinus) prec)).lo : ℝ) ≤
                (effT : ℝ) * (-(Real.log (1 - (kEff : ℝ) / (N' : ℝ)) / Real.log 2)) :=
              mul_le_mul_of_nonneg_left (le_trans hc.1 hlogLe) (Nat.cast_nonneg effT)
            linarith [hlogSC.2]
          · simp only [hreg, Bool.false_eq_true, ↓reduceIte] at hN' ⊢
            rcases hN' with ⟨hN'Lo, hN'Hi⟩
            have htLeDiff : ¬ effT > pEff.m - kEff := by omega
            rw [ite_eq_right htLeDiff, ite_eq_right (by omega : ¬ N' < kEff + effT)]
            simp only [Rat.cast_sub]
            have hanti := lpn_prange_ratio_anti (n := kEff) (t := effT) hN'Lo hN'Hi
            have hchMPos : (0 : ℝ) < (Nat.choose pEff.m effT : ℝ) := by
              exact_mod_cast Nat.choose_pos htBad.2
            have hchMkPos : (0 : ℝ) < (Nat.choose (pEff.m - kEff) effT : ℝ) := by
              exact_mod_cast Nat.choose_pos (by omega : effT ≤ pEff.m - kEff)
            have hlogAnti : Real.log ((Nat.choose pEff.m effT : ℝ) / (Nat.choose (pEff.m - kEff) effT : ℝ)) / Real.log 2 ≤
                Real.log ((Nat.choose N' effT : ℝ) / (Nat.choose (N' - kEff) effT : ℝ)) / Real.log 2 :=
              div_le_div_of_nonneg_right (Real.log_le_log (div_pos hchMPos hchMkPos) hanti) hlog2Pos.le
            have hsplit : Real.log ((Nat.choose pEff.m effT : ℝ) / (Nat.choose (pEff.m - kEff) effT : ℝ)) / Real.log 2 =
                Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2 -
                Real.log (Nat.choose (pEff.m - kEff) effT : ℝ) / Real.log 2 := by
              rw [Real.log_div hchMPos.ne' hchMkPos.ne']; ring
            have hb1 := log2BinomInterval_contains htBad.2 prec
            have hb2 := log2BinomInterval_contains (by omega : effT ≤ pEff.m - kEff) prec
            linarith [hb1.1, hb2.2, hlogSC.2]

/-! #### 3C. Unbounded 2-List Stern/Dumer/Peters ISD & Representation-Safe Universal ISD Soundness -/

/-- Exact real-valued **2-list Stern/Dumer/Peters ISD** `log₂` lower-bound cost at weight split `pw`
and collision window `ell`, canonically evaluated on `pEff := p.effectiveCertParams` with
`kEff := pEff.regularElimDim` (assuming 2-list birthday inner work `C((k+ℓ)/2, p/2) ≤ √W`):
- Unlimited `pEff.m = 0`:
  `max(0, (1/2) log₂ C(kEff, pw) + (pw/2) log₂(q - 1), (kEff - pw)(-log₂(1 - τ)) + pw(-log₂ τ) - (1/2) log₂ C(kEff, pw) + (pw/2) log₂(q - 1))`
- Finite `pEff.m > pEff.n` (for ALL `pw ≤ effT`, `pw ≤ kEff + ell`, `ell + (effT - pw) ≤ pEff.m - kEff`):
  combines hit probability `C(kEff + ell, pw) C(rEff - ell, effT - pw) / C(pEff.m, effT)` with
  2-list birthday/collision work floor `max(√(C(kEff + ell, pw)(q - 1)^pw), C(kEff + ell, pw)(q - 1)^pw / q^ell)`.
For arbitrary representation ISD (MMT / BJMM / Both–May) without the `√W` assumption, see
`isdRepSafeLog2CostReal` below! Adjusted by `1/2` when `quantum = true`. -/
def isdLog2CostReal (p : LPNParams) (pw ell : ℕ) (quantum : Bool) : ℝ :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  let log2Q := Real.log (q : ℝ) / Real.log 2
  let log2Qm1 := Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2
  let cls : ℝ :=
    if kEff = 0 ∨ q < 2 then 0
    else if pEff.m = 0 then
      let tau : ℝ := (pEff.noiseRate : ℝ)
      if tau ≤ 0 ∨ 1 ≤ tau ∨ pw > kEff then 0
      else
        let logBin := Real.log (Nat.choose kEff pw : ℝ) / Real.log 2
        let f1 := logBin / 2 + ((pw : ℝ) / 2) * log2Qm1
        let f2 := ((kEff - pw : ℕ) : ℝ) * (-(Real.log (1 - tau) / Real.log 2)) +
          (pw : ℝ) * (-(Real.log tau / Real.log 2)) - logBin / 2 + ((pw : ℝ) / 2) * log2Qm1
        max 0 (max f1 f2)
    else
      let effT := pEff.expectedWeight
      let rEff := pEff.m - kEff
      let tp := effT - pw
      if pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m ∨ pw > effT ∨
          pw > kEff + ell ∨ ell + tp > rEff then 0
      else
        let logBinNt := Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2
        let logBinWin := Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2
        let logBinRem := Real.log (Nat.choose (rEff - ell) tp : ℝ) / Real.log 2
        let logS := multiSolLog2RealEff pEff effT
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
    (hkPos : 0 < p.effectiveCertParams.regularElimDim)
    (hmn : p.effectiveCertParams.n < p.effectiveCertParams.m)
    (hq : 2 ≤ p.effectiveCertParams.modulus.modulusSize)
    (htPos : 0 < p.effectiveCertParams.expectedWeight)
    (htLeM : p.effectiveCertParams.expectedWeight ≤ p.effectiveCertParams.m)
    (hpw : pw ≤ p.effectiveCertParams.expectedWeight)
    (hpwLo : pw ≤ p.effectiveCertParams.regularElimDim + ellLo)
    (hellLo : ellLo ≤ ell) (hellHi : ell ≤ ellHi)
    (hellValid : ellHi + (p.effectiveCertParams.expectedWeight - pw) ≤
      p.effectiveCertParams.m - p.effectiveCertParams.regularElimDim)
    (hNt : (logBinNtLo : ℝ) ≤
      Real.log (Nat.choose p.effectiveCertParams.m p.effectiveCertParams.expectedWeight : ℝ) / Real.log 2)
    (hQHi : Real.log (p.effectiveCertParams.modulus.modulusSize : ℝ) / Real.log 2 ≤ (log2QHi : ℝ))
    (hQm1Lo : (log2Qm1Lo : ℝ) ≤
      Real.log ((p.effectiveCertParams.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
    (hSHi : multiSolLog2RealEff p.effectiveCertParams p.effectiveCertParams.expectedWeight ≤ (logSHi : ℝ)) :
    (isdFiniteBlockLower p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
      p.effectiveCertParams.expectedWeight pw ellLo ellHi
      logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi quantum prec : ℝ) ≤
      isdLog2CostReal p pw ell quantum := by
  set pEff := p.effectiveCertParams
  set kEff := pEff.regularElimDim
  set effT := pEff.expectedWeight
  unfold isdFiniteBlockLower isdLog2CostReal
  dsimp only
  have hm0 : pEff.m ≠ 0 := by omega
  have hnotBadB : (ellLo > ellHi || pw > kEff + ellLo || ellHi + (effT - pw) > pEff.m - kEff) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega
  rw [ite_eq_right (by simp [hnotBadB]), ite_eq_right (by omega : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2)),
      ite_eq_right hm0,
      ite_eq_right (by omega : ¬ (pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m ∨ pw > effT ∨
        pw > kEff + ell ∨ ell + (effT - pw) > pEff.m - kEff))]
  have hwinHi : Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 ≤
      ((log2BinomInterval (kEff + ellHi) pw prec).hi : ℝ) :=
    le_trans (log2_choose_mono_n (by omega) (by omega))
      (log2BinomInterval_contains (by omega : pw ≤ kEff + ellHi) prec).2
  have hwinLo : ((log2BinomInterval (kEff + ellLo) pw prec).lo : ℝ) ≤
      Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 :=
    le_trans (log2BinomInterval_contains hpwLo prec).1
      (log2_choose_mono_n (by omega) hpwLo)
  have hremHi : Real.log (Nat.choose (pEff.m - kEff - ell) (effT - pw) : ℝ) / Real.log 2 ≤
      ((log2BinomInterval (pEff.m - kEff - ellLo) (effT - pw) prec).hi : ℝ) :=
    le_trans (log2_choose_mono_n (by omega) (by omega))
      (log2BinomInterval_contains (by omega : effT - pw ≤ pEff.m - kEff - ellLo) prec).2
  have hqPos : (0 : ℝ) ≤ Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ pEff.modulus.modulusSize by omega)))
      (Real.log_pos (by norm_num)).le
  have hellMul : (ell : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) ≤
      (ellHi : ℝ) * (log2QHi : ℝ) :=
    mul_le_mul (by exact_mod_cast hellHi) hQHi hqPos (Nat.cast_nonneg ellHi)
  have hpwQm1 : (pw : ℝ) * (log2Qm1Lo : ℝ) ≤
      (pw : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
    mul_le_mul_of_nonneg_left hQm1Lo (Nat.cast_nonneg pw)
  have hf1 : (logBinNtLo : ℝ) - ((log2BinomInterval (kEff + ellHi) pw prec).hi : ℝ) / 2 -
      ((log2BinomInterval (pEff.m - kEff - ellLo) (effT - pw) prec).hi : ℝ) +
      ((pw : ℝ) / 2) * (log2Qm1Lo : ℝ) - (logSHi : ℝ) ≤
      Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2 -
      (Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2) / 2 -
      Real.log (Nat.choose (pEff.m - kEff - ell) (effT - pw) : ℝ) / Real.log 2 +
      ((pw : ℝ) / 2) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
      multiSolLog2RealEff pEff effT := by linarith
  have hf2 : (logBinNtLo : ℝ) -
      ((log2BinomInterval (pEff.m - kEff - ellLo) (effT - pw) prec).hi : ℝ) +
      (pw : ℝ) * (log2Qm1Lo : ℝ) - (ellHi : ℝ) * (log2QHi : ℝ) - (logSHi : ℝ) ≤
      Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2 -
      Real.log (Nat.choose (pEff.m - kEff - ell) (effT - pw) : ℝ) / Real.log 2 +
      (pw : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
      (ell : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) -
      multiSolLog2RealEff pEff effT := by linarith
  have hf3 : ((log2BinomInterval (kEff + ellLo) pw prec).lo : ℝ) / 2 +
      ((pw : ℝ) / 2) * (log2Qm1Lo : ℝ) - (logSHi : ℝ) ≤
      (Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2) / 2 +
      ((pw : ℝ) / 2) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
      multiSolLog2RealEff pEff effT := by linarith
  have hmax : max (0 : ℝ) (max _ (max _ _)) ≤ max (0 : ℝ) (max _ (max _ _)) :=
    max_le_max le_rfl (max_le_max hf1 (max_le_max hf2 hf3))
  cases quantum
  · simpa using hmax
  · simpa using div_le_div_of_nonneg_right hmax (by norm_num : (0 : ℝ) ≤ 2)

private lemma isdCheckEllRange_sound {p : LPNParams} {pw ellLo ellHi : ℕ}
    {logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi targetBits : ℚ} {quantum : Bool} {prec : ℕ}
    (hkPos : 0 < p.effectiveCertParams.regularElimDim)
    (hmn : p.effectiveCertParams.n < p.effectiveCertParams.m)
    (hq : 2 ≤ p.effectiveCertParams.modulus.modulusSize)
    (htPos : 0 < p.effectiveCertParams.expectedWeight)
    (htLeM : p.effectiveCertParams.expectedWeight ≤ p.effectiveCertParams.m)
    (hpw : pw ≤ p.effectiveCertParams.expectedWeight)
    (hpwLo : pw ≤ p.effectiveCertParams.regularElimDim + ellLo)
    (hellValid : ellHi + (p.effectiveCertParams.expectedWeight - pw) ≤
      p.effectiveCertParams.m - p.effectiveCertParams.regularElimDim)
    (hNt : (logBinNtLo : ℝ) ≤
      Real.log (Nat.choose p.effectiveCertParams.m p.effectiveCertParams.expectedWeight : ℝ) / Real.log 2)
    (hQHi : Real.log (p.effectiveCertParams.modulus.modulusSize : ℝ) / Real.log 2 ≤ (log2QHi : ℝ))
    (hQm1Lo : (log2Qm1Lo : ℝ) ≤
      Real.log ((p.effectiveCertParams.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
    (hSHi : multiSolLog2RealEff p.effectiveCertParams p.effectiveCertParams.expectedWeight ≤ (logSHi : ℝ))
    (hok : isdCheckEllRange p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
      p.effectiveCertParams.expectedWeight pw logBinNtLo log2QLo log2QHi
      log2Qm1Lo logSHi targetBits quantum prec ellLo ellHi = true) :
    ∀ ell : ℕ, ellLo ≤ ell → ell ≤ ellHi → (targetBits : ℝ) ≤ isdLog2CostReal p pw ell quantum := by
  unfold isdCheckEllRange at hok
  suffices ∀ (d : ℕ) (lo hi : ℕ), hi - lo = d →
      pw ≤ p.effectiveCertParams.regularElimDim + lo →
      hi + (p.effectiveCertParams.expectedWeight - pw) ≤
        p.effectiveCertParams.m - p.effectiveCertParams.regularElimDim →
      isdCheckEllRange.go p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
        p.effectiveCertParams.expectedWeight pw logBinNtLo log2QLo log2QHi
        log2Qm1Lo logSHi targetBits quantum prec lo hi = true →
      ∀ ell : ℕ, lo ≤ ell → ell ≤ hi → (targetBits : ℝ) ≤ isdLog2CostReal p pw ell quantum by
    exact this (ellHi - ellLo) ellLo ellHi rfl hpwLo hellValid hok
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hpwLo' hhiV hgo ell hlo hhi
    rw [isdCheckEllRange.go] at hgo
    dsimp only at hgo
    by_cases hgt : lo > hi
    · omega
    · rw [ite_eq_right hgt] at hgo
      by_cases hle : targetBits ≤ isdFiniteBlockLower p.effectiveCertParams.m
          p.effectiveCertParams.regularElimDim p.effectiveCertParams.expectedWeight pw lo hi
          logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi quantum prec
      · have hleR : (targetBits : ℝ) ≤
            (isdFiniteBlockLower p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
              p.effectiveCertParams.expectedWeight pw lo hi
              logBinNtLo log2QLo log2QHi log2Qm1Lo logSHi quantum prec : ℝ) := by exact_mod_cast hle
        exact le_trans hleR
          (isdFiniteBlockLower_sound hkPos hmn hq htPos htLeM hpw hpwLo' hlo hhi hhiV hNt hQHi hQm1Lo hSHi)
      · rw [ite_eq_right hle] at hgo
        by_cases heq : lo = hi
        · rw [ite_eq_left heq] at hgo; cases hgo
        · rw [ite_eq_right heq] at hgo
          simp only [Bool.and_eq_true] at hgo
          set mid := (lo + hi) / 2
          by_cases hleft : ell ≤ mid
          · exact ih (mid - lo) (by omega) lo mid rfl hpwLo' (by omega) hgo.1 ell hlo hleft
          · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hhiV hgo.2 ell (by omega) hhi

/-- **Globally Unbounded 2-List Stern/Dumer/Peters ISD Soundness Theorem (`certifyISDUnbounded_sound`)**:
Whenever `certifyISDUnbounded p targetBits quantum prec = true`, on `pEff := p.effectiveCertParams`
with `kEff := pEff.regularElimDim`:
- For unlimited `pEff.m = 0`: `∀ pw ell : ℕ, pw ≤ kEff → targetBits ≤ isdLog2CostReal p pw ell quantum`.
- For finite `pEff.m > 0`: `∀ pw ell : ℕ, pw ≤ effT ∧ pw ≤ kEff + ell ∧ ell + (effT - pw) ≤ pEff.m - kEff → targetBits ≤ isdLog2CostReal p pw ell quantum`
  (covering the FULL `pw ∈ [0, effT]` range, NOT capped at `min effT n`!).
Random-weight instances (Bernoulli / projected ring) are conditioned on `wt(e) ≥ effT` (`ratFloor`). -/
theorem certifyISDUnbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyISDUnbounded p targetBits quantum prec = true) :
    let pEff := p.effectiveCertParams
    let kEff := pEff.regularElimDim
    ∀ pw ell : ℕ,
      (if pEff.m = 0 then pw ≤ kEff
       else pw ≤ pEff.expectedWeight ∧ pw ≤ kEff + ell ∧
         ell + (pEff.expectedWeight - pw) ≤ pEff.m - kEff) →
      (targetBits : ℝ) ≤ isdLog2CostReal p pw ell quantum := by
  intro pEff kEff pw ell hvalid
  unfold certifyISDUnbounded at hcert
  dsimp only at hcert
  change (if (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true then false else _) = true at hcert
  by_cases hbad : (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    by_cases htb0 : targetBits ≤ 0
    · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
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
      rcases hbad with ⟨⟨hkNe, hqGe2⟩, hprecGe⟩
      have hkPos : 0 < kEff := by omega
      have hlog2Qm1 := log2NonzeroInterval_contains pEff.modulus hqGe2 prec
      have hQm1LoNn : (0 : ℝ) ≤ ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ) :=
        log2NonzeroInterval_lo_nonneg pEff.modulus hqGe2 prec
      by_cases hm0 : pEff.m = 0
      · have hm0B : (p.effectiveCertParams.m == 0) = true := beq_iff_eq.mpr hm0
        rw [ite_eq_left hm0B] at hcert
        rw [ite_eq_left hm0] at hvalid
        have hpwK : pw ≤ kEff := hvalid
        by_cases htau : (pEff.noiseRate ≤ 0 || pEff.noiseRate ≥ 1) = true
        · rw [ite_eq_left htau] at hcert; cases hcert
        · rw [ite_eq_right htau] at hcert
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at htau
          have htau0R : (0 : ℝ) < (pEff.noiseRate : ℝ) := by exact_mod_cast htau.1
          have htau1R : (pEff.noiseRate : ℝ) < 1 := by exact_mod_cast htau.2
          have h1mtQ : 0 < 1 - pEff.noiseRate := by linarith
          have h1mtC := ((Interval.point_contains (1 - pEff.noiseRate)).log2 h1mtQ prec).neg
          have htC := ((Interval.point_contains pEff.noiseRate).log2 htau.1 prec).neg
          have h1mtLe : ∀ a b : ℕ, a ≤ b →
              (a : ℝ) * ((Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo : ℝ) ≤
              (b : ℝ) * (-(Real.log (1 - (pEff.noiseRate : ℝ)) / Real.log 2)) := by
            intro a b hab
            have hrNn : 0 ≤ -(Real.log (1 - (pEff.noiseRate : ℝ)) / Real.log 2) := by
              have h1 := Real.log_neg (by linarith : 0 < 1 - (pEff.noiseRate : ℝ)) (by linarith)
              have h2 := div_neg_of_neg_of_pos h1 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
              linarith
            by_cases hsign : (0 : ℝ) ≤ ((Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo : ℝ)
            · exact mul_le_mul (by exact_mod_cast hab) (by simpa using h1mtC.1) hsign (Nat.cast_nonneg b)
            · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) (le_of_not_ge hsign))
                (mul_nonneg (Nat.cast_nonneg b) hrNn)
          have htLe : ∀ a b : ℕ, a ≤ b →
              (a : ℝ) * ((Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo : ℝ) ≤
              (b : ℝ) * (-(Real.log (pEff.noiseRate : ℝ) / Real.log 2)) := by
            intro a b hab
            have hrNn : 0 ≤ -(Real.log (pEff.noiseRate : ℝ) / Real.log 2) := by
              have h1 := Real.log_neg htau0R htau1R
              have h2 := div_neg_of_neg_of_pos h1 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
              linarith
            by_cases hsign : (0 : ℝ) ≤ ((Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo : ℝ)
            · exact mul_le_mul (by exact_mod_cast hab) (by simpa using htC.1) hsign (Nat.cast_nonneg b)
            · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) (le_of_not_ge hsign))
                (mul_nonneg (Nat.cast_nonneg b) hrNn)
          unfold isdCheckBernoulliPRange at hcert
          suffices ∀ (d : ℕ) (lo hi : ℕ), hi - lo = d → hi ≤ kEff →
              isdCheckBernoulliPRange.go kEff
                (Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo
                (Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo
                (pEff.modulus.log2NonzeroInterval prec).lo targetBits quantum prec lo hi = true →
              ∀ w : ℕ, lo ≤ w → w ≤ hi → (targetBits : ℝ) ≤ isdLog2CostReal p w ell quantum by
            exact this (kEff - 0) 0 kEff rfl le_rfl hcert pw (Nat.zero_le _) hpwK
          intro d
          induction d using Nat.strongRecOn with
          | ind d ih =>
            intro lo hi hd hhiK hgo w hlo hhi
            rw [isdCheckBernoulliPRange.go] at hgo
            dsimp only at hgo
            by_cases hgt : lo > hi
            · omega
            · rw [ite_eq_right hgt] at hgo
              by_cases hle : targetBits ≤ isdBernoulliBlockLower kEff
                  (Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo
                  (Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo
                  (pEff.modulus.log2NonzeroInterval prec).lo quantum prec lo hi
              · have hleR : (targetBits : ℝ) ≤
                    (isdBernoulliBlockLower kEff
                      (Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo
                      (Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo
                      (pEff.modulus.log2NonzeroInterval prec).lo quantum prec lo hi : ℝ) := by exact_mod_cast hle
                refine le_trans hleR ?_
                unfold isdBernoulliBlockLower isdLog2CostReal
                dsimp only
                have hnb : (lo > hi || hi > kEff) = false := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega
                have hcR : ¬ ((pEff.noiseRate : ℝ) ≤ 0 ∨ 1 ≤ (pEff.noiseRate : ℝ) ∨ w > kEff) := by
                  push Not; exact ⟨htau0R, htau1R, by omega⟩
                rw [ite_eq_right (by simp [hnb]),
                    ite_eq_right (by omega : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2)),
                    ite_eq_left hm0, ite_eq_right hcR]
                have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
                have hbinHi : Real.log (Nat.choose kEff w : ℝ) / Real.log 2 ≤
                    ((if hi ≤ kEff / 2 then (log2BinomInterval kEff hi prec).hi
                      else if lo ≥ kEff / 2 then (log2BinomInterval kEff lo prec).hi
                      else (log2BinomInterval kEff (kEff / 2) prec).hi : ℚ) : ℝ) := by
                  split_ifs with h1 h2
                  · exact le_trans (log2_choose_mono_k_half hhi h1) (log2BinomInterval_contains hhiK prec).2
                  · exact le_trans (log2_choose_anti_k_half h2 hlo (by omega))
                      (log2BinomInterval_contains (by omega : lo ≤ kEff) prec).2
                  · have hchPos : (0 : ℝ) < (Nat.choose kEff w : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
                    exact le_trans (div_le_div_of_nonneg_right
                      (Real.log_le_log hchPos (by exact_mod_cast choose_le_choose_half kEff w)) hlog2Pos.le)
                      (log2BinomInterval_contains (Nat.div_le_self kEff 2) prec).2
                have hbinLo : (min (log2BinomInterval kEff lo prec).lo (log2BinomInterval kEff hi prec).lo : ℝ) ≤
                    Real.log (Nat.choose kEff w : ℝ) / Real.log 2 := by
                  by_cases hhalf : w ≤ kEff / 2
                  · exact le_trans (by exact_mod_cast min_le_left _ _)
                      (le_trans (log2BinomInterval_contains (by omega : lo ≤ kEff) prec).1
                        (log2_choose_mono_k_half hlo hhalf))
                  · exact le_trans (by exact_mod_cast min_le_right _ _)
                      (le_trans (log2BinomInterval_contains hhiK prec).1
                        (log2_choose_anti_k_half (by omega) hhi hhiK))
                have hqm : ((lo : ℝ) / 2) * ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ) ≤
                    ((w : ℝ) / 2) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
                  mul_le_mul (by have hle' : (lo : ℝ) ≤ (w : ℝ) := (by exact_mod_cast hlo); linarith)
                    hlog2Qm1.1 hQm1LoNn (by positivity)
                have ht1 := h1mtLe (kEff - hi) (kEff - w) (by omega)
                have ht2 := htLe lo w hlo
                have hcls :
                    max (0 : ℝ) (max
                      ((min (log2BinomInterval kEff lo prec).lo (log2BinomInterval kEff hi prec).lo : ℝ) / 2 +
                        ((lo : ℝ) / 2) * ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ))
                      (((kEff - hi : ℕ) : ℝ) * ((Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo : ℝ) +
                        (lo : ℝ) * ((Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo : ℝ) -
                        ((if hi ≤ kEff / 2 then (log2BinomInterval kEff hi prec).hi
                          else if lo ≥ kEff / 2 then (log2BinomInterval kEff lo prec).hi
                          else (log2BinomInterval kEff (kEff / 2) prec).hi : ℚ) : ℝ) / 2 +
                        ((lo : ℝ) / 2) * ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ))) ≤
                    max (0 : ℝ) (max
                      ((Real.log (Nat.choose kEff w : ℝ) / Real.log 2) / 2 +
                        ((w : ℝ) / 2) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))
                      (((kEff - w : ℕ) : ℝ) * (-(Real.log (1 - (pEff.noiseRate : ℝ)) / Real.log 2)) +
                        (w : ℝ) * (-(Real.log (pEff.noiseRate : ℝ) / Real.log 2)) -
                        (Real.log (Nat.choose kEff w : ℝ) / Real.log 2) / 2 +
                        ((w : ℝ) / 2) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2))) :=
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
                  · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl hhiK hgo.2 w (by omega) hhi
      · have hm0B : (p.effectiveCertParams.m == 0) = false := beq_false_of_ne hm0
        rw [ite_eq_right (by simp [hm0B])] at hcert
        rw [ite_eq_right hm0] at hvalid
        rcases hvalid with ⟨hpwT, hpwKEll, hellValid⟩
        by_cases hmn : pEff.m ≤ pEff.n
        · rw [ite_eq_left hmn] at hcert; cases hcert
        · rw [ite_eq_right hmn] at hcert
          set effT := pEff.expectedWeight
          by_cases htBad : (effT == 0 || effT > pEff.m) = true
          · rw [ite_eq_left htBad] at hcert; cases hcert
          · rw [ite_eq_right htBad] at hcert
            push Not at hmn
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at htBad
            have htPos : 0 < effT := by omega
            have hNtC := log2BinomInterval_contains htBad.2 prec
            have hQC := log2ModulusInterval_contains pEff.modulus hqGe2 prec
            have hSC := multiSolLog2IntervalEff_contains pEff effT hqGe2 prec
            suffices ∀ (rem cur : ℕ), effT + 1 - cur = rem →
                cur ≤ pw → pw ≤ effT →
                certifyISDUnbounded.sweepP targetBits quantum prec pEff kEff
                  (pEff.modulus.log2NonzeroInterval prec).lo effT
                  (log2BinomInterval pEff.m effT prec).lo
                  (pEff.modulus.log2ModulusInterval prec)
                  (multiSolLog2IntervalEff pEff effT prec).hi
                  (pEff.m - kEff) (kEff / 2)
                  (fun w =>
                    let cls := (log2BinomInterval kEff w prec).lo / 2 +
                      ((w : ℚ) / 2) * (pEff.modulus.log2NonzeroInterval prec).lo -
                      (multiSolLog2IntervalEff pEff effT prec).hi
                    if quantum then max 0 cls / 2 else max 0 cls) cur = true →
                (targetBits : ℝ) ≤ isdLog2CostReal p pw ell quantum by
              exact this (effT + 1) 0 rfl (Nat.zero_le _) hpwT hcert
            intro rem
            induction rem with
            | zero => intro cur hrem hle hpw; omega
            | succ k ih =>
              intro cur hrem hcurPw hpwLe hsw
              rw [certifyISDUnbounded.sweepP] at hsw
              dsimp only at hsw
              by_cases hgt : cur > effT
              · omega
              · rw [ite_eq_right hgt] at hsw
                by_cases htail : (effT ≤ kEff / 2 &&
                    decide (targetBits ≤
                      (if quantum then
                        max 0 ((log2BinomInterval kEff cur prec).lo / 2 +
                          ((cur : ℚ) / 2) * (pEff.modulus.log2NonzeroInterval prec).lo -
                          (multiSolLog2IntervalEff pEff effT prec).hi) / 2
                      else
                        max 0 ((log2BinomInterval kEff cur prec).lo / 2 +
                          ((cur : ℚ) / 2) * (pEff.modulus.log2NonzeroInterval prec).lo -
                          (multiSolLog2IntervalEff pEff effT prec).hi)))) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
                  rcases htail with ⟨htHalf, htbFloor⟩
                  have hleR : (targetBits : ℝ) ≤
                      ((if quantum then
                          max 0 ((log2BinomInterval kEff cur prec).lo / 2 +
                            ((cur : ℚ) / 2) * (pEff.modulus.log2NonzeroInterval prec).lo -
                            (multiSolLog2IntervalEff pEff effT prec).hi) / 2
                        else
                          max 0 ((log2BinomInterval kEff cur prec).lo / 2 +
                            ((cur : ℚ) / 2) * (pEff.modulus.log2NonzeroInterval prec).lo -
                            (multiSolLog2IntervalEff pEff effT prec).hi) : ℚ) : ℝ) := by
                    exact_mod_cast htbFloor
                  refine le_trans hleR ?_
                  unfold isdLog2CostReal
                  dsimp only
                  rw [ite_eq_right (by omega : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2)),
                      ite_eq_right hm0,
                      ite_eq_right (by omega : ¬ (pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m ∨
                        pw > effT ∨ pw > kEff + ell ∨ ell + (effT - pw) > pEff.m - kEff))]
                  have hbinCur : ((log2BinomInterval kEff cur prec).lo : ℝ) ≤
                      Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 :=
                    le_trans (log2BinomInterval_contains (by omega : cur ≤ kEff) prec).1
                      (le_trans (log2_choose_mono_k_half hcurPw (le_trans hpwLe htHalf))
                        (log2_choose_mono_n (by omega) (by omega)))
                  have hqm : ((cur : ℝ) / 2) * ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ) ≤
                      ((pw : ℝ) / 2) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
                    mul_le_mul (by have hle' : (cur : ℝ) ≤ (pw : ℝ) := (by exact_mod_cast hcurPw); linarith)
                      hlog2Qm1.1 hQm1LoNn (by positivity)
                  have hf3 : ((log2BinomInterval kEff cur prec).lo : ℝ) / 2 +
                      ((cur : ℝ) / 2) * ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ) -
                      ((multiSolLog2IntervalEff pEff effT prec).hi : ℝ) ≤
                      (Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2) / 2 +
                      ((pw : ℝ) / 2) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
                      multiSolLog2RealEff pEff effT := by linarith [hSC.2]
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
                  set ellStart := cur - kEff
                  set ellOk := if effT - cur > pEff.m - kEff || ellStart > pEff.m - kEff - (effT - cur) then true
                    else isdCheckEllRange pEff.m kEff effT cur
                      (log2BinomInterval pEff.m effT prec).lo
                      (pEff.modulus.log2ModulusInterval prec).lo
                      (pEff.modulus.log2ModulusInterval prec).hi
                      (pEff.modulus.log2NonzeroInterval prec).lo
                      (multiSolLog2IntervalEff pEff effT prec).hi
                      targetBits quantum prec ellStart (pEff.m - kEff - (effT - cur))
                  by_cases hfail : (!ellOk) = true
                  · rw [ite_eq_left hfail] at hsw; cases hsw
                  · rw [ite_eq_right hfail] at hsw
                    by_cases hcurEq : cur = pw
                    · subst hcurEq
                      have hnotSkip : (effT - cur > pEff.m - kEff || ellStart > pEff.m - kEff - (effT - cur)) = false := by
                        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
                        dsimp only [ellStart]; omega
                      have hEllOk : isdCheckEllRange pEff.m kEff effT cur
                          (log2BinomInterval pEff.m effT prec).lo
                          (pEff.modulus.log2ModulusInterval prec).lo
                          (pEff.modulus.log2ModulusInterval prec).hi
                          (pEff.modulus.log2NonzeroInterval prec).lo
                          (multiSolLog2IntervalEff pEff effT prec).hi
                          targetBits quantum prec ellStart (pEff.m - kEff - (effT - cur)) = true := by
                        have he : ellOk = true := by cases h : ellOk <;> simp [h] at hfail ⊢
                        dsimp only [ellOk] at he
                        rw [ite_eq_right (by simp [hnotSkip])] at he
                        exact he
                      exact isdCheckEllRange_sound hkPos hmn hqGe2 htPos htBad.2 hpwT
                        (by dsimp only [ellStart, pEff, kEff] at *; omega)
                        (by dsimp only [pEff, kEff, effT] at *; omega)
                        hNtC.1 hQC.2 hlog2Qm1.1 hSC.2 hEllOk ell
                        (by dsimp only [ellStart, pEff, kEff] at *; omega)
                        (by dsimp only [pEff, kEff, effT] at *; omega)
                    · exact ih (cur + 1) (by omega) (by omega) hpwLe hsw

/-- Exact real-valued **representation-safe universal ISD** `log₂` lower bound (`isdRepSafeLog2CostReal`):
replaces the 2-list `√W` assumption with the unconditional `max(1, W / q^ℓ)` / `1 / P_hit(p, ℓ)`
floor, lower-bounding arbitrary representation ISD (Stern, Dumer, MMT, BJMM, Both–May, and
arbitrary depth-`d` merge trees!). Adjusted by `1/2` when `quantum = true`. -/
def isdRepSafeLog2CostReal (p : LPNParams) (pw ell : ℕ) (quantum : Bool) : ℝ :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  let log2Q := Real.log (q : ℝ) / Real.log 2
  let log2Qm1 := Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2
  let cls : ℝ :=
    if kEff = 0 ∨ q < 2 then 0
    else if pEff.m = 0 then
      let tau : ℝ := (pEff.noiseRate : ℝ)
      if tau ≤ 0 ∨ 1 ≤ tau ∨ pw > kEff then 0
      else
        let logBin := Real.log (Nat.choose kEff pw : ℝ) / Real.log 2
        let f1 := ((kEff - pw : ℕ) : ℝ) * (-(Real.log (1 - tau) / Real.log 2)) +
          (pw : ℝ) * (-(Real.log tau / Real.log 2)) - logBin
        max 0 f1
    else
      let effT := pEff.expectedWeight
      let rEff := pEff.m - kEff
      let tp := effT - pw
      if pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m ∨ pw > effT ∨
          pw > kEff + ell ∨ ell + tp > rEff then 0
      else
        let logBinNt := Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2
        let logBinWin := Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2
        let logBinRem := Real.log (Nat.choose (rEff - ell) tp : ℝ) / Real.log 2
        let logS := multiSolLog2RealEff pEff effT
        let f1 := logBinNt - logBinWin - logBinRem - logS
        let f2 := logBinNt - logBinRem + (pw : ℝ) * log2Qm1 - (ell : ℝ) * log2Q - logS
        let f3 := logBinWin + (pw : ℝ) * log2Qm1 - (ell : ℝ) * log2Q - logS
        max 0 (max f1 (max f2 f3))
  if quantum then cls / 2 else cls

private lemma isdRepSafeFiniteBlockLower_sound {p : LPNParams} {pw ellLo ellHi ell : ℕ}
    {logBinNtLo log2QHi log2Qm1Lo logSHi : ℚ} {quantum : Bool} {prec : ℕ}
    (hkPos : 0 < p.effectiveCertParams.regularElimDim)
    (hmn : p.effectiveCertParams.n < p.effectiveCertParams.m)
    (hq : 2 ≤ p.effectiveCertParams.modulus.modulusSize)
    (htPos : 0 < p.effectiveCertParams.expectedWeight)
    (htLeM : p.effectiveCertParams.expectedWeight ≤ p.effectiveCertParams.m)
    (hpw : pw ≤ p.effectiveCertParams.expectedWeight)
    (hpwLo : pw ≤ p.effectiveCertParams.regularElimDim + ellLo)
    (hellLo : ellLo ≤ ell) (hellHi : ell ≤ ellHi)
    (hellValid : ellHi + (p.effectiveCertParams.expectedWeight - pw) ≤
      p.effectiveCertParams.m - p.effectiveCertParams.regularElimDim)
    (hNt : (logBinNtLo : ℝ) ≤
      Real.log (Nat.choose p.effectiveCertParams.m p.effectiveCertParams.expectedWeight : ℝ) / Real.log 2)
    (hQHi : Real.log (p.effectiveCertParams.modulus.modulusSize : ℝ) / Real.log 2 ≤ (log2QHi : ℝ))
    (hQm1Lo : (log2Qm1Lo : ℝ) ≤
      Real.log ((p.effectiveCertParams.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
    (hSHi : multiSolLog2RealEff p.effectiveCertParams p.effectiveCertParams.expectedWeight ≤ (logSHi : ℝ)) :
    (isdRepSafeFiniteBlockLower p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
      p.effectiveCertParams.expectedWeight pw ellLo ellHi
      logBinNtLo log2QHi log2Qm1Lo logSHi quantum prec : ℝ) ≤
      isdRepSafeLog2CostReal p pw ell quantum := by
  set pEff := p.effectiveCertParams
  set kEff := pEff.regularElimDim
  set effT := pEff.expectedWeight
  unfold isdRepSafeFiniteBlockLower isdRepSafeLog2CostReal
  dsimp only
  have hm0 : pEff.m ≠ 0 := by omega
  have hnotBadB : (ellLo > ellHi || pw > kEff + ellLo || ellHi + (effT - pw) > pEff.m - kEff) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega
  rw [ite_eq_right (by simp [hnotBadB]), ite_eq_right (by omega : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2)),
      ite_eq_right hm0,
      ite_eq_right (by omega : ¬ (pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m ∨ pw > effT ∨
        pw > kEff + ell ∨ ell + (effT - pw) > pEff.m - kEff))]
  have hwinHi : Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 ≤
      ((log2BinomInterval (kEff + ellHi) pw prec).hi : ℝ) :=
    le_trans (log2_choose_mono_n (by omega) (by omega))
      (log2BinomInterval_contains (by omega : pw ≤ kEff + ellHi) prec).2
  have hwinLo : ((log2BinomInterval (kEff + ellLo) pw prec).lo : ℝ) ≤
      Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 :=
    le_trans (log2BinomInterval_contains hpwLo prec).1
      (log2_choose_mono_n (by omega) hpwLo)
  have hremHi : Real.log (Nat.choose (pEff.m - kEff - ell) (effT - pw) : ℝ) / Real.log 2 ≤
      ((log2BinomInterval (pEff.m - kEff - ellLo) (effT - pw) prec).hi : ℝ) :=
    le_trans (log2_choose_mono_n (by omega) (by omega))
      (log2BinomInterval_contains (by omega : effT - pw ≤ pEff.m - kEff - ellLo) prec).2
  have hqPos : (0 : ℝ) ≤ Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ pEff.modulus.modulusSize by omega)))
      (Real.log_pos (by norm_num)).le
  have hellMul : (ell : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) ≤
      (ellHi : ℝ) * (log2QHi : ℝ) :=
    mul_le_mul (by exact_mod_cast hellHi) hQHi hqPos (Nat.cast_nonneg ellHi)
  have hpwQm1 : (pw : ℝ) * (log2Qm1Lo : ℝ) ≤
      (pw : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
    mul_le_mul_of_nonneg_left hQm1Lo (Nat.cast_nonneg pw)
  have hf1 : (logBinNtLo : ℝ) - ((log2BinomInterval (kEff + ellHi) pw prec).hi : ℝ) -
      ((log2BinomInterval (pEff.m - kEff - ellLo) (effT - pw) prec).hi : ℝ) - (logSHi : ℝ) ≤
      Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2 -
      Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 -
      Real.log (Nat.choose (pEff.m - kEff - ell) (effT - pw) : ℝ) / Real.log 2 -
      multiSolLog2RealEff pEff effT := by linarith
  have hf2 : (logBinNtLo : ℝ) -
      ((log2BinomInterval (pEff.m - kEff - ellLo) (effT - pw) prec).hi : ℝ) +
      (pw : ℝ) * (log2Qm1Lo : ℝ) - (ellHi : ℝ) * (log2QHi : ℝ) - (logSHi : ℝ) ≤
      Real.log (Nat.choose pEff.m effT : ℝ) / Real.log 2 -
      Real.log (Nat.choose (pEff.m - kEff - ell) (effT - pw) : ℝ) / Real.log 2 +
      (pw : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
      (ell : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) -
      multiSolLog2RealEff pEff effT := by linarith
  have hf3 : ((log2BinomInterval (kEff + ellLo) pw prec).lo : ℝ) +
      (pw : ℝ) * (log2Qm1Lo : ℝ) - (ellHi : ℝ) * (log2QHi : ℝ) - (logSHi : ℝ) ≤
      Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 +
      (pw : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
      (ell : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) -
      multiSolLog2RealEff pEff effT := by linarith
  have hmax : max (0 : ℝ) (max _ (max _ _)) ≤ max (0 : ℝ) (max _ (max _ _)) :=
    max_le_max le_rfl (max_le_max hf1 (max_le_max hf2 hf3))
  cases quantum
  · simpa using hmax
  · simpa using div_le_div_of_nonneg_right hmax (by norm_num : (0 : ℝ) ≤ 2)

private lemma isdRepSafeCheckEllRange_sound {p : LPNParams} {pw ellLo ellHi : ℕ}
    {logBinNtLo log2QHi log2Qm1Lo logSHi targetBits : ℚ} {quantum : Bool} {prec : ℕ}
    (hkPos : 0 < p.effectiveCertParams.regularElimDim)
    (hmn : p.effectiveCertParams.n < p.effectiveCertParams.m)
    (hq : 2 ≤ p.effectiveCertParams.modulus.modulusSize)
    (htPos : 0 < p.effectiveCertParams.expectedWeight)
    (htLeM : p.effectiveCertParams.expectedWeight ≤ p.effectiveCertParams.m)
    (hpw : pw ≤ p.effectiveCertParams.expectedWeight)
    (hpwLo : pw ≤ p.effectiveCertParams.regularElimDim + ellLo)
    (hellValid : ellHi + (p.effectiveCertParams.expectedWeight - pw) ≤
      p.effectiveCertParams.m - p.effectiveCertParams.regularElimDim)
    (hNt : (logBinNtLo : ℝ) ≤
      Real.log (Nat.choose p.effectiveCertParams.m p.effectiveCertParams.expectedWeight : ℝ) / Real.log 2)
    (hQHi : Real.log (p.effectiveCertParams.modulus.modulusSize : ℝ) / Real.log 2 ≤ (log2QHi : ℝ))
    (hQm1Lo : (log2Qm1Lo : ℝ) ≤
      Real.log ((p.effectiveCertParams.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)
    (hSHi : multiSolLog2RealEff p.effectiveCertParams p.effectiveCertParams.expectedWeight ≤ (logSHi : ℝ))
    (hok : isdRepSafeCheckEllRange p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
      p.effectiveCertParams.expectedWeight pw logBinNtLo log2QHi
      log2Qm1Lo logSHi targetBits quantum prec ellLo ellHi = true) :
    ∀ ell : ℕ, ellLo ≤ ell → ell ≤ ellHi → (targetBits : ℝ) ≤ isdRepSafeLog2CostReal p pw ell quantum := by
  unfold isdRepSafeCheckEllRange at hok
  suffices ∀ (d : ℕ) (lo hi : ℕ), hi - lo = d →
      pw ≤ p.effectiveCertParams.regularElimDim + lo →
      hi + (p.effectiveCertParams.expectedWeight - pw) ≤
        p.effectiveCertParams.m - p.effectiveCertParams.regularElimDim →
      isdRepSafeCheckEllRange.go p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
        p.effectiveCertParams.expectedWeight pw logBinNtLo log2QHi
        log2Qm1Lo logSHi targetBits quantum prec lo hi = true →
      ∀ ell : ℕ, lo ≤ ell → ell ≤ hi → (targetBits : ℝ) ≤ isdRepSafeLog2CostReal p pw ell quantum by
    exact this (ellHi - ellLo) ellLo ellHi rfl hpwLo hellValid hok
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro lo hi hd hpwLo' hhiV hgo ell hlo hhi
    rw [isdRepSafeCheckEllRange.go] at hgo
    dsimp only at hgo
    by_cases hgt : lo > hi
    · omega
    · rw [ite_eq_right hgt] at hgo
      by_cases hle : targetBits ≤ isdRepSafeFiniteBlockLower p.effectiveCertParams.m
          p.effectiveCertParams.regularElimDim p.effectiveCertParams.expectedWeight pw lo hi
          logBinNtLo log2QHi log2Qm1Lo logSHi quantum prec
      · have hleR : (targetBits : ℝ) ≤
            (isdRepSafeFiniteBlockLower p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
              p.effectiveCertParams.expectedWeight pw lo hi
              logBinNtLo log2QHi log2Qm1Lo logSHi quantum prec : ℝ) := by exact_mod_cast hle
        exact le_trans hleR
          (isdRepSafeFiniteBlockLower_sound hkPos hmn hq htPos htLeM hpw hpwLo' hlo hhi hhiV hNt hQHi hQm1Lo hSHi)
      · rw [ite_eq_right hle] at hgo
        by_cases heq : lo = hi
        · rw [ite_eq_left heq] at hgo; cases hgo
        · rw [ite_eq_right heq] at hgo
          simp only [Bool.and_eq_true] at hgo
          set mid := (lo + hi) / 2
          by_cases hleft : ell ≤ mid
          · exact ih (mid - lo) (by omega) lo mid rfl hpwLo' (by omega) hgo.1 ell hlo hleft
          · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hhiV hgo.2 ell (by omega) hhi

/-- **Representation-Safe Universal ISD Soundness Theorem (`certifyISDRepSafeUnbounded_sound`)**:
Whenever `certifyISDRepSafeUnbounded p targetBits ellMax quantum prec = true`, on
`pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim`:
- For unlimited `pEff.m = 0`: `∀ pw ell : ℕ, pw ≤ kEff → targetBits ≤ isdRepSafeLog2CostReal p pw ell quantum`.
- For finite `pEff.m > 0`: `∀ pw ell : ℕ, pw ≤ effT ∧ pw ≤ kEff + ell ∧ ell ≤ ellMax ∧ ell + (effT - pw) ≤ pEff.m - kEff → targetBits ≤ isdRepSafeLog2CostReal p pw ell quantum`.
Lower-bounds Stern, Dumer, MMT, BJMM, Both–May, and arbitrary representation ISD without assuming `√W`! -/
theorem certifyISDRepSafeUnbounded_sound {p : LPNParams} {targetBits : ℚ}
    {ellMax : ℕ} {quantum : Bool} {prec : ℕ}
    (hcert : certifyISDRepSafeUnbounded p targetBits ellMax quantum prec = true) :
    let pEff := p.effectiveCertParams
    let kEff := pEff.regularElimDim
    ∀ pw ell : ℕ,
      (if pEff.m = 0 then pw ≤ kEff
       else pw ≤ pEff.expectedWeight ∧ pw ≤ kEff + ell ∧
         ell ≤ ellMax ∧ ell + (pEff.expectedWeight - pw) ≤ pEff.m - kEff) →
      (targetBits : ℝ) ≤ isdRepSafeLog2CostReal p pw ell quantum := by
  intro pEff kEff pw ell hvalid
  unfold certifyISDRepSafeUnbounded at hcert
  dsimp only at hcert
  change (if (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true then false else _) = true at hcert
  by_cases hbad : (kEff == 0 || pEff.modulus.modulusSize < 2 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    by_cases htb0 : targetBits ≤ 0
    · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
      refine le_trans htbR ?_
      unfold isdRepSafeLog2CostReal
      dsimp only
      cases quantum
      · simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> first | exact le_rfl | exact le_max_left 0 _
      · simp only [↓reduceIte]
        apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)
        split_ifs <;> first | exact le_rfl | exact le_max_left 0 _
    · rw [ite_eq_right htb0] at hcert
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hbad
      rcases hbad with ⟨⟨hkNe, hqGe2⟩, hprecGe⟩
      have hkPos : 0 < kEff := by omega
      have hlog2Qm1 := log2NonzeroInterval_contains pEff.modulus hqGe2 prec
      have hQm1LoNn : (0 : ℝ) ≤ ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ) :=
        log2NonzeroInterval_lo_nonneg pEff.modulus hqGe2 prec
      by_cases hm0 : pEff.m = 0
      · have hm0B : (p.effectiveCertParams.m == 0) = true := beq_iff_eq.mpr hm0
        rw [ite_eq_left hm0B] at hcert
        rw [ite_eq_left hm0] at hvalid
        have hpwK : pw ≤ kEff := hvalid
        by_cases htau : (pEff.noiseRate ≤ 0 || pEff.noiseRate ≥ 1) = true
        · rw [ite_eq_left htau] at hcert; cases hcert
        · rw [ite_eq_right htau] at hcert
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at htau
          have htau0R : (0 : ℝ) < (pEff.noiseRate : ℝ) := by exact_mod_cast htau.1
          have htau1R : (pEff.noiseRate : ℝ) < 1 := by exact_mod_cast htau.2
          have h1mtQ : 0 < 1 - pEff.noiseRate := by linarith
          have h1mtC := ((Interval.point_contains (1 - pEff.noiseRate)).log2 h1mtQ prec).neg
          have htC := ((Interval.point_contains pEff.noiseRate).log2 htau.1 prec).neg
          have h1mtLe : ∀ a b : ℕ, a ≤ b →
              (a : ℝ) * ((Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo : ℝ) ≤
              (b : ℝ) * (-(Real.log (1 - (pEff.noiseRate : ℝ)) / Real.log 2)) := by
            intro a b hab
            have hrNn : 0 ≤ -(Real.log (1 - (pEff.noiseRate : ℝ)) / Real.log 2) := by
              have h1 := Real.log_neg (by linarith : 0 < 1 - (pEff.noiseRate : ℝ)) (by linarith)
              have h2 := div_neg_of_neg_of_pos h1 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
              linarith
            by_cases hsign : (0 : ℝ) ≤ ((Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo : ℝ)
            · exact mul_le_mul (by exact_mod_cast hab) (by simpa using h1mtC.1) hsign (Nat.cast_nonneg b)
            · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) (le_of_not_ge hsign))
                (mul_nonneg (Nat.cast_nonneg b) hrNn)
          have htLe : ∀ a b : ℕ, a ≤ b →
              (a : ℝ) * ((Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo : ℝ) ≤
              (b : ℝ) * (-(Real.log (pEff.noiseRate : ℝ) / Real.log 2)) := by
            intro a b hab
            have hrNn : 0 ≤ -(Real.log (pEff.noiseRate : ℝ) / Real.log 2) := by
              have h1 := Real.log_neg htau0R htau1R
              have h2 := div_neg_of_neg_of_pos h1 (Real.log_pos (by norm_num : (1 : ℝ) < 2))
              linarith
            by_cases hsign : (0 : ℝ) ≤ ((Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo : ℝ)
            · exact mul_le_mul (by exact_mod_cast hab) (by simpa using htC.1) hsign (Nat.cast_nonneg b)
            · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg a) (le_of_not_ge hsign))
                (mul_nonneg (Nat.cast_nonneg b) hrNn)
          unfold isdRepSafeCheckBernoulliPRange at hcert
          suffices ∀ (d : ℕ) (lo hi : ℕ), hi - lo = d → hi ≤ kEff →
              isdRepSafeCheckBernoulliPRange.go kEff
                (Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo
                (Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo
                targetBits quantum prec lo hi = true →
              ∀ w : ℕ, lo ≤ w → w ≤ hi → (targetBits : ℝ) ≤ isdRepSafeLog2CostReal p w ell quantum by
            exact this (kEff - 0) 0 kEff rfl le_rfl hcert pw (Nat.zero_le _) hpwK
          intro d
          induction d using Nat.strongRecOn with
          | ind d ih =>
            intro lo hi hd hhiK hgo w hlo hhi
            rw [isdRepSafeCheckBernoulliPRange.go] at hgo
            dsimp only at hgo
            by_cases hgt : lo > hi
            · omega
            · rw [ite_eq_right hgt] at hgo
              by_cases hle : targetBits ≤ isdRepSafeBernoulliBlockLower kEff
                  (Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo
                  (Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo
                  quantum prec lo hi
              · have hleR : (targetBits : ℝ) ≤
                    (isdRepSafeBernoulliBlockLower kEff
                      (Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo
                      (Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo
                      quantum prec lo hi : ℝ) := by exact_mod_cast hle
                refine le_trans hleR ?_
                unfold isdRepSafeBernoulliBlockLower isdRepSafeLog2CostReal
                dsimp only
                have hnb : (lo > hi || hi > kEff) = false := by
                  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]; omega
                have hcR : ¬ ((pEff.noiseRate : ℝ) ≤ 0 ∨ 1 ≤ (pEff.noiseRate : ℝ) ∨ w > kEff) := by
                  push Not; exact ⟨htau0R, htau1R, by omega⟩
                rw [ite_eq_right (by simp [hnb]),
                    ite_eq_right (by omega : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2)),
                    ite_eq_left hm0, ite_eq_right hcR]
                have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
                have hbinHi : Real.log (Nat.choose kEff w : ℝ) / Real.log 2 ≤
                    ((if hi ≤ kEff / 2 then (log2BinomInterval kEff hi prec).hi
                      else if lo ≥ kEff / 2 then (log2BinomInterval kEff lo prec).hi
                      else (log2BinomInterval kEff (kEff / 2) prec).hi : ℚ) : ℝ) := by
                  split_ifs with h1 h2
                  · exact le_trans (log2_choose_mono_k_half hhi h1) (log2BinomInterval_contains hhiK prec).2
                  · exact le_trans (log2_choose_anti_k_half h2 hlo (by omega))
                      (log2BinomInterval_contains (by omega : lo ≤ kEff) prec).2
                  · have hchPos : (0 : ℝ) < (Nat.choose kEff w : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
                    exact le_trans (div_le_div_of_nonneg_right
                      (Real.log_le_log hchPos (by exact_mod_cast choose_le_choose_half kEff w)) hlog2Pos.le)
                      (log2BinomInterval_contains (Nat.div_le_self kEff 2) prec).2
                have ht1 := h1mtLe (kEff - hi) (kEff - w) (by omega)
                have ht2 := htLe lo w hlo
                have hcls :
                    max (0 : ℝ)
                      (((kEff - hi : ℕ) : ℝ) * ((Interval.neg (Interval.log2 (Interval.point (1 - pEff.noiseRate)) prec)).lo : ℝ) +
                        (lo : ℝ) * ((Interval.neg (Interval.log2 (Interval.point pEff.noiseRate) prec)).lo : ℝ) -
                        ((if hi ≤ kEff / 2 then (log2BinomInterval kEff hi prec).hi
                          else if lo ≥ kEff / 2 then (log2BinomInterval kEff lo prec).hi
                          else (log2BinomInterval kEff (kEff / 2) prec).hi : ℚ) : ℝ)) ≤
                    max (0 : ℝ)
                      (((kEff - w : ℕ) : ℝ) * (-(Real.log (1 - (pEff.noiseRate : ℝ)) / Real.log 2)) +
                        (w : ℝ) * (-(Real.log (pEff.noiseRate : ℝ) / Real.log 2)) -
                        Real.log (Nat.choose kEff w : ℝ) / Real.log 2) :=
                  max_le_max le_rfl (by linarith)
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
                  · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl hhiK hgo.2 w (by omega) hhi
      · have hm0B : (p.effectiveCertParams.m == 0) = false := beq_false_of_ne hm0
        rw [ite_eq_right (by simp [hm0B])] at hcert
        rw [ite_eq_right hm0] at hvalid
        rcases hvalid with ⟨hpwT, hpwKEll, hellLeMax, hellValid⟩
        by_cases hmn : pEff.m ≤ pEff.n
        · rw [ite_eq_left hmn] at hcert; cases hcert
        · rw [ite_eq_right hmn] at hcert
          set effT := pEff.expectedWeight
          by_cases htBad : (effT == 0 || effT > pEff.m) = true
          · rw [ite_eq_left htBad] at hcert; cases hcert
          · rw [ite_eq_right htBad] at hcert
            push Not at hmn
            simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at htBad
            have htPos : 0 < effT := by omega
            have hNtC := log2BinomInterval_contains htBad.2 prec
            have hQC := log2ModulusInterval_contains pEff.modulus hqGe2 prec
            have hSC := multiSolLog2IntervalEff_contains pEff effT hqGe2 prec
            suffices ∀ (rem cur : ℕ), effT + 1 - cur = rem →
                cur ≤ pw → pw ≤ effT →
                certifyISDRepSafeUnbounded.sweepP targetBits ellMax quantum prec pEff kEff effT
                  (log2BinomInterval pEff.m effT prec).lo
                  (pEff.modulus.log2ModulusInterval prec).hi
                  (pEff.modulus.log2NonzeroInterval prec).lo
                  (multiSolLog2IntervalEff pEff effT prec).hi
                  (pEff.m - kEff) (kEff / 2)
                  (fun w =>
                    let cls := (log2BinomInterval kEff w prec).lo +
                      (w : ℚ) * (pEff.modulus.log2NonzeroInterval prec).lo -
                      (ellMax : ℚ) * (pEff.modulus.log2ModulusInterval prec).hi -
                      (multiSolLog2IntervalEff pEff effT prec).hi
                    if quantum then max 0 cls / 2 else max 0 cls) cur = true →
                (targetBits : ℝ) ≤ isdRepSafeLog2CostReal p pw ell quantum by
              exact this (effT + 1) 0 rfl (Nat.zero_le _) hpwT hcert
            intro rem
            induction rem with
            | zero => intro cur hrem hle hpw; omega
            | succ k ih =>
              intro cur hrem hcurPw hpwLe hsw
              rw [certifyISDRepSafeUnbounded.sweepP] at hsw
              dsimp only at hsw
              by_cases hgt : cur > effT
              · omega
              · rw [ite_eq_right hgt] at hsw
                by_cases htail : (effT ≤ kEff / 2 &&
                    decide (targetBits ≤
                      (if quantum then
                        max 0 ((log2BinomInterval kEff cur prec).lo +
                          (cur : ℚ) * (pEff.modulus.log2NonzeroInterval prec).lo -
                          (ellMax : ℚ) * (pEff.modulus.log2ModulusInterval prec).hi -
                          (multiSolLog2IntervalEff pEff effT prec).hi) / 2
                      else
                        max 0 ((log2BinomInterval kEff cur prec).lo +
                          (cur : ℚ) * (pEff.modulus.log2NonzeroInterval prec).lo -
                          (ellMax : ℚ) * (pEff.modulus.log2ModulusInterval prec).hi -
                          (multiSolLog2IntervalEff pEff effT prec).hi)))) = true
                · simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
                  rcases htail with ⟨htHalf, htbFloor⟩
                  have hleR : (targetBits : ℝ) ≤
                      ((if quantum then
                          max 0 ((log2BinomInterval kEff cur prec).lo +
                            (cur : ℚ) * (pEff.modulus.log2NonzeroInterval prec).lo -
                            (ellMax : ℚ) * (pEff.modulus.log2ModulusInterval prec).hi -
                            (multiSolLog2IntervalEff pEff effT prec).hi) / 2
                        else
                          max 0 ((log2BinomInterval kEff cur prec).lo +
                            (cur : ℚ) * (pEff.modulus.log2NonzeroInterval prec).lo -
                            (ellMax : ℚ) * (pEff.modulus.log2ModulusInterval prec).hi -
                            (multiSolLog2IntervalEff pEff effT prec).hi) : ℚ) : ℝ) := by
                    exact_mod_cast htbFloor
                  refine le_trans hleR ?_
                  unfold isdRepSafeLog2CostReal
                  dsimp only
                  rw [ite_eq_right (by omega : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2)),
                      ite_eq_right hm0,
                      ite_eq_right (by omega : ¬ (pEff.m ≤ pEff.n ∨ effT = 0 ∨ effT > pEff.m ∨
                        pw > effT ∨ pw > kEff + ell ∨ ell + (effT - pw) > pEff.m - kEff))]
                  have hbinCur : ((log2BinomInterval kEff cur prec).lo : ℝ) ≤
                      Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 :=
                    le_trans (log2BinomInterval_contains (by omega : cur ≤ kEff) prec).1
                      (le_trans (log2_choose_mono_k_half hcurPw (le_trans hpwLe htHalf))
                        (log2_choose_mono_n (by omega) (by omega)))
                  have hqm : (cur : ℝ) * ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ) ≤
                      (pw : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) :=
                    mul_le_mul (by exact_mod_cast hcurPw) hlog2Qm1.1 hQm1LoNn (Nat.cast_nonneg pw)
                  have hqPos : (0 : ℝ) ≤ Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2 :=
                    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ pEff.modulus.modulusSize by omega)))
                      (Real.log_pos (by norm_num)).le
                  have hellMul : (ell : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) ≤
                      (ellMax : ℝ) * ((pEff.modulus.log2ModulusInterval prec).hi : ℝ) :=
                    mul_le_mul (by exact_mod_cast hellLeMax) hQC.2 hqPos (Nat.cast_nonneg ellMax)
                  have hf3 : ((log2BinomInterval kEff cur prec).lo : ℝ) +
                      (cur : ℝ) * ((pEff.modulus.log2NonzeroInterval prec).lo : ℝ) -
                      (ellMax : ℝ) * ((pEff.modulus.log2ModulusInterval prec).hi : ℝ) -
                      ((multiSolLog2IntervalEff pEff effT prec).hi : ℝ) ≤
                      Real.log (Nat.choose (kEff + ell) pw : ℝ) / Real.log 2 +
                      (pw : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) -
                      (ell : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) -
                      multiSolLog2RealEff pEff effT := by linarith [hSC.2]
                  cases quantum
                  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_max, Rat.cast_zero,
                      Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
                    exact max_le_max le_rfl (le_trans hf3 (le_trans (le_max_right _ _) (le_max_right _ _)))
                  · simp only [↓reduceIte, Rat.cast_div, Rat.cast_max, Rat.cast_zero,
                      Rat.cast_sub, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
                    exact div_le_div_of_nonneg_right
                      (max_le_max le_rfl (le_trans hf3 (le_trans (le_max_right _ _) (le_max_right _ _))))
                      (by norm_num : (0 : ℝ) ≤ 2)
                · rw [ite_eq_right htail] at hsw
                  set ellStart := cur - kEff
                  set ellEnd := min ellMax (pEff.m - kEff - (effT - cur))
                  set ellOk := if effT - cur > pEff.m - kEff || ellStart > ellEnd then true
                    else isdRepSafeCheckEllRange pEff.m kEff effT cur
                      (log2BinomInterval pEff.m effT prec).lo
                      (pEff.modulus.log2ModulusInterval prec).hi
                      (pEff.modulus.log2NonzeroInterval prec).lo
                      (multiSolLog2IntervalEff pEff effT prec).hi
                      targetBits quantum prec ellStart ellEnd
                  by_cases hfail : (!ellOk) = true
                  · rw [ite_eq_left hfail] at hsw; cases hsw
                  · rw [ite_eq_right hfail] at hsw
                    by_cases hcurEq : cur = pw
                    · subst hcurEq
                      have hnotSkip : (effT - cur > pEff.m - kEff || ellStart > ellEnd) = false := by
                        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, not_lt]
                        dsimp only [ellStart, ellEnd]; omega
                      have hEllOk : isdRepSafeCheckEllRange pEff.m kEff effT cur
                          (log2BinomInterval pEff.m effT prec).lo
                          (pEff.modulus.log2ModulusInterval prec).hi
                          (pEff.modulus.log2NonzeroInterval prec).lo
                          (multiSolLog2IntervalEff pEff effT prec).hi
                          targetBits quantum prec ellStart ellEnd = true := by
                        have he : ellOk = true := by cases h : ellOk <;> simp [h] at hfail ⊢
                        dsimp only [ellOk] at he
                        rw [ite_eq_right (by simp [hnotSkip])] at he
                        exact he
                      exact isdRepSafeCheckEllRange_sound hkPos hmn hqGe2 htPos htBad.2 hpwT
                        (by dsimp only [ellStart, pEff, kEff] at *; omega)
                        (by dsimp only [ellEnd, pEff, kEff, effT] at *; omega)
                        hNtC.1 hQC.2 hlog2Qm1.1 hSC.2 hEllOk ell
                        (by dsimp only [ellStart, pEff, kEff] at *; omega)
                        (by dsimp only [ellEnd, pEff, kEff, effT] at *; omega)
                    · exact ih (cur + 1) (by omega) (by omega) hpwLe hsw

/-! #### 3D. Unbounded Plain/LF1/LF2 LPN-BKW & Covering-Code BKW Soundness -/

/-- Exact real-valued plain/LF1/LF2 LPN-BKW `log₂` cost for `a ≥ 0` reduction steps and block width
`b ≥ 1`, canonically evaluated on `pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim`:
`c_Q · log₂(|R_eff|^b + |δ|^{-2^{a+1}})` (halved for quantum Grover/BHT).
For Bogos–Vaudenay (`BV16`) covering-code BKW compressing the final block, see
`bkwCoveringLog2CostReal` below! -/
def bkwLog2CostReal (p : LPNParams) (a b : ℕ) (quantum : Bool) : ℝ :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q : ℝ := (pEff.modulus.modulusSize : ℝ)
  let delta : ℝ := (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ)
  if kEff = 0 ∨ q < 2 ∨ delta ≤ 0 ∨ 1 ≤ delta then 0
  else
    let cls := Real.log (q ^ b + delta ^ (-(2 ^ (a + 1) : ℤ))) / Real.log 2
    if quantum then cls / 2 else cls

private lemma bkwFindACut_sound {negLog2DeltaLo targetBits : ℚ} {quantum : Bool} {maxA aCut : ℕ}
    (hfind : bkwFindACut negLog2DeltaLo targetBits quantum maxA = some aCut) :
    targetBits ≤
      (if quantum then ((2 ^ (aCut + 1) : ℕ) : ℚ) * negLog2DeltaLo / 2
       else ((2 ^ (aCut + 1) : ℕ) : ℚ) * negLog2DeltaLo) := by
  unfold bkwFindACut at hfind
  suffices ∀ (d a pow2 : ℕ), maxA + 1 - a = d → pow2 = 2 ^ (a + 1) →
      bkwFindACut.go negLog2DeltaLo targetBits quantum maxA a pow2 = some aCut →
      targetBits ≤
        (if quantum then ((2 ^ (aCut + 1) : ℕ) : ℚ) * negLog2DeltaLo / 2
         else ((2 ^ (aCut + 1) : ℕ) : ℚ) * negLog2DeltaLo) by
    exact this (maxA + 1) 0 2 (by omega) (by norm_num) hfind
  intro d
  induction d with
  | zero =>
    intro a pow2 hd _ hgo
    rw [bkwFindACut.go, ite_eq_left (by omega)] at hgo
    cases hgo
  | succ k ih =>
    intro a pow2 hd hpow hgo
    rw [bkwFindACut.go] at hgo
    dsimp only at hgo
    by_cases hgt : a > maxA
    · omega
    · rw [ite_eq_right hgt] at hgo
      by_cases hle : targetBits ≤ (if quantum then (pow2 : ℚ) * negLog2DeltaLo / 2 else (pow2 : ℚ) * negLog2DeltaLo)
      · rw [ite_eq_left hle] at hgo
        cases hgo
        rw [hpow] at hle
        exact hle
      · rw [ite_eq_right hle] at hgo
        exact ih (a + 1) (2 * pow2) (by omega)
          (by rw [hpow, pow_succ]; ring) hgo

/-- **Globally Unbounded Plain/LF1/LF2 LPN-BKW Soundness Theorem (`certifyLPNBKWUnbounded_sound`)**:
Whenever `certifyLPNBKWUnbounded p targetBits quantum prec = true`, on `pEff := p.effectiveCertParams`
with `kEff := pEff.regularElimDim`, for **EVERY** BKW step count `a ≥ 0` (including `a = 0` direct
FWHT!) and **EVERY** block width `b ≥ 1` covering `kEff` coordinates (`kEff ≤ (a + 1) * b`),
`targetBits ≤ bkwLog2CostReal p a b quantum`! -/
theorem certifyLPNBKWUnbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyLPNBKWUnbounded p targetBits quantum prec = true) :
    ∀ a b : ℕ, 1 ≤ b → p.effectiveCertParams.regularElimDim ≤ (a + 1) * b →
      (targetBits : ℝ) ≤ bkwLog2CostReal p a b quantum := by
  intro a b _hb hcov
  set pEff := p.effectiveCertParams
  set kEff := pEff.regularElimDim
  unfold certifyLPNBKWUnbounded at hcert
  dsimp only at hcert
  change (if (kEff == 0 || pEff.modulus.modulusSize < 2 || pEff.noiseRate ≤ 0 || prec < 10) = true then false else _) = true at hcert
  by_cases hbad : (kEff == 0 || pEff.modulus.modulusSize < 2 || pEff.noiseRate ≤ 0 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    by_cases htb0 : targetBits ≤ 0
    · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
      refine le_trans htbR ?_
      unfold bkwLog2CostReal
      dsimp only
      by_cases h1 : kEff = 0 ∨ (pEff.modulus.modulusSize : ℝ) < 2 ∨
          (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ≤ 0 ∨
          1 ≤ (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ)
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        push Not at h1
        have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
        have hge1 : (1 : ℝ) ≤ (pEff.modulus.modulusSize : ℝ) ^ b +
            (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ^ (-(2 ^ (a + 1) : ℤ)) := by
          have h1' : (1 : ℝ) ≤ (pEff.modulus.modulusSize : ℝ) ^ b := one_le_pow₀ (by linarith)
          have h2' : 0 ≤ (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ^ (-(2 ^ (a + 1) : ℤ)) :=
            zpow_nonneg h1.2.2.1.le _
          linarith
        have hnn : 0 ≤ Real.log ((pEff.modulus.modulusSize : ℝ) ^ b +
            (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) / Real.log 2 :=
          div_nonneg (Real.log_nonneg hge1) hlog2.le
        cases quantum
        · simpa using hnn
        · simpa using div_nonneg hnn (by norm_num : (0 : ℝ) ≤ 2)
    · rw [ite_eq_right htb0] at hcert
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
      rcases hbad with ⟨⟨⟨hkNe, hqGe2⟩, htauPos⟩, hprecGe⟩
      set delta := lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate
      by_cases hdelBad : (delta ≤ 0 || delta ≥ 1) = true
      · rw [ite_eq_left hdelBad] at hcert; cases hcert
      · rw [ite_eq_right hdelBad] at hcert
        by_cases hlogBad : ((pEff.modulus.log2ModulusInterval prec).lo ≤ 0 ||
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
            have haCutBound := bkwFindACut_sound hfind
            have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
            have hqPos : (0 : ℝ) < (pEff.modulus.modulusSize : ℝ) := by
              exact_mod_cast (show 0 < pEff.modulus.modulusSize by omega)
            have hdel0R : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hdel0
            have hdel1R : (delta : ℝ) < 1 := by exact_mod_cast hdel1
            have hlog2QC := log2ModulusInterval_contains pEff.modulus hqGe2 prec
            have hnegDelC := ((Interval.point_contains delta).log2 hdel0 prec).neg
            have hcore :
                max ((b : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2))
                  (((2 ^ (a + 1) : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2))) ≤
                Real.log ((pEff.modulus.modulusSize : ℝ) ^ b + (delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) / Real.log 2 := by
              have hqbPos : 0 < (pEff.modulus.modulusSize : ℝ) ^ b := pow_pos hqPos b
              have hdelPowPos : 0 < (delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ)) := zpow_pos hdel0R _
              apply max_le
              · have h1 : Real.log ((pEff.modulus.modulusSize : ℝ) ^ b) ≤
                    Real.log ((pEff.modulus.modulusSize : ℝ) ^ b + (delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) :=
                  Real.log_le_log hqbPos (by linarith)
                rw [Real.log_pow] at h1
                have h2 := div_le_div_of_nonneg_right h1 hlog2Pos.le
                simpa [mul_div_assoc] using h2
              · have h1 : Real.log ((delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) ≤
                    Real.log ((pEff.modulus.modulusSize : ℝ) ^ b + (delta : ℝ) ^ (-(2 ^ (a + 1) : ℤ))) :=
                  Real.log_le_log hdelPowPos (by linarith)
                rw [Real.log_zpow, Int.cast_neg] at h1
                have h2 := div_le_div_of_nonneg_right h1 hlog2Pos.le
                have hEq : ((2 ^ (a + 1) : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2)) =
                    -((2 ^ (a + 1) : ℤ) : ℝ) * Real.log (delta : ℝ) / Real.log 2 := by
                  push_cast; ring
                linarith
            unfold bkwLog2CostReal
            dsimp only
            have hnotB : ¬ (kEff = 0 ∨ (pEff.modulus.modulusSize : ℝ) < 2 ∨ (delta : ℝ) ≤ 0 ∨ 1 ≤ (delta : ℝ)) := by
              push Not; exact ⟨hkNe, by exact_mod_cast hqGe2, hdel0R, hdel1R⟩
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
              have hbMinLe : (kEff + a) / (a + 1) ≤ b := by
                rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
                have : (a + 1) * b + a = b * (a + 1) + a := by ring
                omega
              suffices hsmall : ∀ (d cur pow2 : ℕ), aCut - cur = d →
                  cur ≤ a → a < aCut → pow2 = 2 ^ (cur + 1) →
                  certifyLPNBKWUnbounded.checkSmallA targetBits quantum kEff
                    (pEff.modulus.log2ModulusInterval prec).lo
                    (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
                    aCut cur pow2 = true →
                  targetBits ≤
                    (if quantum then
                      max ((((kEff + a) / (a + 1) : ℕ) : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo)
                        (((2 ^ (a + 1) : ℕ) : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo) / 2
                    else
                      max ((((kEff + a) / (a + 1) : ℕ) : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo)
                        (((2 ^ (a + 1) : ℕ) : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo)) by
                have hqB := hsmall aCut 0 2 (by omega) (Nat.zero_le _) haGe (by norm_num) hcert
                have h1 : ((((kEff + a) / (a + 1) : ℕ) : ℝ)) * ((pEff.modulus.log2ModulusInterval prec).lo : ℝ) ≤
                    (b : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) :=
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
                      max ((((kEff + a) / (a + 1) : ℕ) : ℝ) * ((pEff.modulus.log2ModulusInterval prec).lo : ℝ))
                        (((2 ^ (a + 1) : ℕ) : ℝ) * ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ)) := by
                    exact_mod_cast hqB
                  exact le_trans hqBR hcomb
                · simp only [↓reduceIte] at hqB ⊢
                  have hqBR : (targetBits : ℝ) ≤
                      max ((((kEff + a) / (a + 1) : ℕ) : ℝ) * ((pEff.modulus.log2ModulusInterval prec).lo : ℝ))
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
                        max ((((kEff + cur) / (cur + 1) : ℕ) : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo)
                          ((pow2 : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo) / 2
                      else
                        max ((((kEff + cur) / (cur + 1) : ℕ) : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo)
                          ((pow2 : ℚ) * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo))
                  · rw [ite_eq_left hle] at hchk
                    by_cases heq : cur = a
                    · subst heq; rw [hpow] at hle; exact hle
                    · exact ih (cur + 1) (2 * pow2) (by omega) (by omega) haCut
                        (by rw [hpow, pow_succ]; ring) hchk
                  · rw [ite_eq_right hle] at hchk; cases hchk

/-- Exact `q`-ary covering-code compression factor `log₂ q - H₂(ρ) - ρ · log₂(q - 1)` on
`[0, 1 - 1/q]`, extended by `log₂ q` for `ρ ≤ 0` and `0` for `ρ ≥ 1 - 1/q`
(specializes to `1 - H₂(ρ)` over `𝔽₂` for `ρ ∈ [0, 1/2]`). -/
def qAryCompression (q : ℕ) (ρ : ℝ) : ℝ :=
  if q < 2 then 0
  else if ρ ≤ 0 then Real.log (q : ℝ) / Real.log 2
  else if 1 - 1 / (q : ℝ) ≤ ρ then 0
  else max 0 (Real.log (q : ℝ) / Real.log 2 - binaryEntropyReal ρ -
    ρ * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2))

private lemma qAryCompression_nonneg (q : ℕ) (ρ : ℝ) : 0 ≤ qAryCompression q ρ := by
  unfold qAryCompression
  split_ifs with hq _ _
  · exact le_rfl
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega)))
      (Real.log_pos (by norm_num)).le
  · exact le_rfl
  · exact le_max_left 0 _

private lemma qAryCompression_antitone {q : ℕ} (hq : 2 ≤ q) {ρ₁ ρ₂ : ℝ}
    (h0 : 0 ≤ ρ₁) (h12 : ρ₁ ≤ ρ₂) :
    qAryCompression q ρ₂ ≤ qAryCompression q ρ₁ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1R : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hqm1Pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set c : ℝ := 1 - 1 / (q : ℝ)
  have hc0 : 0 < c := by dsimp only [c]; rw [sub_pos, div_lt_one hqPos]; linarith
  have hc1 : c < 1 := by dsimp only [c]; linarith [one_div_pos.mpr hqPos]
  let g : ℝ → ℝ := fun x =>
    Real.log (q : ℝ) / Real.log 2 +
      (x * Real.log x + (1 - x) * Real.log (1 - x)) / Real.log 2 -
      x * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2)
  have hg0 : g 0 = Real.log (q : ℝ) / Real.log 2 := by simp [g]
  have hgc : g c = 0 := by
    dsimp only [g]
    have h1mc : 1 - c = 1 / (q : ℝ) := by dsimp only [c]; ring
    have hcFrac : c = ((q : ℝ) - 1) / (q : ℝ) := by
      dsimp only [c]; field_simp [hqPos.ne']
    rw [h1mc, hqm1R]
    have hlogC : Real.log c = Real.log ((q : ℝ) - 1) - Real.log (q : ℝ) := by
      rw [hcFrac, Real.log_div hqm1Pos.ne' hqPos.ne']
    have hlog1mc : Real.log (1 / (q : ℝ)) = -Real.log (q : ℝ) := by
      rw [one_div, Real.log_inv]
    rw [hlogC, hlog1mc]
    field_simp [hlog2.ne', hqPos.ne']
    dsimp only [c]
    field_simp [hqPos.ne']
    ring
  have hgEq : ∀ x : ℝ, 0 < x → x < 1 →
      g x = Real.log (q : ℝ) / Real.log 2 - binaryEntropyReal x -
        x * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2) := by
    intro x hx0 hx1
    have hcond : ¬ (x ≤ 0 ∨ 1 ≤ x) := by push Not; exact ⟨hx0, hx1⟩
    dsimp only [g]
    rw [binaryEntropyReal, ite_eq_right hcond]
    ring
  have hantiG : AntitoneOn g (Set.Icc 0 c) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 c)
    · -- Continuous on `[0, c]`
      have h1 : Continuous (fun x : ℝ => x * Real.log x) := Real.continuous_mul_log
      have h2 : Continuous (fun x : ℝ => (1 - x) * Real.log (1 - x)) :=
        Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
      have h3 : Continuous g := by
        dsimp only [g]
        exact (continuous_const.add ((h1.add h2).div_const _)).sub
          (continuous_id.mul continuous_const)
      exact h3.continuousOn
    · -- Differentiable on `(0, c)`
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : x ≠ 0 := hx.1.ne'
      have h1mx : 1 - x ≠ 0 := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
        convert (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0) using 1
        field_simp [hx0]
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
          ring
        have hlogSub : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x :=
          hsub.log h1mx
        convert hsub.mul hlogSub using 1
        field_simp [h1mx]; ring
      have hd3 : HasDerivAt (fun t : ℝ => t * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2))
          (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2) x := by
        convert (hasDerivAt_id' x).mul_const (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2) using 1
        ring
      have hdG : HasDerivAt g
          (((Real.log x + 1) + -(Real.log (1 - x) + 1)) / Real.log 2 -
            Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2) x := by
        have hA : HasDerivAt (fun t : ℝ => (t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2)
            (((Real.log x + 1) + -(Real.log (1 - x) + 1)) / Real.log 2) x :=
          (hd1.add hd2).div_const (Real.log 2)
        have hB : HasDerivAt (fun t : ℝ => Real.log (q : ℝ) / Real.log 2 +
            (t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2)
            (0 + ((Real.log x + 1) + -(Real.log (1 - x) + 1)) / Real.log 2) x :=
          (hasDerivAt_const x (Real.log (q : ℝ) / Real.log 2)).add hA
        convert hB.sub hd3 using 1
        ring
      exact hdG.differentiableAt.differentiableWithinAt
    · -- Nonpositive derivative on `(0, c)`
      intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 < x := hx.1
      have h1mx : 0 < 1 - x := by linarith [hx.2]
      have hd1 : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log x + 1) x := by
        convert (hasDerivAt_id' x).mul (Real.hasDerivAt_log hx0.ne') using 1
        field_simp [hx0.ne']
      have hd2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - x) + 1)) x := by
        have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
          convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id' x) using 1
          ring
        have hlogSub : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((-1) / (1 - x)) x :=
          hsub.log h1mx.ne'
        convert hsub.mul hlogSub using 1
        field_simp [h1mx.ne']; ring
      have hd3 : HasDerivAt (fun t : ℝ => t * (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2))
          (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2) x := by
        convert (hasDerivAt_id' x).mul_const (Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2) using 1
        ring
      have hdG : HasDerivAt g
          (((Real.log x + 1) + -(Real.log (1 - x) + 1)) / Real.log 2 -
            Real.log ((q - 1 : ℕ) : ℝ) / Real.log 2) x := by
        have hA : HasDerivAt (fun t : ℝ => (t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2)
            (((Real.log x + 1) + -(Real.log (1 - x) + 1)) / Real.log 2) x :=
          (hd1.add hd2).div_const (Real.log 2)
        have hB : HasDerivAt (fun t : ℝ => Real.log (q : ℝ) / Real.log 2 +
            (t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2)
            (0 + ((Real.log x + 1) + -(Real.log (1 - x) + 1)) / Real.log 2) x :=
          (hasDerivAt_const x (Real.log (q : ℝ) / Real.log 2)).add hA
        convert hB.sub hd3 using 1
        ring
      rw [hdG.deriv, hqm1R]
      have hxc : x * (q : ℝ) < (q : ℝ) - 1 := by
        have hxlt : x < 1 - 1 / (q : ℝ) := hx.2
        have hmul := mul_lt_mul_of_pos_right hxlt hqPos
        have hsimp : (1 - 1 / (q : ℝ)) * (q : ℝ) = (q : ℝ) - 1 := by field_simp [hqPos.ne']
        linarith
      have hxLeProd : x ≤ ((q : ℝ) - 1) * (1 - x) := by nlinarith
      have hlogLe : Real.log x ≤ Real.log (((q : ℝ) - 1) * (1 - x)) := Real.log_le_log hx0 hxLeProd
      rw [Real.log_mul hqm1Pos.ne' h1mx.ne'] at hlogLe
      have hnumLe : Real.log x - Real.log (1 - x) - Real.log ((q : ℝ) - 1) ≤ 0 := by linarith
      have heq : ((Real.log x + 1) + -(Real.log (1 - x) + 1)) / Real.log 2 -
          Real.log ((q : ℝ) - 1) / Real.log 2 =
          (Real.log x - Real.log (1 - x) - Real.log ((q : ℝ) - 1)) / Real.log 2 := by ring
      rw [heq]
      exact div_nonpos_of_nonpos_of_nonneg hnumLe hlog2.le
  have hqCompEq : ∀ x : ℝ, 0 ≤ x → x ≤ c → qAryCompression q x = g x := by
    intro x hx0 hxc
    unfold qAryCompression
    rw [ite_eq_right (by omega : ¬ q < 2)]
    by_cases hxEq0 : x = 0
    · subst hxEq0; simp [hg0]
    · have hxPos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hxEq0)
      rw [ite_eq_right (not_le.mpr hxPos)]
      by_cases hxEqC : x = c
      · subst hxEqC; rw [ite_eq_left le_rfl, hgc]
      · have hxLtC : x < c := lt_of_le_of_ne hxc hxEqC
        rw [ite_eq_right (not_le.mpr hxLtC), ← hgEq x hxPos (lt_trans hxLtC hc1)]
        have hnn : 0 ≤ g x := by
          rw [← hgc]
          exact hantiG ⟨hx0, hxc⟩ ⟨hc0.le, le_rfl⟩ hxc
        exact max_eq_right hnn
  by_cases h2c : ρ₂ ≤ c
  · rw [hqCompEq ρ₁ h0 (le_trans h12 h2c), hqCompEq ρ₂ (le_trans h0 h12) h2c]
    exact hantiG ⟨h0, le_trans h12 h2c⟩ ⟨le_trans h0 h12, h2c⟩ h12
  · push Not at h2c
    have h2Zero : qAryCompression q ρ₂ = 0 := by
      unfold qAryCompression
      rw [ite_eq_right (by omega : ¬ q < 2), ite_eq_right (by linarith : ¬ ρ₂ ≤ 0),
          ite_eq_left h2c.le]
    rw [h2Zero]
    exact qAryCompression_nonneg q ρ₁

private lemma qAryCompressionLower_sound (mod : LPNModulus) (hq : 2 ≤ mod.modulusSize)
    (rho : ℚ) (hrho0 : 0 ≤ rho) (prec : ℕ) :
    (qAryCompressionLower mod rho prec : ℝ) ≤ qAryCompression mod.modulusSize (rho : ℝ) := by
  unfold qAryCompressionLower qAryCompression
  dsimp only
  have hnotLt : ¬ mod.modulusSize < 2 := by omega
  rw [ite_eq_right hnotLt, ite_eq_right hnotLt]
  have hlog2Q := log2ModulusInterval_contains mod hq prec
  have hlog2Qm1 := log2NonzeroInterval_contains mod hq prec
  by_cases hr0 : rho ≤ 0
  · have hr0R : (rho : ℝ) ≤ 0 := by exact_mod_cast hr0
    rw [ite_eq_left hr0, ite_eq_left hr0R]
    exact hlog2Q.1
  · push Not at hr0
    have hr0R : (0 : ℝ) < (rho : ℝ) := by exact_mod_cast hr0
    rw [ite_eq_right (not_le.mpr hr0), ite_eq_right (not_le.mpr hr0R)]
    set rhoMaxQ : ℚ := ((mod.modulusSize - 1 : ℕ) : ℚ) / (mod.modulusSize : ℚ)
    have hrhoMaxEq : (rhoMaxQ : ℝ) = 1 - 1 / (mod.modulusSize : ℝ) := by
      dsimp only [rhoMaxQ]
      have hqPos : (0 : ℝ) < (mod.modulusSize : ℝ) := by exact_mod_cast (show 0 < mod.modulusSize by omega)
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, Nat.cast_sub (by omega : 1 ≤ mod.modulusSize),
          Nat.cast_one]
      field_simp [hqPos.ne']
    by_cases hrMax : rho ≥ rhoMaxQ
    · have hrMaxR : 1 - 1 / (mod.modulusSize : ℝ) ≤ (rho : ℝ) := by
        rw [← hrhoMaxEq]; exact_mod_cast hrMax
      rw [ite_eq_left hrMax, ite_eq_left hrMaxR, Rat.cast_zero]
    · push Not at hrMax
      have hrMaxR : ¬ 1 - 1 / (mod.modulusSize : ℝ) ≤ (rho : ℝ) := by
        rw [← hrhoMaxEq]; push Not; exact_mod_cast hrMax
      rw [ite_eq_right (not_le.mpr hrMax), ite_eq_right hrMaxR]
      simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul]
      apply max_le_max le_rfl
      have hH := binaryEntropyInterval_contains rho prec
      have hmul : (rho : ℝ) * (Real.log ((mod.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) ≤
          (rho : ℝ) * ((mod.log2NonzeroInterval prec).hi : ℝ) :=
        mul_le_mul_of_nonneg_left hlog2Qm1.2 (by exact_mod_cast hrho0)
      linarith [hlog2Q.1, hH.2, hmul]

/-- Exact real-valued Bogos–Vaudenay (`BV16`) **Covering-Code BKW** `log₂` cost across ALL
reduction steps `a ≥ 0`, block widths `b ≥ 0`, and real covering-code distortion radii `ρ ≥ 0`,
canonically evaluated on `pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim`:
- Reduction table cost (when `a ≥ 1`): `b · log₂ |R_eff|`
- Compressed final FWHT block (`rem = kEff - a * b`): `rem · qAryCompression |R_eff| ρ`
  (`= rem · (1 - H₂(ρ))` over `𝔽₂`!)
- Covering-code sample complexity (normal form): `(2^{a+1} + 2 ρ · rem) · (-log₂ δ)`.
Adjusted by `1/2` when `quantum = true`. -/
def bkwCoveringLog2CostReal (p : LPNParams) (a b : ℕ) (ρ : ℝ) (quantum : Bool) : ℝ :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q := pEff.modulus.modulusSize
  let delta : ℝ := (lpnBiasRat q pEff.noiseRate : ℝ)
  if kEff = 0 ∨ q < 2 ∨ delta ≤ 0 ∨ 1 ≤ delta ∨ ρ < 0 then 0
  else
    let log2Q := Real.log (q : ℝ) / Real.log 2
    let negLog2Delta := -(Real.log delta / Real.log 2)
    let rem : ℕ := kEff - a * b
    let cTable : ℝ := if a = 0 then 0 else (b : ℝ) * log2Q
    let cFwht : ℝ := (rem : ℝ) * qAryCompression q ρ
    let cSamps : ℝ := (((2 ^ (a + 1) : ℕ) : ℝ) + 2 * ρ * (rem : ℝ)) * negLog2Delta
    let cls := max cTable (max cFwht cSamps)
    if quantum then cls / 2 else cls

private lemma bkwCoveringCheckRho_sound {mod : LPNModulus} {rem pow2 prec fuel : ℕ}
    {negLog2DeltaLo effTarget rhoLo rhoHi : ℚ} {negLog2Delta : ℝ}
    (hq : 2 ≤ mod.modulusSize)
    (hDel : (negLog2DeltaLo : ℝ) ≤ negLog2Delta) (hDelNn : 0 ≤ (negLog2DeltaLo : ℝ))
    (hrhoLo0 : 0 ≤ rhoLo) (hrhoLe : rhoLo ≤ rhoHi)
    (hok : bkwCoveringCheckRho mod rem pow2 negLog2DeltaLo effTarget prec rhoLo rhoHi fuel = true) :
    ∀ ρ : ℝ, (rhoLo : ℝ) ≤ ρ → ρ ≤ (rhoHi : ℝ) →
      (effTarget : ℝ) ≤ max ((rem : ℝ) * qAryCompression mod.modulusSize ρ)
        (((pow2 : ℝ) + 2 * ρ * (rem : ℝ)) * negLog2Delta) := by
  unfold bkwCoveringCheckRho at hok
  induction fuel generalizing rhoLo rhoHi with
  | zero =>
    intro ρ hlo hhi
    rw [bkwCoveringCheckRho.go] at hok
    have hleQ : effTarget ≤ max ((rem : ℚ) * qAryCompressionLower mod rhoHi prec)
        (((pow2 : ℚ) + 2 * rhoLo * (rem : ℚ)) * negLog2DeltaLo) := of_decide_eq_true hok
    have hleR : (effTarget : ℝ) ≤
        max ((rem : ℝ) * (qAryCompressionLower mod rhoHi prec : ℝ))
          (((pow2 : ℝ) + 2 * (rhoLo : ℝ) * (rem : ℝ)) * (negLog2DeltaLo : ℝ)) := by
      exact_mod_cast hleQ
    refine le_trans hleR (max_le_max ?_ ?_)
    · exact mul_le_mul_of_nonneg_left
        (le_trans (qAryCompressionLower_sound mod hq rhoHi (le_trans hrhoLo0 hrhoLe) prec)
          (qAryCompression_antitone hq (le_trans (by exact_mod_cast hrhoLo0) hlo) hhi))
        (Nat.cast_nonneg rem)
    · have hcoef : (pow2 : ℝ) + 2 * (rhoLo : ℝ) * (rem : ℝ) ≤ (pow2 : ℝ) + 2 * ρ * (rem : ℝ) := by
        have hmul : 2 * (rhoLo : ℝ) * (rem : ℝ) ≤ 2 * ρ * (rem : ℝ) := by nlinarith
        linarith
      have hcoefNn : 0 ≤ (pow2 : ℝ) + 2 * ρ * (rem : ℝ) := by
        have hρ0 : 0 ≤ ρ := le_trans (by exact_mod_cast hrhoLo0) hlo
        positivity
      exact mul_le_mul hcoef hDel hDelNn hcoefNn
  | succ f ih =>
    intro ρ hlo hhi
    rw [bkwCoveringCheckRho.go] at hok
    dsimp only at hok
    by_cases hle : effTarget ≤ max ((rem : ℚ) * qAryCompressionLower mod rhoHi prec)
        (((pow2 : ℚ) + 2 * rhoLo * (rem : ℚ)) * negLog2DeltaLo)
    · have hleR : (effTarget : ℝ) ≤
          max ((rem : ℝ) * (qAryCompressionLower mod rhoHi prec : ℝ))
            (((pow2 : ℝ) + 2 * (rhoLo : ℝ) * (rem : ℝ)) * (negLog2DeltaLo : ℝ)) := by
        exact_mod_cast hle
      refine le_trans hleR (max_le_max ?_ ?_)
      · exact mul_le_mul_of_nonneg_left
          (le_trans (qAryCompressionLower_sound mod hq rhoHi (le_trans hrhoLo0 hrhoLe) prec)
            (qAryCompression_antitone hq (le_trans (by exact_mod_cast hrhoLo0) hlo) hhi))
          (Nat.cast_nonneg rem)
      · have hcoef : (pow2 : ℝ) + 2 * (rhoLo : ℝ) * (rem : ℝ) ≤ (pow2 : ℝ) + 2 * ρ * (rem : ℝ) := by
          have hmul : 2 * (rhoLo : ℝ) * (rem : ℝ) ≤ 2 * ρ * (rem : ℝ) := by nlinarith
          linarith
        have hcoefNn : 0 ≤ (pow2 : ℝ) + 2 * ρ * (rem : ℝ) := by
          have hρ0 : 0 ≤ ρ := le_trans (by exact_mod_cast hrhoLo0) hlo
          positivity
        exact mul_le_mul hcoef hDel hDelNn hcoefNn
    · rw [ite_eq_right hle] at hok
      simp only [Bool.and_eq_true] at hok
      set mid : ℚ := (rhoLo + rhoHi) / 2
      by_cases hleft : ρ ≤ (mid : ℝ)
      · exact ih hrhoLo0 (by dsimp only [mid]; linarith) hok.1 ρ hlo hleft
      · push Not at hleft
        exact ih (by dsimp only [mid]; linarith) (by dsimp only [mid]; linarith) hok.2 ρ hleft.le hhi

/-- **Globally Unbounded Covering-Code BKW Soundness Theorem (`certifyLPNCoveringBKWUnbounded_sound`)**:
Whenever `certifyLPNCoveringBKWUnbounded p targetBits quantum prec = true`, on
`pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim`, for **EVERY** BKW step count
`a : ℕ`, **EVERY** block width `b : ℕ`, and **EVERY** real covering-code distortion radius `ρ ≥ 0`,
`targetBits ≤ bkwCoveringLog2CostReal p a b ρ quantum`! -/
theorem certifyLPNCoveringBKWUnbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyLPNCoveringBKWUnbounded p targetBits quantum prec = true) :
    ∀ (a b : ℕ) (ρ : ℝ), 0 ≤ ρ →
      (targetBits : ℝ) ≤ bkwCoveringLog2CostReal p a b ρ quantum := by
  intro a b ρ hρ0
  set pEff := p.effectiveCertParams
  set kEff := pEff.regularElimDim
  unfold certifyLPNCoveringBKWUnbounded at hcert
  dsimp only at hcert
  change (if (kEff == 0 || pEff.modulus.modulusSize < 2 || pEff.noiseRate ≤ 0 || prec < 10) = true then false else _) = true at hcert
  by_cases hbad : (kEff == 0 || pEff.modulus.modulusSize < 2 || pEff.noiseRate ≤ 0 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    by_cases htb0 : targetBits ≤ 0
    · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
      refine le_trans htbR ?_
      unfold bkwCoveringLog2CostReal
      dsimp only
      by_cases h1 : kEff = 0 ∨ pEff.modulus.modulusSize < 2 ∨
          (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ≤ 0 ∨
          1 ≤ (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ∨ ρ < 0
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        have hfwhtNn : 0 ≤ ((kEff - a * b : ℕ) : ℝ) * qAryCompression pEff.modulus.modulusSize ρ :=
          mul_nonneg (Nat.cast_nonneg _) (qAryCompression_nonneg _ _)
        have hclsNn : 0 ≤ max (if a = 0 then (0 : ℝ) else (b : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2))
            (max (((kEff - a * b : ℕ) : ℝ) * qAryCompression pEff.modulus.modulusSize ρ)
              ((((2 ^ (a + 1) : ℕ) : ℝ) + 2 * ρ * ((kEff - a * b : ℕ) : ℝ)) *
                (-(Real.log (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) / Real.log 2)))) :=
          le_max_of_le_right (le_max_of_le_left hfwhtNn)
        cases quantum
        · simpa using hclsNn
        · simpa using div_nonneg hclsNn (by norm_num : (0 : ℝ) ≤ 2)
    · rw [ite_eq_right htb0] at hcert
      push Not at htb0
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
      rcases hbad with ⟨⟨⟨hkNe, hqGe2⟩, htauPos⟩, hprecGe⟩
      set delta := lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate
      by_cases hdelBad : (delta ≤ 0 || delta ≥ 1) = true
      · rw [ite_eq_left hdelBad] at hcert; cases hcert
      · rw [ite_eq_right hdelBad] at hcert
        by_cases hlogBad : ((pEff.modulus.log2ModulusInterval prec).lo ≤ 0 ||
            (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo ≤ 0) = true
        · rw [ite_eq_left hlogBad] at hcert; cases hcert
        · rw [ite_eq_right hlogBad] at hcert
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdelBad hlogBad
          rcases hdelBad with ⟨hdel0, hdel1⟩
          rcases hlogBad with ⟨hlog2QLoPos, hnegDelPos⟩
          set effTarget : ℚ := if quantum then 2 * targetBits else targetBits
          set rhoMax : ℚ := ((pEff.modulus.modulusSize - 1 : ℕ) : ℚ) / (pEff.modulus.modulusSize : ℚ)
          set bCut : ℕ := (Interval.ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo)).toNat
          have heffPos : (0 : ℚ) < effTarget := by
            dsimp only [effTarget]; cases quantum <;> simp <;> linarith
          have hrhoMaxNn : (0 : ℚ) ≤ rhoMax := by
            dsimp only [rhoMax]; positivity
          have hdel0R : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hdel0
          have hdel1R : (delta : ℝ) < 1 := by exact_mod_cast hdel1
          have hlog2QC := log2ModulusInterval_contains pEff.modulus hqGe2 prec
          have hnegDelC := ((Interval.point_contains delta).log2 hdel0 prec).neg
          have hnegDelPosR : (0 : ℝ) < -(Real.log (delta : ℝ) / Real.log 2) :=
            lt_of_lt_of_le (by exact_mod_cast hnegDelPos : (0 : ℝ) < ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ))
              (by simpa using hnegDelC.1)
          have hfinish : (effTarget : ℝ) ≤
              max (if a = 0 then (0 : ℝ) else (b : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2))
                (max (((kEff - a * b : ℕ) : ℝ) * qAryCompression pEff.modulus.modulusSize ρ)
                  ((((2 ^ (a + 1) : ℕ) : ℝ) + 2 * ρ * ((kEff - a * b : ℕ) : ℝ)) *
                    (-(Real.log (delta : ℝ) / Real.log 2)))) →
              (targetBits : ℝ) ≤ bkwCoveringLog2CostReal p a b ρ quantum := by
            intro hle
            unfold bkwCoveringLog2CostReal
            dsimp only
            have hnotB : ¬ (kEff = 0 ∨ pEff.modulus.modulusSize < 2 ∨ (delta : ℝ) ≤ 0 ∨ 1 ≤ (delta : ℝ) ∨ ρ < 0) := by
              push Not; exact ⟨hkNe, hqGe2, hdel0R, hdel1R, hρ0⟩
            rw [ite_eq_right hnotB]
            cases quantum
            · dsimp only [effTarget] at hle; simpa using hle
            · dsimp only [effTarget] at hle
              simp only [↓reduceIte, Rat.cast_mul, Rat.cast_ofNat] at hle ⊢
              linarith
          cases hfind : bkwFindACut (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
              targetBits quantum 60 with
          | none => rw [hfind] at hcert; cases hcert
          | some aCut =>
            rw [hfind] at hcert
            have haCutBound := bkwFindACut_sound hfind
            by_cases haGe : aCut ≤ a
            · apply hfinish
              refine le_max_of_le_right (le_max_of_le_right ?_)
              have hpowLe : (2 ^ (aCut + 1) : ℕ) ≤ 2 ^ (a + 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              have heffCut : (effTarget : ℝ) ≤
                  ((2 ^ (aCut + 1) : ℕ) : ℝ) *
                    ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ) := by
                cases quantum
                · dsimp only [effTarget]; simp only [Bool.false_eq_true, ↓reduceIte] at haCutBound ⊢
                  exact_mod_cast haCutBound
                · dsimp only [effTarget]; simp only [↓reduceIte] at haCutBound ⊢
                  have h1 : (targetBits : ℝ) ≤ ((2 ^ (aCut + 1) : ℕ) : ℝ) *
                      ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ) / 2 := by
                    exact_mod_cast haCutBound
                  rw [Rat.cast_mul, Rat.cast_ofNat]
                  linarith
              have hterm : ((2 ^ (aCut + 1) : ℕ) : ℝ) *
                  ((Interval.neg (Interval.log2 (Interval.point delta) prec)).lo : ℝ) ≤
                  (((2 ^ (a + 1) : ℕ) : ℝ) + 2 * ρ * ((kEff - a * b : ℕ) : ℝ)) *
                    (-(Real.log (delta : ℝ) / Real.log 2)) := by
                have hcoef : ((2 ^ (aCut + 1) : ℕ) : ℝ) ≤
                    ((2 ^ (a + 1) : ℕ) : ℝ) + 2 * ρ * ((kEff - a * b : ℕ) : ℝ) := by
                  have h1 : ((2 ^ (aCut + 1) : ℕ) : ℝ) ≤ ((2 ^ (a + 1) : ℕ) : ℝ) := by exact_mod_cast hpowLe
                  have h2 : 0 ≤ 2 * ρ * ((kEff - a * b : ℕ) : ℝ) := by positivity
                  linarith
                exact mul_le_mul hcoef (by simpa using hnegDelC.1) (by exact_mod_cast hnegDelPos.le) (by positivity)
              exact le_trans heffCut hterm
            · push Not at haGe
              -- Check whether `a ≥ 1` and `b ≥ bCut` (table cost discharges immediately!)
              have hbCutBound : effTarget ≤ (bCut : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo := by
                have hceil := Interval.le_ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo)
                have htoNat : (Interval.ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo) : ℚ) ≤ (bCut : ℚ) := by
                  have h1 : (0 : ℤ) ≤ Interval.ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo) := by
                    have : (0 : ℚ) < effTarget / (pEff.modulus.log2ModulusInterval prec).lo := div_pos heffPos hlog2QLoPos
                    exact_mod_cast (lt_of_lt_of_le this hceil).le
                  dsimp only [bCut]
                  exact_mod_cast (Int.toNat_of_nonneg h1).ge
                exact (div_le_iff₀ hlog2QLoPos).mp (le_trans hceil htoNat)
              by_cases htable : a ≠ 0 ∧ bCut ≤ b
              · apply hfinish
                refine le_max_of_le_left ?_
                rw [ite_eq_right htable.1]
                calc (effTarget : ℝ)
                    ≤ (bCut : ℝ) * ((pEff.modulus.log2ModulusInterval prec).lo : ℝ) := by exact_mod_cast hbCutBound
                  _ ≤ (b : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) :=
                      mul_le_mul (by exact_mod_cast htable.2) hlog2QC.1
                        (by exact_mod_cast hlog2QLoPos.le) (Nat.cast_nonneg b)
              · -- Otherwise either `a = 0` or `b < bCut`; in both cases `remMin ≤ kEff - a * b`!
                have hremLe : (if a == 0 then kEff else if bCut ≤ 1 then kEff else kEff - a * (bCut - 1)) ≤ kEff - a * b := by
                  by_cases ha0 : a = 0
                  · simp [ha0]
                  · have ha0B : (a == 0) = false := beq_false_of_ne ha0
                    simp only [ha0B, Bool.false_eq_true, ↓reduceIte]
                    have hbLt : b < bCut := by
                      by_contra hge; exact htable ⟨ha0, by omega⟩
                    by_cases hbc1 : bCut ≤ 1
                    · have hb0 : b = 0 := by omega
                      simp [hbc1, hb0]
                    · rw [ite_eq_right hbc1]
                      have hmul : a * b ≤ a * (bCut - 1) := Nat.mul_le_mul_left a (by omega)
                      omega
                suffices hchkA : ∀ (d cur pow2 : ℕ), aCut - cur = d →
                    cur ≤ a → a < aCut → pow2 = 2 ^ (cur + 1) →
                    certifyLPNCoveringBKWUnbounded.checkSmallA prec pEff kEff
                      (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
                      effTarget rhoMax bCut aCut cur pow2 = true →
                    bkwCoveringCheckRho pEff.modulus
                      (if a == 0 then kEff else if bCut ≤ 1 then kEff else kEff - a * (bCut - 1))
                      (2 ^ (a + 1)) (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
                      effTarget prec 0 rhoMax 24 = true by
                  have hrhoOk := hchkA aCut 0 2 (by omega) (Nat.zero_le _) haGe (by norm_num) hcert
                  set remMin := if a == 0 then kEff else if bCut ≤ 1 then kEff else kEff - a * (bCut - 1)
                  have hbis := bkwCoveringCheckRho_sound hqGe2 (by simpa using hnegDelC.1)
                    (by exact_mod_cast hnegDelPos.le) le_rfl hrhoMaxNn hrhoOk
                  apply hfinish
                  refine le_max_of_le_right ?_
                  by_cases hρLe : ρ ≤ (rhoMax : ℝ)
                  · have hAt := hbis ρ (by simpa using hρ0) hρLe
                    refine le_trans hAt (max_le_max ?_ ?_)
                    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hremLe)
                        (qAryCompression_nonneg _ _)
                    · apply mul_le_mul_of_nonneg_right _ hnegDelPosR.le
                      have h1 : (remMin : ℝ) ≤ ((kEff - a * b : ℕ) : ℝ) := by exact_mod_cast hremLe
                      have h2 : 2 * ρ * (remMin : ℝ) ≤ 2 * ρ * ((kEff - a * b : ℕ) : ℝ) := by nlinarith
                      linarith
                  · push Not at hρLe
                    have hAtMax := hbis (rhoMax : ℝ) (by exact_mod_cast hrhoMaxNn) le_rfl
                    have hqMaxZero : qAryCompression pEff.modulus.modulusSize (rhoMax : ℝ) = 0 := by
                      unfold qAryCompression
                      have hqPosR : (0 : ℝ) < (pEff.modulus.modulusSize : ℝ) := by
                        exact_mod_cast (show 0 < pEff.modulus.modulusSize by omega)
                      have hrhoMaxEq : (rhoMax : ℝ) = 1 - 1 / (pEff.modulus.modulusSize : ℝ) := by
                        dsimp only [rhoMax]
                        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
                            Nat.cast_sub (by omega : 1 ≤ pEff.modulus.modulusSize), Nat.cast_one]
                        field_simp [hqPosR.ne']
                      have hrhoMaxPos : (0 : ℝ) < (rhoMax : ℝ) := by
                        rw [hrhoMaxEq, sub_pos, div_lt_one hqPosR]
                        exact_mod_cast (show 1 < pEff.modulus.modulusSize by omega)
                      rw [ite_eq_right (by omega : ¬ pEff.modulus.modulusSize < 2),
                          ite_eq_right (not_le.mpr hrhoMaxPos),
                          ite_eq_left hrhoMaxEq.ge]
                    rw [hqMaxZero, mul_zero] at hAtMax
                    have hsampPos : 0 ≤ (((2 ^ (a + 1) : ℕ) : ℝ) + 2 * (rhoMax : ℝ) * (remMin : ℝ)) *
                        (-(Real.log (delta : ℝ) / Real.log 2)) := by
                      have hrm : (0 : ℝ) ≤ (rhoMax : ℝ) := by exact_mod_cast hrhoMaxNn
                      positivity
                    rw [max_eq_right hsampPos] at hAtMax
                    refine le_max_of_le_right (le_trans hAtMax ?_)
                    apply mul_le_mul_of_nonneg_right _ hnegDelPosR.le
                    have h1 : (remMin : ℝ) ≤ ((kEff - a * b : ℕ) : ℝ) := by exact_mod_cast hremLe
                    have hrm0 : (0 : ℝ) ≤ (rhoMax : ℝ) := by exact_mod_cast hrhoMaxNn
                    nlinarith
                intro d
                induction d with
                | zero => intro cur _ hd hca haCut; omega
                | succ k ih =>
                  intro cur pow2 hd hca haCut hpow hchk
                  rw [certifyLPNCoveringBKWUnbounded.checkSmallA] at hchk
                  dsimp only at hchk
                  by_cases hge : cur ≥ aCut
                  · omega
                  · rw [ite_eq_right hge] at hchk
                    by_cases hcurOk : bkwCoveringCheckRho pEff.modulus
                        (if cur == 0 then kEff else if bCut ≤ 1 then kEff else kEff - cur * (bCut - 1))
                        pow2 (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo
                        effTarget prec 0 rhoMax 24 = true
                    · rw [ite_eq_left hcurOk] at hchk
                      by_cases heq : cur = a
                      · subst heq; rw [hpow] at hcurOk; exact hcurOk
                      · exact ih (cur + 1) (2 * pow2) (by omega) (by omega) haCut
                          (by rw [hpow, pow_succ]; ring) hchk
                    · rw [ite_eq_right hcurOk] at hchk; cases hchk

/-! #### 3E. Unbounded Statistical Decoding 2.0 Soundness (`certifySD2Unbounded_sound`) -/

/-- Exact real-valued Statistical Decoding 2.0 `log₂` cost at FFT split `u ∈ [0, kEff]` and
parity-check weight `w ≥ 1` (with `w ≤ pEff.m - u` when `pEff.m > 0`), canonically evaluated on
`pEff := p.effectiveCertParams` with `kEff := pEff.regularElimDim`:
- Unlimited `pEff.m = 0`:
  `cls = max cGen (max (u * log2Q) (2 * w * negLog2Delta))` (parallel/sequential `max`, NOT `+`!).
- Finite `pEff.m > pEff.n` (with `w ≤ pEff.m - u`):
  `cls = max (u * log2Q) (cGen + 2 * w * negLog2Delta)` (existence deficit adds ONLY to the
  parity-check branch, never multiplying the FFT cost!).
Halved for quantum Grover + QAE. -/
def sd2Log2CostReal (p : LPNParams) (u w : ℕ) (quantum : Bool) : ℝ :=
  let pEff := p.effectiveCertParams
  let kEff := pEff.regularElimDim
  let q : ℝ := (pEff.modulus.modulusSize : ℝ)
  let delta : ℝ := (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ)
  if kEff = 0 ∨ q < 2 ∨ delta ≤ 0 ∨ 1 ≤ delta ∨ u > kEff ∨ w = 0 ∨
      (pEff.m > 0 ∧ (pEff.m ≤ pEff.n ∨ w > pEff.m - u)) then 0
  else
    let log2Q := Real.log q / Real.log 2
    let log2Qm1 := Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2
    let negLog2Delta := -(Real.log delta / Real.log 2)
    let cFft : ℝ := (u : ℝ) * log2Q
    let cSamps : ℝ := ((2 * w : ℕ) : ℝ) * negLog2Delta
    let cls : ℝ :=
      if pEff.m = 0 then
        let cGen := ((kEff - u : ℕ) : ℝ) * log2Q / ((1 + Nat.log2 w : ℕ) : ℝ)
        max cGen (max cFft cSamps)
      else
        let cGen := max 0 (((kEff - u : ℕ) : ℝ) * log2Q -
          Real.log (Nat.choose (pEff.m - u) w : ℝ) / Real.log 2 - (w : ℝ) * log2Qm1)
        max cFft (cGen + cSamps)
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
    (hkPos : 0 < p.effectiveCertParams.regularElimDim)
    (hq : 2 ≤ p.effectiveCertParams.modulus.modulusSize)
    (hmn : p.effectiveCertParams.m = 0 ∨ p.effectiveCertParams.n < p.effectiveCertParams.m)
    (hdel0 : 0 < (lpnBiasRat p.effectiveCertParams.modulus.modulusSize p.effectiveCertParams.noiseRate : ℝ))
    (hdel1 : (lpnBiasRat p.effectiveCertParams.modulus.modulusSize p.effectiveCertParams.noiseRate : ℝ) < 1)
    (huLo : uLo ≤ u) (huHi : u ≤ uHi) (huHiK : uHi ≤ p.effectiveCertParams.regularElimDim)
    (hwLo : wLo ≤ w) (hwHi : w ≤ wHi) (hwLoPos : 1 ≤ wLo)
    (hwValid : p.effectiveCertParams.m = 0 ∨ w ≤ p.effectiveCertParams.m - u)
    (hQLo : (log2QLo : ℝ) ≤ Real.log (p.effectiveCertParams.modulus.modulusSize : ℝ) / Real.log 2)
    (hQLoNn : 0 ≤ (log2QLo : ℝ))
    (hQm1Hi : Real.log ((p.effectiveCertParams.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2 ≤ (log2Qm1Hi : ℝ))
    (hDelLo : (negLog2DeltaLo : ℝ) ≤
      -(Real.log (lpnBiasRat p.effectiveCertParams.modulus.modulusSize p.effectiveCertParams.noiseRate : ℝ) / Real.log 2))
    (hDelLoNn : 0 ≤ (negLog2DeltaLo : ℝ)) :
    (sd2BoxCostLower p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
      log2QLo log2Qm1Hi negLog2DeltaLo quantum prec uLo uHi wLo wHi : ℝ) ≤
      sd2Log2CostReal p u w quantum := by
  set pEff := p.effectiveCertParams
  set kEff := pEff.regularElimDim
  unfold sd2BoxCostLower sd2Log2CostReal
  dsimp only
  have hnb : (uLo > uHi || wLo > wHi || uHi > kEff || wLo == 0) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne, not_lt]
    omega
  have hcondR : ¬ (kEff = 0 ∨ (pEff.modulus.modulusSize : ℝ) < 2 ∨
      (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ≤ 0 ∨
      1 ≤ (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ∨ u > kEff ∨ w = 0 ∨
      (pEff.m > 0 ∧ (pEff.m ≤ pEff.n ∨ w > pEff.m - u))) := by
    push Not
    refine ⟨by omega, by exact_mod_cast hq, hdel0, hdel1, by omega, by omega, ?_⟩
    intro hmPos
    have hlt : pEff.n < pEff.m := by rcases hmn with h | h; omega; exact h
    have hwLe : w ≤ pEff.m - u := by rcases hwValid with h | h; omega; exact h
    exact ⟨hlt, hwLe⟩
  rw [ite_eq_right (by simp [hnb]), ite_eq_right hcondR]
  have hfft : (uLo : ℝ) * (log2QLo : ℝ) ≤
      (u : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) :=
    mul_le_mul (by exact_mod_cast huLo) hQLo hQLoNn (Nat.cast_nonneg u)
  have hsamps : ((2 * wLo : ℕ) : ℝ) * (negLog2DeltaLo : ℝ) ≤
      ((2 * w : ℕ) : ℝ) * (-(Real.log (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) / Real.log 2)) :=
    mul_le_mul (by exact_mod_cast (show 2 * wLo ≤ 2 * w by omega)) hDelLo hDelLoNn (Nat.cast_nonneg _)
  have hcls :
      ((if pEff.m == 0 then
          let kDiv : ℕ := 1 + Nat.log2 wHi
          let genLo : ℚ := ((kEff - uHi : ℕ) : ℚ) * log2QLo / (kDiv : ℚ)
          max genLo (max ((uLo : ℚ) * log2QLo) (((2 * wLo : ℕ) : ℚ) * negLog2DeltaLo))
        else if pEff.m ≤ kEff then 0
        else
          let nMax := pEff.m - uLo
          let halfNMax := nMax / 2
          let binHi : ℚ :=
            if wHi ≤ halfNMax then (log2BinomInterval nMax wHi prec).hi
            else if wLo ≥ halfNMax && wLo ≤ nMax then (log2BinomInterval nMax wLo prec).hi
            else (nMax : ℚ)
          let genLo : ℚ := max 0 (((kEff - uHi : ℕ) : ℚ) * log2QLo - binHi - (wHi : ℚ) * log2Qm1Hi)
          max ((uLo : ℚ) * log2QLo) (genLo + ((2 * wLo : ℕ) : ℚ) * negLog2DeltaLo) : ℚ) : ℝ) ≤
      (if pEff.m = 0 then
         max (((kEff - u : ℕ) : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) /
           ((1 + Nat.log2 w : ℕ) : ℝ))
           (max ((u : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2))
             (((2 * w : ℕ) : ℝ) * (-(Real.log (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) / Real.log 2))))
       else
         max ((u : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2))
           (max 0 (((kEff - u : ℕ) : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) -
             Real.log (Nat.choose (pEff.m - u) w : ℝ) / Real.log 2 -
             (w : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)) +
             ((2 * w : ℕ) : ℝ) * (-(Real.log (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) / Real.log 2)))) := by
    by_cases hm0 : pEff.m = 0
    · simp only [hm0, beq_self_eq_true, ↓reduceIte, Rat.cast_max, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast]
      have hnum : ((kEff - uHi : ℕ) : ℝ) * (log2QLo : ℝ) ≤
          ((kEff - u : ℕ) : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) :=
        mul_le_mul (by exact_mod_cast (show kEff - uHi ≤ kEff - u by omega)) hQLo hQLoNn (Nat.cast_nonneg _)
      have hlogW : Nat.log2 w ≤ Nat.log2 wHi := nat_log2_mono hwHi
      have hdenPos : (0 : ℝ) < ((1 + Nat.log2 w : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 1 + Nat.log2 w by omega)
      have hdenLe : ((1 + Nat.log2 w : ℕ) : ℝ) ≤ ((1 + Nat.log2 wHi : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_left hlogW 1
      have hgen := div_le_div₀ (mul_nonneg (Nat.cast_nonneg _) (le_trans hQLoNn hQLo)) hnum hdenPos hdenLe
      exact max_le_max hgen (max_le_max hfft hsamps)
    · have hm0B : (pEff.m == 0) = false := beq_false_of_ne hm0
      have hlt : pEff.n < pEff.m := by rcases hmn with h | h; exact absurd h hm0; exact h
      have hkLeN : kEff ≤ pEff.n := regularElimDim_le_n pEff
      have hnotLe : ¬ pEff.m ≤ kEff := by omega
      have hwLe : w ≤ pEff.m - u := by rcases hwValid with h | h; exact absurd h hm0; exact h
      simp only [hm0B, Bool.false_eq_true, ↓reduceIte, hm0, hnotLe, Rat.cast_max, Rat.cast_zero,
        Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      apply max_le_max hfft
      apply add_le_add _ hsamps
      apply max_le_max le_rfl
      have hnum : ((kEff - uHi : ℕ) : ℝ) * (log2QLo : ℝ) ≤
          ((kEff - u : ℕ) : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) :=
        mul_le_mul (by exact_mod_cast (show kEff - uHi ≤ kEff - u by omega)) hQLo hQLoNn (Nat.cast_nonneg _)
      have hqm1Nn : 0 ≤ Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2 :=
        div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ pEff.modulus.modulusSize - 1 by omega)))
          (Real.log_pos (by norm_num)).le
      have hqm : (w : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2) ≤
          (wHi : ℝ) * (log2Qm1Hi : ℝ) :=
        mul_le_mul (by exact_mod_cast hwHi) hQm1Hi hqm1Nn (Nat.cast_nonneg wHi)
      have hbin : Real.log (Nat.choose (pEff.m - u) w : ℝ) / Real.log 2 ≤
          ((if wHi ≤ (pEff.m - uLo) / 2 then (log2BinomInterval (pEff.m - uLo) wHi prec).hi
            else if (wLo ≥ (pEff.m - uLo) / 2 && wLo ≤ pEff.m - uLo) = true then
              (log2BinomInterval (pEff.m - uLo) wLo prec).hi
            else ((pEff.m - uLo : ℕ) : ℚ) : ℚ) : ℝ) := by
        split_ifs with h1 h2
        · exact le_trans (log2_choose_mono_n (by omega) hwLe)
            (le_trans (log2_choose_mono_k_half hwHi h1)
              (log2BinomInterval_contains (by omega : wHi ≤ pEff.m - uLo) prec).2)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          exact le_trans (log2_choose_mono_n (by omega) hwLe)
            (le_trans (log2_choose_anti_k_half h2.1 hwLo (by omega))
              (log2BinomInterval_contains h2.2 prec).2)
        · calc Real.log (Nat.choose (pEff.m - u) w : ℝ) / Real.log 2
              ≤ ((pEff.m - u : ℕ) : ℝ) := log2_choose_le_n (pEff.m - u) w
            _ ≤ ((pEff.m - uLo : ℕ) : ℝ) := by exact_mod_cast (show pEff.m - u ≤ pEff.m - uLo by omega)
            _ = (((pEff.m - uLo : ℕ) : ℚ) : ℝ) := by simp
      linarith
  cases quantum
  · simpa using hcls
  · simpa using div_le_div_of_nonneg_right hcls (by norm_num : (0 : ℝ) ≤ 2)

private lemma sd2Check2DBox_sound {p : LPNParams} {uLo uHi wLo wHi : ℕ}
    {log2QLo log2Qm1Hi negLog2DeltaLo targetBits : ℚ} {quantum : Bool} {prec : ℕ}
    (hkPos : 0 < p.effectiveCertParams.regularElimDim)
    (hq : 2 ≤ p.effectiveCertParams.modulus.modulusSize)
    (hmn : p.effectiveCertParams.m = 0 ∨ p.effectiveCertParams.n < p.effectiveCertParams.m)
    (hdel0 : 0 < (lpnBiasRat p.effectiveCertParams.modulus.modulusSize p.effectiveCertParams.noiseRate : ℝ))
    (hdel1 : (lpnBiasRat p.effectiveCertParams.modulus.modulusSize p.effectiveCertParams.noiseRate : ℝ) < 1)
    (huHiK : uHi ≤ p.effectiveCertParams.regularElimDim) (hwLoPos : 1 ≤ wLo)
    (hQLo : (log2QLo : ℝ) ≤ Real.log (p.effectiveCertParams.modulus.modulusSize : ℝ) / Real.log 2)
    (hQLoNn : 0 ≤ (log2QLo : ℝ))
    (hQm1Hi : Real.log ((p.effectiveCertParams.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2 ≤ (log2Qm1Hi : ℝ))
    (hDelLo : (negLog2DeltaLo : ℝ) ≤
      -(Real.log (lpnBiasRat p.effectiveCertParams.modulus.modulusSize p.effectiveCertParams.noiseRate : ℝ) / Real.log 2))
    (hDelLoNn : 0 ≤ (negLog2DeltaLo : ℝ))
    (hok : sd2Check2DBox p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
      log2QLo log2Qm1Hi negLog2DeltaLo targetBits quantum prec uLo uHi wLo wHi = true) :
    ∀ u w : ℕ, uLo ≤ u → u ≤ uHi → wLo ≤ w → w ≤ wHi →
      (p.effectiveCertParams.m = 0 ∨ w ≤ p.effectiveCertParams.m - u) →
      (targetBits : ℝ) ≤ sd2Log2CostReal p u w quantum := by
  unfold sd2Check2DBox at hok
  suffices ∀ (d loU hiU loW hiW : ℕ), (hiU - loU) + (hiW - loW) = d →
      hiU ≤ p.effectiveCertParams.regularElimDim → 1 ≤ loW →
      sd2Check2DBox.go p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
        log2QLo log2Qm1Hi negLog2DeltaLo targetBits quantum prec loU hiU loW hiW = true →
      ∀ u w : ℕ, loU ≤ u → u ≤ hiU → loW ≤ w → w ≤ hiW →
        (p.effectiveCertParams.m = 0 ∨ w ≤ p.effectiveCertParams.m - u) →
        (targetBits : ℝ) ≤ sd2Log2CostReal p u w quantum by
    exact this ((uHi - uLo) + (wHi - wLo)) uLo uHi wLo wHi rfl huHiK hwLoPos hok
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro loU hiU loW hiW hd hhiU hloW hgo u w hu1 hu2 hw1 hw2 hwValid
    rw [sd2Check2DBox.go] at hgo
    dsimp only at hgo
    by_cases hgt : loU > hiU ∨ loW > hiW
    · omega
    · rw [ite_eq_right hgt] at hgo
      by_cases hprune : (p.effectiveCertParams.m > 0 && loW > p.effectiveCertParams.m - loU) = true
      · exfalso
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hprune
        rcases hwValid with hm0 | hwLe <;> omega
      · rw [ite_eq_right hprune] at hgo
        by_cases hle : targetBits ≤ sd2BoxCostLower p.effectiveCertParams.m
            p.effectiveCertParams.regularElimDim log2QLo log2Qm1Hi negLog2DeltaLo quantum prec loU hiU loW hiW
        · have hleR : (targetBits : ℝ) ≤
              (sd2BoxCostLower p.effectiveCertParams.m p.effectiveCertParams.regularElimDim
                log2QLo log2Qm1Hi negLog2DeltaLo quantum prec loU hiU loW hiW : ℝ) := by
            exact_mod_cast hle
          exact le_trans hleR
            (sd2BoxCostLower_sound hkPos hq hmn hdel0 hdel1 hu1 hu2 hhiU hw1 hw2 hloW hwValid
              hQLo hQLoNn hQm1Hi hDelLo hDelLoNn)
        · rw [ite_eq_right hle] at hgo
          by_cases hsplit : hiU - loU ≥ hiW - loW
          · rw [ite_eq_left hsplit] at hgo
            by_cases heqU : loU = hiU
            · rw [ite_eq_left heqU] at hgo; cases hgo
            · rw [ite_eq_right heqU] at hgo
              simp only [Bool.and_eq_true] at hgo
              set midU := (loU + hiU) / 2
              by_cases hleft : u ≤ midU
              · exact ih ((midU - loU) + (hiW - loW)) (by omega) loU midU loW hiW rfl (by omega) hloW hgo.1 u w hu1 hleft hw1 hw2 hwValid
              · exact ih ((hiU - (midU + 1)) + (hiW - loW)) (by omega) (midU + 1) hiU loW hiW rfl hhiU hloW hgo.2 u w (by omega) hu2 hw1 hw2 hwValid
          · rw [ite_eq_right hsplit] at hgo
            simp only [Bool.and_eq_true] at hgo
            set midW := (loW + hiW) / 2
            by_cases hleft : w ≤ midW
            · exact ih ((hiU - loU) + (midW - loW)) (by omega) loU hiU loW midW rfl hhiU hloW hgo.1 u w hu1 hu2 hw1 hleft hwValid
            · exact ih ((hiU - loU) + (hiW - (midW + 1))) (by omega) loU hiU (midW + 1) hiW rfl hhiU (by omega) hgo.2 u w hu1 hu2 (by omega) hw2 hwValid

/-- **Globally Unbounded Statistical Decoding 2.0 Soundness Theorem (`certifySD2Unbounded_sound`)**:
Whenever `certifySD2Unbounded p targetBits quantum prec = true`, on `pEff := p.effectiveCertParams`
with `kEff := pEff.regularElimDim`, for **EVERY** FFT split dimension `u ∈ [0, kEff]` and
**EVERY** valid parity-check weight `w ≥ 1` (with `w ≤ pEff.m - u` when `pEff.m > 0`),
`targetBits ≤ sd2Log2CostReal p u w quantum`! -/
theorem certifySD2Unbounded_sound {p : LPNParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifySD2Unbounded p targetBits quantum prec = true) :
    ∀ u w : ℕ, u ≤ p.effectiveCertParams.regularElimDim → 1 ≤ w →
      (p.effectiveCertParams.m = 0 ∨ w ≤ p.effectiveCertParams.m - u) →
      (targetBits : ℝ) ≤ sd2Log2CostReal p u w quantum := by
  intro u w hu hw hwValid
  set pEff := p.effectiveCertParams
  set kEff := pEff.regularElimDim
  unfold certifySD2Unbounded at hcert
  dsimp only at hcert
  change (if (kEff == 0 || pEff.modulus.modulusSize < 2 || pEff.noiseRate ≤ 0 || prec < 10) = true then false else _) = true at hcert
  by_cases hbad : (kEff == 0 || pEff.modulus.modulusSize < 2 || pEff.noiseRate ≤ 0 || prec < 10) = true
  · rw [ite_eq_left hbad] at hcert; cases hcert
  · rw [ite_eq_right hbad] at hcert
    by_cases hmnBad : (pEff.m > 0 && pEff.m ≤ pEff.n) = true
    · rw [ite_eq_left hmnBad] at hcert; cases hcert
    · rw [ite_eq_right hmnBad] at hcert
      by_cases htb0 : targetBits ≤ 0
      · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
        refine le_trans htbR ?_
        unfold sd2Log2CostReal
        dsimp only
        by_cases h1 : kEff = 0 ∨ (pEff.modulus.modulusSize : ℝ) < 2 ∨
            (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ≤ 0 ∨
            1 ≤ (lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate : ℝ) ∨ u > kEff ∨ w = 0 ∨
            (pEff.m > 0 ∧ (pEff.m ≤ pEff.n ∨ w > pEff.m - u))
        · rw [ite_eq_left h1]
        · rw [ite_eq_right h1]
          push Not at h1
          have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hlogQ : 0 ≤ Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by linarith)) hlog2Pos.le
          have hfftNn : (0 : ℝ) ≤ (u : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) :=
            mul_nonneg (Nat.cast_nonneg _) hlogQ
          cases quantum
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · exact le_max_of_le_right (le_max_of_le_left hfftNn)
            · exact le_max_of_le_left hfftNn
          · simp only [↓reduceIte]
            apply div_nonneg _ (by norm_num : (0 : ℝ) ≤ 2)
            split_ifs
            · exact le_max_of_le_right (le_max_of_le_left hfftNn)
            · exact le_max_of_le_left hfftNn
      · rw [ite_eq_right htb0] at hcert
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
        rcases hbad with ⟨⟨⟨hkNe, hqGe2⟩, htauPos⟩, hprecGe⟩
        have hkPos : 0 < kEff := by omega
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, not_le] at hmnBad
        have hmn : pEff.m = 0 ∨ pEff.n < pEff.m := by
          by_cases hm0 : pEff.m = 0
          · exact Or.inl hm0
          · exact Or.inr (hmnBad (by omega))
        push Not at htb0
        set delta := lpnBiasRat pEff.modulus.modulusSize pEff.noiseRate
        by_cases hdelBad : (delta ≤ 0 || delta ≥ 1) = true
        · rw [ite_eq_left hdelBad] at hcert; cases hcert
        · rw [ite_eq_right hdelBad] at hcert
          by_cases hlogBad : ((pEff.modulus.log2ModulusInterval prec).lo ≤ 0 ||
              (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo ≤ 0) = true
          · rw [ite_eq_left hlogBad] at hcert; cases hcert
          · rw [ite_eq_right hlogBad] at hcert
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdelBad hlogBad
            rcases hdelBad with ⟨hdel0, hdel1⟩
            rcases hlogBad with ⟨hlog2QLoPos, hnegDelPos⟩
            have hdel0R : (0 : ℝ) < (delta : ℝ) := by exact_mod_cast hdel0
            have hdel1R : (delta : ℝ) < 1 := by exact_mod_cast hdel1
            have hlog2QC := log2ModulusInterval_contains pEff.modulus hqGe2 prec
            have hlog2Qm1C := log2NonzeroInterval_contains pEff.modulus hqGe2 prec
            have hnegDelC := ((Interval.point_contains delta).log2 hdel0 prec).neg
            set effTarget : ℚ := if quantum then 2 * targetBits else targetBits
            set uCut : ℕ := (Interval.ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo)).toNat
            set wCut : ℕ := (Interval.ratCeil (effTarget / (2 * (Interval.neg (Interval.log2 (Interval.point delta) prec)).lo))).toNat
            have heffPos : (0 : ℚ) < effTarget := by
              dsimp only [effTarget]; cases quantum <;> simp <;> linarith
            have huCutPos : 1 ≤ uCut := by
              have h1 : (0 : ℚ) < effTarget / (pEff.modulus.log2ModulusInterval prec).lo :=
                div_pos heffPos hlog2QLoPos
              have h2 : (0 : ℚ) < (Interval.ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo) : ℚ) :=
                lt_of_lt_of_le h1 (Interval.le_ratCeil _)
              have h3 : (0 : ℤ) < Interval.ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo) := by
                exact_mod_cast h2
              dsimp only [uCut]; omega
            have huCutBound : effTarget ≤ (uCut : ℚ) * (pEff.modulus.log2ModulusInterval prec).lo := by
              have hceil := Interval.le_ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo)
              have htoNat : (Interval.ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo) : ℚ) ≤ (uCut : ℚ) := by
                have h1 : (0 : ℤ) ≤ Interval.ratCeil (effTarget / (pEff.modulus.log2ModulusInterval prec).lo) := by
                  have : (0 : ℚ) < effTarget / (pEff.modulus.log2ModulusInterval prec).lo := div_pos heffPos hlog2QLoPos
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
                max ((u : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2))
                  (((2 * w : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2))) →
                (targetBits : ℝ) ≤ sd2Log2CostReal p u w quantum := by
              intro hd
              unfold sd2Log2CostReal
              dsimp only
              have hcondR : ¬ (kEff = 0 ∨ (pEff.modulus.modulusSize : ℝ) < 2 ∨ (delta : ℝ) ≤ 0 ∨
                  1 ≤ (delta : ℝ) ∨ u > kEff ∨ w = 0 ∨
                  (pEff.m > 0 ∧ (pEff.m ≤ pEff.n ∨ w > pEff.m - u))) := by
                push Not
                refine ⟨hkNe, by exact_mod_cast hqGe2, hdel0R, hdel1R, hu, by omega, ?_⟩
                intro hmPos
                have hlt : pEff.n < pEff.m := by rcases hmn with h | h; omega; exact h
                have hwLe : w ≤ pEff.m - u := by rcases hwValid with h | h; omega; exact h
                exact ⟨hlt, hwLe⟩
              rw [ite_eq_right hcondR]
              cases quantum
              · dsimp only [effTarget] at hd
                simp only [Bool.false_eq_true, ↓reduceIte] at hd ⊢
                split_ifs
                · exact le_max_of_le_right hd
                · exact le_trans hd (max_le_max le_rfl (le_add_of_nonneg_left (le_max_left 0 _)))
              · dsimp only [effTarget] at hd
                simp only [↓reduceIte, Rat.cast_mul, Rat.cast_ofNat] at hd ⊢
                have hclsGe : 2 * (targetBits : ℝ) ≤
                    (if pEff.m = 0 then
                      max (((kEff - u : ℕ) : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) /
                        ((1 + Nat.log2 w : ℕ) : ℝ))
                        (max ((u : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2))
                          (((2 * w : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2))))
                    else
                      max ((u : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2))
                        (max 0 (((kEff - u : ℕ) : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) -
                          Real.log (Nat.choose (pEff.m - u) w : ℝ) / Real.log 2 -
                          (w : ℝ) * (Real.log ((pEff.modulus.modulusSize - 1 : ℕ) : ℝ) / Real.log 2)) +
                          ((2 * w : ℕ) : ℝ) * (-(Real.log (delta : ℝ) / Real.log 2)))) := by
                  split_ifs
                  · exact le_max_of_le_right hd
                  · exact le_trans hd (max_le_max le_rfl (le_add_of_nonneg_left (le_max_left 0 _)))
                linarith
            by_cases huBig : uCut ≤ u
            · apply hdistFinish
              refine le_max_of_le_left ?_
              calc (effTarget : ℝ)
                  ≤ (uCut : ℝ) * ((pEff.modulus.log2ModulusInterval prec).lo : ℝ) := by exact_mod_cast huCutBound
                _ ≤ (u : ℝ) * (Real.log (pEff.modulus.modulusSize : ℝ) / Real.log 2) :=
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
                set wMax := if pEff.m == 0 then wCut - 1 else min pEff.m (wCut - 1)
                have hwLeWMax : w ≤ wMax := by
                  dsimp only [wMax]
                  by_cases hm0 : pEff.m = 0
                  · simp [hm0]; omega
                  · have hm0B : (pEff.m == 0) = false := beq_false_of_ne hm0
                    simp only [hm0B, Bool.false_eq_true, ↓reduceIte]
                    have hwLeM : w ≤ pEff.m := by rcases hwValid with h | h; exact absurd h hm0; omega
                    omega
                have hwMaxNe0 : (wMax == 0) = false := beq_false_of_ne (by omega)
                rw [ite_eq_right (by simp [hwMaxNe0])] at hcert
                exact sd2Check2DBox_sound hkPos hqGe2 hmn hdel0R hdel1R (min_le_left _ _) le_rfl
                  hlog2QC.1 (by exact_mod_cast hlog2QLoPos.le) hlog2Qm1C.2
                  (by simpa using hnegDelC.1) (by exact_mod_cast hnegDelPos.le) hcert
                  u w (Nat.zero_le _) (le_min hu (by omega)) hw hwLeWMax hwValid

/-! #### 3F. Binomial Chernoff Lower-Tail Weight Wrapper (`lpn_binomial_lower_tail_kl`, `certifyRandomWeightLPN_sound`) -/

/-- Exact lower-tail probability `Pr[Bin(N, τ) ≤ t0] = ∑_{k=0}^{t0} C(N, k) τ^k (1 - τ)^{N - k}`. -/
def binomLowerTailProbReal (N : ℕ) (tau : ℝ) (t0 : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (t0 + 1), (Nat.choose N k : ℝ) * tau ^ k * (1 - tau) ^ (N - k)

/-- At `t0 = 0`, `Pr[Bin(N, τ) ≤ 0] = (1 - τ)^N`. -/
theorem lpn_binomial_lower_tail_zero (N : ℕ) (tau : ℝ) :
    binomLowerTailProbReal N tau 0 = (1 - tau) ^ N := by
  simp [binomLowerTailProbReal]

/-- **Multiplicative Chernoff Lower-Tail Bound (`lpn_binomial_lower_tail_chernoff`)**:
For `0 < τ < 1`, `t0 ≤ N`, and any `u ∈ (0, 1]` (`u = e^{-s}`):
`Pr[Bin(N, τ) ≤ t0] ≤ u^{-t0} · (1 - τ + u τ)^N` (direct finite-sum proof via `add_pow`). -/
theorem lpn_binomial_lower_tail_chernoff {N t0 : ℕ} {tau u : ℝ}
    (ht0 : 0 < tau) (ht1 : tau < 1) (htN : t0 ≤ N) (hu0 : 0 < u) (hu1 : u ≤ 1) :
    binomLowerTailProbReal N tau t0 ≤ u ^ (-(t0 : ℤ)) * (1 - tau + u * tau) ^ N := by
  have h1mt : 0 < 1 - tau := by linarith
  have hstep : u ^ t0 * binomLowerTailProbReal N tau t0 ≤ (1 - tau + u * tau) ^ N := by
    unfold binomLowerTailProbReal
    rw [Finset.mul_sum]
    have hterm : ∑ k ∈ Finset.range (t0 + 1),
        u ^ t0 * ((Nat.choose N k : ℝ) * tau ^ k * (1 - tau) ^ (N - k)) ≤
        ∑ k ∈ Finset.range (t0 + 1),
          (u * tau) ^ k * (1 - tau) ^ (N - k) * (Nat.choose N k : ℝ) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkLe : k ≤ t0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hupow : u ^ t0 ≤ u ^ k := pow_le_pow_of_le_one hu0.le hu1 hkLe
      have hnn : 0 ≤ (Nat.choose N k : ℝ) * tau ^ k * (1 - tau) ^ (N - k) := by positivity
      calc u ^ t0 * ((Nat.choose N k : ℝ) * tau ^ k * (1 - tau) ^ (N - k))
          ≤ u ^ k * ((Nat.choose N k : ℝ) * tau ^ k * (1 - tau) ^ (N - k)) :=
            mul_le_mul_of_nonneg_right hupow hnn
        _ = (u * tau) ^ k * (1 - tau) ^ (N - k) * (Nat.choose N k : ℝ) := by
            rw [mul_pow]; ring
    have hext : ∑ k ∈ Finset.range (t0 + 1),
        (u * tau) ^ k * (1 - tau) ^ (N - k) * (Nat.choose N k : ℝ) ≤
        ∑ k ∈ Finset.range (N + 1),
          (u * tau) ^ k * (1 - tau) ^ (N - k) * (Nat.choose N k : ℝ) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro k _ _
      positivity
    have hbinom : ∑ k ∈ Finset.range (N + 1),
        (u * tau) ^ k * (1 - tau) ^ (N - k) * (Nat.choose N k : ℝ) =
        (1 - tau + u * tau) ^ N := by
      rw [← add_pow (u * tau) (1 - tau) N]
      ring_nf
    exact le_trans hterm (hext.trans_eq hbinom)
  have huzPos : 0 < u ^ (-(t0 : ℤ)) := zpow_pos hu0 _
  have hmul := mul_le_mul_of_nonneg_left hstep huzPos.le
  have hcancel : u ^ (-(t0 : ℤ)) * (u ^ t0 * binomLowerTailProbReal N tau t0) =
      binomLowerTailProbReal N tau t0 := by
    rw [← mul_assoc, zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_pos hu0 t0).ne', one_mul]
  rwa [hcancel] at hmul

/-- **Exact KL-Divergence Binomial Lower-Tail Chernoff Bound (`lpn_binomial_lower_tail_kl`)**:
For `0 < τ < 1` and `t0 < N · τ` (covering both `t0 = 0` and `0 < t0 < N · τ`):
`Pr[Bin(N, τ) ≤ t0] ≤ (τ / (t0 / N))^{t0} · ((1 - τ) / (1 - t0 / N))^{N - t0}`
(which simplifies identically to `(1 - τ)^N` when `t0 = 0`). -/
theorem lpn_binomial_lower_tail_kl {N t0 : ℕ} {tau : ℝ}
    (ht0 : 0 < tau) (ht1 : tau < 1) (hmu : (t0 : ℝ) < (N : ℝ) * tau) :
    binomLowerTailProbReal N tau t0 ≤
      (tau / ((t0 : ℝ) / (N : ℝ))) ^ t0 * ((1 - tau) / (1 - (t0 : ℝ) / (N : ℝ))) ^ (N - t0) := by
  by_cases h0 : t0 = 0
  · subst h0
    rw [lpn_binomial_lower_tail_zero]
    simp
  · have ht0Pos : (0 : ℝ) < (t0 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    have hNPos : (0 : ℝ) < (N : ℝ) := by nlinarith
    have ht0LtN : (t0 : ℝ) < (N : ℝ) := by nlinarith
    have htN : t0 ≤ N := by
      have : (t0 : ℝ) ≤ (N : ℝ) := ht0LtN.le
      exact_mod_cast this
    set p0 : ℝ := (t0 : ℝ) / (N : ℝ)
    have hp0Pos : 0 < p0 := div_pos ht0Pos hNPos
    have hp0LtTau : p0 < tau := (div_lt_iff₀ hNPos).mpr (by linarith)
    have hp0Lt1 : p0 < 1 := lt_trans hp0LtTau ht1
    have h1mp0 : 0 < 1 - p0 := by linarith
    have h1mt : 0 < 1 - tau := by linarith
    set u : ℝ := (p0 * (1 - tau)) / (tau * (1 - p0))
    have hu0 : 0 < u := div_pos (mul_pos hp0Pos h1mt) (mul_pos ht0 h1mp0)
    have hu1 : u ≤ 1 := by
      dsimp only [u]
      rw [div_le_one (mul_pos ht0 h1mp0)]
      nlinarith
    have hch := lpn_binomial_lower_tail_chernoff ht0 ht1 htN hu0 hu1
    have hlin : 1 - tau + u * tau = (1 - tau) / (1 - p0) := by
      dsimp only [u]
      field_simp [ht0.ne', h1mp0.ne']
      ring
    have huInv : u ^ (-(t0 : ℤ)) = (tau / p0) ^ t0 * ((1 - p0) / (1 - tau)) ^ t0 := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow]
      congr 1
      dsimp only [u]
      field_simp [hp0Pos.ne', h1mt.ne', ht0.ne', h1mp0.ne']
    have hNsplit : ((1 - tau) / (1 - p0)) ^ N =
        ((1 - tau) / (1 - p0)) ^ t0 * ((1 - tau) / (1 - p0)) ^ (N - t0) := by
      conv_lhs => rw [show N = t0 + (N - t0) by omega]
      rw [pow_add]
    have hcancel : ((1 - p0) / (1 - tau)) ^ t0 * ((1 - tau) / (1 - p0)) ^ t0 = 1 := by
      rw [← mul_pow]
      have h1 : ((1 - p0) / (1 - tau)) * ((1 - tau) / (1 - p0)) = 1 := by
        field_simp [h1mt.ne', h1mp0.ne']
      rw [h1, one_pow]
    rw [hlin, huInv, hNsplit] at hch
    calc binomLowerTailProbReal N tau t0
        ≤ (tau / p0) ^ t0 * ((1 - p0) / (1 - tau)) ^ t0 *
            (((1 - tau) / (1 - p0)) ^ t0 * ((1 - tau) / (1 - p0)) ^ (N - t0)) := hch
      _ = (tau / p0) ^ t0 * (((1 - p0) / (1 - tau)) ^ t0 * ((1 - tau) / (1 - p0)) ^ t0) *
            ((1 - tau) / (1 - p0)) ^ (N - t0) := by ring
      _ = (tau / p0) ^ t0 * ((1 - tau) / (1 - p0)) ^ (N - t0) := by rw [hcancel, mul_one]

/-- **Soundness of `certifyBinomLowerTailBound` (`certifyBinomLowerTailBound_sound`)**:
Whenever `certifyBinomLowerTailBound N t0 tau targetTailBits prec = true`, the exact binomial
lower-tail probability satisfies `Pr[Bin(N, τ) ≤ t0] ≤ 2^{-targetTailBits}` over `ℝ`. -/
theorem certifyBinomLowerTailBound_sound {N t0 : ℕ} {tau targetTailBits : ℚ} {prec : ℕ}
    (hcert : certifyBinomLowerTailBound N t0 tau targetTailBits prec = true) :
    binomLowerTailProbReal N (tau : ℝ) t0 ≤ (2 : ℝ) ^ (-(targetTailBits : ℝ)) := by
  unfold certifyBinomLowerTailBound at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨ht0Q, ht1Q⟩, hmuQ⟩, htbQ⟩
  have ht0R : (0 : ℝ) < (tau : ℝ) := by exact_mod_cast ht0Q
  have ht1R : (tau : ℝ) < 1 := by exact_mod_cast ht1Q
  have hmuR : (t0 : ℝ) < (N : ℝ) * (tau : ℝ) := by exact_mod_cast hmuQ
  have h1mtQ : (0 : ℚ) < 1 - tau := by linarith
  have h1mtR : (0 : ℝ) < 1 - (tau : ℝ) := by linarith
  have hNne : N ≠ 0 := by
    intro hN0
    subst hN0
    simp only [Nat.cast_zero, zero_mul] at hmuQ
    linarith [Nat.cast_nonneg (α := ℚ) t0]
  have hNPosQ : (0 : ℚ) < (N : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero hNne)
  have hNPosR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hNne)
  have ht0LtN : t0 < N := by
    have hlt : (t0 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast hlt
  have hlog2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htbR : (targetTailBits : ℝ) ≤ (binomKLChernoffNegLog2Lower N t0 tau prec : ℝ) := by
    exact_mod_cast htbQ
  have hbadB : (N == 0 || tau ≤ 0 || tau ≥ 1) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not, not_le]
    exact ⟨⟨hNne, ht0Q⟩, ht1Q⟩
  have hgeB : ¬ ((t0 : ℚ) ≥ (N : ℚ) * tau) := not_le.mpr hmuQ
  set effPrec := prec + Nat.log2 N + 4
  have hExpFromLog : ∀ B : ℝ, 0 < B → (targetTailBits : ℝ) ≤ -(Real.log B / Real.log 2) →
      B ≤ (2 : ℝ) ^ (-(targetTailBits : ℝ)) := by
    intro B hBPos hle
    have hlogLe : Real.log B ≤ Real.log 2 * (-(targetTailBits : ℝ)) := by
      have h1 : Real.log B / Real.log 2 ≤ -(targetTailBits : ℝ) := by linarith
      have h2 := (div_le_iff₀ hlog2Pos).mp h1
      linarith
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc B = Real.exp (Real.log B) := (Real.exp_log hBPos).symm
      _ ≤ Real.exp (Real.log 2 * (-(targetTailBits : ℝ))) := Real.exp_le_exp.mpr hlogLe
  by_cases h0 : t0 = 0
  · subst h0
    rw [lpn_binomial_lower_tail_zero]
    have hBPos : 0 < (1 - (tau : ℝ)) ^ N := pow_pos h1mtR N
    apply hExpFromLog ((1 - (tau : ℝ)) ^ N) hBPos
    refine le_trans htbR ?_
    unfold binomKLChernoffNegLog2Lower
    dsimp only
    rw [ite_eq_right (by simp [hbadB]), ite_eq_right hgeB]
    simp only [beq_self_eq_true, ↓reduceIte, Rat.cast_max, Rat.cast_zero, Rat.cast_mul,
      Rat.cast_natCast]
    have hlogPow : -(Real.log ((1 - (tau : ℝ)) ^ N) / Real.log 2) =
        (N : ℝ) * (-(Real.log (1 - (tau : ℝ)) / Real.log 2)) := by
      rw [Real.log_pow]; ring
    rw [hlogPow]
    apply max_le
    · have hlogNeg : Real.log (1 - (tau : ℝ)) ≤ 0 := Real.log_nonpos h1mtR.le (by linarith)
      have hdivNeg : Real.log (1 - (tau : ℝ)) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlogNeg hlog2Pos.le
      exact mul_nonneg (Nat.cast_nonneg N) (by linarith)
    · have hc := ((Interval.point_contains (1 - tau)).log2 h1mtQ effPrec).neg
      exact mul_le_mul_of_nonneg_left (by simpa using hc.1) (Nat.cast_nonneg N)
  · have hkl := lpn_binomial_lower_tail_kl ht0R ht1R hmuR
    set p0R : ℝ := (t0 : ℝ) / (N : ℝ)
    set B : ℝ := ((tau : ℝ) / p0R) ^ t0 * ((1 - (tau : ℝ)) / (1 - p0R)) ^ (N - t0)
    have ht0PosQ : (0 : ℚ) < (t0 : ℚ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    have ht0PosR : (0 : ℝ) < (t0 : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero h0)
    have hp0PosR : 0 < p0R := div_pos ht0PosR hNPosR
    have hp0Lt1R : p0R < 1 := (div_lt_one hNPosR).mpr (by exact_mod_cast ht0LtN)
    have h1mp0R : 0 < 1 - p0R := by linarith
    have hBPos : 0 < B := mul_pos (pow_pos (div_pos ht0R hp0PosR) t0)
      (pow_pos (div_pos h1mtR h1mp0R) (N - t0))
    refine le_trans hkl (hExpFromLog B hBPos ?_)
    refine le_trans htbR ?_
    unfold binomKLChernoffNegLog2Lower
    dsimp only
    have h0B : (t0 == 0) = false := beq_false_of_ne h0
    rw [ite_eq_right (by simp [hbadB]), ite_eq_right hgeB, ite_eq_right (by simp [h0B])]
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    have hlogB : Real.log B =
        -((t0 : ℝ) * Real.log (p0R / (tau : ℝ)) +
          ((N - t0 : ℕ) : ℝ) * Real.log ((1 - p0R) / (1 - (tau : ℝ)))) := by
      dsimp only [B]
      rw [Real.log_mul (pow_pos (div_pos ht0R hp0PosR) t0).ne'
            (pow_pos (div_pos h1mtR h1mp0R) (N - t0)).ne',
          Real.log_pow, Real.log_pow,
          Real.log_div ht0R.ne' hp0PosR.ne',
          Real.log_div h1mtR.ne' h1mp0R.ne',
          Real.log_div hp0PosR.ne' ht0R.ne',
          Real.log_div h1mp0R.ne' h1mtR.ne']
      ring
    have hnegLog2B : -(Real.log B / Real.log 2) =
        (t0 : ℝ) * (Real.log (p0R / (tau : ℝ)) / Real.log 2) +
        ((N - t0 : ℕ) : ℝ) * (Real.log ((1 - p0R) / (1 - (tau : ℝ))) / Real.log 2) := by
      rw [hlogB]; ring
    rw [hnegLog2B]
    apply max_le
    · -- Nonnegativity of KL divergence (`Gibbs' inequality`): `log B ≤ 0`
      have hA : Real.log ((tau : ℝ) / p0R) ≤ (tau : ℝ) / p0R - 1 :=
        Real.log_le_sub_one_of_pos (div_pos ht0R hp0PosR)
      have hC : Real.log ((1 - (tau : ℝ)) / (1 - p0R)) ≤ (1 - (tau : ℝ)) / (1 - p0R) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos h1mtR h1mp0R)
      have hmulA : (t0 : ℝ) * Real.log ((tau : ℝ) / p0R) ≤ (t0 : ℝ) * ((tau : ℝ) / p0R - 1) :=
        mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg t0)
      have hmulC : ((N - t0 : ℕ) : ℝ) * Real.log ((1 - (tau : ℝ)) / (1 - p0R)) ≤
          ((N - t0 : ℕ) : ℝ) * ((1 - (tau : ℝ)) / (1 - p0R) - 1) :=
        mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg (N - t0))
      have hsubCast : ((N - t0 : ℕ) : ℝ) = (N : ℝ) - (t0 : ℝ) := by
        rw [Nat.cast_sub ht0LtN.le]
      have hsumZero : (t0 : ℝ) * ((tau : ℝ) / p0R - 1) +
          ((N - t0 : ℕ) : ℝ) * ((1 - (tau : ℝ)) / (1 - p0R) - 1) = 0 := by
        rw [hsubCast]
        dsimp only [p0R]
        have h1mp0Eq : 1 - (t0 : ℝ) / (N : ℝ) = ((N : ℝ) - (t0 : ℝ)) / (N : ℝ) := by
          field_simp [hNPosR.ne']
        rw [h1mp0Eq]
        have hNmTNe : (N : ℝ) - (t0 : ℝ) ≠ 0 := by linarith [show (t0 : ℝ) < (N : ℝ) by exact_mod_cast ht0LtN]
        field_simp [ht0PosR.ne', hNPosR.ne', hNmTNe]
        ring
      have hlogBLe0 : Real.log B ≤ 0 := by
        dsimp only [B]
        rw [Real.log_mul (pow_pos (div_pos ht0R hp0PosR) t0).ne'
              (pow_pos (div_pos h1mtR h1mp0R) (N - t0)).ne',
            Real.log_pow, Real.log_pow]
        linarith
      rw [← hnegLog2B]
      have hdivLe0 : Real.log B / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlogBLe0 hlog2Pos.le
      linarith
    · -- Interval soundness for `r1 = p0 / tau` and `r2 = (1 - p0) / (1 - tau)`
      set p0Q : ℚ := (t0 : ℚ) / (N : ℚ)
      have hp0PosQ : (0 : ℚ) < p0Q := div_pos ht0PosQ hNPosQ
      have hp0Lt1Q : p0Q < 1 := (div_lt_one hNPosQ).mpr (by exact_mod_cast ht0LtN)
      have hr1PosQ : (0 : ℚ) < p0Q / tau := div_pos hp0PosQ ht0Q
      have hr2PosQ : (0 : ℚ) < (1 - p0Q) / (1 - tau) := div_pos (by linarith) h1mtQ
      have hc1 := (Interval.point_contains (p0Q / tau)).log2 hr1PosQ effPrec
      have hc2 := (Interval.point_contains ((1 - p0Q) / (1 - tau))).log2 hr2PosQ effPrec
      have hr1Cast : ((p0Q / tau : ℚ) : ℝ) = p0R / (tau : ℝ) := by
        dsimp only [p0Q, p0R]; push_cast; rfl
      have hr2Cast : (((1 - p0Q) / (1 - tau) : ℚ) : ℝ) = (1 - p0R) / (1 - (tau : ℝ)) := by
        dsimp only [p0Q, p0R]; push_cast; rfl
      rw [hr1Cast] at hc1
      rw [hr2Cast] at hc2
      exact add_le_add
        (mul_le_mul_of_nonneg_left hc1.1 (Nat.cast_nonneg t0))
        (mul_le_mul_of_nonneg_left hc2.1 (Nat.cast_nonneg (N - t0)))

/-- Soundness of `findCertifiedWeightFloorForParams`: any returned weight floor `t0` certifies
`Pr[Bin(bigN, tau) ≤ t0] ≤ 2^{-targetTailBits}` for the extracted `(bigN, tau)`. -/
theorem findCertifiedWeightFloorForParams_sound {p : LPNParams} {targetTailBits : ℚ}
    {prec t0 : ℕ}
    (hfind : findCertifiedWeightFloorForParams p targetTailBits prec = some t0) :
    ∃ (bigN : ℕ) (tau : ℚ),
      randomWeightBinomParams p = some (bigN, tau) ∧
      binomLowerTailProbReal bigN (tau : ℝ) t0 ≤ (2 : ℝ) ^ (-(targetTailBits : ℝ)) := by
  unfold findCertifiedWeightFloorForParams at hfind
  cases hrw : randomWeightBinomParams p with
  | none => rw [hrw] at hfind; cases hfind
  | some val =>
    rcases val with ⟨bigN, tau⟩
    rw [hrw] at hfind
    dsimp only at hfind
    by_cases hok : certifyBinomLowerTailBound bigN
        (findCertifiedWeightFloor bigN tau targetTailBits prec) tau targetTailBits prec = true
    · rw [ite_eq_left hok] at hfind
      cases hfind
      exact ⟨bigN, tau, rfl, certifyBinomLowerTailBound_sound hok⟩
    · rw [ite_eq_right hok] at hfind
      cases hfind

/-- **End-to-End Random-Weight LPN Soundness Theorem (`certifyRandomWeightLPN_sound`)**:
Composes `certifyBinomLowerTailBound_sound` with `certifyPrangeUnbounded_sound` (and optionally
`certifyISDUnbounded_sound` / `certifyISDRepSafeUnbounded_sound`) on the conditioned exact-weight
instance `pCond := { p.effectiveCertParams with noise := .exactWeight t0 }`.
Whenever `certifyRandomWeightLPN p t0 targetBits targetTailBits quantum includeISD includeRepSafe ellMax prec = true`:
1. The random weight `W ~ Bin(bigN, tau)` satisfies `Pr[W ≤ t0] ≤ 2^{-targetTailBits}`;
2. Conditioned on `W = t0`, Prange costs `≥ targetBits` across all valid `N'`;
3. If `includeISD = true`, 2-list Stern/Dumer/Peters ISD costs `≥ targetBits` across all `(pw, ell)`;
4. If `includeRepSafe = true`, representation-safe universal ISD costs `≥ targetBits` across all `(pw, ell)` with `ell ≤ ellMax`. -/
theorem certifyRandomWeightLPN_sound {p : LPNParams} {t0 : ℕ} {targetBits targetTailBits : ℚ}
    {quantum includeISD includeRepSafe : Bool} {ellMax prec : ℕ}
    (hcert : certifyRandomWeightLPN p t0 targetBits targetTailBits
      quantum includeISD includeRepSafe ellMax prec = true) :
    ∃ (bigN : ℕ) (tau : ℚ),
      randomWeightBinomParams p = some (bigN, tau) ∧
      binomLowerTailProbReal bigN (tau : ℝ) t0 ≤ (2 : ℝ) ^ (-(targetTailBits : ℝ)) ∧
      let pCond : LPNParams := { p.effectiveCertParams with noise := .exactWeight t0 }
      let pEff := pCond.effectiveCertParams
      let kEff := pEff.regularElimDim
      (∀ N' : ℕ,
        (if pEff.m = 0 then kEff < N'
         else if pEff.isRegular then kEff < N' ∧ N' ≤ pEff.m
         else kEff + pEff.expectedWeight ≤ N' ∧ N' ≤ pEff.m) →
        (targetBits : ℝ) ≤ prangeLog2CostReal pCond N' quantum) ∧
      (includeISD = true →
        ∀ pw ell : ℕ,
          (if pEff.m = 0 then pw ≤ kEff
           else pw ≤ pEff.expectedWeight ∧ pw ≤ kEff + ell ∧
             ell + (pEff.expectedWeight - pw) ≤ pEff.m - kEff) →
          (targetBits : ℝ) ≤ isdLog2CostReal pCond pw ell quantum) ∧
      (includeRepSafe = true →
        ∀ pw ell : ℕ,
          (if pEff.m = 0 then pw ≤ kEff
           else pw ≤ pEff.expectedWeight ∧ pw ≤ kEff + ell ∧
             ell ≤ ellMax ∧ ell + (pEff.expectedWeight - pw) ≤ pEff.m - kEff) →
          (targetBits : ℝ) ≤ isdRepSafeLog2CostReal pCond pw ell quantum) := by
  unfold certifyRandomWeightLPN at hcert
  cases hrw : randomWeightBinomParams p with
  | none => rw [hrw] at hcert; cases hcert
  | some val =>
    rcases val with ⟨bigN, tau⟩
    rw [hrw] at hcert
    dsimp only at hcert
    simp only [Bool.and_eq_true] at hcert
    rcases hcert with ⟨⟨⟨hTail, hPrange⟩, hISD⟩, hRepSafe⟩
    refine ⟨bigN, tau, rfl, certifyBinomLowerTailBound_sound hTail,
      certifyPrangeUnbounded_sound hPrange, ?_, ?_⟩
    · intro hInc
      rw [hInc] at hISD
      exact certifyISDUnbounded_sound hISD
    · intro hRep
      rw [hRep] at hRepSafe
      exact certifyISDRepSafeUnbounded_sound hRepSafe

end

end FormalProof4FHE.LWE.Estimator.LPN
