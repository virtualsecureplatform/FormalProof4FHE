/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.IntervalSoundness
public import FormalProof4FHE.LWE.Estimator.Prob
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-!
# Formal Soundness of Special Functions for LWE Security Estimation

Proves over `ℝ` the interval soundness of every remaining special function used in
`FormalProof4FHE.LWE.Estimator`:
1. `powNatNonneg_contains` and `rpow_contains`
2. `tanhNonneg_contains` and `cothPos_contains`
3. `erfRat_contains` and `erf_contains` (via exact alternating Taylor bounds for `e^{-t²}`
   and exact Mills-ratio bounds for `erfc(x)`)
4. `logGammaHalfPlusOne_contains`, `ballLogVol_contains`, and `logGH_contains`
5. `betaTailNormFactor_contains`, `betaUpperTailFast_contains`, and `betaUpperTail_contains`
   (both the Riemann monotone integral enclosure and the certified exponential tail shortcut).
-/

namespace FormalProof4FHE.LWE.Estimator

open FormalProof4FHE.LWE.Estimator.Interval

noncomputable section

/-! ### `powNatNonneg` and `rpow` -/

theorem powNatNonneg_contains {A : Interval} {x : ℝ}
    (hA : A.Contains x) (k : ℕ) (prec : ℕ := defaultPrec) :
    (powNatNonneg A k prec).Contains (x ^ k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 =>
      rw [powNatNonneg]
      simpa using point_contains (1 : ℚ)
    | 1 =>
      rw [powNatNonneg]
      simpa using hA
    | n + 2 =>
      set m := (n + 2) / 2
      have hm : m < n + 2 := by omega
      have hhalf : (powNatNonneg A m prec).Contains (x ^ m) := ih m hm
      have hsq : (mulRound (powNatNonneg A m prec) (powNatNonneg A m prec) prec).Contains
          (x ^ m * x ^ m) := hhalf.mulRound hhalf prec
      rw [powNatNonneg.eq_def]
      change (if ((n + 2) % 2 == 0) = true then
          mulRound (powNatNonneg A m prec) (powNatNonneg A m prec) prec
        else
          mulRound (mulRound (powNatNonneg A m prec) (powNatNonneg A m prec) prec) A prec).Contains
        (x ^ (n + 2))
      split_ifs with heven
      · have hmod : (n + 2) % 2 = 0 := by simpa using heven
        have h2m : m + m = n + 2 := by omega
        simpa [← pow_add, h2m] using hsq
      · have hmod : (n + 2) % 2 ≠ 0 := by simpa using heven
        have h2m1 : m + m + 1 = n + 2 := by omega
        have hmul := hsq.mulRound hA prec
        simpa [← pow_add, ← pow_succ, h2m1] using hmul

theorem rpow_contains {A B : Interval} {a b : ℝ}
    (hA : A.Contains a) (hB : B.Contains b) (hApos : 0 < A.lo) (prec : ℕ := defaultPrec)
    (hlo : |((mulRound B (log A prec) prec).lo : ℝ)| ≤ 1000000)
    (hhi : |((mulRound B (log A prec) prec).hi : ℝ)| ≤ 1000000) :
    (rpow A B prec).Contains (a ^ b) := by
  have haPos : 0 < a := lt_of_lt_of_le (by exact_mod_cast hApos) hA.1
  have hlog := hA.log hApos prec
  have hmul := hB.mulRound hlog prec
  have hexp := hmul.exp hlo hhi prec
  have hEq : Real.exp (b * Real.log a) = a ^ b := by
    rw [Real.rpow_def_of_pos haPos, mul_comm]
  rwa [hEq] at hexp

/-! ### `tanh` and `coth` -/

/-- Exact real hyperbolic tangent `(exp(2x) - 1) / (exp(2x) + 1)`. -/
def tanhReal (x : ℝ) : ℝ :=
  (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1)

/-- Exact real hyperbolic cotangent `(exp(2x) + 1) / (exp(2x) - 1)`. -/
def cothReal (x : ℝ) : ℝ :=
  (Real.exp (2 * x) + 1) / (Real.exp (2 * x) - 1)

theorem tanhReal_mono {x y : ℝ} (hxy : x ≤ y) : tanhReal x ≤ tanhReal y := by
  unfold tanhReal
  have he1 : 0 < Real.exp (2 * x) := Real.exp_pos _
  have he2 : 0 < Real.exp (2 * y) := Real.exp_pos _
  have hle : Real.exp (2 * x) ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

theorem cothReal_anti {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : cothReal y ≤ cothReal x := by
  unfold cothReal
  have h1 : 1 < Real.exp (2 * x) := Real.one_lt_exp_iff.mpr (by linarith)
  have h2 : 1 < Real.exp (2 * y) := Real.one_lt_exp_iff.mpr (by linarith)
  have hle : Real.exp (2 * x) ≤ Real.exp (2 * y) := Real.exp_le_exp.mpr (by linarith)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem tanhEvalPt_contains {x : ℚ} (hx : 0 ≤ x) (hxHi : (x : ℝ) ≤ 500000) (prec : ℕ) :
    let evalPt (q : ℚ) : Interval :=
      if q ≤ 0 then point 0
      else if 30 ≤ q then
        let eNeg := expRat (-2 * q) prec
        (⟨max 0 (1 - 2 * eNeg.hi), 1⟩ : Interval).roundOut prec
      else
        let e2 := expRat (2 * q) prec
        let e2Lo := max 1 e2.lo
        let e2Hi := max 1 e2.hi
        let loVal := (e2Lo - 1) / (e2Lo + 1)
        let hiVal := (e2Hi - 1) / (e2Hi + 1)
        (⟨loVal, hiVal⟩ : Interval).roundOut prec
    (evalPt x).Contains (tanhReal (x : ℝ)) := by
  dsimp only
  split_ifs with h0 h30
  · have hx0 : x = 0 := le_antisymm h0 hx
    subst hx0
    simp [tanhReal, point, Contains]
  · have hbound : |((-2 * x : ℚ) : ℝ)| ≤ 1000000 := by
      have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      rw [Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, abs_of_nonpos (by linarith)]
      linarith
    have heNeg := expRat_contains (-2 * x) hbound prec
    apply Contains.roundOut
    constructor
    · simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
      apply max_le
      · unfold tanhReal
        have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
        have h1 : 1 ≤ Real.exp (2 * (x : ℝ)) := Real.one_le_exp (by linarith)
        exact div_nonneg (by linarith) (by linarith)
      · unfold tanhReal
        have hePos : 0 < Real.exp (2 * (x : ℝ)) := Real.exp_pos _
        have hinv : Real.exp (-(2 * (x : ℝ))) = (Real.exp (2 * (x : ℝ)))⁻¹ := Real.exp_neg _
        have hhi : Real.exp (-(2 * (x : ℝ))) ≤ ((expRat (-2 * x) prec).hi : ℝ) := by
          simpa [Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, neg_mul] using heNeg.2
        have h1 : 1 - 2 * Real.exp (-(2 * (x : ℝ))) ≤
            (Real.exp (2 * (x : ℝ)) - 1) / (Real.exp (2 * (x : ℝ)) + 1) := by
          rw [hinv, le_div_iff₀ (by linarith)]
          have hmul : (Real.exp (2 * (x : ℝ)))⁻¹ * Real.exp (2 * (x : ℝ)) = 1 :=
            inv_mul_cancel₀ hePos.ne'
          nlinarith [inv_pos.mpr hePos]
        linarith
    · simp only [Rat.cast_one]
      unfold tanhReal
      have hePos : 0 < Real.exp (2 * (x : ℝ)) := Real.exp_pos _
      rw [div_le_one (by linarith)]
      linarith
  · have hxPos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_of_not_ge h0)
    have hxLt : (x : ℝ) < 30 := by exact_mod_cast (lt_of_not_ge h30)
    have hbound : |((2 * x : ℚ) : ℝ)| ≤ 1000000 := by
      rw [Rat.cast_mul, Rat.cast_ofNat, abs_of_pos (by linarith)]
      linarith
    have he2 := expRat_contains (2 * x) hbound prec
    have h1lt : 1 < Real.exp (2 * (x : ℝ)) := Real.one_lt_exp_iff.mpr (by linarith)
    have hlo : (max 1 (expRat (2 * x) prec).lo : ℝ) ≤ Real.exp (2 * (x : ℝ)) := by
      exact max_le h1lt.le (by simpa [Rat.cast_mul, Rat.cast_ofNat] using he2.1)
    have hhi : Real.exp (2 * (x : ℝ)) ≤ (max 1 (expRat (2 * x) prec).hi : ℝ) :=
      le_max_of_le_right (by simpa [Rat.cast_mul, Rat.cast_ofNat] using he2.2)
    have hlo1 : (1 : ℝ) ≤ max 1 ((expRat (2 * x) prec).lo : ℝ) := le_max_left _ _
    have hhi1 : (1 : ℝ) ≤ max 1 ((expRat (2 * x) prec).hi : ℝ) := le_max_left _ _
    apply Contains.roundOut
    unfold tanhReal
    constructor
    · simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_max]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · simp only [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one, Rat.cast_max]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith

theorem tanhNonneg_contains {I : Interval} {x : ℝ}
    (hI : I.Contains x) (hNonneg : 0 ≤ I.lo) (hHi : (I.hi : ℝ) ≤ 500000)
    (prec : ℕ := defaultPrec) :
    (tanhNonneg I prec).Contains (tanhReal x) := by
  have hIhiNonneg : 0 ≤ I.hi := le_trans hNonneg hI.valid
  have hLoBound : (I.lo : ℝ) ≤ 500000 := le_trans (by exact_mod_cast hI.valid) hHi
  have ha := tanhEvalPt_contains hNonneg hLoBound prec
  have hb := tanhEvalPt_contains hIhiNonneg hHi prec
  unfold tanhNonneg
  exact ⟨le_trans ha.1 (tanhReal_mono hI.1), le_trans (tanhReal_mono hI.2) hb.2⟩

private theorem cothEvalPt_contains {x : ℚ} (hx : 0 < x) (hxHi : (x : ℝ) ≤ 500000) (prec : ℕ) :
    let evalPt (q : ℚ) : Interval :=
      if q ≤ 0 then point 1
      else if 30 ≤ q then
        let eNeg := expRat (-2 * q) prec
        (⟨1, 1 + 3 * eNeg.hi⟩ : Interval).roundOut prec
      else
        let e2 := expRat (2 * q) prec
        if e2.lo ≤ 1 then
          (⟨1, (max 1 e2.hi + 1) / (2 * q)⟩ : Interval).roundOut prec
        else
          let loVal := (e2.hi + 1) / (e2.hi - 1)
          let hiVal := (e2.lo + 1) / (e2.lo - 1)
          (⟨loVal, hiVal⟩ : Interval).roundOut prec
    (evalPt x).Contains (cothReal (x : ℝ)) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h1lt : 1 < Real.exp (2 * (x : ℝ)) := Real.one_lt_exp_iff.mpr (by linarith)
  dsimp only
  rw [ite_eq_right (not_le.mpr hx)]
  split_ifs with h30 he2lo
  · have hbound : |((-2 * x : ℚ) : ℝ)| ≤ 1000000 := by
      rw [Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, abs_of_nonpos (by linarith)]
      linarith
    have heNeg := expRat_contains (-2 * x) hbound prec
    have hhi : Real.exp (-(2 * (x : ℝ))) ≤ ((expRat (-2 * x) prec).hi : ℝ) := by
      simpa [Rat.cast_mul, Rat.cast_neg, Rat.cast_ofNat, neg_mul] using heNeg.2
    have hx30 : (30 : ℝ) ≤ (x : ℝ) := by exact_mod_cast h30
    have heBig : (3 : ℝ) ≤ Real.exp (2 * (x : ℝ)) := by
      have h1 : 1 + 2 * (x : ℝ) ≤ Real.exp (2 * (x : ℝ)) := by
        simpa [add_comm] using Real.add_one_le_exp (2 * (x : ℝ))
      linarith
    apply Contains.roundOut
    unfold cothReal
    constructor
    · simp only [Rat.cast_one]
      rw [one_le_div (by linarith)]
      linarith
    · simp only [Rat.cast_add, Rat.cast_one, Rat.cast_mul, Rat.cast_ofNat]
      have hinv : Real.exp (-(2 * (x : ℝ))) = (Real.exp (2 * (x : ℝ)))⁻¹ := Real.exp_neg _
      have hePos : 0 < Real.exp (2 * (x : ℝ)) := by linarith
      have h1 : (Real.exp (2 * (x : ℝ)) + 1) / (Real.exp (2 * (x : ℝ)) - 1) ≤
          1 + 3 * Real.exp (-(2 * (x : ℝ))) := by
        rw [hinv, div_le_iff₀ (by linarith)]
        have hmul : (Real.exp (2 * (x : ℝ)))⁻¹ * Real.exp (2 * (x : ℝ)) = 1 :=
          inv_mul_cancel₀ hePos.ne'
        nlinarith [inv_pos.mpr hePos]
      linarith
  · have hxLt : (x : ℝ) < 30 := by exact_mod_cast (lt_of_not_ge h30)
    have hbound : |((2 * x : ℚ) : ℝ)| ≤ 1000000 := by
      rw [Rat.cast_mul, Rat.cast_ofNat, abs_of_pos (by linarith)]
      linarith
    have he2 := expRat_contains (2 * x) hbound prec
    have hhi : Real.exp (2 * (x : ℝ)) ≤ (max 1 (expRat (2 * x) prec).hi : ℝ) :=
      le_max_of_le_right (by simpa [Rat.cast_mul, Rat.cast_ofNat] using he2.2)
    have hlin : 2 * (x : ℝ) ≤ Real.exp (2 * (x : ℝ)) - 1 := by
      have := Real.add_one_le_exp (2 * (x : ℝ))
      linarith
    apply Contains.roundOut
    unfold cothReal
    constructor
    · simp only [Rat.cast_one]
      rw [one_le_div (by linarith)]
      linarith
    · simp only [Rat.cast_div, Rat.cast_add, Rat.cast_one, Rat.cast_max, Rat.cast_mul, Rat.cast_ofNat]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  · have hxLt : (x : ℝ) < 30 := by exact_mod_cast (lt_of_not_ge h30)
    have hbound : |((2 * x : ℚ) : ℝ)| ≤ 1000000 := by
      rw [Rat.cast_mul, Rat.cast_ofNat, abs_of_pos (by linarith)]
      linarith
    have he2 := expRat_contains (2 * x) hbound prec
    have hloGt : (1 : ℝ) < ((expRat (2 * x) prec).lo : ℝ) := by
      exact_mod_cast (lt_of_not_ge he2lo)
    have hlo : ((expRat (2 * x) prec).lo : ℝ) ≤ Real.exp (2 * (x : ℝ)) := by
      simpa [Rat.cast_mul, Rat.cast_ofNat] using he2.1
    have hhi : Real.exp (2 * (x : ℝ)) ≤ ((expRat (2 * x) prec).hi : ℝ) := by
      simpa [Rat.cast_mul, Rat.cast_ofNat] using he2.2
    apply Contains.roundOut
    unfold cothReal
    constructor
    · simp only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · simp only [Rat.cast_div, Rat.cast_add, Rat.cast_sub, Rat.cast_one]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith

theorem cothPos_contains {I : Interval} {x : ℝ}
    (hI : I.Contains x) (hPos : 0 < I.lo) (hHi : (I.hi : ℝ) ≤ 500000)
    (prec : ℕ := defaultPrec) :
    (cothPos I prec).Contains (cothReal x) := by
  have hIhiPos : 0 < I.hi := lt_of_lt_of_le hPos hI.valid
  have hLoBound : (I.lo : ℝ) ≤ 500000 := le_trans (by exact_mod_cast hI.valid) hHi
  have ha := cothEvalPt_contains hIhiPos hHi prec
  have hb := cothEvalPt_contains hPos hLoBound prec
  have hxPos : 0 < x := lt_of_lt_of_le (by exact_mod_cast hPos) hI.1
  unfold cothPos
  exact ⟨le_trans ha.1 (cothReal_anti hxPos hI.2),
         le_trans (cothReal_anti (by exact_mod_cast hPos) hI.1) hb.2⟩

/-! ### Certified `erf` via Alternating Taylor Bounds and Mills' Ratio -/

/-- Exact real error function `erf(x) = (2 / √π) * ∫_0^x exp(-t²) dt`. -/
def erfReal (x : ℝ) : ℝ :=
  (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))

theorem erfReal_mono {x y : ℝ} (hxy : x ≤ y) : erfReal x ≤ erfReal y := by
  unfold erfReal
  apply mul_le_mul_of_nonneg_left _ (div_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hsub := intervalIntegral.integral_add_adjacent_intervals
    (μ := MeasureTheory.volume) (a := (0 : ℝ)) (b := x) (c := y)
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x y)
  have hnn : 0 ≤ ∫ t in x..y, Real.exp (-(t ^ 2)) :=
    intervalIntegral.integral_nonneg hxy (fun _ _ => (Real.exp_pos _).le)
  linarith

/-- Alternating partial sum `∑_{k=0}^{N} (-u)^k / k!` for `exp(-u)`. -/
def expNegSum (N : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (-u) ^ k / (Nat.factorial k : ℝ)

private theorem hasDerivAt_expNegSum (N : ℕ) (u : ℝ) :
    HasDerivAt (expNegSum (N + 1)) (-expNegSum N u) u := by
  unfold expNegSum
  have hterm : ∀ k ∈ Finset.range (N + 2),
      HasDerivAt (fun x : ℝ => (-x) ^ k / (Nat.factorial k : ℝ))
        (if k = 0 then 0 else -((-u) ^ (k - 1) / (Nat.factorial (k - 1) : ℝ))) u := by
    intro k _
    cases k with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
      exact hasDerivAt_const u (1 : ℝ)
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have h1 : HasDerivAt (fun x : ℝ => (-x) ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * (-u) ^ m * (-1)) u := by
        convert ((hasDerivAt_neg u).pow (m + 1)) using 1
        simp only [Nat.add_sub_cancel]
      have h2 := h1.div_const (Nat.factorial (m + 1) : ℝ)
      convert h2 using 1
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hmf : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      field_simp [hm1, hmf]
  have hsum := HasDerivAt.fun_sum hterm
  convert hsum using 1
  simp only [Finset.sum_range_succ', Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, add_zero,
    Finset.sum_neg_distrib]

/-- **Universal Alternating Taylor Bracket for `exp(-u)`**:
For EVERY `u ≥ 0` and EVERY `N : ℕ`:
- Even `N`: `exp(-u) ≤ ∑_{k=0}^{N} (-u)^k / k!`
- Odd `N`:  `∑_{k=0}^{N} (-u)^k / k! ≤ exp(-u)`. -/
theorem exp_neg_alt_bounds (N : ℕ) :
    ∀ u : ℝ, 0 ≤ u →
      if N % 2 = 0 then Real.exp (-u) ≤ expNegSum N u
      else expNegSum N u ≤ Real.exp (-u) := by
  induction N with
  | zero =>
    intro u hu
    simp only [Nat.zero_mod, ↓reduceIte, expNegSum, zero_add, Finset.range_one,
      Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  | succ m ih =>
    intro u hu
    let f : ℝ → ℝ := fun x => Real.exp (-x) - expNegSum (m + 1) x
    have hf0 : f 0 = 0 := by
      have hs0 : expNegSum (m + 1) 0 = 1 := by
        unfold expNegSum
        rw [Finset.sum_range_succ']
        simp
      simp [f, hs0]
    have hderiv : ∀ x : ℝ, HasDerivAt f (-(Real.exp (-x) - expNegSum m x)) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => Real.exp (-y)) (Real.exp (-x) * (-1)) x :=
        (hasDerivAt_neg x).exp
      have h2 := hasDerivAt_expNegSum m x
      convert h1.sub h2 using 1
      ring
    have hcontF : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hderiv x).continuousAt)
    by_cases hm : m % 2 = 0
    · have hodd : (m + 1) % 2 ≠ 0 := by omega
      rw [ite_eq_right hodd]
      have hmono : MonotoneOn f (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hcontF.continuousOn
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        intro x hx
        rw [(hderiv x).deriv]
        have hxPos : (0 : ℝ) < x := by simpa [interior_Ici] using hx
        have hih := ih x hxPos.le
        rw [ite_eq_left hm] at hih
        linarith
      have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
      rw [hf0] at hle
      dsimp only [f] at hle
      linarith
    · have heven : (m + 1) % 2 = 0 := by omega
      rw [ite_eq_left heven]
      have hanti : AntitoneOn f (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0) hcontF.continuousOn
          (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
        intro x hx
        rw [(hderiv x).deriv]
        have hxPos : (0 : ℝ) < x := by simpa [interior_Ici] using hx
        have hih := ih x hxPos.le
        rw [ite_eq_right hm] at hih
        linarith
      have hge := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hu hu
      rw [hf0] at hge
      dsimp only [f] at hge
      linarith

/-- Closed form of `erfTaylorRaw x n` as a `Finset.sum` over `ℝ`. -/
private theorem erfTaylorRaw_eq_sum (x : ℚ) (n : ℕ) :
    (erfTaylorRaw x n : ℝ) =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (x : ℝ) ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * (k : ℝ) + 1)) := by
  unfold erfTaylorRaw
  suffices h : ∀ (k : ℕ) (acc : ℚ), k ≤ n →
      (erfTaylorRaw.go n (x * x) k (x ^ (2 * k + 1)) (Nat.factorial k) acc : ℝ) =
        (acc : ℝ) + ∑ j ∈ Finset.Ico k n,
          (-1 : ℝ) ^ j * (x : ℝ) ^ (2 * j + 1) /
            ((Nat.factorial j : ℝ) * (2 * (j : ℝ) + 1)) by
    have h0 := h 0 0 (Nat.zero_le n)
    simpa [Nat.Ico_zero_eq_range] using h0
  intro k
  induction hrem : n - k generalizing k with
  | zero =>
    intro acc hk
    have hkn : k = n := by omega
    subst hkn
    rw [erfTaylorRaw.go, ite_eq_left le_rfl]
    simp
  | succ m ih =>
    intro acc hk
    have hlt : k < n := by omega
    rw [erfTaylorRaw.go, ite_eq_right (not_le.mpr hlt)]
    dsimp only
    have hpow : x ^ (2 * k + 1) * (x * x) = x ^ (2 * (k + 1) + 1) := by ring
    have hfac : Nat.factorial k * (k + 1) = Nat.factorial (k + 1) := by
      rw [Nat.factorial_succ, mul_comm]
    rw [hpow, hfac, ih (k + 1) (by omega) _ (by omega)]
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt]
    have hsign : (if (k % 2 == 0) = true then (acc : ℝ) + ((x ^ (2 * k + 1) : ℚ) : ℝ) /
        (((Nat.factorial k * (2 * k + 1) : ℕ) : ℚ) : ℝ)
        else (acc : ℝ) - ((x ^ (2 * k + 1) : ℚ) : ℝ) /
        (((Nat.factorial k * (2 * k + 1) : ℕ) : ℚ) : ℝ)) =
        (acc : ℝ) + (-1 : ℝ) ^ k * (x : ℝ) ^ (2 * k + 1) /
          ((Nat.factorial k : ℝ) * (2 * (k : ℝ) + 1)) := by
      split_ifs with hev
      · have hmod : k % 2 = 0 := by simpa using hev
        have h1 : (-1 : ℝ) ^ k = 1 := by
          obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q := ⟨k / 2, by omega⟩
          simp [pow_mul]
        rw [h1, one_mul]
        push_cast; ring
      · have hmod : k % 2 = 1 := by simp at hev; omega
        have h1 : (-1 : ℝ) ^ k = -1 := by
          obtain ⟨q, rfl⟩ : ∃ q, k = 2 * q + 1 := ⟨k / 2, by omega⟩
          simp [pow_add, pow_mul]
        rw [h1]
        push_cast; ring
    have hite : ((if (k % 2 == 0) = true then
        acc + x ^ (2 * k + 1) / ((Nat.factorial k * (2 * k + 1) : ℕ) : ℚ)
        else acc - x ^ (2 * k + 1) / ((Nat.factorial k * (2 * k + 1) : ℕ) : ℚ) : ℚ) : ℝ) =
      if (k % 2 == 0) = true then (acc : ℝ) + ((x ^ (2 * k + 1) : ℚ) : ℝ) /
        (((Nat.factorial k * (2 * k + 1) : ℕ) : ℚ) : ℝ)
        else (acc : ℝ) - ((x ^ (2 * k + 1) : ℚ) : ℝ) /
        (((Nat.factorial k * (2 * k + 1) : ℕ) : ℚ) : ℝ) := by
      split_ifs <;> push_cast <;> rfl
    rw [hite, hsign]
    ring

private theorem intervalIntegrable_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) MeasureTheory.volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s' hj ih =>
    have h1 : (fun t => ∑ i ∈ insert j s', f i t) = fun t => f j t + ∑ i ∈ s', f i t := by
      ext t; exact Finset.sum_insert hj
    rw [h1]
    exact (hf j (Finset.mem_insert_self j s')).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private theorem integral_finset_sum_real {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ t in a..b, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s' hj ih =>
    have h1 : ∀ t, ∑ i ∈ insert j s', f i t = f j t + ∑ i ∈ s', f i t :=
      fun t => Finset.sum_insert hj
    simp_rw [h1]
    have hint1 := hf j (Finset.mem_insert_self j s')
    have hint2 := intervalIntegrable_finset_sum_real s' f a b
      (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [intervalIntegral.integral_add hint1 hint2,
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)), Finset.sum_insert hj]

private theorem integral_expNegSum (N : ℕ) (x : ℝ) :
    ∫ t in (0 : ℝ)..x, expNegSum N (t ^ 2) =
      ∑ k ∈ Finset.range (N + 1), (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
        ((Nat.factorial k : ℝ) * (2 * (k : ℝ) + 1)) := by
  unfold expNegSum
  rw [integral_finset_sum_real]
  · apply Finset.sum_congr rfl
    intro k _
    have hrew : (fun t : ℝ => (-(t ^ 2)) ^ k / (Nat.factorial k : ℝ)) =
        (fun t : ℝ => ((-1 : ℝ) ^ k / (Nat.factorial k : ℝ)) * t ^ (2 * k)) := by
      ext t
      rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_pow]
    have h0 : (0 : ℝ) ^ (2 * k + 1) = 0 := zero_pow (Nat.succ_ne_zero _)
    rw [h0, sub_zero, Nat.cast_mul, Nat.cast_ofNat]
    have hfac : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    have h2k : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hfac, h2k]
  · intro k _
    exact (by fun_prop : Continuous (fun t : ℝ => (-(t ^ 2)) ^ k / (Nat.factorial k : ℝ))).intervalIntegrable 0 x

/-- **Exact Alternating Bracket for `∫_0^x exp(-t²) dt`**:
For EVERY rational `x ≥ 0`, `erfTaylorRaw x 28 ≤ ∫_0^x exp(-t²) dt ≤ erfTaylorRaw x 29`! -/
theorem erfTaylorRaw_brackets (x : ℚ) (hx : 0 ≤ x) :
    (erfTaylorRaw x 28 : ℝ) ≤ ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-(t ^ 2)) ∧
    ∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-(t ^ 2)) ≤ (erfTaylorRaw x 29 : ℝ) := by
  have hxR : (0 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hcontE : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hcontS : ∀ N : ℕ, Continuous (fun t : ℝ => expNegSum N (t ^ 2)) := by
    intro N; unfold expNegSum; fun_prop
  constructor
  · rw [erfTaylorRaw_eq_sum, ← integral_expNegSum 27 (x : ℝ)]
    apply intervalIntegral.integral_mono_on hxR
      ((hcontS 27).intervalIntegrable 0 (x : ℝ)) (hcontE.intervalIntegrable 0 (x : ℝ))
    intro t _
    have h := exp_neg_alt_bounds 27 (t ^ 2) (sq_nonneg t)
    simpa using h
  · rw [erfTaylorRaw_eq_sum, ← integral_expNegSum 28 (x : ℝ)]
    apply intervalIntegral.integral_mono_on hxR
      (hcontE.intervalIntegrable 0 (x : ℝ)) ((hcontS 28).intervalIntegrable 0 (x : ℝ))
    intro t _
    have h := exp_neg_alt_bounds 28 (t ^ 2) (sq_nonneg t)
    simpa using h

/-- **Exact Mills-Ratio Bounds for `erf(x)`**:
For EVERY `x > 0`:
`1 - exp(-x²) / (x √π) ≤ erfReal x ≤ 1 - (2x / (2x² + 1)) * exp(-x²) / √π`. -/
theorem mills_ratio_bounds {x : ℝ} (hx : 0 < x) :
    1 - Real.exp (-(x ^ 2)) / (x * Real.sqrt Real.pi) ≤ erfReal x ∧
    erfReal x ≤ 1 - (2 * x / (2 * x ^ 2 + 1)) * Real.exp (-(x ^ 2)) / Real.sqrt Real.pi := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
    have h := integral_gaussian_Ioi (1 : ℝ)
    simpa [one_mul, div_one] using h
  have hint0 : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi (0 : ℝ)) := by
    have h := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 by norm_num)
    simpa [one_mul] using h.integrableOn
  have htend : Filter.Tendsto (fun b : ℝ => ∫ t in (0 : ℝ)..b, Real.exp (-(t ^ 2)))
      Filter.atTop (nhds (Real.sqrt Real.pi / 2)) := by
    rw [← hgauss]
    exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 hint0 Filter.tendsto_id
  have hcontE : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  -- Upper bound on tail `∫_x^b exp(-t²) dt ≤ exp(-x²) / (2x)` for all `b ≥ x`
  have htail_le : ∀ b : ℝ, x ≤ b →
      ∫ t in x..b, Real.exp (-(t ^ 2)) ≤ Real.exp (-(x ^ 2)) / (2 * x) := by
    intro b hxb
    have hmono : ∫ t in x..b, Real.exp (-(t ^ 2)) ≤
        ∫ t in x..b, (t / x) * Real.exp (-(t ^ 2)) := by
      apply intervalIntegral.integral_mono_on hxb (hcontE.intervalIntegrable x b)
        ((by fun_prop : Continuous (fun t : ℝ => (t / x) * Real.exp (-(t ^ 2)))).intervalIntegrable x b)
      intro t ht
      have h1 : 1 ≤ t / x := (one_le_div hx).mpr ht.1
      nlinarith [Real.exp_pos (-(t ^ 2))]
    have hftc : ∫ t in x..b, (t / x) * Real.exp (-(t ^ 2)) =
        -(Real.exp (-(b ^ 2)) / (2 * x)) - -(Real.exp (-(x ^ 2)) / (2 * x)) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro t _
        have h1 : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * t)) t := by
          have hpow := (hasDerivAt_pow 2 t).neg
          convert hpow using 1; ring
        have h2 := ((h1.exp).div_const (2 * x)).neg
        convert h2 using 1
        field_simp [hx.ne']
      · exact (by fun_prop : Continuous (fun t : ℝ => (t / x) * Real.exp (-(t ^ 2)))).intervalIntegrable x b
    have heb : 0 ≤ Real.exp (-(b ^ 2)) / (2 * x) := by positivity
    linarith
  -- Lower bound on tail `∫_x^b exp(-t²) dt ≥ (x / (2x²+1)) exp(-x²) - (b / (2b²+1)) exp(-b²)` for all `b ≥ x`
  have htail_ge : ∀ b : ℝ, x ≤ b →
      (x / (2 * x ^ 2 + 1)) * Real.exp (-(x ^ 2)) - (b / (2 * b ^ 2 + 1)) * Real.exp (-(b ^ 2)) ≤
      ∫ t in x..b, Real.exp (-(t ^ 2)) := by
    intro b hxb
    let g : ℝ → ℝ := fun t => -(t / (2 * t ^ 2 + 1)) * Real.exp (-(t ^ 2))
    let g' : ℝ → ℝ := fun t => Real.exp (-(t ^ 2)) * ((4 * t ^ 4 + 4 * t ^ 2 - 1) / (2 * t ^ 2 + 1) ^ 2)
    have hgderiv : ∀ t : ℝ, HasDerivAt g (g' t) t := by
      intro t
      have hden : 2 * t ^ 2 + 1 ≠ 0 := by positivity
      have h1 : HasDerivAt (fun u : ℝ => 2 * u ^ 2 + 1) (4 * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul 2).add_const 1
        convert this using 1
        ring
      have hq : HasDerivAt (fun u : ℝ => u / (2 * u ^ 2 + 1))
          ((1 * (2 * t ^ 2 + 1) - t * (4 * t)) / (2 * t ^ 2 + 1) ^ 2) t :=
        (hasDerivAt_id t).div h1 hden
      have he : HasDerivAt (fun u : ℝ => Real.exp (-(u ^ 2))) (Real.exp (-(t ^ 2)) * (-(2 * t))) t := by
        have hpow := (hasDerivAt_pow 2 t).neg
        have hpow' : HasDerivAt (fun u : ℝ => -(u ^ 2)) (-(2 * t)) t := by
          convert hpow using 1; ring
        exact hpow'.exp
      have hprod := hq.neg.mul he
      convert hprod using 1
      dsimp only [g', Pi.neg_apply]
      field_simp [hden]
      ring
    have hgcont : Continuous g' := by
      unfold g'
      apply Continuous.mul (by fun_prop)
      apply Continuous.div (by fun_prop) (by fun_prop)
      intro t; positivity
    have hftc : ∫ t in x..b, g' t = g b - g x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hgderiv t) (hgcont.intervalIntegrable x b)
    have hmono : ∫ t in x..b, g' t ≤ ∫ t in x..b, Real.exp (-(t ^ 2)) := by
      apply intervalIntegral.integral_mono_on hxb (hgcont.intervalIntegrable x b) (hcontE.intervalIntegrable x b)
      intro t _
      dsimp only [g']
      have hden : 0 < (2 * t ^ 2 + 1) ^ 2 := by positivity
      have hrat : (4 * t ^ 4 + 4 * t ^ 2 - 1) / (2 * t ^ 2 + 1) ^ 2 ≤ 1 := by
        rw [div_le_one hden]; nlinarith
      nlinarith [Real.exp_pos (-(t ^ 2))]
    dsimp only [g] at hftc
    linarith
  -- Pass `b → ∞`
  have htail_upper : Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) ≤
      Real.exp (-(x ^ 2)) / (2 * x) := by
    have hlim : Filter.Tendsto (fun b : ℝ => ∫ t in x..b, Real.exp (-(t ^ 2)))
        Filter.atTop (nhds (Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)))) := by
      have heq : (fun b : ℝ => ∫ t in x..b, Real.exp (-(t ^ 2))) =
          (fun b : ℝ => (∫ t in (0 : ℝ)..b, Real.exp (-(t ^ 2))) - ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))) := by
        ext b
        have h := intervalIntegral.integral_add_adjacent_intervals
          (μ := MeasureTheory.volume)
          (hcontE.intervalIntegrable 0 x) (hcontE.intervalIntegrable x b)
        linarith
      rw [heq]
      exact htend.sub tendsto_const_nhds
    exact le_of_tendsto hlim (Filter.eventually_atTop.mpr ⟨x, htail_le⟩)
  have htail_lower : (x / (2 * x ^ 2 + 1)) * Real.exp (-(x ^ 2)) ≤
      Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) := by
    have hlim : Filter.Tendsto (fun b : ℝ => ∫ t in x..b, Real.exp (-(t ^ 2)))
        Filter.atTop (nhds (Real.sqrt Real.pi / 2 - ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)))) := by
      have heq : (fun b : ℝ => ∫ t in x..b, Real.exp (-(t ^ 2))) =
          (fun b : ℝ => (∫ t in (0 : ℝ)..b, Real.exp (-(t ^ 2))) - ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))) := by
        ext b
        have h := intervalIntegral.integral_add_adjacent_intervals
          (μ := MeasureTheory.volume)
          (hcontE.intervalIntegrable 0 x) (hcontE.intervalIntegrable x b)
        linarith
      rw [heq]
      exact htend.sub tendsto_const_nhds
    have hinv0 : Filter.Tendsto (fun b : ℝ => (1 : ℝ) / b) Filter.atTop (nhds 0) := by
      simpa [one_div] using tendsto_inv_atTop_zero
    have hzero : Filter.Tendsto (fun b : ℝ => (b / (2 * b ^ 2 + 1)) * Real.exp (-(b ^ 2)))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun b : ℝ => (1 : ℝ) / b) ?_ hinv0
      filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with b hb
      rw [Real.norm_of_nonneg (by positivity)]
      have he1 : Real.exp (-(b ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hb1 : b / (2 * b ^ 2 + 1) ≤ 1 / b := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      nlinarith [div_nonneg (show (0 : ℝ) ≤ b by linarith) (show (0 : ℝ) ≤ 2 * b ^ 2 + 1 by positivity)]
    have hlimL : Filter.Tendsto
        (fun b : ℝ => (x / (2 * x ^ 2 + 1)) * Real.exp (-(x ^ 2)) - (b / (2 * b ^ 2 + 1)) * Real.exp (-(b ^ 2)))
        Filter.atTop (nhds ((x / (2 * x ^ 2 + 1)) * Real.exp (-(x ^ 2)) - 0)) :=
      tendsto_const_nhds.sub hzero
    rw [sub_zero] at hlimL
    exact le_of_tendsto_of_tendsto hlimL hlim (Filter.eventually_atTop.mpr ⟨x, htail_ge⟩)
  unfold erfReal
  constructor
  · have hmul := mul_le_mul_of_nonneg_left htail_upper (show 0 ≤ 2 / Real.sqrt Real.pi by positivity)
    have h1 : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by field_simp [hpi.ne']
    have h2 : 2 / Real.sqrt Real.pi * (Real.exp (-(x ^ 2)) / (2 * x)) =
        Real.exp (-(x ^ 2)) / (x * Real.sqrt Real.pi) := by field_simp [hpi.ne', hx.ne']
    linarith
  · have hmul := mul_le_mul_of_nonneg_left htail_lower (show 0 ≤ 2 / Real.sqrt Real.pi by positivity)
    have h1 : 2 / Real.sqrt Real.pi * (Real.sqrt Real.pi / 2) = 1 := by field_simp [hpi.ne']
    have h2 : 2 / Real.sqrt Real.pi * ((x / (2 * x ^ 2 + 1)) * Real.exp (-(x ^ 2))) =
        (2 * x / (2 * x ^ 2 + 1)) * Real.exp (-(x ^ 2)) / Real.sqrt Real.pi := by
      field_simp [hpi.ne']
    linarith

theorem erfReal_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ erfReal x := by
  have h0 : erfReal 0 = 0 := by simp [erfReal]
  rw [← h0]
  exact erfReal_mono hx

theorem erfReal_le_one {x : ℝ} : erfReal x ≤ 1 := by
  by_cases hx : 0 < x
  · have hm := (mills_ratio_bounds hx).2
    have hnn : 0 ≤ (2 * x / (2 * x ^ 2 + 1)) * Real.exp (-(x ^ 2)) / Real.sqrt Real.pi := by positivity
    linarith
  · push Not at hx
    have h0 : erfReal 0 = 0 := by simp [erfReal]
    have hle := erfReal_mono hx
    linarith

private theorem pi_lo_den_le_num : pi.lo.den ≤ pi.lo.num.toNat := by
  have hpi3 : (3 : ℚ) < pi.lo := by norm_num [pi]
  have hdenPos : (0 : ℚ) < (pi.lo.den : ℚ) := by exact_mod_cast pi.lo.pos
  have h1 : (pi.lo.den : ℚ) < (pi.lo.num : ℚ) := by
    have := (lt_div_iff₀ hdenPos).mp (show (1 : ℚ) < (pi.lo.num : ℚ) / (pi.lo.den : ℚ) by
      rw [Rat.num_div_den]; linarith)
    linarith
  have h1Z : (pi.lo.den : ℤ) < pi.lo.num := by exact_mod_cast h1
  omega

private theorem one_le_sqrtPi_lo (prec : ℕ) : (1 : ℚ) ≤ (sqrt pi prec).lo := by
  unfold sqrt sqrtRat
  have hpiPos : ¬ pi.lo ≤ 0 := by norm_num [pi]
  rw [ite_eq_right hpiPos]
  dsimp only
  have hdenPos : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := by positivity
  rw [one_le_div hdenPos]
  have h2 : 2 ^ prec * 2 ^ prec ≤ (pi.lo.num.toNat * (2 ^ prec * 2 ^ prec)) / pi.lo.den := by
    rw [Nat.le_div_iff_mul_le pi.lo.pos]
    calc 2 ^ prec * 2 ^ prec * pi.lo.den = pi.lo.den * (2 ^ prec * 2 ^ prec) := mul_comm _ _
      _ ≤ pi.lo.num.toNat * (2 ^ prec * 2 ^ prec) := Nat.mul_le_mul_right _ pi_lo_den_le_num
  have h3 : 2 ^ prec ≤ Nat.sqrt ((pi.lo.num.toNat * (2 ^ prec * 2 ^ prec)) / pi.lo.den) :=
    Nat.le_sqrt.mpr h2
  exact_mod_cast h3

private theorem sqrtPi_lo_pos (prec : ℕ) : 0 < (sqrt pi prec).lo :=
  lt_of_lt_of_le (by norm_num) (one_le_sqrtPi_lo prec)

theorem erfRat_contains {x : ℚ} (hx : 0 ≤ x) (hxHi : (x : ℝ) ≤ 1000) (prec : ℕ := defaultPrec) :
    (erfRat x prec).Contains (erfReal (x : ℝ)) := by
  unfold erfRat
  split_ifs with h0 h3
  · have hx0 : x = 0 := le_antisymm h0 hx
    subst hx0
    simp [erfReal, point, Contains]
  · have hbr : (⟨erfTaylorRaw x 28, erfTaylorRaw x 29⟩ : Interval).Contains
        (∫ t in (0 : ℝ)..(x : ℝ), Real.exp (-(t ^ 2))) := erfTaylorRaw_brackets x hx
    have hsqrtPi := pi_contains.sqrt (by norm_num [pi]) prec
    have hscale := (ofNat_contains 2).divPos hsqrtPi (sqrtPi_lo_pos prec) prec
    have hraw := hscale.mulRound hbr prec
    have hraw' : (mulRound (divPos (ofNat 2) (sqrt pi prec) prec)
        ⟨erfTaylorRaw x 28, erfTaylorRaw x 29⟩ prec).Contains (erfReal (x : ℝ)) := by
      simpa [erfReal, Nat.cast_ofNat] using hraw
    constructor
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le (erfReal_nonneg (by exact_mod_cast hx)) hraw'.1
    · simp only [Rat.cast_min, Rat.cast_one]
      exact le_min erfReal_le_one hraw'.2
  · have hxGt3 : (3 : ℚ) < x := lt_of_not_ge h3
    have hxPos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (lt_trans (by norm_num) hxGt3)
    have hbound : |((-(x * x) : ℚ) : ℝ)| ≤ 1000000 := by
      rw [Rat.cast_neg, Rat.cast_mul, abs_neg, abs_of_nonneg (mul_self_nonneg _)]
      nlinarith
    have heNeg := expRat_contains (-(x * x)) hbound prec
    have heNeg' : (expRat (-(x * x)) prec).Contains (Real.exp (-((x : ℝ) ^ 2))) := by
      simpa [sq, Rat.cast_neg, Rat.cast_mul] using heNeg
    have hsqrtPi := pi_contains.sqrt (by norm_num [pi]) prec
    have hsqrtPiPos : 0 < (sqrt pi prec).lo := sqrtPi_lo_pos prec
    have hxSqrt := (point_contains x).mulRound hsqrtPi prec
    have hxSqrtPos : 0 < (mulRound (point x) (sqrt pi prec) prec).lo := by
      have hsp1 : (1 : ℚ) ≤ (sqrt pi prec).lo := one_le_sqrtPi_lo prec
      have hmul3 : (3 : ℚ) < (mul (point x) (sqrt pi prec)).lo := by
        rw [mul_of_nonneg (by dsimp [point]; linarith) (by linarith)]
        dsimp only [point]
        nlinarith
      unfold mulRound roundOut floorDyadic
      dsimp only
      set q := (mul (point x) (sqrt pi prec)).lo
      have hq3 : (3 : ℚ) < q := hmul3
      have hnum : (q.den : ℤ) ≤ q.num * ((2 ^ prec : ℕ) : ℤ) := by
        have h1 : (q.den : ℚ) < (q.num : ℚ) := by
          have := (lt_div_iff₀ (show (0 : ℚ) < q.den by exact_mod_cast q.pos)).mp
            (show (1 : ℚ) < q.num / q.den by rw [Rat.num_div_den]; linarith)
          linarith
        have h1Z : (q.den : ℤ) ≤ q.num := by
          have : (q.den : ℤ) < q.num := by exact_mod_cast h1
          omega
        have hpow : (1 : ℤ) ≤ ((2 ^ prec : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
        nlinarith
      have hfdiv : (1 : ℤ) ≤ Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) := by
        have h := Int.mul_fdiv_add_fmod (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ)
        have hmod := Int.fmod_lt_of_pos (q.num * ((2 ^ prec : ℕ) : ℤ)) (Int.natCast_pos.mpr q.pos)
        nlinarith [mul_comm (q.den : ℤ) (Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ))]
      have hnumPos : (0 : ℚ) < (Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) : ℚ) := by
        exact_mod_cast (show (0 : ℤ) < Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) by omega)
      positivity
    have herfcHi := heNeg'.divPos hxSqrt hxSqrtPos prec
    have herfcLo := ((point_contains (2 * x / (2 * x * x + 1))).mulRound heNeg' prec).divPos
      hsqrtPi hsqrtPiPos prec
    have hm := mills_ratio_bounds hxPos
    apply Contains.roundOut
    constructor
    · simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one]
      exact max_le (erfReal_nonneg hxPos.le) (by linarith [herfcHi.2, hm.1])
    · simp only [Rat.cast_min, Rat.cast_one, Rat.cast_sub]
      have hEq : (((2 * x / (2 * x * x + 1) : ℚ) : ℝ) * Real.exp (-((x : ℝ) ^ 2))) / Real.sqrt Real.pi =
          (2 * (x : ℝ) / (2 * (x : ℝ) ^ 2 + 1)) * Real.exp (-((x : ℝ) ^ 2)) / Real.sqrt Real.pi := by
        push_cast; ring
      rw [hEq] at herfcLo
      exact le_min erfReal_le_one (by linarith [herfcLo.1, hm.2])

theorem erf_contains {I : Interval} {x : ℝ}
    (hI : I.Contains x) (hNonneg : 0 ≤ I.lo) (hHi : (I.hi : ℝ) ≤ 1000)
    (prec : ℕ := defaultPrec) :
    (erf I prec).Contains (erfReal x) := by
  have hIhiNonneg : 0 ≤ I.hi := le_trans hNonneg hI.valid
  have hLoBound : (I.lo : ℝ) ≤ 1000 := le_trans (by exact_mod_cast hI.valid) hHi
  have ha := erfRat_contains hNonneg hLoBound prec
  have hb := erfRat_contains hIhiNonneg hHi prec
  unfold erf
  exact ⟨le_trans ha.1 (erfReal_mono hI.1), le_trans (erfReal_mono hI.2) hb.2⟩

/-! ### `logGammaHalfPlusOne`, `ballLogVol`, and `logGH` -/

theorem logGammaHalfPlusOne_contains (d : ℕ) (prec : ℕ := defaultPrec) :
    (logGammaHalfPlusOne d prec).Contains (Real.log (Real.Gamma ((d : ℝ) / 2 + 1))) := by
  unfold logGammaHalfPlusOne
  by_cases hev : d % 2 = 0
  · have hcond : (d % 2 == 0) = true := by simp [hev]
    rw [ite_eq_left hcond]
    set k := d / 2
    have hdk : (d : ℝ) / 2 = (k : ℝ) := by
      have : d = 2 * k := by omega
      rw [this]; push_cast; ring
    rw [hdk, Real.Gamma_nat_eq_factorial]
    have hlogFac : Real.log ((Nat.factorial k : ℕ) : ℝ) =
        ∑ j ∈ Finset.Icc 1 k, Real.log (j : ℝ) := by
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih]
        have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
    rw [hlogFac]
    suffices hgo : ∀ (j : ℕ) (acc : Interval) (val : ℝ), 1 ≤ j → j ≤ k + 1 →
        acc.Contains val →
        (logGammaHalfPlusOne.goEven prec k j acc).Contains
          (val + ∑ i ∈ Finset.Icc j k, Real.log (i : ℝ)) by
      have h0 := hgo 1 (point 0) 0 le_rfl (by omega) (by simpa using point_contains 0)
      simpa using h0
    intro j
    induction hrem : k + 1 - j generalizing j with
    | zero =>
      intro acc val _ hle hacc
      have hgt : j > k := by omega
      rw [logGammaHalfPlusOne.goEven, ite_eq_left hgt]
      have hemp : Finset.Icc j k = ∅ := Finset.Icc_eq_empty (by omega)
      simpa [hemp] using hacc
    | succ m ih =>
      intro acc val hj1 hle hacc
      have hnotgt : ¬ j > k := by omega
      rw [logGammaHalfPlusOne.goEven, ite_eq_right hnotgt]
      have hstep : ((add acc (logRat (j : ℚ) prec)).roundOut defaultPrec).Contains
          (val + Real.log (j : ℝ)) := by
        apply Contains.roundOut
        have hl := logRat_contains (j : ℚ) (by exact_mod_cast (show 0 < j by omega)) prec
        exact hacc.add (by simpa using hl)
      have hrec := ih (j + 1) (by omega) _ (val + Real.log (j : ℝ)) (by omega) (by omega) hstep
      have hIcc : Finset.Icc j k = insert j (Finset.Icc (j + 1) k) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      simpa [add_assoc] using hrec
  · have hcond : (d % 2 == 0) = false := by simp [hev]
    rw [ite_eq_right (by simp [hcond])]
    set k := d / 2
    have hdk : (d : ℝ) / 2 + 1 = (k : ℝ) + 3 / 2 := by
      have : d = 2 * k + 1 := by omega
      rw [this]; push_cast; ring
    rw [hdk]
    have hlogGam : Real.log (Real.Gamma ((k : ℝ) + 3 / 2)) =
        (1 / 2 : ℝ) * Real.log Real.pi +
          ∑ j ∈ Finset.range (k + 1), Real.log (((2 * j + 1 : ℕ) : ℝ) / 2) := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_add, Finset.range_one, Finset.sum_singleton,
          mul_zero, Nat.cast_one]
        have h32 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
        rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
            Real.log_mul (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos).ne',
            Real.log_sqrt Real.pi_pos.le]
        ring
      | succ m ih =>
        have hEq : ((m + 1 : ℕ) : ℝ) + 3 / 2 = ((m : ℝ) + 3 / 2) + 1 := by push_cast; ring
        have hpos : (0 : ℝ) < (m : ℝ) + 3 / 2 := by positivity
        have hGpos : 0 < Real.Gamma ((m : ℝ) + 3 / 2) := Real.Gamma_pos_of_pos hpos
        rw [hEq, Real.Gamma_add_one hpos.ne', Real.log_mul hpos.ne' hGpos.ne', ih]
        conv_rhs => rw [Finset.sum_range_succ]
        have hval : ((2 * (m + 1) + 1 : ℕ) : ℝ) / 2 = (m : ℝ) + 3 / 2 := by push_cast; ring
        rw [hval]
        ring
    rw [hlogGam]
    have hinit : (scaleNonneg (1 / 2) (log pi prec)).Contains ((1 / 2 : ℝ) * Real.log Real.pi) := by
      have hl := pi_contains.log (by norm_num [pi]) prec
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
        hl.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
    suffices hgo : ∀ (j : ℕ) (acc : Interval) (val : ℝ), j ≤ k + 1 →
        acc.Contains val →
        (logGammaHalfPlusOne.goOdd prec k j acc).Contains
          (val + ∑ i ∈ Finset.Ico j (k + 1), Real.log (((2 * i + 1 : ℕ) : ℝ) / 2)) by
      have h0 := hgo 0 _ _ (Nat.zero_le _) hinit
      simpa [Nat.Ico_zero_eq_range] using h0
    intro j
    induction hrem : k + 1 - j generalizing j with
    | zero =>
      intro acc val hle hacc
      have hgt : j > k := by omega
      rw [logGammaHalfPlusOne.goOdd, ite_eq_left hgt]
      have hemp : Finset.Ico j (k + 1) = ∅ := Finset.Ico_eq_empty (by omega)
      simpa [hemp] using hacc
    | succ m ih =>
      intro acc val hle hacc
      have hnotgt : ¬ j > k := by omega
      rw [logGammaHalfPlusOne.goOdd, ite_eq_right hnotgt]
      have hstep : ((add acc (logRat (((2 * j + 1 : ℕ) : ℚ) / 2) prec)).roundOut defaultPrec).Contains
          (val + Real.log (((2 * j + 1 : ℕ) : ℝ) / 2)) := by
        apply Contains.roundOut
        have hl := logRat_contains (((2 * j + 1 : ℕ) : ℚ) / 2) (by positivity) prec
        exact hacc.add (by simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using hl)
      have hrec := ih (j + 1) (by omega) _ (val + Real.log (((2 * j + 1 : ℕ) : ℝ) / 2)) (by omega) hstep
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : j < k + 1)]
      simpa [add_assoc] using hrec

/-- Exact real log-volume of the `d`-dimensional unit Euclidean ball. -/
def ballLogVolReal (d : ℕ) : ℝ :=
  ((d : ℝ) / 2) * Real.log Real.pi - Real.log (Real.Gamma ((d : ℝ) / 2 + 1))

theorem ballLogVol_contains (d : ℕ) (prec : ℕ := defaultPrec) :
    (ballLogVol d prec).Contains (ballLogVolReal d) := by
  unfold ballLogVol ballLogVolReal
  apply Contains.roundOut
  have h1 := (pi_contains.log (by norm_num [pi]) prec).scaleNonneg (by positivity : (0 : ℚ) ≤ (d : ℚ) / 2)
  have h1' : (scaleNonneg ((d : ℚ) / 2) (log pi prec)).Contains (((d : ℝ) / 2) * Real.log Real.pi) := by
    simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h1
  exact h1'.sub (logGammaHalfPlusOne_contains d prec)

/-- Exact real `log_gh(d, logvol)`. -/
def logGHReal (d : ℕ) (logvol : ℝ) : ℝ :=
  if d = 0 then 0
  else if d < 49 then (ghConstant d : ℝ) + logvol / (d : ℝ)
  else (logvol - ballLogVolReal d) / (d : ℝ)

theorem logGH_contains {d : ℕ} {logvolI : Interval} {logvol : ℝ}
    (hvol : logvolI.Contains logvol) (prec : ℕ := defaultPrec) :
    (logGH d logvolI prec).Contains (logGHReal d logvol) := by
  unfold logGH logGHReal
  by_cases hd0 : d = 0
  · subst hd0
    simpa using point_contains 0
  · have hcond : (d == 0) = false := by simp [hd0]
    rw [ite_eq_right (by simp [hcond]), ite_eq_right hd0]
    have hdPos : 0 < (ofNat d).lo := by
      simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (Nat.pos_of_ne_zero hd0))
    split_ifs with h49
    · apply Contains.roundOut
      exact (point_contains (ghConstant d)).add (hvol.divPos (ofNat_contains d) hdPos prec)
    · exact (hvol.sub (ballLogVol_contains d prec)).divPos (ofNat_contains d) hdPos prec

/-! ### Regularized Incomplete Beta (`betaTailNormFactor` and `betaUpperTailFast`) -/

/-- Exact real normalization factor `2 * Γ(k/2) / (√π * Γ((k-1)/2))` (`k ≥ 4`). -/
def betaNormFactorReal (k : ℕ) : ℝ :=
  2 * Real.Gamma ((k : ℝ) / 2) / (Real.sqrt Real.pi * Real.Gamma (((k - 1 : ℕ) : ℝ) / 2))

theorem betaNormFactorReal_pos {k : ℕ} (hk : 4 ≤ k) : 0 < betaNormFactorReal k := by
  unfold betaNormFactorReal
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1Pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have h1 : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.Gamma (((k - 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have h3 : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  positivity

theorem betaTailNormFactor_contains {k : ℕ} (hk : 4 ≤ k) (prec : ℕ := defaultPrec)
    (hlo : |((sub (add (logRat 2 prec) (logGammaHalfPlusOne (k - 2) prec))
        (add (scaleNonneg (1 / 2) (log pi prec)) (logGammaHalfPlusOne (k - 3) prec))).lo : ℝ)| ≤ 1000000)
    (hhi : |((sub (add (logRat 2 prec) (logGammaHalfPlusOne (k - 2) prec))
        (add (scaleNonneg (1 / 2) (log pi prec)) (logGammaHalfPlusOne (k - 3) prec))).hi : ℝ)| ≤ 1000000) :
    (betaTailNormFactor k prec).Contains (betaNormFactorReal k) := by
  unfold betaTailNormFactor
  rw [ite_eq_right (by omega : ¬ k < 4)]
  have hlog2 := logRat_contains 2 (by norm_num) prec
  have hg1 := logGammaHalfPlusOne_contains (k - 2) prec
  have hg2 := logGammaHalfPlusOne_contains (k - 3) prec
  have hpi : (scaleNonneg (1 / 2) (log pi prec)).Contains ((1 / 2 : ℝ) * Real.log Real.pi) := by
    simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      (pi_contains.log (by norm_num [pi]) prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  have hsub := (hlog2.add hg1).sub (hpi.add hg2)
  have hexp := hsub.exp hlo hhi prec
  have hk2 : ((k - 2 : ℕ) : ℝ) / 2 + 1 = (k : ℝ) / 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]; ring
  have hk3 : ((k - 3 : ℕ) : ℝ) / 2 + 1 = ((k - 1 : ℕ) : ℝ) / 2 := by
    rw [Nat.cast_sub (by omega : 3 ≤ k), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_ofNat, Nat.cast_one]; ring
  rw [hk2, hk3] at hexp
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk1Pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hG1 : 0 < Real.Gamma ((k : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hG2 : 0 < Real.Gamma (((k - 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hEq : Real.exp (Real.log ((2 : ℚ) : ℝ) + Real.log (Real.Gamma ((k : ℝ) / 2)) -
      ((1 / 2 : ℝ) * Real.log Real.pi + Real.log (Real.Gamma (((k - 1 : ℕ) : ℝ) / 2)))) =
      betaNormFactorReal k := by
    unfold betaNormFactorReal
    rw [Rat.cast_ofNat, Real.exp_sub, Real.exp_add, Real.exp_add,
        Real.exp_log (by norm_num), Real.exp_log hG1, Real.exp_log hG2,
        show (1 / 2 : ℝ) * Real.log Real.pi = Real.log Real.pi / 2 by ring,
        ← Real.log_sqrt Real.pi_pos.le, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)]
  rwa [hEq] at hexp

/-- Exact regularized incomplete beta `I_u(1/2, (k-1)/2)` for `k ≥ 2` and `u ∈ [0, 1]`. -/
def betaUpperTailReal (k : ℕ) (u : ℝ) : ℝ :=
  if k ≤ 1 then 1
  else if u ≤ 0 then 0
  else if 1 ≤ u then 1
  else if k = 2 then (2 / Real.pi) * Real.arcsin (Real.sqrt u)
  else if k = 3 then Real.sqrt u
  else betaNormFactorReal k *
    ∫ s in (0 : ℝ)..Real.sqrt u, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2)

/-- Wallis normalization identity:
`betaNormFactorReal k * ∫_0^1 (1 - s²)^{(k-3)/2} ds = 1` for every `k ≥ 4`. -/
theorem betaNormFactorReal_mul_integral_one {k : ℕ} (hk : 4 ≤ k) :
    betaNormFactorReal k * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) = 1 := by
  -- Substitute `s = sin θ` (`θ ∈ [0, π/2]`): `∫_0^1 (1 - s²)^{(k-3)/2} ds = ∫_0^{π/2} (cos θ)^{k-2} dθ`.
  have hsubst : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) =
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (k - 2) := by
    have hcontG : Continuous (fun s : ℝ => (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro _; right; positivity
    have hcomp := intervalIntegral.integral_comp_mul_deriv
      (a := (0 : ℝ)) (b := Real.pi / 2)
      (f := Real.sin) (f' := Real.cos)
      (g := fun s : ℝ => (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2))
      (fun θ _ => Real.hasDerivAt_sin θ)
      Real.continuous_cos.continuousOn
      hcontG
    rw [Real.sin_zero, Real.sin_pi_div_two] at hcomp
    rw [← hcomp]
    apply intervalIntegral.integral_congr
    intro θ hθ
    have hcos_nn : 0 ≤ Real.cos θ := by
      rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2)] at hθ
      exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h1sin : 1 - Real.sin θ ^ 2 = Real.cos θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [Function.comp_apply]
    rw [h1sin, ← Real.rpow_natCast (Real.cos θ) 2, ← Real.rpow_mul hcos_nn]
    have hexp : ((2 : ℕ) : ℝ) * (((k - 3 : ℕ) : ℝ) / 2) = ((k - 3 : ℕ) : ℝ) := by
      rw [Nat.cast_ofNat]; ring
    rw [hexp, Real.rpow_natCast]
    have hk2 : k - 2 = (k - 3) + 1 := by omega
    rw [hk2, pow_succ]
  rw [hsubst]
  -- Prove `betaNormFactorReal k * ∫_0^{π/2} cos^{k-2} = 1` by 2-step strong induction on `k ≥ 4`.
  have hwallis : ∀ m : ℕ,
      ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (m + 2) =
        (((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ)) *
          ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ m := by
    intro m
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := Real.pi / 2)
      (u := fun θ => Real.cos θ ^ (m + 1))
      (u' := fun θ => ((m + 1 : ℕ) : ℝ) * Real.cos θ ^ m * (-Real.sin θ))
      (v := Real.sin) (v' := Real.cos)
      (fun θ _ => by
        have h := (Real.hasDerivAt_cos θ).pow (m + 1)
        convert h using 1
        simp only [Nat.add_sub_cancel])
      (fun θ _ => Real.hasDerivAt_sin θ)
      ((by fun_prop : Continuous (fun θ => ((m + 1 : ℕ) : ℝ) * Real.cos θ ^ m * (-Real.sin θ))).intervalIntegrable 0 (Real.pi / 2))
      (Real.continuous_cos.intervalIntegrable 0 (Real.pi / 2))
    simp only [Real.cos_pi_div_two, zero_pow (Nat.succ_ne_zero m), zero_mul,
      Real.sin_zero, mul_zero, sub_self] at hibp
    have hrew1 : (fun θ => Real.cos θ ^ (m + 1) * Real.cos θ) = (fun θ => Real.cos θ ^ (m + 2)) := by
      ext θ; rw [← pow_succ]
    have hrew2 : (fun θ => ((m + 1 : ℕ) : ℝ) * Real.cos θ ^ m * -Real.sin θ * Real.sin θ) =
        (fun θ => -(((m + 1 : ℕ) : ℝ) * (Real.cos θ ^ m - Real.cos θ ^ (m + 2)))) := by
      ext θ
      have hsq : Real.sin θ * Real.sin θ = 1 - Real.cos θ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ, sq (Real.sin θ)]
      calc ((m + 1 : ℕ) : ℝ) * Real.cos θ ^ m * -Real.sin θ * Real.sin θ
          = -(((m + 1 : ℕ) : ℝ) * Real.cos θ ^ m * (Real.sin θ * Real.sin θ)) := by ring
        _ = -(((m + 1 : ℕ) : ℝ) * Real.cos θ ^ m * (1 - Real.cos θ ^ 2)) := by rw [hsq]
        _ = -(((m + 1 : ℕ) : ℝ) * (Real.cos θ ^ m - Real.cos θ ^ (m + 2))) := by
            rw [pow_add]; ring
    rw [hrew1, hrew2, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub
          ((by fun_prop : Continuous (fun θ => Real.cos θ ^ m)).intervalIntegrable 0 (Real.pi / 2))
          ((by fun_prop : Continuous (fun θ => Real.cos θ ^ (m + 2))).intervalIntegrable 0 (Real.pi / 2))] at hibp
    have hpos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
    have hlin : ((m + 2 : ℕ) : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (m + 2) =
        ((m + 1 : ℕ) : ℝ) * ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ m := by
      push_cast at hibp ⊢
      linarith
    rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm]
    exact hlin
  clear hsubst
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hk4 : k = 4
    · subst hk4
      have h0 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 0 = Real.pi / 2 := by simp
      have h2 := hwallis 0
      rw [h0] at h2
      unfold betaNormFactorReal
      rw [show ((4 : ℕ) : ℝ) / 2 = (1 : ℕ) + 1 by norm_num,
          show ((4 - 1 : ℕ) : ℝ) / 2 = (1 / 2 : ℝ) + 1 by norm_num,
          Real.Gamma_nat_eq_factorial 1, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
      simp only [Nat.factorial_one, Nat.cast_one, show (4 - 2 : ℕ) = 2 by rfl, h2]
      have hpi := Real.pi_pos.ne'
      have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      push_cast
      field_simp [hpi, (Real.sqrt_pos.mpr Real.pi_pos).ne']
      linarith
    · by_cases hk5 : k = 5
      · subst hk5
        have h1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ 1 = 1 := by
          simp [integral_cos]
        have h3 := hwallis 1
        rw [h1] at h3
        unfold betaNormFactorReal
        rw [show ((5 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) + 1 by norm_num,
            show ((5 - 1 : ℕ) : ℝ) / 2 = (1 : ℕ) + 1 by norm_num,
            Real.Gamma_add_one (by norm_num),
            show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
            Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
            Real.Gamma_nat_eq_factorial 1]
        simp only [Nat.factorial_one, Nat.cast_one, show (5 - 2 : ℕ) = 3 by rfl, h3]
        have hsq := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        push_cast
        field_simp [hsq]
        ring
      · have hk6 : 6 ≤ k := by omega
        have hrec := ih (k - 2) (by omega) (by omega)
        have hkeq : k - 2 = (k - 4) + 2 := by omega
        rw [hkeq, hwallis (k - 4)]
        have hgam : betaNormFactorReal k =
            ((((k - 4) + 2 : ℕ) : ℝ) / (((k - 4) + 1 : ℕ) : ℝ)) * betaNormFactorReal (k - 2) := by
          unfold betaNormFactorReal
          have h1 : (k : ℝ) / 2 = ((k - 2 : ℕ) : ℝ) / 2 + 1 := by
            rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat]; ring
          have h2 : ((k - 1 : ℕ) : ℝ) / 2 = ((k - 2 - 1 : ℕ) : ℝ) / 2 + 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ k - 2),
                Nat.cast_sub (by omega : 2 ≤ k)]; push_cast; ring
          have hk2Pos : (0 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 2 by omega)
          have hk3Pos : (0 : ℝ) < ((k - 2 - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 2 - 1 by omega)
          have h1ne : ((k - 2 : ℕ) : ℝ) / 2 ≠ 0 := by linarith
          have h2ne : ((k - 2 - 1 : ℕ) : ℝ) / 2 ≠ 0 := by linarith
          rw [h1, h2, Real.Gamma_add_one h1ne, Real.Gamma_add_one h2ne]
          have hnum : (((k - 4) + 2 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) := by
            exact_mod_cast (show (k - 4) + 2 = k - 2 by omega)
          have hden : (((k - 4) + 1 : ℕ) : ℝ) = ((k - 2 - 1 : ℕ) : ℝ) := by
            exact_mod_cast (show (k - 4) + 1 = k - 2 - 1 by omega)
          rw [hnum, hden]
          have hG2 := (Real.Gamma_pos_of_pos (show 0 < ((k - 2 - 1 : ℕ) : ℝ) / 2 by linarith)).ne'
          have hsq := (Real.sqrt_pos.mpr Real.pi_pos).ne'
          field_simp [h1ne, h2ne, hG2, hsq]
        rw [hgam]
        have ha : (((k - 4) + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hb : (((k - 4) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hstep : (((k - 4) + 2 : ℕ) : ℝ) / (((k - 4) + 1 : ℕ) : ℝ) *
            betaNormFactorReal (k - 2) *
            ((((k - 4) + 1 : ℕ) : ℝ) / (((k - 4) + 2 : ℕ) : ℝ) *
              ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (k - 4)) =
            betaNormFactorReal (k - 2) *
              ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ ^ (k - 4) := by
          field_simp [ha, hb]
        rw [hstep]
        have hkeq2 : k - 2 - 2 = k - 4 := by omega
        rwa [hkeq2] at hrec

theorem betaUpperTailReal_mem_Icc (k : ℕ) (u : ℝ) :
    0 ≤ betaUpperTailReal k u ∧ betaUpperTailReal k u ≤ 1 := by
  unfold betaUpperTailReal
  split_ifs with hk1 hu0 hu1 hk2 hk3
  · exact ⟨by norm_num, le_rfl⟩
  · exact ⟨le_rfl, by norm_num⟩
  · exact ⟨by norm_num, le_rfl⟩
  · have huPos : 0 < u := lt_of_not_ge hu0
    have huLt : u < 1 := lt_of_not_ge hu1
    have hsu0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have hsu1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr huLt.le
    constructor
    · exact mul_nonneg (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) Real.pi_pos.le) (Real.arcsin_nonneg.mpr hsu0)
    · have harc : Real.arcsin (Real.sqrt u) ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
      have hmul := mul_le_mul_of_nonneg_left harc (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) Real.pi_pos.le)
      have heq : 2 / Real.pi * (Real.pi / 2) = 1 := by field_simp [Real.pi_pos.ne']
      linarith
  · have huLt : u < 1 := lt_of_not_ge hu1
    exact ⟨Real.sqrt_nonneg u, Real.sqrt_le_one.mpr huLt.le⟩
  · have hk4 : 4 ≤ k := by omega
    have huPos : 0 < u := lt_of_not_ge hu0
    have huLt : u < 1 := lt_of_not_ge hu1
    have hsu0 : 0 ≤ Real.sqrt u := Real.sqrt_nonneg u
    have hsu1 : Real.sqrt u ≤ 1 := Real.sqrt_le_one.mpr huLt.le
    have hnf := betaNormFactorReal_pos hk4
    have hcont : Continuous (fun s : ℝ => (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2)) := by
      apply Continuous.rpow_const (by fun_prop)
      intro _; right; positivity
    constructor
    · apply mul_nonneg hnf.le
      apply intervalIntegral.integral_nonneg hsu0
      intro s hs
      exact Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
    · have hle : ∫ s in (0 : ℝ)..Real.sqrt u, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) ≤
          ∫ s in (0 : ℝ)..1, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) := by
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (μ := MeasureTheory.volume)
          (hcont.intervalIntegrable 0 (Real.sqrt u)) (hcont.intervalIntegrable (Real.sqrt u) 1)
        have hnn : 0 ≤ ∫ s in Real.sqrt u..1, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) := by
          apply intervalIntegral.integral_nonneg hsu1
          intro s hs
          exact Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _
        linarith
      have hmul := mul_le_mul_of_nonneg_left hle hnf.le
      rw [betaNormFactorReal_mul_integral_one hk4] at hmul
      exact hmul

/-- **Exact Soundness of `betaUpperTailFast`**:
Proves that `betaUpperTailFast k normFactor u steps prec` encloses `betaUpperTailReal k uReal`,
covering ALL branches (`k ≤ 1`, `u ≤ 0`, `u ≥ 1`, `k = 2`, `k = 3`, the certified exponential
tail shortcut for `exponentLo ≥ 36`, and the monotone Riemann sum enclosure for `k ≥ 4`)! -/
theorem betaUpperTailFast_contains {k steps : ℕ} {normFactor u : Interval} {uReal : ℝ}
    (hsteps : 0 < steps)
    (hu : u.Contains uReal)
    (hnf : 4 ≤ k → normFactor.Contains (betaNormFactorReal k))
    (hexpBound : 4 ≤ k → u.lo * ((k - 3 : ℕ) : ℚ) / 2 ≥ 36 →
      |((-(u.lo * ((k - 3 : ℕ) : ℚ) / 2) : ℚ) : ℝ)| ≤ 1000000)
    (prec : ℕ := defaultPrec) :
    (betaUpperTailFast k normFactor u steps prec).Contains (betaUpperTailReal k uReal) := by
  unfold betaUpperTailFast
  by_cases hk1 : k ≤ 1
  · rw [ite_eq_left hk1]; unfold betaUpperTailReal; rw [ite_eq_left hk1]; simpa using point_contains 1
  rw [ite_eq_right hk1]
  by_cases huHi0 : u.hi ≤ 0
  · rw [ite_eq_left huHi0]
    have hu0 : uReal ≤ 0 := le_trans hu.2 (by exact_mod_cast huHi0)
    unfold betaUpperTailReal; rw [ite_eq_right hk1, ite_eq_left hu0]; simpa using point_contains 0
  rw [ite_eq_right huHi0]
  by_cases huLo1 : 1 ≤ u.lo
  · rw [ite_eq_left huLo1]
    have hu1 : 1 ≤ uReal := le_trans (by exact_mod_cast huLo1) hu.1
    unfold betaUpperTailReal
    rw [ite_eq_right hk1, ite_eq_right (by linarith), ite_eq_left hu1]; simpa using point_contains 1
  rw [ite_eq_right huLo1]
  by_cases hk2 : k = 2
  · subst hk2
    rw [ite_eq_left (by decide : (2 == 2) = true)]
    have hmem := betaUpperTailReal_mem_Icc 2 uReal
    refine ⟨?_, by simpa using hmem.2⟩
    simp only [Rat.cast_max, Rat.cast_zero]
    apply max_le hmem.1
    by_cases hu0 : uReal ≤ 0
    · have hlo0 : u.lo ≤ 0 := by
        have : (u.lo : ℝ) ≤ 0 := le_trans hu.1 hu0
        exact_mod_cast this
      have hmax0 : max (0 : ℚ) u.lo = 0 := max_eq_left hlo0
      have hsqrt0 : (sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec).lo = 0 := by
        simp [sqrt, sqrtRat, hmax0, point]
      have h0le : (0 : ℚ) ≤ min 1 u.hi := le_min (by norm_num) (le_of_lt (lt_of_not_ge huHi0))
      have hsr := sqrtRat_contains (min 1 u.hi) h0le prec
      have hsqPos : (0 : ℝ) ≤ ((sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec).hi : ℝ) :=
        le_trans (Real.sqrt_nonneg _) hsr.2
      have h0 : (scaleNonneg 2 (sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec)).Contains 0 := by
        refine ⟨by simp [scaleNonneg, hsqrt0], ?_⟩
        unfold scaleNonneg; dsimp only; push_cast; linarith
      have hd := h0.divPos pi_contains (by norm_num [pi]) prec
      have hle0 : ((divPos (scaleNonneg 2 (sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec)) pi prec).lo : ℝ) ≤ 0 := by
        simpa [zero_div] using hd.1
      linarith
    · by_cases hu1 : 1 ≤ uReal
      · have hcl : (⟨max 0 u.lo, min 1 u.hi⟩ : Interval).Contains 1 := by
          refine ⟨?_, ?_⟩
          · simp only [Rat.cast_max, Rat.cast_zero]
            exact max_le (by norm_num) (le_of_lt (by exact_mod_cast (lt_of_not_ge huLo1)))
          · simp only [Rat.cast_min, Rat.cast_one]
            exact le_min le_rfl (le_trans hu1 hu.2)
        have hsu := hcl.sqrt (le_max_left 0 _) prec
        have hd := (hsu.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)).divPos pi_contains (by norm_num [pi]) prec
        have h2pi : (2 : ℝ) * Real.sqrt 1 / Real.pi ≤ 1 := by
          rw [Real.sqrt_one, mul_one, div_le_one Real.pi_pos]
          exact le_trans (by norm_num) Real.pi_gt_d6.le
        have hval : betaUpperTailReal 2 uReal = 1 := by
          unfold betaUpperTailReal; simp [hu0, hu1]
        rw [hval]
        exact le_trans hd.1 (by simpa [Rat.cast_ofNat] using h2pi)
      · have hcl : (⟨max 0 u.lo, min 1 u.hi⟩ : Interval).Contains uReal := by
          refine ⟨?_, ?_⟩
          · simp only [Rat.cast_max, Rat.cast_zero]; exact max_le (le_of_lt (lt_of_not_ge hu0)) hu.1
          · simp only [Rat.cast_min, Rat.cast_one]; exact le_min (le_of_lt (lt_of_not_ge hu1)) hu.2
        have hsu := hcl.sqrt (le_max_left 0 _) prec
        have hd := (hsu.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)).divPos pi_contains (by norm_num [pi]) prec
        have harc : Real.sqrt uReal ≤ Real.arcsin (Real.sqrt uReal) := by
          have h0 : 0 ≤ Real.sqrt uReal := Real.sqrt_nonneg _
          have h1 : Real.sqrt uReal ≤ 1 := Real.sqrt_le_one.mpr (le_of_lt (lt_of_not_ge hu1))
          have hsin := Real.sin_le (Real.arcsin_nonneg.mpr h0)
          rw [Real.sin_arcsin (by linarith) h1] at hsin
          exact hsin
        have hval : betaUpperTailReal 2 uReal = (2 / Real.pi) * Real.arcsin (Real.sqrt uReal) := by
          unfold betaUpperTailReal; simp [hu0, hu1]
        rw [hval]
        have h2 : (2 : ℝ) * Real.sqrt uReal / Real.pi ≤ (2 / Real.pi) * Real.arcsin (Real.sqrt uReal) := by
          rw [mul_div_right_comm]
          exact mul_le_mul_of_nonneg_left harc (div_nonneg (by norm_num) Real.pi_pos.le)
        exact le_trans (by simpa [Rat.cast_ofNat] using hd.1) h2
  rw [ite_eq_right (by simp [hk2])]
  by_cases hk3 : k = 3
  · subst hk3
    rw [ite_eq_left (by decide : (3 == 3) = true)]
    have hcl : (⟨max 0 u.lo, min 1 u.hi⟩ : Interval).Contains (max 0 (min 1 uReal)) := by
      refine ⟨?_, ?_⟩
      · simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le (le_max_left _ _) (le_max_of_le_right (le_min (le_of_lt (by exact_mod_cast (lt_of_not_ge huLo1))) hu.1))
      · simp only [Rat.cast_min, Rat.cast_one]
        exact le_min (max_le (by norm_num) (min_le_left _ _))
          (max_le (le_of_lt (by exact_mod_cast (lt_of_not_ge huHi0))) (le_trans (min_le_right _ _) hu.2))
    have hsu := hcl.sqrt (le_max_left 0 _) prec
    have hEq : Real.sqrt (max 0 (min 1 uReal)) = betaUpperTailReal 3 uReal := by
      unfold betaUpperTailReal
      by_cases hu0 : uReal ≤ 0
      · simp [hu0, min_eq_right (le_trans hu0 (show (0 : ℝ) ≤ 1 by norm_num))]
      · by_cases hu1 : 1 ≤ uReal
        · simp [hu0, hu1]
        · have h0 : 0 ≤ uReal := le_of_lt (lt_of_not_ge hu0)
          have h1 : uReal ≤ 1 := le_of_lt (lt_of_not_ge hu1)
          simp [hu0, hu1, min_eq_right h1, max_eq_right h0]
    rwa [hEq] at hsu
  rw [ite_eq_right (by simp [hk3])]
  -- Main case: `k ≥ 4`
  have hk4 : 4 ≤ k := by omega
  have hnfC := hnf hk4
  have hnfPos := betaNormFactorReal_pos hk4
  have hmem := betaUpperTailReal_mem_Icc k uReal
  dsimp only
  by_cases hexp36 : u.lo * ((k - 3 : ℕ) : ℚ) / 2 ≥ 36
  · rw [ite_eq_left hexp36]
    refine ⟨?_, by simpa using hmem.2⟩
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one]
    apply max_le hmem.1
    have huLoPos : (0 : ℚ) < u.lo := by
      have hk3pos : (0 : ℚ) < ((k - 3 : ℕ) : ℚ) := by exact_mod_cast (show 0 < k - 3 by omega)
      nlinarith
    have huPos : 0 < uReal := lt_of_lt_of_le (by exact_mod_cast huLoPos) hu.1
    by_cases hu1 : 1 ≤ uReal
    · have hval : betaUpperTailReal k uReal = 1 := by
        unfold betaUpperTailReal; simp [show ¬ k ≤ 1 by omega, show ¬ uReal ≤ 0 by linarith, hu1]
      rw [hval]
      have heC := expRat_contains (-(u.lo * ((k - 3 : ℕ) : ℚ) / 2)) (hexpBound hk4 hexp36) prec
      have htailC := hnfC.mulRound heC prec
      have htailPos : 0 ≤ ((mulRound normFactor (expRat (-(u.lo * ((k - 3 : ℕ) : ℚ) / 2)) prec) prec).hi : ℝ) :=
        le_trans (mul_nonneg hnfPos.le (Real.exp_pos _).le) htailC.2
      linarith
    · have huLt : uReal < 1 := lt_of_not_ge hu1
      have hsu1 : Real.sqrt uReal ≤ 1 := Real.sqrt_le_one.mpr huLt.le
      have hval : betaUpperTailReal k uReal =
          1 - betaNormFactorReal k * ∫ s in Real.sqrt uReal..1, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) := by
        unfold betaUpperTailReal
        rw [ite_eq_right (by omega), ite_eq_right (by linarith), ite_eq_right hu1,
            ite_eq_right (by omega), ite_eq_right (by omega)]
        have hcont : Continuous (fun s : ℝ => (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2)) := by
          apply Continuous.rpow_const (by fun_prop); intro _; right; positivity
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (μ := MeasureTheory.volume)
          (hcont.intervalIntegrable 0 (Real.sqrt uReal)) (hcont.intervalIntegrable (Real.sqrt uReal) 1)
        have hone := betaNormFactorReal_mul_integral_one hk4
        rw [← hadd, mul_add] at hone
        linarith
      rw [hval]
      have htail_le : ∫ s in Real.sqrt uReal..1, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) ≤
          Real.exp (-((u.lo : ℝ) * ((k - 3 : ℕ) : ℝ) / 2)) := by
        have hcont : Continuous (fun s : ℝ => (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2)) := by
          apply Continuous.rpow_const (by fun_prop); intro _; right; positivity
        have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hsu1
          (hcont.intervalIntegrable (Real.sqrt uReal) 1)
          (continuous_const.intervalIntegrable (Real.sqrt uReal) 1)
          (fun s hs => by
            have h1s2 : 1 - s ^ 2 ≤ Real.exp (-(s ^ 2)) := by
              simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(s ^ 2))
            have hnn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2, Real.sqrt_nonneg uReal]
            have hr1 : (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) ≤
                (Real.exp (-(s ^ 2))) ^ (((k - 3 : ℕ) : ℝ) / 2) :=
              Real.rpow_le_rpow hnn h1s2 (by positivity)
            rw [← Real.exp_mul] at hr1
            have hs2 : (u.lo : ℝ) ≤ s ^ 2 := by
              have hsu : Real.sqrt uReal ≤ s := hs.1
              have hsq : uReal ≤ s ^ 2 := by
                rw [← Real.sq_sqrt huPos.le]
                exact sq_le_sq' (by linarith [Real.sqrt_nonneg uReal]) hsu
              exact le_trans hu.1 hsq
            have hexp_le : Real.exp (-(s ^ 2) * (((k - 3 : ℕ) : ℝ) / 2)) ≤
                Real.exp (-((u.lo : ℝ) * ((k - 3 : ℕ) : ℝ) / 2)) := by
              apply Real.exp_le_exp.mpr
              have : (0 : ℝ) ≤ ((k - 3 : ℕ) : ℝ) / 2 := by positivity
              nlinarith
            exact le_trans hr1 hexp_le)
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hlen : 1 - Real.sqrt uReal ≤ 1 := by linarith [Real.sqrt_nonneg uReal]
        exact le_trans hmono (by nlinarith [Real.exp_pos (-((u.lo : ℝ) * ((k - 3 : ℕ) : ℝ) / 2))])
      have heC := expRat_contains (-(u.lo * ((k - 3 : ℕ) : ℚ) / 2)) (hexpBound hk4 hexp36) prec
      have htailC := hnfC.mulRound heC prec
      have hprod_le : betaNormFactorReal k * ∫ s in Real.sqrt uReal..1, (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) ≤
          ((mulRound normFactor (expRat (-(u.lo * ((k - 3 : ℕ) : ℚ) / 2)) prec) prec).hi : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left htail_le hnfPos.le
        have h2 : betaNormFactorReal k * Real.exp (-((u.lo : ℝ) * ((k - 3 : ℕ) : ℝ) / 2)) ≤
            ((mulRound normFactor (expRat (-(u.lo * ((k - 3 : ℕ) : ℚ) / 2)) prec) prec).hi : ℝ) := by
          simpa [Rat.cast_neg, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using htailC.2
        linarith
      linarith
  · rw [ite_eq_right hexp36]
    let f : ℝ → ℝ := fun s => (1 - s ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2)
    have hf_cont : Continuous f := by
      apply Continuous.rpow_const (by fun_prop); intro _; right; positivity
    have hf_anti : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ 1 → f s₂ ≤ f s₁ := by
      intro s₁ s₂ h0 h12 h21
      apply Real.rpow_le_rpow (by nlinarith) (by nlinarith) (by positivity)
    let evalF (s : ℚ) : Interval :=
      if 1 ≤ s then point 0
      else
        let base := point (1 - s * s)
        if k % 2 == 1 then powNatNonneg base ((k - 3) / 2) prec
        else mulRound (powNatNonneg base ((k - 4) / 2) prec) (sqrt base prec) prec
    have hevalF : ∀ s : ℚ, 0 ≤ s → s ≤ 1 → (evalF s).Contains (f (s : ℝ)) := by
      intro s hs0 hs1
      dsimp only [evalF, f]
      by_cases h1 : 1 ≤ s
      · rw [ite_eq_left h1]
        have hsEq : s = 1 := le_antisymm hs1 h1
        subst hsEq
        have hk3Pos : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 3 by omega)
        have hne : (((k - 3 : ℕ) : ℝ) / 2) ≠ 0 := by linarith
        simpa [Real.zero_rpow hne] using point_contains 0
      · rw [ite_eq_right h1]
        have hbase : (point (1 - s * s)).Contains (1 - (s : ℝ) ^ 2) := by
          simpa [sq, Rat.cast_sub, Rat.cast_one, Rat.cast_mul] using point_contains (1 - s * s)
        by_cases hodd : k % 2 = 1
        · rw [ite_eq_left (by simp [hodd])]
          have hpow := powNatNonneg_contains hbase ((k - 3) / 2) prec
          have hEq : (((k - 3 : ℕ) : ℝ) / 2) = (((k - 3) / 2 : ℕ) : ℝ) := by
            have hkdiv : k - 3 = 2 * ((k - 3) / 2) := by omega
            conv_lhs => rw [hkdiv]
            push_cast; ring
          rw [hEq, Real.rpow_natCast]
          exact hpow
        · rw [ite_eq_right (by simp [hodd])]
          have hbaseNN : 0 ≤ (point (1 - s * s)).lo := by
            dsimp only [point]; nlinarith
          have hpow := powNatNonneg_contains hbase ((k - 4) / 2) prec
          have hsq := hbase.sqrt hbaseNN prec
          have hmul := hpow.mulRound hsq prec
          have hnn : 0 ≤ 1 - (s : ℝ) ^ 2 := by
            have hs0R : (0 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs0
            have hs1R : (s : ℝ) ≤ 1 := by exact_mod_cast hs1
            nlinarith
          have hEq : (1 - (s : ℝ) ^ 2) ^ (((k - 4) / 2 : ℕ)) * Real.sqrt (1 - (s : ℝ) ^ 2) =
              (1 - (s : ℝ) ^ 2) ^ (((k - 3 : ℕ) : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
                ← Real.rpow_add_of_nonneg hnn (by positivity) (by positivity)]
            congr 1
            have hkdiv : k - 3 = 2 * ((k - 4) / 2) + 1 := by omega
            conv_rhs => rw [hkdiv]
            push_cast; ring
          rwa [hEq] at hmul
    -- Riemann sum soundness for any `a ≥ 0`
    have hintBound : ∀ a : ℚ, 0 ≤ a →
        (if a ≤ 0 then point 0
         else
           let aClamped := min 1 a
           let h := aClamped / (steps : ℚ)
           betaUpperTailFast.go steps evalF h 0 0 0).Contains
          (∫ s in (0 : ℝ)..(min 1 (a : ℝ)), f s) := by
      intro a ha0
      split_ifs with haLe0
      · have haEq : a = 0 := le_antisymm haLe0 ha0
        subst haEq
        simpa using point_contains 0
      · set aC : ℚ := min 1 a
        have haC0 : 0 ≤ aC := le_min (by norm_num) ha0
        have haC1 : aC ≤ 1 := min_le_left _ _
        set h : ℚ := aC / (steps : ℚ)
        have hh0 : (0 : ℝ) ≤ (h : ℝ) := by
          have : (0 : ℚ) ≤ h := div_nonneg haC0 (Nat.cast_nonneg _)
          exact_mod_cast this
        have hstepsR : (steps : ℝ) ≠ 0 := by exact_mod_cast hsteps.ne'
        have hEqEnd : (steps : ℝ) * (h : ℝ) = min 1 (a : ℝ) := by
          have : (h : ℝ) = min 1 (a : ℝ) / (steps : ℝ) := by
            simp [h, aC, Rat.cast_div, Rat.cast_min, Rat.cast_one, Rat.cast_natCast]
          rw [this, mul_div_cancel₀ _ hstepsR]
        suffices hgo : ∀ (i : ℕ) (loAcc hiAcc : ℚ), i ≤ steps →
            ((loAcc : ℝ) * (h : ℝ) ≤ ∫ s in (0 : ℝ)..((i : ℝ) * (h : ℝ)), f s ∧
             ∫ s in (0 : ℝ)..((i : ℝ) * (h : ℝ)), f s ≤ (hiAcc : ℝ) * (h : ℝ)) →
            (betaUpperTailFast.go steps evalF h i loAcc hiAcc).Contains
              (∫ s in (0 : ℝ)..((steps : ℝ) * (h : ℝ)), f s) by
          rw [← hEqEnd]
          exact hgo 0 0 0 (Nat.zero_le _) (by simp)
        intro i
        induction hrem : steps - i generalizing i with
        | zero =>
          intro loAcc hiAcc hi hinv
          have hieq : i = steps := by omega
          subst hieq
          rw [betaUpperTailFast.go, ite_eq_left le_rfl]
          simpa [Contains, Rat.cast_mul] using hinv
        | succ m ih =>
          intro loAcc hiAcc hi hinv
          have hilt : i < steps := by omega
          rw [betaUpperTailFast.go, ite_eq_right (not_le.mpr hilt)]
          have hi0 : (0 : ℚ) ≤ (i : ℚ) * h := mul_nonneg (Nat.cast_nonneg _) (div_nonneg haC0 (Nat.cast_nonneg _))
          have hi1_le : ((i + 1 : ℕ) : ℚ) * h ≤ 1 := by
            have hle : ((i + 1 : ℕ) : ℚ) ≤ (steps : ℚ) := by exact_mod_cast (show i + 1 ≤ steps by omega)
            have hsPos : (0 : ℚ) < (steps : ℚ) := by exact_mod_cast hsteps
            calc ((i + 1 : ℕ) : ℚ) * (aC / (steps : ℚ))
                ≤ (steps : ℚ) * (aC / (steps : ℚ)) :=
                  mul_le_mul_of_nonneg_right hle (div_nonneg haC0 hsPos.le)
              _ = aC := mul_div_cancel₀ _ hsPos.ne'
              _ ≤ 1 := haC1
          have hi_le : (i : ℚ) * h ≤ 1 := le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ i) (div_nonneg haC0 (Nat.cast_nonneg _))) hi1_le
          have hi1_0 : (0 : ℚ) ≤ ((i + 1 : ℕ) : ℚ) * h := mul_nonneg (Nat.cast_nonneg _) (div_nonneg haC0 (Nat.cast_nonneg _))
          have hL := hevalF ((i : ℚ) * h) hi0 hi_le
          have hR := hevalF (((i + 1 : ℕ) : ℚ) * h) hi1_0 hi1_le
          have hsub : (i : ℝ) * (h : ℝ) ≤ ((i + 1 : ℕ) : ℝ) * (h : ℝ) := by push_cast; nlinarith
          have hstep_lo : ((evalF (((i + 1 : ℕ) : ℚ) * h)).lo : ℝ) * (h : ℝ) ≤
              ∫ s in ((i : ℝ) * (h : ℝ))..(((i + 1 : ℕ) : ℝ) * (h : ℝ)), f s := by
            have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hsub
              (continuous_const.intervalIntegrable _ _)
              (hf_cont.intervalIntegrable _ _)
              (fun s hs => le_trans (by simpa [Rat.cast_mul, Rat.cast_natCast] using hR.1)
                (hf_anti s (((i + 1 : ℕ) : ℝ) * (h : ℝ)) (le_trans (by exact_mod_cast hi0) hs.1)
                  hs.2 (by exact_mod_cast hi1_le)))
            rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
            have hdiff : ((i + 1 : ℕ) : ℝ) * (h : ℝ) - (i : ℝ) * (h : ℝ) = (h : ℝ) := by push_cast; ring
            rw [hdiff, show ((i : ℚ) + 1) = ((i + 1 : ℕ) : ℚ) by push_cast; ring] at hmono
            linarith [mul_comm (h : ℝ) ((evalF (((i + 1 : ℕ) : ℚ) * h)).lo : ℝ)]
          have hstep_hi : ∫ s in ((i : ℝ) * (h : ℝ))..(((i + 1 : ℕ) : ℝ) * (h : ℝ)), f s ≤
              ((evalF ((i : ℚ) * h)).hi : ℝ) * (h : ℝ) := by
            have hmono := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hsub
              (hf_cont.intervalIntegrable _ _)
              (continuous_const.intervalIntegrable _ _)
              (fun s hs => le_trans
                (hf_anti ((i : ℝ) * (h : ℝ)) s (by exact_mod_cast hi0) hs.1
                  (le_trans hs.2 (by exact_mod_cast hi1_le)))
                (by simpa [Rat.cast_mul, Rat.cast_natCast] using hL.2))
            rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
            have hdiff : ((i + 1 : ℕ) : ℝ) * (h : ℝ) - (i : ℝ) * (h : ℝ) = (h : ℝ) := by push_cast; ring
            rw [hdiff] at hmono
            linarith [mul_comm (h : ℝ) ((evalF ((i : ℚ) * h)).hi : ℝ)]
          have hadd := intervalIntegral.integral_add_adjacent_intervals
            (μ := MeasureTheory.volume)
            (hf_cont.intervalIntegrable 0 ((i : ℝ) * (h : ℝ)))
            (hf_cont.intervalIntegrable ((i : ℝ) * (h : ℝ)) (((i + 1 : ℕ) : ℝ) * (h : ℝ)))
          dsimp only
          apply ih (i + 1) (by omega) _ _ (by omega)
          rw [← hadd]
          constructor
          · simp only [Rat.cast_add]; linarith
          · simp only [Rat.cast_add]; linarith
    -- Combine `[intLo, intHi]` with `normFactor`
    have hcl : (⟨max 0 u.lo, min 1 u.hi⟩ : Interval).Contains (max 0 (min 1 uReal)) := by
      refine ⟨?_, ?_⟩
      · simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le (le_max_left _ _) (le_max_of_le_right (le_min (le_of_lt (by exact_mod_cast (lt_of_not_ge huLo1))) hu.1))
      · simp only [Rat.cast_min, Rat.cast_one]
        exact le_min (max_le (by norm_num) (min_le_left _ _))
          (max_le (le_of_lt (by exact_mod_cast (lt_of_not_ge huHi0))) (le_trans (min_le_right _ _) hu.2))
    have hsu := hcl.sqrt (le_max_left 0 _) prec
    set su := sqrt ⟨max 0 u.lo, min 1 u.hi⟩ prec
    have hsuLoNN : 0 ≤ su.lo := by
      unfold su sqrt sqrtRat
      dsimp only
      split_ifs
      · simp [point]
      · positivity
    have hsuHiNN : 0 ≤ su.hi := le_trans hsuLoNN hsu.valid
    have hIlo := hintBound su.lo hsuLoNN
    have hIhi := hintBound su.hi hsuHiNN
    have hsuReal : 0 ≤ Real.sqrt (max 0 (min 1 uReal)) ∧ Real.sqrt (max 0 (min 1 uReal)) ≤ 1 :=
      ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (max_le (by norm_num) (min_le_left _ _))⟩
    have hintMono : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 →
        ∫ s in (0 : ℝ)..a, f s ≤ ∫ s in (0 : ℝ)..b, f s := by
      intro a b ha hab hb
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (μ := MeasureTheory.volume)
        (hf_cont.intervalIntegrable 0 a) (hf_cont.intervalIntegrable a b)
      have hnn : 0 ≤ ∫ s in a..b, f s :=
        intervalIntegral.integral_nonneg hab (fun s hs => Real.rpow_nonneg (by nlinarith [hs.1, hs.2]) _)
      linarith
    have hIntC : (⟨(if su.lo ≤ 0 then point 0
          else betaUpperTailFast.go steps evalF ((min 1 su.lo) / (steps : ℚ)) 0 0 0).lo,
          (if su.hi ≤ 0 then point 0
          else betaUpperTailFast.go steps evalF ((min 1 su.hi) / (steps : ℚ)) 0 0 0).hi⟩ : Interval).Contains
        (∫ s in (0 : ℝ)..Real.sqrt (max 0 (min 1 uReal)), f s) := by
      constructor
      · exact le_trans hIlo.1 (hintMono (min 1 (su.lo : ℝ)) _ (le_min (by norm_num) (by exact_mod_cast hsuLoNN))
          (le_trans (min_le_right _ _) hsu.1) hsuReal.2)
      · exact le_trans (hintMono _ (min 1 (su.hi : ℝ)) hsuReal.1 (le_min hsuReal.2 hsu.2) (min_le_left _ _)) hIhi.2
    have hres := hnfC.mulRound hIntC prec
    have hValEq : betaNormFactorReal k * ∫ s in (0 : ℝ)..Real.sqrt (max 0 (min 1 uReal)), f s =
        betaUpperTailReal k uReal := by
      unfold betaUpperTailReal
      by_cases hu0 : uReal ≤ 0
      · simp [show ¬ k ≤ 1 by omega, hu0, min_eq_right (le_trans hu0 (show (0 : ℝ) ≤ 1 by norm_num))]
      · by_cases hu1 : 1 ≤ uReal
        · simp only [show ¬ k ≤ 1 by omega, ↓reduceIte, hu0, hu1, min_eq_left hu1,
            max_eq_right (show (0 : ℝ) ≤ 1 by norm_num), Real.sqrt_one]
          exact betaNormFactorReal_mul_integral_one hk4
        · have h0 : 0 ≤ uReal := le_of_lt (lt_of_not_ge hu0)
          have h1 : uReal ≤ 1 := le_of_lt (lt_of_not_ge hu1)
          simp [show ¬ k ≤ 1 by omega, hu0, hu1, show k ≠ 2 by omega, show k ≠ 3 by omega,
            min_eq_right h1, max_eq_right h0, f]
    rw [hValEq] at hres
    constructor
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hmem.1 hres.1
    · simp only [Rat.cast_min, Rat.cast_one]
      exact le_min hmem.2 hres.2

end

end FormalProof4FHE.LWE.Estimator
