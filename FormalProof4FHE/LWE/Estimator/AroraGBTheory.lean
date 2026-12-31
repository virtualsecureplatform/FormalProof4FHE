/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.AroraGB
public import FormalProof4FHE.LWE.Estimator.ParametersTheory
public import FormalProof4FHE.LWE.Estimator.ProbTheory
public import FormalProof4FHE.LWE.Estimator.IntervalSoundness
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# Formal Correctness of the Arora-Ge / Arora-GB Algebraic LWE Attack

Proves the algebraic correctness of the polynomial system and Hilbert series
computation underlying `lwe-estimator` (`gb.py` / Arora-Ge 2011 / ACFP 2014):
1. **Arora-Ge Vanishing Polynomial Theorem (`arora_ge_polynomial_vanishes`)**:
   For any LWE sample `(a, b)` with `b = ⟨a, s⟩ + e (mod q)`, if the error `e` lies in
   a finite set `S : Finset (ZMod q)` of size `d`, then the degree-`d` polynomial
   `P(x) = ∏_{c ∈ S} (b - ⟨a, x⟩ - c)` vanishes identically at `x = s`!
2. **Secret-Bound Vanishing Polynomial (`arora_secret_polynomial_vanishes`)**:
   If coordinate `s j` lies in a finite set `S_s : Finset (ZMod q)` of size `d_s`, then
   `Q_j(x) = ∏_{c ∈ S_s} (x j - c)` vanishes at `x = s` (justifying the `n` additional
   equations `equations_for_secret` in `gb.py`)!
3. **Exactness of Truncated Hilbert Series Multiplication (`mulOneMinusPow_exact`)**:
   Multiplying a truncated series `s` by `(1 - z^d)` modulo `z^{prec}` gives exact
   coefficients `s[k]` for `k < d` and `s[k] - s[k - d]` for `d ≤ k < prec`.
-/

namespace FormalProof4FHE.LWE.Estimator

/-- The Arora-Ge polynomial associated with an LWE sample `(a, b)` and error support `S`:
`P(x) = ∏_{c ∈ S} (b - ⟨a, x⟩ - c)`. -/
def aroraGePolyEval {n q : ℕ} (a : Fin n → ZMod q) (b : ZMod q)
    (S : Finset (ZMod q)) (x : Fin n → ZMod q) : ZMod q :=
  ∏ c ∈ S, (b - dotProduct a x - c)

/-- **Arora-Ge Vanishing Polynomial Theorem**:
Whenever `b = ⟨a, s⟩ + e` and `e ∈ S`, the Arora-Ge polynomial vanishes at the true LWE
secret `x = s` (`aroraGePolyEval a b S s = 0`)! -/
theorem arora_ge_polynomial_vanishes {n q : ℕ}
    (a s : Fin n → ZMod q) (e : ZMod q) (S : Finset (ZMod q)) (he : e ∈ S) :
    aroraGePolyEval a (dotProduct a s + e) S s = 0 := by
  unfold aroraGePolyEval
  apply Finset.prod_eq_zero he
  ring

/-- **Secret-Bound Vanishing Polynomial Theorem**:
Whenever `s j ∈ S_s`, the univariate equation `∏_{c ∈ S_s} (x j - c)` vanishes at `x = s`,
justifying the `n` secret-support equations added by `AroraGB.equations_for_secret`. -/
theorem arora_secret_polynomial_vanishes {n q : ℕ}
    (s : Fin n → ZMod q) (j : Fin n) (S_s : Finset (ZMod q)) (hs : s j ∈ S_s) :
    ∏ c ∈ S_s, (s j - c) = 0 := by
  apply Finset.prod_eq_zero hs
  ring

/-- **Exactness of `AroraGB.mulOneMinusPow`**:
Multiplying a truncated series `s` by `(1 - z^d)` produces the exact Cauchy product
coefficient modulo `z^{s.size}` for every index `k < s.size`. -/
theorem mulOneMinusPow_exact (s : AroraGB.Series) (d k : ℕ) (hd : 0 < d) (hk : k < s.size) :
    (AroraGB.mulOneMinusPow s d)[k]! =
      if k < d then s[k]! else s[k]! - s[k - d]! := by
  unfold AroraGB.mulOneMinusPow
  by_cases hge : d ≥ s.size
  · have hcond : (d == 0 || decide (d ≥ s.size)) = true := by simp [hge]
    rw [ite_eq_left hcond, ite_eq_left (by omega : k < d)]
  · have hcond : (d == 0 || decide (d ≥ s.size)) = false := by
      simp [Nat.ne_of_gt hd, hge]
    rw [ite_eq_right (by simp [hcond])]
    rw [getElem!_pos _ k (by simp [hk])]
    simp [getElem!_pos s k hk]

/-! ### Hilbert Series Size, Exact Regularity Degree Specification, and Certified Lower Bound -/

section AroraGBCert

open FormalProof4FHE.LWE.Estimator.Interval

private theorem invOneMinusPow_build_size (n prec : ℕ) :
    ∀ (k : ℕ) (cur : ℤ) (acc : Array ℤ),
      k ≤ prec → (AroraGB.invOneMinusPow.build n prec k cur acc).size = acc.size + (prec - k) := by
  intro k
  induction hrem : prec - k generalizing k with
  | zero =>
    intro cur acc hk
    rw [AroraGB.invOneMinusPow.build, ite_eq_left (by omega : k ≥ prec)]
    omega
  | succ m ih =>
    intro cur acc hk
    rw [AroraGB.invOneMinusPow.build, ite_eq_right (by omega : ¬ k ≥ prec)]
    rw [ih (k + 1) (by omega) _ _ (by omega)]
    simp; omega

theorem invOneMinusPow_size (n prec : ℕ) :
    (AroraGB.invOneMinusPow n prec).size = prec := by
  unfold AroraGB.invOneMinusPow
  split_ifs with h0 h1
  · simp [beq_iff_eq] at h0; simp [h0]
  · simp
  · rw [invOneMinusPow_build_size n prec 0 1 #[] (Nat.zero_le _)]
    simp

theorem mulOneMinusPowExp_size (s : AroraGB.Series) (d m : ℕ) :
    (AroraGB.mulOneMinusPowExp s d m).size = s.size := by
  unfold AroraGB.mulOneMinusPowExp
  dsimp only
  split_ifs
  · rfl
  · simp

theorem hilbertSeries_size (n : ℕ) (D : List (ℕ × ℕ)) (prec : ℕ) :
    (AroraGB.hilbertSeries n D prec).size = prec := by
  unfold AroraGB.hilbertSeries
  have hfold : ∀ (L : List (ℕ × ℕ)) (s : AroraGB.Series),
      (L.foldl (fun s (dm : ℕ × ℕ) => AroraGB.mulOneMinusPowExp s dm.1 dm.2) s).size = s.size := by
    intro L
    induction L with
    | nil => intro s; rfl
    | cons dm rest ih => intro s; simp only [List.foldl_cons, ih, mulOneMinusPowExp_size]
  rw [hfold, invOneMinusPow_size]

private theorem scan_spec (s : AroraGB.Series) :
    ∀ (k : ℕ), k ≤ s.size →
      (∀ d, AroraGB.degreeOfRegularity.scan s k = some d →
        k ≤ d ∧ d < s.size ∧ s[d]! < 0 ∧ ∀ j, k ≤ j → j < d → 0 ≤ s[j]!) ∧
      (AroraGB.degreeOfRegularity.scan s k = none →
        ∀ j, k ≤ j → j < s.size → 0 ≤ s[j]!) := by
  intro k
  induction hrem : s.size - k generalizing k with
  | zero =>
    intro hk
    refine ⟨fun d h => ?_, fun _ j hj1 hj2 => by omega⟩
    rw [AroraGB.degreeOfRegularity.scan, ite_eq_left (by omega : k ≥ s.size)] at h
    cases h
  | succ m ih =>
    intro hk
    have hlt : k < s.size := by omega
    by_cases hneg : s[k]! < 0
    · refine ⟨fun d h => ?_, fun h => ?_⟩
      · rw [AroraGB.degreeOfRegularity.scan, ite_eq_right (by omega : ¬ k ≥ s.size),
            ite_eq_left hneg] at h
        injection h with heq; subst heq
        exact ⟨le_rfl, hlt, hneg, fun j hj1 hj2 => by omega⟩
      · rw [AroraGB.degreeOfRegularity.scan, ite_eq_right (by omega : ¬ k ≥ s.size),
            ite_eq_left hneg] at h
        cases h
    · have hnn : 0 ≤ s[k]! := not_lt.mp hneg
      have ⟨ihSome, ihNone⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨fun d h => ?_, fun h j hj1 hj2 => ?_⟩
      · rw [AroraGB.degreeOfRegularity.scan, ite_eq_right (by omega : ¬ k ≥ s.size),
            ite_eq_right hneg] at h
        have ⟨h1, h2, h3, h4⟩ := ihSome d h
        refine ⟨by omega, h2, h3, fun j hj1 hj2 => ?_⟩
        by_cases heq : j = k
        · subst heq; exact hnn
        · exact h4 j (by omega) hj2
      · rw [AroraGB.degreeOfRegularity.scan, ite_eq_right (by omega : ¬ k ≥ s.size),
            ite_eq_right hneg] at h
        by_cases heq : j = k
        · subst heq; exact hnn
        · exact ihNone h j (by omega) hj2

/-- Exact specification of `AroraGB.degreeOfRegularity = some dreg`:
`dreg < prec`, `[z^{dreg}] S(z) < 0`, and every earlier coefficient is nonnegative! -/
theorem degreeOfRegularity_eq_some {n prec dreg : ℕ} {D : List (ℕ × ℕ)}
    (h : AroraGB.degreeOfRegularity n D prec = some dreg) :
    dreg < prec ∧ (AroraGB.hilbertSeries n D prec)[dreg]! < 0 ∧
      ∀ j < dreg, 0 ≤ (AroraGB.hilbertSeries n D prec)[j]! := by
  have ⟨_, hlt, hneg, hall⟩ := (scan_spec (AroraGB.hilbertSeries n D prec) 0 (Nat.zero_le _)).1 dreg h
  rw [hilbertSeries_size] at hlt
  exact ⟨hlt, hneg, fun j hj => hall j (Nat.zero_le _) hj⟩

/-- Exact specification of `AroraGB.degreeOfRegularity = none`:
every coefficient `[z^j] S(z)` for `j < prec` is nonnegative (so `dreg ≥ prec`)! -/
theorem degreeOfRegularity_eq_none {n prec : ℕ} {D : List (ℕ × ℕ)}
    (h : AroraGB.degreeOfRegularity n D prec = none) :
    ∀ j < prec, 0 ≤ (AroraGB.hilbertSeries n D prec)[j]! := by
  have hall := (scan_spec (AroraGB.hilbertSeries n D prec) 0 (Nat.zero_le _)).2 h
  intro j hj
  rw [← hilbertSeries_size n D prec] at hj
  exact hall j (Nat.zero_le _) hj

/-- Monotonicity of `C(n + d, d)` in `d`. -/
theorem natChoose_add_mono (n : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    Nat.choose (n + d₁) d₁ ≤ Nat.choose (n + d₂) d₂ := by
  induction d₂ with
  | zero =>
    have heq : d₁ = 0 := by omega
    subst heq; exact le_rfl
  | succ k ih =>
    by_cases heq : d₁ = k + 1
    · subst heq; exact le_rfl
    · have h1 := ih (by omega)
      have h2 : Nat.choose (n + k) k ≤ Nat.choose (n + (k + 1)) (k + 1) := by
        rw [show n + (k + 1) = (n + k) + 1 by omega, Nat.choose_succ_succ]
        exact Nat.le_add_right _ _
      exact le_trans h1 h2

/-- A candidate regularity degree `dreg` is valid for Hilbert series `S(z)` if no
strictly smaller degree `< prec` already has a negative coefficient, and either
`dreg ≥ prec` or `S[dreg] < 0`! -/
def AroraGB.isValidRegDegree (n : ℕ) (D : List (ℕ × ℕ)) (prec dreg : ℕ) : Prop :=
  (dreg < prec → (AroraGB.hilbertSeries n D prec)[dreg]! < 0) ∧
  (∀ j < dreg, j < prec → 0 ≤ (AroraGB.hilbertSeries n D prec)[j]!)

/-- **End-to-End Certified Bounded-Noise Arora-GB Lower-Bound Theorem**:
Whenever `AroraGB.certifyBoundedLowerBound` returns `true` (checked in Lean's kernel via
`decide +kernel`), there is a bounded equation system `D` and EVERY valid regularity
degree `dreg` satisfies
`(targetBits : ℝ) ≤ (omega : ℝ) * (Real.log (Nat.choose (p.n + dreg) dreg) / Real.log 2)`! -/
theorem AroraGB.certifyBoundedLowerBound_sound
    {rawParams : LWEParams} {targetBits omega : ℚ} {precOpt : Option ℕ} {iprec : ℕ}
    (hcert : AroraGB.certifyBoundedLowerBound rawParams targetBits omega precOpt iprec = true) :
    let p := rawParams.normalize iprec
    let prec := precOpt.getD (min (2 * p.n) 256)
    ∃ D : List (ℕ × ℕ), AroraGB.boundedEquations p iprec = some D ∧
      ∀ dreg : ℕ, AroraGB.isValidRegDegree p.n D prec dreg →
        (targetBits : ℝ) ≤
          (omega : ℝ) * (Real.log ((Nat.choose (p.n + dreg) dreg : ℕ) : ℝ) / Real.log 2) := by
  intro p prec
  unfold AroraGB.certifyBoundedLowerBound at hcert
  by_cases hneg : omega < 0
  · rw [ite_eq_left hneg] at hcert; simp at hcert
  rw [ite_eq_right hneg] at hcert
  have homegaNn : (0 : ℚ) ≤ omega := not_lt.mp hneg
  dsimp only at hcert
  cases hD : AroraGB.boundedEquations p iprec with
  | none => rw [hD] at hcert; simp at hcert
  | some D =>
    rw [hD] at hcert
    dsimp only at hcert
    refine ⟨D, rfl, fun dreg hval => ?_⟩
    set dCheck : ℕ := (AroraGB.degreeOfRegularity p.n D prec).getD prec
    have hdLe : dCheck ≤ dreg := by
      cases hreg : AroraGB.degreeOfRegularity p.n D prec with
      | none =>
        have hall := degreeOfRegularity_eq_none hreg
        simp only [dCheck, hreg, Option.getD_none]
        by_contra hlt
        have h1 := hval.1 (not_le.mp hlt)
        have h2 := hall dreg (not_le.mp hlt)
        omega
      | some d0 =>
        have ⟨h0lt, h0neg, h0nn⟩ := degreeOfRegularity_eq_some hreg
        simp only [dCheck, hreg, Option.getD_some]
        by_contra hlt
        have h1 := hval.1 (by omega : dreg < prec)
        have h2 := h0nn dreg (not_le.mp hlt)
        omega
    set bin : ℕ := choose (p.n + dCheck) dCheck
    by_cases hbin0 : bin == 0
    · rw [ite_eq_left hbin0] at hcert; simp at hcert
    rw [ite_eq_right hbin0] at hcert
    have hbinPos : 0 < bin := by
      have : bin ≠ 0 := fun h => hbin0 (by simp [h])
      omega
    have htb : (targetBits : ℝ) ≤
        ((scaleNonneg omega ((ofNat bin).log2 iprec)).lo : ℝ) := by
      exact_mod_cast (of_decide_eq_true hcert)
    have hlogC := ((ofNat_contains bin).log2 (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hbinPos)) iprec).scaleNonneg homegaNn
    have hbinEq : bin = Nat.choose (p.n + dCheck) dCheck := choose_eq_natChoose (p.n + dCheck) dCheck
    have hmono : Nat.choose (p.n + dCheck) dCheck ≤ Nat.choose (p.n + dreg) dreg :=
      natChoose_add_mono p.n hdLe
    have hlogMono : Real.log ((bin : ℕ) : ℝ) / Real.log 2 ≤
        Real.log ((Nat.choose (p.n + dreg) dreg : ℕ) : ℝ) / Real.log 2 := by
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      apply div_le_div_of_nonneg_right _ hln2.le
      apply Real.log_le_log (by exact_mod_cast hbinPos)
      rw [hbinEq]; exact_mod_cast hmono
    have homegaNnR : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast homegaNn
    exact le_trans htb (le_trans hlogC.1 (mul_le_mul_of_nonneg_left hlogMono homegaNnR))

/-! ### Campa–Fumiani–Roy (`arXiv:2608.29977`, PKC 2027) Algebraic Search-LWE Theorems -/

/-- **CFR26 Multichoose Monomial Count Lower Bound (`arXiv:2608.29977`, Theorem 1.2)**:
For every `n ≥ 1` and error support size `d : ℕ`, the exact number of degree-`d` monomials
`C(n + d - 1, d)` satisfies `n^d ≤ d! · C(n + d - 1, d)` (so `n^d / d! ≤ C(n + d - 1, d)`),
connecting the exact linearization matrix dimension to Theorem 1.2's `O(d · (n^d / d!)^ω)`! -/
theorem cfr26_algebraic_complexity_le_power (n d : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ d / (Nat.factorial d : ℝ) ≤ ((Nat.choose (n + d - 1) d : ℕ) : ℝ) := by
  have hnat : n ^ d ≤ Nat.factorial d * Nat.choose (n + d - 1) d := by
    induction d with
    | zero => simp
    | succ k ih =>
      have hdesc : (n + k) * Nat.choose (n + k - 1) k = (k + 1) * Nat.choose (n + k) (k + 1) := by
        have h := Nat.add_one_mul_choose_eq (n + k - 1) k
        have heq : n + k - 1 + 1 = n + k := by omega
        rw [heq] at h
        linarith
      have hfac : Nat.factorial (k + 1) = (k + 1) * Nat.factorial k := Nat.factorial_succ k
      have h1 : n ^ (k + 1) = n * n ^ k := by rw [pow_succ, mul_comm]
      have h2 : n + (k + 1) - 1 = n + k := by omega
      rw [h1, h2, hfac]
      calc n * n ^ k
          ≤ (n + k) * (Nat.factorial k * Nat.choose (n + k - 1) k) :=
            Nat.mul_le_mul (by omega) ih
        _ = Nat.factorial k * ((n + k) * Nat.choose (n + k - 1) k) := by ring
        _ = Nat.factorial k * ((k + 1) * Nat.choose (n + k) (k + 1)) := by rw [hdesc]
        _ = (k + 1) * Nat.factorial k * Nat.choose (n + k) (k + 1) := by ring
  have hfacPos : (0 : ℝ) < (Nat.factorial d : ℝ) := by exact_mod_cast Nat.factorial_pos d
  rw [div_le_iff₀ hfacPos]
  have hR : ((n ^ d : ℕ) : ℝ) ≤ ((Nat.factorial d * Nat.choose (n + d - 1) d : ℕ) : ℝ) := by
    exact_mod_cast hnat
  push_cast at hR
  linarith

/-- **CFR26 Success Probability Bounds (`arXiv:2608.29977`, Theorem 5.2)**:
For any error support size `1 ≤ d < q`, the algorithm's success probability lower bound
`1 - d / q` strictly lies in `(0, 1)`! -/
theorem cfr26_success_prob_bounds {d q : ℕ} (hd : 1 ≤ d) (hlt : d < q) :
    0 < 1 - (d : ℝ) / (q : ℝ) ∧ 1 - (d : ℝ) / (q : ℝ) < 1 := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hltR : (d : ℝ) < (q : ℝ) := by exact_mod_cast hlt
  constructor
  · have hdiv : (d : ℝ) / (q : ℝ) < 1 := (div_lt_one hqPos).mpr hltR
    linarith
  · have hdiv : 0 < (d : ℝ) / (q : ℝ) := div_pos hdPos hqPos
    linarith

/-! ### Wave 12 — Steiner (`EUROCRYPT 2024`, `arXiv:2402.07852`) Generic-Coordinates
    Monomial Collapse & Variable-Exchange Macaulay Theorems -/

private theorem squareFreeMonomials_go_eq (n : ℕ) :
    ∀ (rem k acc : ℕ),
      AroraGB.squareFreeMonomials.go n k acc rem =
        acc + ∑ i ∈ Finset.range rem, Nat.choose n (k + i) := by
  intro rem
  induction rem with
  | zero => intro k acc; rw [AroraGB.squareFreeMonomials.go]; simp
  | succ m ih =>
    intro k acc
    rw [AroraGB.squareFreeMonomials.go, ih (k + 1) (acc + choose n k),
        Finset.sum_range_succ', Nat.add_zero, choose_eq_natChoose]
    have hsumShift : ∑ i ∈ Finset.range m, Nat.choose n (k + 1 + i) =
        ∑ i ∈ Finset.range m, Nat.choose n (k + (i + 1)) :=
      Finset.sum_congr rfl (fun i _ => by congr 1; omega)
    rw [hsumShift, Nat.add_zero]
    omega

/-- **Steiner Square-Free Binary Field-Equation Monomial Collapse (`EUROCRYPT 2024`,
`arXiv:2402.07852`, §4.3)**:
Adding binary field equations `x_i² - x_i = 0` collapses the degree-`≤ d` monomial space from
`C(n + d, d)` to `squareFreeMonomials n d = ∑_{k=0}^{d} C(n, k) ≤ C(n + d, d)`, with
**strict** reduction `< C(n + d, d)` whenever `1 ≤ n` and `2 ≤ d`! -/
theorem steiner24_squarefree_le_total_monomials (n d : ℕ) :
    AroraGB.squareFreeMonomials n d ≤ Nat.choose (n + d) d ∧
    (1 ≤ n → 2 ≤ d → AroraGB.squareFreeMonomials n d < Nat.choose (n + d) d) := by
  have hsum : AroraGB.squareFreeMonomials n d = ∑ k ∈ Finset.range (d + 1), Nat.choose n k := by
    unfold AroraGB.squareFreeMonomials
    rw [squareFreeMonomials_go_eq]
    simp only [Nat.zero_add]
  rw [hsum]
  have hstep : ∀ m k : ℕ,
      ∑ i ∈ Finset.range (k + 1 + 1), Nat.choose (m + 1) i =
        (∑ i ∈ Finset.range (k + 1), Nat.choose m i) + ∑ i ∈ Finset.range (k + 1 + 1), Nat.choose m i := by
    intro m k
    rw [Finset.sum_range_succ' (fun i => Nat.choose (m + 1) i) (k + 1)]
    have hterm : ∀ i, Nat.choose (m + 1) (i + 1) = Nat.choose m i + Nat.choose m (i + 1) :=
      fun i => Nat.choose_succ_succ m i
    simp_rw [hterm, Nat.choose_zero_right, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => Nat.choose m i) (k + 1)]
    simp only [Nat.choose_zero_right]
    omega
  have hle : ∀ m k : ℕ, ∑ i ∈ Finset.range (k + 1), Nat.choose m i ≤ Nat.choose (m + k) k := by
    intro m k
    induction m generalizing k with
    | zero =>
      cases k with
      | zero => simp
      | succ j =>
        rw [Finset.sum_range_succ']
        simp
    | succ m ih =>
      cases k with
      | zero => simp
      | succ j =>
        have h1 := ih (j + 1)
        have h2 := ih j
        have hs := hstep m j
        have hpas : Nat.choose (m + 1 + (j + 1)) (j + 1) =
            Nat.choose (m + (j + 1)) (j + 1) + Nat.choose (m + 1 + j) j := by
          have heq1 : m + 1 + (j + 1) = (m + 1 + j) + 1 := by omega
          have heq2 : m + (j + 1) = m + 1 + j := by omega
          rw [heq1, Nat.choose_succ_succ, heq2]
          simp only [Nat.succ_eq_add_one]
          omega
        have hmono : Nat.choose (m + j) j ≤ Nat.choose (m + 1 + j) j :=
          Nat.choose_le_choose j (by omega)
        omega
  refine ⟨hle n d, fun hn hd => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 2 := ⟨d - 2, by omega⟩
  have h1 := hle m (j + 2)
  have h2 := hle m (j + 1)
  have hs := hstep m (j + 1)
  have hpas : Nat.choose (m + 1 + (j + 2)) (j + 2) =
      Nat.choose (m + (j + 2)) (j + 2) + Nat.choose (m + 1 + (j + 1)) (j + 1) := by
    have heq1 : m + 1 + (j + 2) = (m + 1 + (j + 1)) + 1 := by omega
    have heq2 : m + (j + 2) = m + 1 + (j + 1) := by omega
    rw [heq1, show j + 2 = (j + 1) + 1 by omega, Nat.choose_succ_succ, heq2]
    simp only [Nat.succ_eq_add_one]
    omega
  have hstrict : Nat.choose (m + (j + 1)) (j + 1) < Nat.choose (m + 1 + (j + 1)) (j + 1) := by
    have heq : m + 1 + (j + 1) = (m + (j + 1)) + 1 := by omega
    rw [heq, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have hpos : 0 < Nat.choose (m + (j + 1)) j := Nat.choose_pos (by omega)
    omega
  have hr : j + 1 + 1 = j + 2 := by omega
  rw [hr] at hs h2
  omega

/-- **Steiner Variable-Exchange Macaulay Bound (`EUROCRYPT 2024`, `arXiv:2402.07852`, Eq. 28)**:
When `D_E < D_S` (e.g., binary error `D_E = 2` with ternary secret `D_S = 3`), exchanging
the roles of `F_S` and `F_LWE` strictly tightens the unconditional generic-coordinates Macaulay
solving degree: `n (D_S - 1) + D_E < (n + 1) (D_S - 1) + 1`! -/
theorem steiner24_macaulay_solving_degree_exchange {n ds de : ℕ}
    (hlt : de < ds) :
    n * (ds - 1) + de < (n + 1) * (ds - 1) + 1 := by
  have hmul : (n + 1) * (ds - 1) = n * (ds - 1) + (ds - 1) := by ring
  omega

/-! ### Wave 19 & Wave 20 — Certified Unbounded (`∀ kGuess < n`) Steiner Field-Equation
    (`x_i^{d_S} = …` for Binary, Ternary & Arbitrary Bounded Secrets) & Hybrid Guess+GB Soundness -/

/-- Exact Mathlib-backed degree-`≤ d` monomial count matching `AroraGB.monomialCount`:
- `maxExpOpt = none` (unbounded secret): `Nat.choose (nRem + dreg) dreg`.
- `maxExpOpt = some maxExp` (bounded secret of support `ds = maxExp + 1 ≥ 2`, e.g., binary
  `maxExp = 1`, ternary `maxExp = 2`, `B_η` `maxExp = 2η`):
  `AroraGB.boundedVarDegMonomialsList nRem dreg maxExp`! -/
def AroraGB.natMonomialCount (maxExpOpt : Option ℕ) (nRem dreg : ℕ) : ℕ :=
  match maxExpOpt with
  | none => Nat.choose (nRem + dreg) dreg
  | some maxExp => AroraGB.boundedVarDegMonomialsList nRem dreg maxExp

theorem AroraGB.monomialCount_eq_natMonomialCount (maxExpOpt : Option ℕ) (nRem dreg : ℕ) :
    AroraGB.monomialCount maxExpOpt nRem dreg = AroraGB.natMonomialCount maxExpOpt nRem dreg := by
  unfold AroraGB.monomialCount AroraGB.natMonomialCount
  cases maxExpOpt with
  | none => exact choose_eq_natChoose (nRem + dreg) dreg
  | some _ => rfl

theorem squareFreeMonomials_pos (n d : ℕ) : 1 ≤ AroraGB.squareFreeMonomials n d := by
  unfold AroraGB.squareFreeMonomials
  rw [squareFreeMonomials_go_eq, Nat.zero_add, Finset.sum_range_succ']
  simp only [Nat.add_zero, Nat.choose_zero_right]
  omega

theorem squareFreeMonomials_mono_d (n : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    AroraGB.squareFreeMonomials n d₁ ≤ AroraGB.squareFreeMonomials n d₂ := by
  unfold AroraGB.squareFreeMonomials
  rw [squareFreeMonomials_go_eq, squareFreeMonomials_go_eq, Nat.zero_add, Nat.zero_add]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (by omega : d₁ + 1 ≤ d₂ + 1)) (fun _ _ _ => Nat.zero_le _)

private theorem foldl_add_eq_add_sum (l : List ℕ) (init : ℕ) :
    l.foldl (· + ·) init = init + l.sum := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [ih (init + a)]
    omega

private theorem list_sum_pointwise_le :
    ∀ (l₁ l₂ : List ℕ), l₁.length ≤ l₂.length →
      (∀ i < l₁.length, l₁.getD i 0 ≤ l₂.getD i 0) →
      l₁.sum ≤ l₂.sum := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; simp
  | cons a₁ r₁ ih =>
    intro l₂ hlen hpt
    cases l₂ with
    | nil => simp at hlen
    | cons a₂ r₂ =>
      simp only [List.length_cons] at hlen
      simp only [List.sum_cons]
      have h0 : a₁ ≤ a₂ := by simpa [List.getD] using hpt 0 (by simp)
      have hr : r₁.sum ≤ r₂.sum := ih r₂ (by omega) (fun i hi => by
        simpa [List.getD] using hpt (i + 1) (by simp; omega))
      omega

private theorem list_sum_drop_take_eq_Icc (l : List ℕ) (lo hi : ℕ) (hlo : lo ≤ hi) :
    ((l.drop lo).take (hi - lo + 1)).sum = ∑ t ∈ Finset.Icc lo hi, l.getD t 0 := by
  have haux : ∀ (len : ℕ) (m : List ℕ) (base : ℕ),
      (m.take len).sum = ∑ k ∈ Finset.range len, m.getD k 0 := by
    intro len
    induction len with
    | zero => intro m _; simp
    | succ r ih =>
      intro m base
      cases m with
      | nil =>
        simp only [List.take_nil, List.sum_nil, List.getD_nil]
        simp
      | cons x xs =>
        rw [List.take_succ_cons, List.sum_cons, ih xs (base + 1), Finset.sum_range_succ']
        simp only [List.getD_cons_zero, List.getD_cons_succ, add_comm]
  rw [haux (hi - lo + 1) (l.drop lo) lo]
  have hgetDrop : ∀ (m : List ℕ) (d k : ℕ), (m.drop d).getD k 0 = m.getD (d + k) 0 := by
    intro m d
    induction d generalizing m with
    | zero => intro k; simp
    | succ r ih =>
      intro k
      cases m with
      | nil => simp
      | cons x xs =>
        rw [List.drop_succ_cons, ih xs k]
        have : r + 1 + k = (r + k) + 1 := by omega
        rw [this, List.getD_cons_succ]
  refine Finset.sum_nbij' (fun k => lo + k) (fun t => t - lo) ?_ ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_range] at hk; simp only [Finset.mem_Icc]; omega
  · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; omega
  · intro k _; omega
  · intro t ht; simp only [Finset.mem_Icc] at ht; omega
  · intro k _; exact hgetDrop l lo k

private theorem boundedVarDegStep_length (maxExp : ℕ) (coeffs : List ℕ) :
    ∀ (rem j : ℕ), (AroraGB.boundedVarDegStep maxExp coeffs j rem).length = rem := by
  intro rem
  induction rem with
  | zero => intro _; rfl
  | succ r ih => intro j; simp [AroraGB.boundedVarDegStep, ih (j + 1)]

private theorem boundedVarDegStep_getD (maxExp : ℕ) (coeffs : List ℕ) :
    ∀ (rem j idx : ℕ), idx < rem →
      (AroraGB.boundedVarDegStep maxExp coeffs j rem).getD idx 0 =
        AroraGB.boundedVarDegCoeff maxExp coeffs (j + idx) := by
  intro rem
  induction rem with
  | zero => intro _ _ h; omega
  | succ r ih =>
    intro j idx hidx
    cases idx with
    | zero => simp [AroraGB.boundedVarDegStep, List.getD]
    | succ u =>
      simp only [AroraGB.boundedVarDegStep, List.getD_cons_succ]
      rw [ih (j + 1) u (by omega)]
      congr 1; omega

private theorem boundedVarDegCoeff_mono (maxExp : ℕ) {c₁ c₂ : List ℕ} {j : ℕ}
    (hpt : ∀ t ≤ j, c₁.getD t 0 ≤ c₂.getD t 0) :
    AroraGB.boundedVarDegCoeff maxExp c₁ j ≤ AroraGB.boundedVarDegCoeff maxExp c₂ j := by
  unfold AroraGB.boundedVarDegCoeff
  dsimp only
  set loIdx : ℕ := if j > maxExp then j - maxExp else 0
  have hloLe : loIdx ≤ j := by dsimp only [loIdx]; split_ifs <;> omega
  rw [foldl_add_eq_add_sum, foldl_add_eq_add_sum, zero_add, zero_add,
      list_sum_drop_take_eq_Icc c₁ loIdx j hloLe,
      list_sum_drop_take_eq_Icc c₂ loIdx j hloLe]
  exact Finset.sum_le_sum (fun t ht => hpt t (Finset.mem_Icc.mp ht).2)

private theorem boundedVarDegIter_length_and_zero (maxExp d : ℕ) :
    ∀ (n : ℕ) (coeffs : List ℕ),
      coeffs.length = d + 1 → coeffs.getD 0 0 = 1 →
      (AroraGB.boundedVarDegIter maxExp d n coeffs).length = d + 1 ∧
        (AroraGB.boundedVarDegIter maxExp d n coeffs).getD 0 0 = 1 := by
  intro n
  induction n with
  | zero => intro coeffs hlen h0; exact ⟨hlen, h0⟩
  | succ m ih =>
    intro coeffs hlen h0
    unfold AroraGB.boundedVarDegIter
    apply ih
    · exact boundedVarDegStep_length maxExp coeffs (d + 1) 0
    · rw [boundedVarDegStep_getD maxExp coeffs (d + 1) 0 0 (by omega), Nat.add_zero]
      unfold AroraGB.boundedVarDegCoeff
      simp only [show ¬ (0 : ℕ) > maxExp by omega, ↓reduceIte, Nat.sub_zero,
        List.drop_zero, foldl_add_eq_add_sum, zero_add]
      cases coeffs with
      | nil => simp at hlen
      | cons c0 cs =>
        simp only [List.getD_cons_zero] at h0
        simp [h0]

private theorem boundedVarDegIter_prefix_eq (maxExp : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    ∀ (n : ℕ) (c₁ c₂ : List ℕ),
      c₁.length = d₁ + 1 → c₂.length = d₂ + 1 →
      (∀ i ≤ d₁, c₁.getD i 0 = c₂.getD i 0) →
      (AroraGB.boundedVarDegIter maxExp d₁ n c₁).length = d₁ + 1 ∧
      (AroraGB.boundedVarDegIter maxExp d₂ n c₂).length = d₂ + 1 ∧
      ∀ i ≤ d₁,
        (AroraGB.boundedVarDegIter maxExp d₁ n c₁).getD i 0 =
        (AroraGB.boundedVarDegIter maxExp d₂ n c₂).getD i 0 := by
  intro n
  induction n with
  | zero => intro c₁ c₂ h1 h2 heq; exact ⟨h1, h2, heq⟩
  | succ m ih =>
    intro c₁ c₂ h1 h2 heq
    unfold AroraGB.boundedVarDegIter
    apply ih
    · exact boundedVarDegStep_length maxExp c₁ (d₁ + 1) 0
    · exact boundedVarDegStep_length maxExp c₂ (d₂ + 1) 0
    · intro i hi
      rw [boundedVarDegStep_getD maxExp c₁ (d₁ + 1) 0 i (by omega),
          boundedVarDegStep_getD maxExp c₂ (d₂ + 1) 0 i (by omega),
          Nat.zero_add]
      apply le_antisymm
      · exact boundedVarDegCoeff_mono maxExp (fun t ht => (heq t (le_trans ht hi)).le)
      · exact boundedVarDegCoeff_mono maxExp (fun t ht => (heq t (le_trans ht hi)).ge)

private theorem boundedVarDegIter_succ_right (maxExp d m : ℕ) (coeffs : List ℕ) :
    AroraGB.boundedVarDegIter maxExp d (m + 1) coeffs =
      AroraGB.boundedVarDegStep maxExp (AroraGB.boundedVarDegIter maxExp d m coeffs) 0 (d + 1) := by
  induction m generalizing coeffs with
  | zero => rfl
  | succ r ih =>
    simp only [AroraGB.boundedVarDegIter]
    exact ih _

private theorem list_take_eq_of_getD_eq {l₁ l₂ : List ℕ} {k : ℕ}
    (hk1 : k = l₁.length) (hk2 : k ≤ l₂.length)
    (heq : ∀ i < k, l₁.getD i 0 = l₂.getD i 0) :
    l₂.take k = l₁ := by
  apply List.ext_getElem
  · rw [List.length_take, min_eq_left hk2, hk1]
  · intro i hi1 hi2
    rw [List.getElem_take]
    have hik : i < k := by rw [hk1]; exact hi2
    have h := heq i hik
    have hgd : ∀ (m : List ℕ) (idx : ℕ) (hm : idx < m.length), m.getD idx 0 = m[idx] := by
      intro m idx hm
      simp [List.getD, List.getElem?_eq_getElem hm]
    rw [hgd l₁ i hi2, hgd l₂ i (lt_of_lt_of_le hik hk2)] at h
    exact h.symm

private theorem monomialCountWithTable_eq (maxExpOpt : Option ℕ) (dMax nRem d : ℕ) (coeffs : List ℕ)
    (hcoeffs : ∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
      coeffs = AroraGB.boundedVarDegIter maxExp dMax nRem (1 :: List.replicate dMax 0)) :
    AroraGB.monomialCountWithTable maxExpOpt dMax coeffs nRem d =
      AroraGB.monomialCount maxExpOpt nRem d := by
  unfold AroraGB.monomialCountWithTable AroraGB.monomialCount
  cases maxExpOpt with
  | none => rfl
  | some maxExp =>
    dsimp only
    by_cases hcond : (decide (maxExp ≥ 2) && decide (d ≤ dMax)) = true
    · rw [ite_eq_left hcond]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      rcases hcond with ⟨hme2, hdLe⟩
      have hcEq := hcoeffs maxExp rfl hme2
      subst hcEq
      unfold AroraGB.boundedVarDegMonomialsList
      have h0F : (maxExp == 0) = false := beq_false_of_ne (by omega)
      have h1F : (maxExp == 1) = false := beq_false_of_ne (by omega)
      rw [h0F, h1F]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hinitEq : ∀ i ≤ d,
          ((1 : ℕ) :: List.replicate d 0).getD i 0 = ((1 : ℕ) :: List.replicate dMax 0).getD i 0 := by
        intro i _
        cases i with
        | zero => rfl
        | succ u =>
          simp only [List.getD_cons_succ]
          have hrep0 : ∀ (k idx : ℕ), (List.replicate k (0 : ℕ)).getD idx 0 = 0 := by
            intro k
            induction k with
            | zero => intro _; rfl
            | succ r ihr =>
              intro idx
              cases idx with
              | zero => rfl
              | succ v => exact ihr v
          rw [hrep0 d u, hrep0 dMax u]
      have ⟨hl1, hl2, hpref⟩ := boundedVarDegIter_prefix_eq maxExp hdLe nRem
        (1 :: List.replicate d 0) (1 :: List.replicate dMax 0) (by simp) (by simp) hinitEq
      have htake := list_take_eq_of_getD_eq hl1.symm (by omega) (fun i hi => hpref i (by omega))
      rw [htake]
    · rw [ite_eq_right hcond]

theorem boundedVarDegMonomialsList_pos (n d maxExp : ℕ) :
    1 ≤ AroraGB.boundedVarDegMonomialsList n d maxExp := by
  unfold AroraGB.boundedVarDegMonomialsList
  split_ifs with h0 h1
  · omega
  · exact squareFreeMonomials_pos n d
  · rw [foldl_add_eq_add_sum, zero_add]
    have ⟨hlen, hget0⟩ := boundedVarDegIter_length_and_zero maxExp d n (1 :: List.replicate d 0)
      (by simp) (by simp)
    cases hL : AroraGB.boundedVarDegIter maxExp d n (1 :: List.replicate d 0) with
    | nil => rw [hL] at hlen; simp at hlen
    | cons x xs =>
      rw [hL] at hget0
      simp only [List.getD_cons_zero] at hget0
      simp [hget0]

theorem boundedVarDegMonomialsList_mono_d (n maxExp : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    AroraGB.boundedVarDegMonomialsList n d₁ maxExp ≤
      AroraGB.boundedVarDegMonomialsList n d₂ maxExp := by
  unfold AroraGB.boundedVarDegMonomialsList
  split_ifs with h0 h1
  · exact le_rfl
  · exact squareFreeMonomials_mono_d n h
  · rw [foldl_add_eq_add_sum, foldl_add_eq_add_sum, zero_add, zero_add]
    have hinitEq : ∀ i ≤ d₁,
        ((1 : ℕ) :: List.replicate d₁ 0).getD i 0 = ((1 : ℕ) :: List.replicate d₂ 0).getD i 0 := by
      intro i hi
      cases i with
      | zero => rfl
      | succ u =>
        simp only [List.getD_cons_succ]
        have hrep0 : ∀ (k idx : ℕ), (List.replicate k (0 : ℕ)).getD idx 0 = 0 := by
          intro k
          induction k with
          | zero => intro _; rfl
          | succ r ihr =>
            intro idx
            cases idx with
            | zero => rfl
            | succ v => exact ihr v
        rw [hrep0 d₁ u, hrep0 d₂ u]
    have ⟨hl1, hl2, hpref⟩ := boundedVarDegIter_prefix_eq maxExp h n
      (1 :: List.replicate d₁ 0) (1 :: List.replicate d₂ 0) (by simp) (by simp) hinitEq
    exact list_sum_pointwise_le _ _ (by omega) (fun i hi => (hpref i (by omega)).le)

theorem AroraGB.natMonomialCount_pos (maxExpOpt : Option ℕ) (nRem dreg : ℕ) :
    1 ≤ AroraGB.natMonomialCount maxExpOpt nRem dreg := by
  unfold AroraGB.natMonomialCount
  cases maxExpOpt with
  | none => exact Nat.choose_pos (Nat.le_add_left dreg nRem)
  | some maxExp => exact boundedVarDegMonomialsList_pos nRem dreg maxExp

theorem AroraGB.natMonomialCount_mono_d (maxExpOpt : Option ℕ) (nRem : ℕ) {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    AroraGB.natMonomialCount maxExpOpt nRem d₁ ≤ AroraGB.natMonomialCount maxExpOpt nRem d₂ := by
  unfold AroraGB.natMonomialCount
  cases maxExpOpt with
  | none => exact natChoose_add_mono nRem h
  | some maxExp => exact boundedVarDegMonomialsList_mono_d nRem maxExp h

/-- **End-to-End Unbounded (`∀ kGuess < n`) Steiner Field-Equation & Hybrid Guess+GB Soundness**
(`Steiner EUROCRYPT 2024`, `arXiv:2402.07852`, §4.3–5):
Whenever `AroraGB.certifySteinerHybridGBLowerBound` returns `true` (checked in Lean's kernel via
`decide +kernel`), for EVERY hybrid guess count `0 ≤ kGuess < p.n`, there exists a bounded equation
system `D` on `p.n - kGuess` variables such that EVERY valid regularity degree `dreg` satisfies
`(targetBits : ℝ) ≤ guessScale * kGuess * hSplitReal + omega * log₂(natMonomialCount (secretMaxVarExp p.xs) (p.n - kGuess) dreg)`
— modeling exact per-variable exponent collapse across binary (`x_i² = x_i`), ternary (`x_i³ = x_i`),
centered binomial (`deg ≤ 2η`), and ALL bounded-support secret quotient rings! -/
theorem AroraGB.certifySteinerHybridGBLowerBound_sound
    {rawParams : LWEParams} {targetBits hSplitBits guessScale omega : ℚ}
    {hSplitReal : ℝ} (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {precOpt : Option ℕ} {iprec : ℕ}
    (hcert : AroraGB.certifySteinerHybridGBLowerBound rawParams targetBits hSplitBits
      guessScale omega precOpt iprec = true) :
    let p := rawParams.normalize iprec
    let prec := precOpt.getD (min (2 * p.n) 64)
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    ∀ kGuess : ℕ, kGuess < p.n →
      ∃ D : List (ℕ × ℕ), AroraGB.boundedEquationsAt p (p.n - kGuess) iprec = some D ∧
        ∀ dreg : ℕ, AroraGB.isValidRegDegree (p.n - kGuess) D prec dreg →
          (targetBits : ℝ) ≤
            (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal +
              (omega : ℝ) *
                (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2) := by
  intro p prec maxExpOpt kGuess hkLt
  unfold AroraGB.certifySteinerHybridGBLowerBound at hcert
  by_cases hbad : (decide (omega < 0) || decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have homegaNn : (0 : ℚ) ≤ omega := hbad.1.1
  have hhPos : (0 : ℚ) < hSplitBits := hbad.1.2
  have hgPos : (0 : ℚ) < guessScale := hbad.2
  have homegaNnR : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast homegaNn
  have hgNnR : (0 : ℝ) ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
  have hhNnR : (0 : ℝ) ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
  have hn0F : (p.n == 0) = false := by simp [show p.n ≠ 0 by omega]
  change (if (p.n == 0) = true then false else _) = true at hcert
  rw [ite_eq_right (by simp [hn0F])] at hcert
  cases hxe : p.xe.bounds with
  | none => rw [hxe] at hcert; simp at hcert
  | some ab =>
    rcases ab with ⟨a, b⟩
    rw [hxe] at hcert
    dsimp only at hcert
    by_cases hd0 : ((b - a + 1).toNat == 0) = true
    · rw [ite_eq_left hd0] at hcert; simp at hcert
    rw [ite_eq_right hd0] at hcert
    -- `boundedEquationsAt p (p.n - kGuess) iprec` is guaranteed `some D`!
    have hDExists : ∃ D, AroraGB.boundedEquationsAt p (p.n - kGuess) iprec = some D := by
      unfold AroraGB.boundedEquationsAt
      rw [hxe]; dsimp only
      rw [ite_eq_right hd0]
      exact ⟨_, rfl⟩
    have hguessMono : ∀ {k₀ : ℕ}, k₀ ≤ kGuess →
        ((guessScale * (k₀ : ℚ) * hSplitBits : ℚ) : ℝ) ≤
          (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal := by
      intro k₀ hk₀
      push_cast
      have hkR : (k₀ : ℝ) ≤ (kGuess : ℝ) := by exact_mod_cast hk₀
      have h1 : (guessScale : ℝ) * (k₀ : ℝ) * (hSplitBits : ℝ) ≤
          (guessScale : ℝ) * (kGuess : ℝ) * (hSplitBits : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkR hgNnR) hhNnR
      have h2 : (guessScale : ℝ) * (kGuess : ℝ) * (hSplitBits : ℝ) ≤
          (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal :=
        mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgNnR (Nat.cast_nonneg kGuess))
      exact le_trans h1 h2
    have hmonTermNn : ∀ dreg : ℕ,
        0 ≤ (omega : ℝ) *
          (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2) := by
      intro dreg
      apply mul_nonneg homegaNnR
      apply div_nonneg _ (Real.log_pos (by norm_num)).le
      apply Real.log_nonneg
      exact_mod_cast AroraGB.natMonomialCount_pos maxExpOpt (p.n - kGuess) dreg
    set kCutNat : ℕ := (Interval.ratCeil (max 0 (targetBits / (guessScale * hSplitBits)))).toNat
    set kLim : ℕ := min (p.n - 1) kCutNat
    have ⟨hcutOk, hloopOk⟩ := Bool.and_eq_true_iff.mp hcert
    by_cases hkGt : kLim < kGuess
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
      rcases hcutOk with hlimEq | htbCut
      · rw [hlimEq] at hkGt; dsimp only [p] at hkLt hkGt; omega
      · rcases hDExists with ⟨D, hD⟩
        refine ⟨D, hD, fun dreg _ => ?_⟩
        have h1 : (targetBits : ℝ) ≤ ((guessScale * ((kLim + 1 : ℕ) : ℚ) * hSplitBits : ℚ) : ℝ) := by
          exact_mod_cast htbCut
        have h2 := hguessMono (show kLim + 1 ≤ kGuess by omega)
        have h3 := hmonTermNn dreg
        linarith
    have hkLe : kGuess ≤ kLim := not_lt.mp hkGt
    have hfindLe : ∀ (dMax : ℕ) (cfs : List ℕ) (dCur : ℕ) {gb : ℚ} {nR : ℕ}, dCur ≤ prec →
        AroraGB.findTargetRegDegreeWithTable maxExpOpt dMax cfs nR prec iprec targetBits gb omega dCur ≤ prec := by
      intro dMax cfs dCur
      induction hrem : prec - dCur generalizing dCur with
      | zero =>
        intro gb nR hd
        rw [AroraGB.findTargetRegDegreeWithTable, ite_eq_left (by omega : dCur ≥ prec)]
      | succ r ih =>
        intro gb nR hd
        rw [AroraGB.findTargetRegDegreeWithTable, ite_eq_right (by omega : ¬ dCur ≥ prec)]
        dsimp only
        split_ifs
        · exact ih (dCur + 1) (by omega) (by omega)
        · omega
        · exact ih (dCur + 1) (by omega) (by omega)
    have hinvPres : ∀ (n p0 k : ℕ) (cur : ℤ) (acc : Array ℤ) (j : ℕ),
        k ≤ p0 → j < acc.size →
        (AroraGB.invOneMinusPow.build n p0 k cur acc)[j]! = acc[j]! := by
      intro n p0 k
      induction hrem : p0 - k generalizing k with
      | zero =>
        intro cur acc j hk _
        rw [AroraGB.invOneMinusPow.build, ite_eq_left (by omega : k ≥ p0)]
      | succ r ih =>
        intro cur acc j hk hj
        rw [AroraGB.invOneMinusPow.build, ite_eq_right (by omega : ¬ k ≥ p0)]
        rw [ih (k + 1) (by omega) _ (acc.push cur) j (by omega) (by simp; omega)]
        rw [getElem!_pos (acc.push cur) j (by simp; omega), getElem!_pos acc j hj]
        exact Array.getElem_push_lt hj
    have hinvEq : ∀ (n p1 p2 : ℕ), p1 ≤ p2 → ∀ {j : ℕ}, j < p1 →
        (AroraGB.invOneMinusPow n p1)[j]! = (AroraGB.invOneMinusPow n p2)[j]! := by
      intro n p1 p2 hp j hj
      have hp1F : (p1 == 0) = false := beq_false_of_ne (by omega)
      have hp2F : (p2 == 0) = false := beq_false_of_ne (by omega)
      unfold AroraGB.invOneMinusPow
      simp only [hp1F, hp2F, Bool.false_eq_true, ↓reduceIte]
      by_cases hn0 : (n == 0) = true
      · simp only [hn0, ↓reduceIte]
        rw [getElem!_pos _ j (by simp [hj]), getElem!_pos _ j (by simp; omega)]
        simp
      · simp only [hn0, Bool.false_eq_true, ↓reduceIte]
        have hstep : ∀ (k : ℕ) (cur : ℤ) (acc : Array ℤ),
            k ≤ p1 → acc.size = k →
            (AroraGB.invOneMinusPow.build n p1 k cur acc)[j]! =
              (AroraGB.invOneMinusPow.build n p2 k cur acc)[j]! := by
          intro k
          induction hrem : p1 - k generalizing k with
          | zero =>
            intro cur acc hk hsz
            have hkEq : k = p1 := by omega
            rw [hkEq] at hsz ⊢
            rw [hinvPres n p1 p1 cur acc j le_rfl (by omega),
                hinvPres n p2 p1 cur acc j hp (by omega)]
          | succ r ih =>
            intro cur acc hk hsz
            conv_lhs => rw [AroraGB.invOneMinusPow.build, ite_eq_right (by omega : ¬ k ≥ p1)]
            conv_rhs => rw [AroraGB.invOneMinusPow.build, ite_eq_right (by omega : ¬ k ≥ p2)]
            exact ih (k + 1) (by omega) _ (acc.push cur) (by omega) (by simp [hsz])
        exact hstep 0 1 #[] (Nat.zero_le _) rfl
    have hcoeffPres : ∀ (m maxJ k : ℕ) (cur : ℤ) (acc : Array ℤ) (u : ℕ),
        k ≤ maxJ + 1 → u < acc.size →
        (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ k cur acc)[u]! = acc[u]! := by
      intro m maxJ k
      induction hrem : maxJ + 1 - k generalizing k with
      | zero =>
        intro cur acc u hk _
        rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_left (by omega : k > maxJ)]
      | succ r ih =>
        intro cur acc u hk hu
        rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_right (by omega : ¬ k > maxJ)]
        rw [ih (k + 1) (by omega) _ (acc.push cur) u (by omega) (by simp; omega)]
        rw [getElem!_pos (acc.push cur) u (by simp; omega), getElem!_pos acc u hu]
        exact Array.getElem_push_lt hu
    have hcoeffEq : ∀ (m maxJ1 maxJ2 u : ℕ), maxJ1 ≤ maxJ2 → u ≤ maxJ1 →
        (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ1 0 1 #[])[u]! =
          (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ2 0 1 #[])[u]! := by
      intro m maxJ1 maxJ2 u h12 hu
      have hstep : ∀ (k : ℕ) (cur : ℤ) (acc : Array ℤ),
          k ≤ maxJ1 + 1 → acc.size = k →
          (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ1 k cur acc)[u]! =
            (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ2 k cur acc)[u]! := by
        intro k
        induction hrem : maxJ1 + 1 - k generalizing k with
        | zero =>
          intro cur acc hk hsz
          have hkEq : k = maxJ1 + 1 := by omega
          rw [hkEq] at hsz ⊢
          rw [hcoeffPres m maxJ1 (maxJ1 + 1) cur acc u le_rfl (by omega),
              hcoeffPres m maxJ2 (maxJ1 + 1) cur acc u (by omega) (by omega)]
        | succ r ih =>
          intro cur acc hk hsz
          conv_lhs => rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_right (by omega : ¬ k > maxJ1)]
          conv_rhs => rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_right (by omega : ¬ k > maxJ2)]
          exact ih (k + 1) (by omega) _ (acc.push cur) (by omega) (by simp [hsz])
      exact hstep 0 1 #[] (Nat.zero_le _) rfl
    have hmulPref : ∀ (s1 s2 : AroraGB.Series) (d m dCap : ℕ),
        dCap ≤ s1.size → s1.size ≤ s2.size →
        (∀ i < dCap, s1[i]! = s2[i]!) →
        ∀ j < dCap, (AroraGB.mulOneMinusPowExp s1 d m)[j]! = (AroraGB.mulOneMinusPowExp s2 d m)[j]! := by
      intro s1 s2 d m dCap hd1 hs12 heq j hj
      unfold AroraGB.mulOneMinusPowExp
      dsimp only
      by_cases hdm0 : d = 0 ∨ m = 0
      · rcases hdm0 with rfl | rfl
        · simp [heq j hj]
        · simp [heq j hj]
      push Not at hdm0
      obtain ⟨hdNe, hmNe⟩ := hdm0
      have hdPos : 0 < d := Nat.pos_of_ne_zero hdNe
      by_cases hdGe1 : d ≥ s1.size
      · have hc1 : (d == 0 || m == 0 || decide (d ≥ s1.size)) = true := by simp [hdGe1]
        rw [ite_eq_left hc1]
        by_cases hdGe2 : d ≥ s2.size
        · have hc2 : (d == 0 || m == 0 || decide (d ≥ s2.size)) = true := by simp [hdGe2]
          rw [ite_eq_left hc2]; exact heq j hj
        · have hc2 : (d == 0 || m == 0 || decide (d ≥ s2.size)) = false := by simp [hdNe, hmNe, hdGe2]
          rw [ite_eq_right (by simp [hc2])]
          conv_rhs => rw [getElem!_pos _ j (by rw [Array.size_ofFn]; omega)]
          simp only [Array.getElem_ofFn]
          have hjDiv0 : j / d = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega : j < d))
          have hjLim0 : min (min m ((s2.size - 1) / d)) (j / d) = 0 := by simp [hjDiv0]
          rw [hjLim0]
          rw [AroraGB.mulOneMinusPowExp.dot, ite_eq_right (by omega : ¬ (0 : ℕ) > 0)]
          rw [AroraGB.mulOneMinusPowExp.dot, ite_eq_left (by omega : (1 : ℕ) > 0)]
          have hc0 : (AroraGB.mulOneMinusPowExp.buildCoeffs m (min m ((s2.size - 1) / d)) 0 1 #[])[0]! = 1 := by
            rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_right (by omega : ¬ (0 : ℕ) > min m ((s2.size - 1) / d))]
            dsimp only
            rw [hcoeffPres m (min m ((s2.size - 1) / d)) 1 _ (#[].push 1) 0 (by omega) (by simp)]
            rfl
          rw [hc0]; simp [heq j hj]
      · have hdGe2 : ¬ d ≥ s2.size := by omega
        have hc1 : (d == 0 || m == 0 || decide (d ≥ s1.size)) = false := by simp [hdNe, hmNe, hdGe1]
        have hc2 : (d == 0 || m == 0 || decide (d ≥ s2.size)) = false := by simp [hdNe, hmNe, hdGe2]
        rw [ite_eq_right (by simp [hc1]), ite_eq_right (by simp [hc2])]
        rw [getElem!_pos _ j (by rw [Array.size_ofFn]; omega),
            getElem!_pos _ j (by rw [Array.size_ofFn]; omega)]
        simp only [Array.getElem_ofFn]
        set maxJ1 := min m ((s1.size - 1) / d)
        set maxJ2 := min m ((s2.size - 1) / d)
        have hmaxLe : maxJ1 ≤ maxJ2 := by
          dsimp only [maxJ1, maxJ2]
          exact min_le_min_left m (Nat.div_le_div_right (by omega))
        have hjDivLe1 : j / d ≤ (s1.size - 1) / d := Nat.div_le_div_right (by omega)
        have hjDivLe2 : j / d ≤ (s2.size - 1) / d := Nat.div_le_div_right (by omega)
        have hjLimEq1 : min maxJ1 (j / d) = min m (j / d) := by
          dsimp only [maxJ1]; omega
        have hjLimEq2 : min maxJ2 (j / d) = min m (j / d) := by
          dsimp only [maxJ2]; omega
        rw [hjLimEq1, hjLimEq2]
        set jLim := min m (j / d)
        have hjLimLe1 : jLim ≤ maxJ1 := by dsimp only [jLim, maxJ1]; omega
        have hdot : ∀ (u : ℕ) (acc : ℤ), u ≤ jLim + 1 →
            AroraGB.mulOneMinusPowExp.dot s1 d
              (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ1 0 1 #[]) j jLim u acc =
            AroraGB.mulOneMinusPowExp.dot s2 d
              (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ2 0 1 #[]) j jLim u acc := by
          intro u
          induction hrem : jLim + 1 - u generalizing u with
          | zero =>
            intro acc hu
            conv_lhs => rw [AroraGB.mulOneMinusPowExp.dot, ite_eq_left (by omega : u > jLim)]
            conv_rhs => rw [AroraGB.mulOneMinusPowExp.dot, ite_eq_left (by omega : u > jLim)]
          | succ r ih =>
            intro acc hu
            have huLe : u ≤ jLim := by omega
            have hudLe : u * d ≤ j := by
              have : u ≤ j / d := le_trans huLe (min_le_right _ _)
              exact le_trans (Nat.mul_le_mul_right d this) (Nat.div_mul_le_self j d)
            conv_lhs => rw [AroraGB.mulOneMinusPowExp.dot, ite_eq_right (by omega : ¬ u > jLim)]
            conv_rhs => rw [AroraGB.mulOneMinusPowExp.dot, ite_eq_right (by omega : ¬ u > jLim)]
            rw [hcoeffEq m maxJ1 maxJ2 u hmaxLe (le_trans huLe hjLimLe1),
                heq (j - u * d) (by omega)]
            exact ih (u + 1) (by omega) _ (by omega)
        exact hdot 0 0 (Nat.zero_le _)
    have hhilbPref : ∀ (n dCap : ℕ) (D : List (ℕ × ℕ)), dCap ≤ prec →
        ∀ {j : ℕ}, j < dCap →
          (AroraGB.hilbertSeries n D dCap)[j]! = (AroraGB.hilbertSeries n D prec)[j]! := by
      intro n dCap D hdCap
      unfold AroraGB.hilbertSeries
      have hfold : ∀ (L : List (ℕ × ℕ)) (s1 s2 : AroraGB.Series),
          dCap ≤ s1.size → s1.size ≤ s2.size →
          (∀ i < dCap, s1[i]! = s2[i]!) →
          ∀ i < dCap,
            (L.foldl (fun s (dm : ℕ × ℕ) => AroraGB.mulOneMinusPowExp s dm.1 dm.2) s1)[i]! =
            (L.foldl (fun s (dm : ℕ × ℕ) => AroraGB.mulOneMinusPowExp s dm.1 dm.2) s2)[i]! := by
        intro L
        induction L with
        | nil => intro s1 s2 _ _ heq i hi; exact heq i hi
        | cons dm rest ih =>
          intro s1 s2 hs1 hs12 heq i hi
          simp only [List.foldl_cons]
          apply ih
          · rw [mulOneMinusPowExp_size]; exact hs1
          · rw [mulOneMinusPowExp_size, mulOneMinusPowExp_size]; exact hs12
          · exact hmulPref s1 s2 dm.1 dm.2 dCap hs1 hs12 heq
          · exact hi
      intro j hj
      exact hfold D (AroraGB.invOneMinusPow n dCap) (AroraGB.invOneMinusPow n prec)
        (by rw [invOneMinusPow_size]) (by rw [invOneMinusPow_size, invOneMinusPow_size]; exact hdCap)
        (fun i hi => hinvEq n dCap prec hdCap hi) j hj
    set nRemInit : ℕ := p.n - kLim
    set dMax : ℕ := AroraGB.findTargetRegDegree maxExpOpt nRemInit prec iprec targetBits 0 omega (min 1 prec)
    have hOneK : ∀ (cfs : List ℕ),
        (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
          cfs = AroraGB.boundedVarDegIter maxExp dMax (p.n - kGuess) (1 :: List.replicate dMax 0)) →
        AroraGB.checkSteinerHybridOneK p maxExpOpt targetBits hSplitBits guessScale omega prec iprec dMax cfs kGuess = true →
        ∃ D : List (ℕ × ℕ), AroraGB.boundedEquationsAt p (p.n - kGuess) iprec = some D ∧
          ∀ dreg : ℕ, AroraGB.isValidRegDegree (p.n - kGuess) D prec dreg →
            (targetBits : ℝ) ≤
              (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal +
                (omega : ℝ) *
                  (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2) := by
      intro cfs hcfs hok
      unfold AroraGB.checkSteinerHybridOneK at hok
      rw [ite_eq_right (by omega : ¬ kGuess ≥ p.n)] at hok
      dsimp only at hok
      set guessBits : ℚ := guessScale * (kGuess : ℚ) * hSplitBits
      by_cases htbG : targetBits ≤ guessBits
      · rcases hDExists with ⟨D, hD⟩
        refine ⟨D, hD, fun dreg _ => ?_⟩
        have h1 : (targetBits : ℝ) ≤ (guessBits : ℝ) := by exact_mod_cast htbG
        have h2 := hguessMono le_rfl
        have h3 := hmonTermNn dreg
        linarith
      · rw [ite_eq_right htbG] at hok
        cases hDk : AroraGB.boundedEquationsAt p (p.n - kGuess) iprec with
        | none => rw [hDk] at hok; simp at hok
        | some Dk =>
          rw [hDk] at hok
          dsimp only at hok
          set dCap : ℕ := AroraGB.findTargetRegDegreeWithTable maxExpOpt dMax cfs (p.n - kGuess) prec iprec targetBits guessBits omega (min 1 prec)
          have hdCapLe : dCap ≤ prec := hfindLe dMax cfs (min 1 prec) (min_le_right 1 prec)
          set dCheck : ℕ := (AroraGB.degreeOfRegularity (p.n - kGuess) Dk dCap).getD dCap
          set mon : ℕ := AroraGB.monomialCountWithTable maxExpOpt dMax cfs (p.n - kGuess) dCheck
          by_cases hmon0 : (mon == 0) = true
          · rw [ite_eq_left hmon0] at hok; simp at hok
          rw [ite_eq_right hmon0] at hok
          have htbR : targetBits ≤ guessBits + (scaleNonneg omega ((ofNat mon).log2 iprec)).lo :=
            of_decide_eq_true hok
          refine ⟨Dk, rfl, fun dreg hval => ?_⟩
          have hdLe : dCheck ≤ dreg := by
            cases hreg : AroraGB.degreeOfRegularity (p.n - kGuess) Dk dCap with
            | none =>
              have hall := degreeOfRegularity_eq_none hreg
              simp only [dCheck, hreg, Option.getD_none]
              by_contra hlt
              have hltCap : dreg < dCap := not_le.mp hlt
              have h1 := hval.1 (lt_of_lt_of_le hltCap hdCapLe)
              have h2 := hall dreg hltCap
              rw [hhilbPref (p.n - kGuess) dCap Dk hdCapLe hltCap] at h2
              omega
            | some d0 =>
              have ⟨hd0Lt, _, h0nn⟩ := degreeOfRegularity_eq_some hreg
              simp only [dCheck, hreg, Option.getD_some]
              by_contra hlt
              have hlt0 : dreg < d0 := not_le.mp hlt
              have hltCap : dreg < dCap := lt_trans hlt0 hd0Lt
              have h1 := hval.1 (lt_of_lt_of_le hltCap hdCapLe)
              have h2 := h0nn dreg hlt0
              rw [hhilbPref (p.n - kGuess) dCap Dk hdCapLe hltCap] at h2
              omega
          have hmonPos : 0 < mon := by
            have : mon ≠ 0 := fun h => hmon0 (by simp [h])
            omega
          have hlogC := ((ofNat_contains mon).log2
            (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hmonPos)) iprec).scaleNonneg homegaNn
          have hmonEq : mon = AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dCheck := by
            rw [show mon = AroraGB.monomialCountWithTable maxExpOpt dMax cfs (p.n - kGuess) dCheck from rfl,
                monomialCountWithTable_eq maxExpOpt dMax (p.n - kGuess) dCheck cfs hcfs]
            exact AroraGB.monomialCount_eq_natMonomialCount maxExpOpt (p.n - kGuess) dCheck
          have hmono := AroraGB.natMonomialCount_mono_d maxExpOpt (p.n - kGuess) hdLe
          have hlogMono : Real.log ((mon : ℕ) : ℝ) / Real.log 2 ≤
              Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2 := by
            apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
            apply Real.log_le_log (by exact_mod_cast hmonPos)
            rw [hmonEq]; exact_mod_cast hmono
          have htbR' : (targetBits : ℝ) ≤ (guessBits : ℝ) + ((scaleNonneg omega ((ofNat mon).log2 iprec)).lo : ℝ) := by
            exact_mod_cast htbR
          have h1 := hguessMono le_rfl
          have h2 := le_trans hlogC.1 (mul_le_mul_of_nonneg_left hlogMono homegaNnR)
          linarith
    have hDown : ∀ (k : ℕ) (cfs : List ℕ), k < p.n → kGuess ≤ k →
        (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
          cfs = AroraGB.boundedVarDegIter maxExp dMax (p.n - k) (1 :: List.replicate dMax 0)) →
        AroraGB.checkSteinerHybridKDown p maxExpOpt targetBits hSplitBits guessScale omega prec iprec dMax cfs k = true →
        ∃ D : List (ℕ × ℕ), AroraGB.boundedEquationsAt p (p.n - kGuess) iprec = some D ∧
          ∀ dreg : ℕ, AroraGB.isValidRegDegree (p.n - kGuess) D prec dreg →
            (targetBits : ℝ) ≤
              (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal +
                (omega : ℝ) *
                  (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2) := by
      intro k
      induction k with
      | zero =>
        intro cfs _ hk0 hcfs hok
        have hkEq : kGuess = 0 := by omega
        subst hkEq
        exact hOneK cfs hcfs hok
      | succ kPrev ih =>
        intro cfs hkLtPn hkLeK hcfs hok
        unfold AroraGB.checkSteinerHybridKDown at hok
        have hokHere : AroraGB.checkSteinerHybridOneK p maxExpOpt targetBits hSplitBits guessScale omega prec iprec dMax cfs (kPrev + 1) = true := by
          by_contra h
          have hf : (!AroraGB.checkSteinerHybridOneK p maxExpOpt targetBits hSplitBits guessScale omega prec iprec dMax cfs (kPrev + 1)) = true := by
            simp [Bool.eq_false_iff.mpr h]
          rw [ite_eq_left hf] at hok; simp at hok
        have hnotF : ¬ (!AroraGB.checkSteinerHybridOneK p maxExpOpt targetBits hSplitBits guessScale omega prec iprec dMax cfs (kPrev + 1)) = true := by
          simp [hokHere]
        rw [ite_eq_right hnotF] at hok
        dsimp only at hok
        by_cases heq : kGuess = kPrev + 1
        · subst heq
          exact hOneK cfs hcfs hokHere
        · rw [ite_eq_right (by omega : ¬ kPrev + 1 ≥ p.n)] at hok
          refine ih _ (by omega) (by omega) (fun maxExp hme hme2 => ?_) hok
          rw [hme]
          dsimp only
          rw [ite_eq_left hme2, hcfs maxExp hme hme2,
              show p.n - kPrev = (p.n - (kPrev + 1)) + 1 by omega,
              boundedVarDegIter_succ_right]
    have hkLimLt : kLim < p.n := by dsimp only [kLim]; omega
    refine hDown kLim _ hkLimLt hkLe (fun maxExp hme hme2 => ?_) hloopOk
    change (match maxExpOpt with
      | some me => if me ≥ 2 then AroraGB.boundedVarDegIter me dMax nRemInit (1 :: List.replicate dMax 0) else []
      | none => []) = _
    rw [hme]
    dsimp only
    exact ite_eq_left hme2

/-! ### Wave 22 — Boundary-Complete `∀ kGuess ≤ p.n` Steiner Hybrid GB,
    Assumption-Free Macaulay Solving-Degree Certificate, & Exact `Polynomial ℤ` Hilbert Series Specification -/

/-- **Boundary-Complete (`∀ kGuess ≤ p.n`) Steiner Field-Equation & Hybrid Guess+GB Soundness**:
Covers the full range `0 ≤ kGuess ≤ p.n`, including the pure guessing boundary `kGuess = p.n`! -/
theorem AroraGB.certifySteinerHybridGBFullLowerBound_sound
    {rawParams : LWEParams} {targetBits hSplitBits guessScale omega : ℚ}
    {hSplitReal : ℝ} (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {precOpt : Option ℕ} {iprec : ℕ}
    (hcert : AroraGB.certifySteinerHybridGBFullLowerBound rawParams targetBits hSplitBits
      guessScale omega precOpt iprec = true) :
    let p := rawParams.normalize iprec
    let prec := precOpt.getD (min (2 * p.n) 64)
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    ∀ kGuess : ℕ, kGuess ≤ p.n →
      ∃ D : List (ℕ × ℕ), AroraGB.boundedEquationsAt p (p.n - kGuess) iprec = some D ∧
        ∀ dreg : ℕ, AroraGB.isValidRegDegree (p.n - kGuess) D prec dreg →
          (targetBits : ℝ) ≤
            (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal +
              (omega : ℝ) *
                (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dreg : ℕ) : ℝ) / Real.log 2) := by
  intro p prec maxExpOpt kGuess hkLe
  unfold AroraGB.certifySteinerHybridGBFullLowerBound at hcert
  obtain ⟨hpnDec, hsubCert⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hkLt : kGuess < p.n
  · exact AroraGB.certifySteinerHybridGBLowerBound_sound hSplitLe hsubCert kGuess hkLt
  · have hkEq : kGuess = p.n := by omega
    subst hkEq
    -- Extract `0 ≤ omega`, `0 < guessScale`, and `p.xe.bounds = some (a, b)` with `(b - a + 1).toNat ≠ 0` from `hsubCert`
    have hsubCopy := hsubCert
    unfold AroraGB.certifySteinerHybridGBLowerBound at hsubCopy
    by_cases hbad : (decide (omega < 0) || decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0)) = true
    · rw [ite_eq_left hbad] at hsubCopy; simp at hsubCopy
    rw [ite_eq_right hbad] at hsubCopy
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
    have homegaNnR : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast hbad.1.1
    have hgNnR : (0 : ℝ) ≤ (guessScale : ℝ) := by exact_mod_cast hbad.2.le
    by_cases hn0 : (p.n == 0) = true
    · change (if (p.n == 0) = true then false else _) = true at hsubCopy
      rw [ite_eq_left hn0] at hsubCopy; simp at hsubCopy
    change (if (p.n == 0) = true then false else _) = true at hsubCopy
    rw [ite_eq_right hn0] at hsubCopy
    cases hxe : p.xe.bounds with
    | none => rw [hxe] at hsubCopy; simp at hsubCopy
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hxe] at hsubCopy; dsimp only at hsubCopy
      by_cases hd0 : ((b - a + 1).toNat == 0) = true
      · rw [ite_eq_left hd0] at hsubCopy; simp at hsubCopy
      have hD : ∃ D, AroraGB.boundedEquationsAt p (p.n - p.n) iprec = some D := by
        unfold AroraGB.boundedEquationsAt
        rw [hxe]; dsimp only; rw [ite_eq_right hd0]
        exact ⟨_, rfl⟩
      rcases hD with ⟨D, hDEq⟩
      refine ⟨D, hDEq, fun dreg _ => ?_⟩
      have hpnQ : targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits := of_decide_eq_true hpnDec
      have hpnR : (targetBits : ℝ) ≤ (guessScale : ℝ) * (p.n : ℝ) * (hSplitBits : ℝ) := by
        have h1 : (targetBits : ℝ) ≤ ((guessScale * (p.n : ℚ) * hSplitBits : ℚ) : ℝ) := by exact_mod_cast hpnQ
        simpa [Rat.cast_mul, Rat.cast_natCast] using h1
      have hguessLe : (guessScale : ℝ) * (p.n : ℝ) * (hSplitBits : ℝ) ≤
          (guessScale : ℝ) * (p.n : ℝ) * hSplitReal :=
        mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgNnR (Nat.cast_nonneg p.n))
      have hmonNn : 0 ≤ (omega : ℝ) *
          (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - p.n) dreg : ℕ) : ℝ) / Real.log 2) := by
        apply mul_nonneg homegaNnR
        apply div_nonneg _ (Real.log_pos (by norm_num)).le
        apply Real.log_nonneg
        exact_mod_cast AroraGB.natMonomialCount_pos maxExpOpt (p.n - p.n) dreg
      linarith

/-- **Assumption-Free Macaulay Solving-Degree Algebraic Lower-Bound Soundness
(`∀ kGuess ≤ p.n, ∀ dSolv ≥ d_E`, ZERO semi-regularity / `isValidRegDegree` assumption!)**: -/
theorem AroraGB.certifyAssumptionFreeAlgebraicLowerBound_sound
    {rawParams : LWEParams} {targetBits hSplitBits guessScale omega : ℚ}
    {hSplitReal : ℝ} (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {iprec : ℕ}
    (hcert : AroraGB.certifyAssumptionFreeAlgebraicLowerBound rawParams targetBits hSplitBits
      guessScale omega iprec = true) :
    let p := rawParams.normalize iprec
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    ∃ a b : ℤ, p.xe.bounds = some (a, b) ∧ 1 ≤ (b - a + 1).toNat ∧
      ∀ kGuess dSolv : ℕ, kGuess ≤ p.n → (b - a + 1).toNat ≤ dSolv →
        (targetBits : ℝ) ≤
          (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal +
            (omega : ℝ) *
              (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2) := by
  intro p maxExpOpt
  unfold AroraGB.certifyAssumptionFreeAlgebraicLowerBound at hcert
  by_cases hbad : (decide (omega < 0) || decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have homegaNn : (0 : ℚ) ≤ omega := hbad.1.1
  have hhPos : (0 : ℚ) < hSplitBits := hbad.1.2
  have hgPos : (0 : ℚ) < guessScale := hbad.2
  have homegaNnR : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast homegaNn
  have hhNnR : (0 : ℝ) ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
  have hgNnR : (0 : ℝ) ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
  by_cases hpnBad : ((p.n == 0) || !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true
  · change (if ((p.n == 0) || !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true then false else _) = true at hcert
    rw [ite_eq_left hpnBad] at hcert; simp at hcert
  change (if ((p.n == 0) || !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true then false else _) = true at hcert
  rw [ite_eq_right hpnBad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hpnBad
  obtain ⟨hpnNe0, htbPn⟩ := hpnBad
  cases hxe : p.xe.bounds with
  | none => rw [hxe] at hcert; simp at hcert
  | some ab =>
    rcases ab with ⟨a, b⟩
    rw [hxe] at hcert; dsimp only at hcert
    set dErr : ℕ := (b - a + 1).toNat
    by_cases hd0 : (dErr == 0) = true
    · rw [ite_eq_left hd0] at hcert; simp at hcert
    rw [ite_eq_right hd0] at hcert
    have hdErrPos : 1 ≤ dErr := by
      have : dErr ≠ 0 := fun h => hd0 (beq_iff_eq.mpr h)
      omega
    refine ⟨a, b, rfl, hdErrPos, fun kGuess dSolv hkLe hdSolv => ?_⟩
    have hmonTermNn : 0 ≤ (omega : ℝ) *
        (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2) := by
      apply mul_nonneg homegaNnR
      apply div_nonneg _ (Real.log_pos (by norm_num)).le
      apply Real.log_nonneg
      exact_mod_cast AroraGB.natMonomialCount_pos maxExpOpt (p.n - kGuess) dSolv
    have hguessMono : ∀ {k₀ : ℕ}, k₀ ≤ kGuess →
        ((guessScale * (k₀ : ℚ) * hSplitBits : ℚ) : ℝ) ≤
          (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal := by
      intro k₀ hk₀
      push_cast
      have hkR : (k₀ : ℝ) ≤ (kGuess : ℝ) := by exact_mod_cast hk₀
      exact le_trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkR hgNnR) hhNnR)
        (mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgNnR (Nat.cast_nonneg kGuess)))
    by_cases hkEqPn : kGuess = p.n
    · subst hkEqPn
      have h1 : (targetBits : ℝ) ≤ ((guessScale * (p.n : ℚ) * hSplitBits : ℚ) : ℝ) := by exact_mod_cast htbPn
      have h2 := hguessMono le_rfl
      linarith
    have hkLt : kGuess < p.n := by omega
    set kCutNat : ℕ := (Interval.ratCeil (max 0 (targetBits / (guessScale * hSplitBits)))).toNat
    set kLim : ℕ := min (p.n - 1) kCutNat
    obtain ⟨hcutOk, hloopOk⟩ := Bool.and_eq_true_iff.mp hcert
    by_cases hkGt : kLim < kGuess
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
      rcases hcutOk with hlimEq | htbCut
      · have hkLt' : kGuess < (rawParams.normalize iprec).n := hkLt
        have hkGt1 : (rawParams.normalize iprec).n - 1 < kGuess := hlimEq ▸ hkGt
        omega
      · have h1 : (targetBits : ℝ) ≤ ((guessScale * ((kLim + 1 : ℕ) : ℚ) * hSplitBits : ℚ) : ℝ) := by
          exact_mod_cast htbCut
        have h2 := hguessMono (show kLim + 1 ≤ kGuess by omega)
        linarith
    have hkLeLim : kGuess ≤ kLim := not_lt.mp hkGt
    have hOneK : ∀ (cfs : List ℕ),
        (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
          cfs = AroraGB.boundedVarDegIter maxExp dErr (p.n - kGuess) (1 :: List.replicate dErr 0)) →
        AroraGB.checkAssumptionFreeOneK p maxExpOpt targetBits hSplitBits guessScale omega iprec dErr cfs kGuess = true →
        (targetBits : ℝ) ≤
          (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal +
            (omega : ℝ) *
              (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2) := by
      intro cfs hcfs hok
      unfold AroraGB.checkAssumptionFreeOneK at hok
      rw [ite_eq_right (by omega : ¬ kGuess ≥ p.n)] at hok
      dsimp only at hok
      set guessBits : ℚ := guessScale * (kGuess : ℚ) * hSplitBits
      by_cases htbG : targetBits ≤ guessBits
      · have h1 : (targetBits : ℝ) ≤ (guessBits : ℝ) := by exact_mod_cast htbG
        have h2 := hguessMono le_rfl
        linarith
      rw [ite_eq_right htbG] at hok
      set mon : ℕ := AroraGB.monomialCountWithTable maxExpOpt dErr cfs (p.n - kGuess) dErr
      by_cases hmon0 : (mon == 0) = true
      · rw [ite_eq_left hmon0] at hok; simp at hok
      rw [ite_eq_right hmon0] at hok
      have htbR : targetBits ≤ guessBits + (scaleNonneg omega ((ofNat mon).log2 iprec)).lo :=
        of_decide_eq_true hok
      have hmonPos : 0 < mon := by
        have : mon ≠ 0 := fun h => hmon0 (beq_iff_eq.mpr h)
        omega
      have hlogC := ((ofNat_contains mon).log2
        (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hmonPos)) iprec).scaleNonneg homegaNn
      have hmonEq : mon = AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dErr := by
        rw [show mon = AroraGB.monomialCountWithTable maxExpOpt dErr cfs (p.n - kGuess) dErr from rfl,
            monomialCountWithTable_eq maxExpOpt dErr (p.n - kGuess) dErr cfs hcfs]
        exact AroraGB.monomialCount_eq_natMonomialCount maxExpOpt (p.n - kGuess) dErr
      have hmono := AroraGB.natMonomialCount_mono_d maxExpOpt (p.n - kGuess) hdSolv
      have hlogMono : Real.log ((mon : ℕ) : ℝ) / Real.log 2 ≤
          Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        apply Real.log_le_log (by exact_mod_cast hmonPos)
        rw [hmonEq]; exact_mod_cast hmono
      have htbR' : (targetBits : ℝ) ≤ (guessBits : ℝ) + ((scaleNonneg omega ((ofNat mon).log2 iprec)).lo : ℝ) := by
        exact_mod_cast htbR
      have h1 := hguessMono le_rfl
      have h2 := le_trans hlogC.1 (mul_le_mul_of_nonneg_left hlogMono homegaNnR)
      linarith
    have hDown : ∀ (k : ℕ) (cfs : List ℕ), k < p.n → kGuess ≤ k →
        (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
          cfs = AroraGB.boundedVarDegIter maxExp dErr (p.n - k) (1 :: List.replicate dErr 0)) →
        AroraGB.checkAssumptionFreeKDown p maxExpOpt targetBits hSplitBits guessScale omega iprec dErr cfs k = true →
        (targetBits : ℝ) ≤
          (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal +
            (omega : ℝ) *
              (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2) := by
      intro k
      induction k with
      | zero =>
        intro cfs _ hk0 hcfs hok
        have hkEq0 : kGuess = 0 := by omega
        subst hkEq0
        exact hOneK cfs hcfs hok
      | succ kPrev ih =>
        intro cfs hkLtPn hkLeK hcfs hok
        unfold AroraGB.checkAssumptionFreeKDown at hok
        have hokHere : AroraGB.checkAssumptionFreeOneK p maxExpOpt targetBits hSplitBits guessScale omega iprec dErr cfs (kPrev + 1) = true := by
          by_contra h
          have hf : (!AroraGB.checkAssumptionFreeOneK p maxExpOpt targetBits hSplitBits guessScale omega iprec dErr cfs (kPrev + 1)) = true := by
            simp [Bool.eq_false_iff.mpr h]
          rw [ite_eq_left hf] at hok; simp at hok
        have hnotF : ¬ (!AroraGB.checkAssumptionFreeOneK p maxExpOpt targetBits hSplitBits guessScale omega iprec dErr cfs (kPrev + 1)) = true := by
          simp [hokHere]
        rw [ite_eq_right hnotF] at hok
        dsimp only at hok
        by_cases heq : kGuess = kPrev + 1
        · subst heq; exact hOneK cfs hcfs hokHere
        · rw [ite_eq_right (by omega : ¬ kPrev + 1 ≥ p.n)] at hok
          refine ih _ (by omega) (by omega) (fun maxExp hme hme2 => ?_) hok
          rw [hme]; dsimp only
          rw [ite_eq_left hme2, hcfs maxExp hme hme2,
              show p.n - kPrev = (p.n - (kPrev + 1)) + 1 by omega,
              boundedVarDegIter_succ_right]
    refine hDown kLim _ (by dsimp only [kLim]; omega) hkLeLim (fun maxExp hme hme2 => ?_) hloopOk
    change (match maxExpOpt with
      | some me => if me ≥ 2 then AroraGB.boundedVarDegIter me dErr (p.n - kLim) (1 :: List.replicate dErr 0) else []
      | none => []) = _
    rw [hme]; dsimp only; exact ite_eq_left hme2

/-! #### Exact `Polynomial ℤ` Formal Power-Series Soundness of `invOneMinusPow`, `mulOneMinusPowExp`, & `hilbertSeries` -/

private theorem poly_coeff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (k : ℕ) :
    (∑ j ∈ s, f j).coeff k = ∑ j ∈ s, (f j).coeff k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Polynomial.coeff_add, ih, Finset.sum_insert ha]

/-- Interpret a truncated integer series `s : AroraGB.Series` as the polynomial
`∑_{j < s.size} s[j]! · X^j ∈ Polynomial ℤ`. -/
noncomputable def AroraGB.seriesToPoly (s : AroraGB.Series) : Polynomial ℤ :=
  ∑ j ∈ Finset.range s.size, Polynomial.monomial j (s[j]!)

theorem AroraGB.seriesToPoly_coeff (s : AroraGB.Series) (k : ℕ) :
    (AroraGB.seriesToPoly s).coeff k = if k < s.size then s[k]! else 0 := by
  unfold AroraGB.seriesToPoly
  rw [poly_coeff_sum]
  by_cases hk : k < s.size
  · rw [ite_eq_left hk, Finset.sum_eq_single k]
    · rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_same
    · intro j _ hjk
      rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne' hjk
    · intro h; exact absurd (Finset.mem_range.mpr hk) h
  · rw [ite_eq_right hk]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjLt := Finset.mem_range.mp hj
    rw [Polynomial.coeff_monomial]
    exact Finsupp.single_eq_of_ne' (by omega)

/-- **Exact Closed-Form Coefficient Theorem for `AroraGB.invOneMinusPow`**:
For every `n, prec, k : ℕ` with `k < prec`:
- If `n = 0`: `(AroraGB.invOneMinusPow 0 prec)[k]! = if k = 0 then 1 else 0`,
- If `1 ≤ n`: `(AroraGB.invOneMinusPow n prec)[k]! = (Nat.choose (n + k - 1) k : ℤ)`
  (the exact multichoose power-series coefficient `[X^k] (1 - X)^{-n}`)! -/
theorem AroraGB.invOneMinusPow_coeff_eq (n prec k : ℕ) (hk : k < prec) :
    (AroraGB.invOneMinusPow n prec)[k]! =
      if n = 0 then (if k = 0 then 1 else 0) else (Nat.choose (n + k - 1) k : ℤ) := by
  have hp0F : (prec == 0) = false := beq_false_of_ne (by omega)
  unfold AroraGB.invOneMinusPow
  rw [hp0F]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hn0 : n = 0
  · subst hn0
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [getElem!_pos _ k (by simp [hk])]
    simp [beq_iff_eq]
  · have hn0F : (n == 0) = false := beq_false_of_ne hn0
    rw [hn0F, ite_eq_right hn0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hinvPres : ∀ (j : ℕ) (cur : ℤ) (acc : Array ℤ) (u : ℕ),
        j ≤ prec → u < acc.size →
        (AroraGB.invOneMinusPow.build n prec j cur acc)[u]! = acc[u]! := by
      intro j
      induction hrem : prec - j generalizing j with
      | zero =>
        intro cur acc u hj _
        rw [AroraGB.invOneMinusPow.build, ite_eq_left (by omega : j ≥ prec)]
      | succ r ih =>
        intro cur acc u hj hu
        rw [AroraGB.invOneMinusPow.build, ite_eq_right (by omega : ¬ j ≥ prec)]
        rw [ih (j + 1) (by omega) _ (acc.push cur) u (by omega) (by simp; omega)]
        rw [getElem!_pos (acc.push cur) u (by simp; omega), getElem!_pos acc u hu]
        exact Array.getElem_push_lt hu
    have hloop : ∀ (j : ℕ) (acc : Array ℤ),
        j ≤ prec → acc.size = j →
        (∀ u < j, acc[u]! = (Nat.choose (n + u - 1) u : ℤ)) →
        (AroraGB.invOneMinusPow.build n prec j (Nat.choose (n + j - 1) j : ℤ) acc)[k]! =
          (Nat.choose (n + k - 1) k : ℤ) := by
      intro j
      induction hrem : prec - j generalizing j with
      | zero =>
        intro acc hj hsz hacc
        have hjEq : j = prec := by omega
        subst hjEq
        rw [AroraGB.invOneMinusPow.build, ite_eq_left le_rfl]
        exact hacc k hk
      | succ r ih =>
        intro acc hj hsz hacc
        rw [AroraGB.invOneMinusPow.build, ite_eq_right (by omega : ¬ j ≥ prec)]
        have hstepNat : (j + 1) * Nat.choose (n + j) (j + 1) = (n + j) * Nat.choose (n + j - 1) j := by
          have h := Nat.add_one_mul_choose_eq (n + j - 1) j
          have heq : n + j - 1 + 1 = n + j := by omega
          rw [heq] at h; linarith
        have hnextCur : (Nat.choose (n + j - 1) j : ℤ) * ((n + j : ℕ) : ℤ) / ((j + 1 : ℕ) : ℤ) =
            (Nat.choose (n + (j + 1) - 1) (j + 1) : ℤ) := by
          have hZ : (Nat.choose (n + j - 1) j : ℤ) * ((n + j : ℕ) : ℤ) =
              (Nat.choose (n + j) (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ) := by
            have h1 : ((Nat.choose (n + j - 1) j * (n + j) : ℕ) : ℤ) =
                ((Nat.choose (n + j) (j + 1) * (j + 1) : ℕ) : ℤ) := by
              congr 1; linarith
            simpa [Nat.cast_mul] using h1
          rw [hZ, Int.mul_ediv_cancel _ (by positivity), show n + (j + 1) - 1 = n + j by omega]
        rw [hnextCur]
        refine ih (j + 1) (by omega) (acc.push (Nat.choose (n + j - 1) j : ℤ)) (by omega)
          (by simp [hsz]) (fun u hu => ?_)
        rw [getElem!_pos _ u (by simp [hsz]; omega)]
        by_cases huj : u < j
        · rw [Array.getElem_push_lt (by omega : u < acc.size), ← getElem!_pos acc u (by omega)]
          exact hacc u huj
        · have huEq : u = acc.size := by omega
          subst huEq
          rw [Array.getElem_push_eq, hsz]
    have h0Eq : (Nat.choose (n + 0 - 1) 0 : ℤ) = 1 := by
      exact_mod_cast Nat.choose_zero_right (n + 0 - 1)
    have hres := hloop 0 #[] (Nat.zero_le _) rfl (fun _ hu => by omega)
    rwa [h0Eq] at hres

/-- **Exact `Polynomial ℤ` Binomial Product Theorem for `AroraGB.mulOneMinusPowExp`**:
For every truncated series `s : AroraGB.Series`, degree `d ≥ 1`, multiplicity `m : ℕ`, and `k < s.size`:
  `(AroraGB.mulOneMinusPowExp s d m)[k]! = ((1 - Polynomial.X ^ d : Polynomial ℤ) ^ m * AroraGB.seriesToPoly s).coeff k`! -/
theorem AroraGB.mulOneMinusPowExp_coeff_eq (s : AroraGB.Series) (d m k : ℕ)
    (hd : 0 < d) (hk : k < s.size) :
    (AroraGB.mulOneMinusPowExp s d m)[k]! =
      (((1 - Polynomial.X ^ d : Polynomial ℤ) ^ m) * AroraGB.seriesToPoly s).coeff k := by
  -- Helper: expand `((1 - X^d)^m * P).coeff k` via binomial theorem `(1 + (-X^d))^m`!
  have hbinomPoly : ∀ (P : Polynomial ℤ),
      (((1 - Polynomial.X ^ d : Polynomial ℤ) ^ m) * P).coeff k =
        ∑ j ∈ Finset.range (min m (k / d) + 1),
          (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) * P.coeff (k - j * d) := by
    intro P
    have hpow : (1 - Polynomial.X ^ d : Polynomial ℤ) ^ m =
        ∑ j ∈ Finset.range (m + 1),
          Polynomial.monomial (j * d) ((-1 : ℤ) ^ j * (Nat.choose m j : ℤ)) := by
      have hsub : (1 - Polynomial.X ^ d : Polynomial ℤ) = (-Polynomial.X ^ d) + 1 := by ring
      rw [hsub, add_pow]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one]
      have h1 : (-Polynomial.X ^ d : Polynomial ℤ) = (-1 : Polynomial ℤ) * Polynomial.X ^ d := by ring
      rw [h1, mul_pow, ← pow_mul, mul_comm d j, ← Polynomial.C_mul_X_pow_eq_monomial,
          map_mul, map_pow, map_neg, map_one, Polynomial.C_eq_natCast]
      ring
    rw [hpow, Finset.sum_mul, poly_coeff_sum]
    have hterm : ∀ j : ℕ,
        (Polynomial.monomial (j * d) ((-1 : ℤ) ^ j * (Nat.choose m j : ℤ)) * P).coeff k =
          if j * d ≤ k then (-1 : ℤ) ^ j * (Nat.choose m j : ℤ) * P.coeff (k - j * d) else 0 := by
      intro j
      rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
          mul_comm (Polynomial.X ^ (j * d)) P, Polynomial.coeff_mul_X_pow']
      split_ifs <;> ring
    simp_rw [hterm]
    -- Restrict `j ∈ range (m + 1)` with `j * d ≤ k` (`↔ j ≤ k / d`) to `range (min m (k / d) + 1)`!
    rw [← Finset.sum_subset (Finset.range_mono (by omega : min m (k / d) + 1 ≤ m + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjMin : j ≤ min m (k / d) := by have := Finset.mem_range.mp hj; omega
      have hjLe : j ≤ k / d := le_trans hjMin (min_le_right _ _)
      have hjdLe : j * d ≤ k := le_trans (Nat.mul_le_mul_right d hjLe) (Nat.div_mul_le_self k d)
      exact ite_eq_left hjdLe
    · intro j hjMem hjNot
      have hjGt : k / d < j := by
        simp only [Finset.mem_range, not_lt] at hjNot
        have hjm : j ≤ m := by have := Finset.mem_range.mp hjMem; omega
        rcases min_choice m (k / d) with hmin | hmin <;> rw [hmin] at hjNot <;> omega
      have hnotLe : ¬ j * d ≤ k := by
        intro hle
        have : j ≤ k / d := (Nat.le_div_iff_mul_le hd).mpr hle
        omega
      exact ite_eq_right hnotLe
  rw [hbinomPoly (AroraGB.seriesToPoly s)]
  unfold AroraGB.mulOneMinusPowExp
  dsimp only
  have hd0F : (d == 0) = false := beq_false_of_ne (by omega)
  by_cases hm0 : m = 0
  · subst hm0
    simp [AroraGB.seriesToPoly_coeff, hk]
  have hm0F : (m == 0) = false := beq_false_of_ne hm0
  by_cases hdGe : d ≥ s.size
  · have hc : (d == 0 || m == 0 || decide (d ≥ s.size)) = true := by simp [hdGe]
    rw [ite_eq_left hc]
    have hkDiv0 : k / d = 0 := Nat.div_eq_zero_iff.mpr (Or.inr (by omega : k < d))
    simp [hkDiv0, AroraGB.seriesToPoly_coeff, hk]
  · have hc : (d == 0 || m == 0 || decide (d ≥ s.size)) = false := by simp [hd0F, hm0F, hdGe]
    rw [ite_eq_right (by simp [hc]), getElem!_pos _ k (by rw [Array.size_ofFn]; exact hk)]
    simp only [Array.getElem_ofFn]
    set maxJ := min m ((s.size - 1) / d)
    have hkDivLe : k / d ≤ (s.size - 1) / d := Nat.div_le_div_right (by omega)
    have hjLimEq : min maxJ (k / d) = min m (k / d) := by dsimp only [maxJ]; omega
    rw [hjLimEq]
    set jLim := min m (k / d)
    -- Prove `buildCoeffs 0 1 #[]` computes `(-1)^j * C(m, j)` for all `j ≤ maxJ`!
    have hcoeffPres : ∀ (j : ℕ) (cur : ℤ) (acc : Array ℤ) (u : ℕ),
        j ≤ maxJ + 1 → u < acc.size →
        (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ j cur acc)[u]! = acc[u]! := by
      intro j
      induction hrem : maxJ + 1 - j generalizing j with
      | zero =>
        intro cur acc u hj _
        rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_left (by omega : j > maxJ)]
      | succ r ih =>
        intro cur acc u hj hu
        rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_right (by omega : ¬ j > maxJ)]
        rw [ih (j + 1) (by omega) _ (acc.push cur) u (by omega) (by simp; omega)]
        rw [getElem!_pos (acc.push cur) u (by simp; omega), getElem!_pos acc u hu]
        exact Array.getElem_push_lt hu
    have hbuildVal : ∀ (u : ℕ), u ≤ maxJ →
        (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ 0 1 #[])[u]! =
          (-1 : ℤ) ^ u * (Nat.choose m u : ℤ) := by
      have hloop : ∀ (j : ℕ) (acc : Array ℤ),
          j ≤ maxJ + 1 → acc.size = j →
          (∀ v < j, acc[v]! = (-1 : ℤ) ^ v * (Nat.choose m v : ℤ)) →
          ∀ u ≤ maxJ,
            (AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ j ((-1 : ℤ) ^ j * (Nat.choose m j : ℤ)) acc)[u]! =
              (-1 : ℤ) ^ u * (Nat.choose m u : ℤ) := by
        intro j
        induction hrem : maxJ + 1 - j generalizing j with
        | zero =>
          intro acc hj hsz hacc u hu
          have hjEq : j = maxJ + 1 := by omega
          subst hjEq
          rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_left (by omega : maxJ + 1 > maxJ)]
          exact hacc u (by omega)
        | succ r ih =>
          intro acc hj hsz hacc u hu
          rw [AroraGB.mulOneMinusPowExp.buildCoeffs, ite_eq_right (by omega : ¬ j > maxJ)]
          have hjLeM : j ≤ m := le_trans (by omega : j ≤ maxJ) (min_le_left _ _)
          have hstepNat := Nat.choose_succ_right_eq m j
          have hnextCur : -(((-1 : ℤ) ^ j * (Nat.choose m j : ℤ)) * ((m - j : ℕ) : ℤ)) / ((j + 1 : ℕ) : ℤ) =
              (-1 : ℤ) ^ (j + 1) * (Nat.choose m (j + 1) : ℤ) := by
            have hZ : ((Nat.choose m j : ℤ) * ((m - j : ℕ) : ℤ)) =
                ((Nat.choose m (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)) := by
              have h1 : ((Nat.choose m j * (m - j) : ℕ) : ℤ) =
                  ((Nat.choose m (j + 1) * (j + 1) : ℕ) : ℤ) := by
                congr 1; exact hstepNat.symm
              simpa [Nat.cast_mul] using h1
            have hnum : -(((-1 : ℤ) ^ j * (Nat.choose m j : ℤ)) * ((m - j : ℕ) : ℤ)) =
                ((-1 : ℤ) ^ (j + 1) * (Nat.choose m (j + 1) : ℤ)) * ((j + 1 : ℕ) : ℤ) := by
              calc -(((-1 : ℤ) ^ j * (Nat.choose m j : ℤ)) * ((m - j : ℕ) : ℤ))
                  = (-1 : ℤ) * (-1 : ℤ) ^ j * ((Nat.choose m j : ℤ) * ((m - j : ℕ) : ℤ)) := by ring
                _ = (-1 : ℤ) * (-1 : ℤ) ^ j * ((Nat.choose m (j + 1) : ℤ) * ((j + 1 : ℕ) : ℤ)) := by rw [hZ]
                _ = ((-1 : ℤ) ^ (j + 1) * (Nat.choose m (j + 1) : ℤ)) * ((j + 1 : ℕ) : ℤ) := by
                  rw [pow_succ]; ring
            rw [hnum, Int.mul_ediv_cancel _ (by positivity)]
          rw [hnextCur]
          refine ih (j + 1) (by omega) (acc.push ((-1 : ℤ) ^ j * (Nat.choose m j : ℤ)))
            (by omega) (by simp [hsz]) (fun v hv => ?_) u hu
          rw [getElem!_pos _ v (by simp [hsz]; omega)]
          by_cases hvj : v < j
          · rw [Array.getElem_push_lt (by omega : v < acc.size), ← getElem!_pos acc v (by omega)]
            exact hacc v hvj
          · have hvEq : v = acc.size := by omega
            subst hvEq; rw [Array.getElem_push_eq, hsz]
      intro u hu
      have h0Eq : (-1 : ℤ) ^ 0 * (Nat.choose m 0 : ℤ) = 1 := by
        rw [pow_zero, Nat.choose_zero_right]; norm_num
      have hres := hloop 0 #[] (Nat.zero_le _) rfl (fun _ hv => by omega) u hu
      rwa [h0Eq] at hres
    -- Evaluate `dot 0 0`!
    set coeffs := AroraGB.mulOneMinusPowExp.buildCoeffs m maxJ 0 1 #[]
    have hdot : ∀ (j : ℕ) (acc : ℤ), j ≤ jLim + 1 →
        AroraGB.mulOneMinusPowExp.dot s d coeffs k jLim j acc =
          acc + ∑ u ∈ Finset.Ico j (jLim + 1),
            (-1 : ℤ) ^ u * (Nat.choose m u : ℤ) * (AroraGB.seriesToPoly s).coeff (k - u * d) := by
      intro j
      induction hrem : jLim + 1 - j generalizing j with
      | zero =>
        intro acc hj
        rw [AroraGB.mulOneMinusPowExp.dot, ite_eq_left (by omega : j > jLim),
            Finset.Ico_eq_empty (by omega), Finset.sum_empty, add_zero]
      | succ r ih =>
        intro acc hj
        have hjLeLim : j ≤ jLim := by omega
        have hjLeMax : j ≤ maxJ := le_trans hjLeLim (by dsimp only [jLim, maxJ]; omega)
        have hjdLe : j * d ≤ k := by
          have : j ≤ k / d := le_trans hjLeLim (min_le_right _ _)
          exact le_trans (Nat.mul_le_mul_right d this) (Nat.div_mul_le_self k d)
        rw [AroraGB.mulOneMinusPowExp.dot, ite_eq_right (by omega : ¬ j > jLim),
            ih (j + 1) (by omega) _ (by omega),
            Finset.sum_eq_sum_Ico_succ_bot (by omega : j < jLim + 1),
            hbuildVal j hjLeMax, AroraGB.seriesToPoly_coeff s (k - j * d),
            ite_eq_left (by omega : k - j * d < s.size), ← add_assoc]
    simpa [Nat.Ico_zero_eq_range] using hdot 0 0 (Nat.zero_le _)

/-- **Exact `Polynomial ℤ` Algebraic Specification of `AroraGB.hilbertSeries`**:
For any `n, prec : ℕ` and equation list `D : List (ℕ × ℕ)` with positive equation degrees
(`∀ dm ∈ D, 0 < dm.1`), every coefficient `k < prec` of `AroraGB.hilbertSeries n D prec`
is **identically equal** to the degree-`k` coefficient of the formal polynomial product
  `(∏_{(d, m) ∈ D} (1 - X^d)^m) * seriesToPoly (invOneMinusPow n prec)` in `Polynomial ℤ`! -/
theorem AroraGB.hilbertSeries_algebraic_spec (n prec : ℕ) (D : List (ℕ × ℕ))
    (hD : ∀ dm ∈ D, 0 < dm.1) (k : ℕ) (hk : k < prec) :
    (AroraGB.hilbertSeries n D prec)[k]! =
      (((D.map (fun dm : ℕ × ℕ => (1 - Polynomial.X ^ dm.1 : Polynomial ℤ) ^ dm.2)).prod) *
        AroraGB.seriesToPoly (AroraGB.invOneMinusPow n prec)).coeff k := by
  -- Truncation invariance mod `X^prec`: if `P` and `Q` agree on all coefficients `< prec`,
  -- then `(A * P).coeff k = (A * Q).coeff k` for every `A : Polynomial ℤ` and `k < prec`!
  have hmulModPrec : ∀ (A P Q : Polynomial ℤ),
      (∀ i < prec, P.coeff i = Q.coeff i) →
      ∀ i < prec, (A * P).coeff i = (A * Q).coeff i := by
    intro A P Q hPQ i hi
    rw [Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun uv huv => ?_
    have hsum : uv.1 + uv.2 = i := Finset.mem_antidiagonal.mp huv
    rw [hPQ uv.2 (by omega)]
  unfold AroraGB.hilbertSeries
  have hfold : ∀ (L : List (ℕ × ℕ)) (s : AroraGB.Series),
      s.size = prec →
      (∀ dm ∈ L, 0 < dm.1) →
      ∀ i < prec,
        (L.foldl (fun s (dm : ℕ × ℕ) => AroraGB.mulOneMinusPowExp s dm.1 dm.2) s)[i]! =
          (((L.map (fun dm : ℕ × ℕ => (1 - Polynomial.X ^ dm.1 : Polynomial ℤ) ^ dm.2)).prod) *
            AroraGB.seriesToPoly s).coeff i := by
    intro L
    induction L with
    | nil =>
      intro s hsz _ i hi
      simp [AroraGB.seriesToPoly_coeff, hsz, hi]
    | cons dm rest ih =>
      intro s hsz hpos i hi
      simp only [List.foldl_cons, List.map_cons, List.prod_cons]
      have hdmPos : 0 < dm.1 := hpos dm (List.mem_cons_self ..)
      have hrestPos : ∀ x ∈ rest, 0 < x.1 := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
      set s' := AroraGB.mulOneMinusPowExp s dm.1 dm.2
      have hsz' : s'.size = prec := by dsimp only [s']; rw [mulOneMinusPowExp_size, hsz]
      rw [ih s' hsz' hrestPos i hi]
      set A := (rest.map (fun dm : ℕ × ℕ => (1 - Polynomial.X ^ dm.1 : Polynomial ℤ) ^ dm.2)).prod
      have hagree : ∀ j < prec,
          (AroraGB.seriesToPoly s').coeff j =
            (((1 - Polynomial.X ^ dm.1 : Polynomial ℤ) ^ dm.2) * AroraGB.seriesToPoly s).coeff j := by
        intro j hj
        rw [AroraGB.seriesToPoly_coeff, ite_eq_left (by omega : j < s'.size)]
        exact AroraGB.mulOneMinusPowExp_coeff_eq s dm.1 dm.2 j hdmPos (by omega)
      rw [hmulModPrec A (AroraGB.seriesToPoly s')
          (((1 - Polynomial.X ^ dm.1 : Polynomial ℤ) ^ dm.2) * AroraGB.seriesToPoly s) hagree i hi,
          ← mul_assoc, mul_comm A ((1 - Polynomial.X ^ dm.1 : Polynomial ℤ) ^ dm.2), mul_assoc]
  exact hfold D (AroraGB.invOneMinusPow n prec) (invOneMinusPow_size n prec) hD k hk

/-! ### Wave 23 — Frobenius Reduction, `.blockBinary` Quotient Monomials, and
    Tail-Cut Gaussian-Error Algebraic Lower-Bound Soundness -/

/-- **Prime-Field Frobenius Monomial Collapse (`x^q = x` in `ZMod q`)**:
For every prime modulus `q` and every `x : ZMod q`, `x ^ q = x`, justifying per-variable
degree reduction modulo `x_i^q - x_i = 0` over `𝔽_q`. -/
theorem zmod_prime_pow_eq_self {q : ℕ} [Fact q.Prime] (x : ZMod q) : x ^ q = x :=
  ZMod.pow_card x

private theorem blockBinaryMonomials_go_eq (numBlocks blockLen : ℕ) :
    ∀ (rem j acc : ℕ),
      AroraGB.blockBinaryMonomials.go numBlocks blockLen j acc rem =
        acc + ∑ i ∈ Finset.range rem, Nat.choose numBlocks (j + i) * (blockLen - 1) ^ (j + i) := by
  intro rem
  induction rem with
  | zero => intro j acc; rw [AroraGB.blockBinaryMonomials.go]; simp
  | succ m ih =>
    intro j acc
    rw [AroraGB.blockBinaryMonomials.go,
        ih (j + 1) (acc + choose numBlocks j * (blockLen - 1) ^ j),
        Finset.sum_range_succ', Nat.add_zero, choose_eq_natChoose]
    have hshift :
        ∑ i ∈ Finset.range m, Nat.choose numBlocks (j + 1 + i) * (blockLen - 1) ^ (j + 1 + i) =
        ∑ i ∈ Finset.range m, Nat.choose numBlocks (j + (i + 1)) * (blockLen - 1) ^ (j + (i + 1)) :=
      Finset.sum_congr rfl (fun i _ => by
        have hidx : j + 1 + i = j + (i + 1) := by omega
        rw [hidx])
    rw [hshift]
    simp only [Nat.add_zero]
    omega

/-- **Block-Binary Simplex Quotient Monomial Collapse (`blockBinaryMonomials ≤ squareFreeMonomials`)**:
For `k` blocks of length `B ≥ 1`, eliminating one coordinate per block via `∑_{j=1}^B x_{r,j} = 1`
and enforcing intra-block orthogonality `x_{r,u} x_{r,v} = 0` (`u ≠ v`) bounds the degree-`≤ d`
quotient monomial count `blockBinaryMonomials k B d = ∑_{j=0}^{min d k} C(k, j) (B - 1)^j`
by `squareFreeMonomials (k * B) d`! -/
theorem AroraGB.blockBinaryMonomials_le_squareFreeMonomials
    (k B d : ℕ) (hB : 1 ≤ B) :
    AroraGB.blockBinaryMonomials k B d ≤ AroraGB.squareFreeMonomials (k * B) d := by
  have hBB : ∀ k' d' : ℕ, AroraGB.blockBinaryMonomials k' B d' =
      ∑ j ∈ Finset.range (d' + 1), Nat.choose k' j * (B - 1) ^ j := by
    intro k' d'
    unfold AroraGB.blockBinaryMonomials
    rw [blockBinaryMonomials_go_eq, Nat.zero_add]
    simp_rw [Nat.zero_add]
    by_cases hdk : d' ≤ k'
    · rw [Nat.min_eq_left hdk]
    · rw [Nat.min_eq_right (by omega : k' ≤ d')]
      apply Finset.sum_subset (Finset.range_mono (by omega : k' + 1 ≤ d' + 1))
      intro j _ hjNot
      simp only [Finset.mem_range, not_lt] at hjNot
      rw [Nat.choose_eq_zero_of_lt (by omega : k' < j), Nat.zero_mul]
  have hSF : ∀ n m : ℕ,
      AroraGB.squareFreeMonomials n m = ∑ j ∈ Finset.range (m + 1), Nat.choose n j := by
    intro n m
    unfold AroraGB.squareFreeMonomials
    rw [squareFreeMonomials_go_eq, Nat.zero_add]
    simp_rw [Nat.zero_add]
  rw [hBB k d, hSF (k * B) d]
  have hsfMonoN : ∀ {n₁ n₂ : ℕ} (m : ℕ), n₁ ≤ n₂ →
      ∑ j ∈ Finset.range (m + 1), Nat.choose n₁ j ≤ ∑ j ∈ Finset.range (m + 1), Nat.choose n₂ j := by
    intro n₁ n₂ m hn
    exact Finset.sum_le_sum fun j _ => Nat.choose_le_choose j hn
  have hsfStep1 : ∀ (n m : ℕ),
      ∑ j ∈ Finset.range (m + 1 + 1), Nat.choose (n + 1) j =
        (∑ j ∈ Finset.range (m + 1 + 1), Nat.choose n j) +
          (∑ j ∈ Finset.range (m + 1), Nat.choose n j) := by
    intro n m
    rw [Finset.sum_range_succ' (fun j => Nat.choose (n + 1) j) (m + 1)]
    simp_rw [Nat.choose_succ_succ, Nat.choose_zero_right, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun j => Nat.choose n j) (m + 1)]
    simp only [Nat.choose_zero_right, Nat.succ_eq_add_one]
    omega
  have hsfStepR : ∀ (r n m : ℕ),
      (∑ j ∈ Finset.range (m + 1 + 1), Nat.choose n j) +
        r * (∑ j ∈ Finset.range (m + 1), Nat.choose n j) ≤
          ∑ j ∈ Finset.range (m + 1 + 1), Nat.choose (n + r) j := by
    intro r
    induction r with
    | zero => intro n m; simp
    | succ r ih =>
      intro n m
      rw [show n + (r + 1) = (n + r) + 1 by omega, hsfStep1 (n + r) m]
      have h1 := ih n m
      have h2 := hsfMonoN m (Nat.le_add_right n r)
      have hmul : (r + 1) * (∑ j ∈ Finset.range (m + 1), Nat.choose n j) =
          r * (∑ j ∈ Finset.range (m + 1), Nat.choose n j) +
            (∑ j ∈ Finset.range (m + 1), Nat.choose n j) := by ring
      omega
  induction k generalizing d with
  | zero =>
    rw [Nat.zero_mul]
    exact Finset.sum_le_sum fun j _ => by
      cases j with
      | zero => simp
      | succ u => simp
  | succ k ih =>
    cases d with
    | zero => simp
    | succ m =>
      have hbbStep :
          ∑ j ∈ Finset.range (m + 1 + 1), Nat.choose (k + 1) j * (B - 1) ^ j =
            (∑ j ∈ Finset.range (m + 1 + 1), Nat.choose k j * (B - 1) ^ j) +
              (B - 1) * (∑ j ∈ Finset.range (m + 1), Nat.choose k j * (B - 1) ^ j) := by
        rw [Finset.sum_range_succ' (fun j => Nat.choose (k + 1) j * (B - 1) ^ j) (m + 1)]
        simp only [Nat.choose_zero_right, pow_zero, Nat.mul_one]
        have hterm : ∀ j,
            Nat.choose (k + 1) (j + 1) * (B - 1) ^ (j + 1) =
              (B - 1) * (Nat.choose k j * (B - 1) ^ j) + Nat.choose k (j + 1) * (B - 1) ^ (j + 1) := by
          intro j
          rw [Nat.choose_succ_succ, pow_succ]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [Finset.sum_range_succ' (fun j => Nat.choose k j * (B - 1) ^ j) (m + 1)]
        simp only [Nat.choose_zero_right, pow_zero, Nat.mul_one]
        omega
      rw [hbbStep]
      have h1 := ih (m + 1)
      have h2 := Nat.mul_le_mul_left (B - 1) (ih m)
      have h3 := hsfStepR (B - 1) (k * B) m
      have h4 := hsfMonoN (m + 1) (show k * B + (B - 1) ≤ (k + 1) * B by
        rw [Nat.succ_mul]; omega)
      omega

/-- Exact centered discrete Gaussian tail-cut survival probability `Pr_{e ~ D_{ℤ, σ}}[|e| ≤ B]`:
`(∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), exp(-k² / (2σ²))) / (∑' k : ℤ, exp(-k² / (2σ²)))`. -/
noncomputable def discreteGaussianAbsLeProb (σ : ℝ) (B : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) /
    (∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)))

/-- **Discrete-Gaussian Peak-Density & Tail-Cut Survival Probability Theorem (`Poisson Summation`)**:
For EVERY `σ > 0` and tail-cut half-width `B : ℕ`, using `gaussian_integer_partition_ge_sqrt_two_pi_sigma`:
1. `0 < discreteGaussianAbsLeProb σ B ≤ 1`,
2. `(∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) / (∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) ≤ (2 * (B : ℝ) + 1) / (Real.sqrt (2 * Real.pi) * σ)`, and
3. `Real.logb 2 (Real.sqrt (2 * Real.pi) * σ / (2 * (B : ℝ) + 1)) ≤ -Real.logb 2 (discreteGaussianAbsLeProb σ B)`,
bridging `tailCutAlgebraicCostLowerReal` directly to the actual discrete Gaussian PMF! -/
theorem AroraGB.discreteGaussian_abs_le_prob_le {σ : ℝ} (hσ : 0 < σ) (B : ℕ) :
    0 < discreteGaussianAbsLeProb σ B ∧
    discreteGaussianAbsLeProb σ B ≤ 1 ∧
    (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) /
      (∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) ≤
      (2 * (B : ℝ) + 1) / (Real.sqrt (2 * Real.pi) * σ) ∧
    Real.logb 2 (Real.sqrt (2 * Real.pi) * σ / (2 * (B : ℝ) + 1)) ≤
      -Real.logb 2 (discreteGaussianAbsLeProb σ B) := by
  obtain ⟨hSum, hPart, hPt⟩ := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσ
  set Z : ℝ := ∑' k : ℤ, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))
  set S : Finset ℤ := Finset.Icc (-(B : ℤ)) (B : ℤ)
  have hZPos : 0 < Z := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hPart)
  have h0Mem : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hNumGe1 : (1 : ℝ) ≤ ∑ k ∈ S, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    have hle := Finset.single_le_sum (f := fun k : ℤ => Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)))
      (fun _ _ => (Real.exp_pos _).le) h0Mem
    simpa using hle
  have hProbPos : 0 < discreteGaussianAbsLeProb σ B :=
    div_pos (lt_of_lt_of_le zero_lt_one hNumGe1) hZPos
  have hProbLe1 : discreteGaussianAbsLeProb σ B ≤ 1 := by
    unfold discreteGaussianAbsLeProb
    rw [div_le_one hZPos]
    exact hSum.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le)
  have hCardS : S.card = 2 * B + 1 := by
    simp only [S, Int.card_Icc]
    omega
  have hProbLe :
      (∑ k ∈ S, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) / Z ≤
        (2 * (B : ℝ) + 1) / (Real.sqrt (2 * Real.pi) * σ) := by
    rw [Finset.sum_div]
    calc ∑ k ∈ S, Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) / Z
        ≤ ∑ _k ∈ S, (1 / (Real.sqrt (2 * Real.pi) * σ)) :=
          Finset.sum_le_sum fun k _ => le_trans (hPt k) (min_le_right _ _)
      _ = (S.card : ℝ) * (1 / (Real.sqrt (2 * Real.pi) * σ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (2 * (B : ℝ) + 1) / (Real.sqrt (2 * Real.pi) * σ) := by
          rw [hCardS]; push_cast; ring
  have hLogbLe :
      Real.logb 2 (Real.sqrt (2 * Real.pi) * σ / (2 * (B : ℝ) + 1)) ≤
        -Real.logb 2 (discreteGaussianAbsLeProb σ B) := by
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnumPos : 0 < Real.sqrt (2 * Real.pi) * σ := by positivity
    have hdenPos : 0 < 2 * (B : ℝ) + 1 := by positivity
    have hInvEq : Real.logb 2 (Real.sqrt (2 * Real.pi) * σ / (2 * (B : ℝ) + 1)) =
        -Real.logb 2 ((2 * (B : ℝ) + 1) / (Real.sqrt (2 * Real.pi) * σ)) := by
      simp only [Real.logb]
      rw [Real.log_div hnumPos.ne' hdenPos.ne', Real.log_div hdenPos.ne' hnumPos.ne']
      ring
    rw [hInvEq]
    simp only [Real.logb, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right (Real.log_le_log hProbPos hProbLe) hln2Pos.le
  exact ⟨hProbPos, hProbLe1, hProbLe, hLogbLe⟩

/-- Exact real `log₂` lower-bound cost model for tail-cut algebraic / Arora-Ge attacks on
discrete-Gaussian LWE errors (`|e_r| ≤ B`, polynomial degree `2B + 1`, solving degree `dSolv ≥ 2B + 1`):
combines hybrid secret-guessing cost `guessScale · kGuess · hSplit` with the maximum of:
1. Macaulay / Gröbner-basis linear-algebra cost `omega · log₂(natMonomialCount maxVarExp nRem dSolv)`, and
2. Sample-survival tail-cut repetition cost `ampScale · nRem · log₂(√(2π) σ_e / (2B + 1))`
   (since each independent LWE sample survives `|e_r| ≤ B` with probability
   `Pr[|e| ≤ B] ≤ (2B + 1) · max_z Pr[e = z] ≤ (2B + 1) / (√(2π) σ_e)`, requiring at least `nRem`
   surviving equations to determine `nRem` remaining secret variables!). -/
noncomputable def tailCutAlgebraicCostLowerReal (nRem : ℕ) (maxVarExp : Option ℕ)
    (kGuess B dSolv : ℕ) (sigmaE hSplit guessScale omega ampScale : ℝ) : ℝ :=
  guessScale * (kGuess : ℝ) * hSplit +
    max (omega * (Real.log (AroraGB.natMonomialCount maxVarExp nRem dSolv : ℝ) / Real.log 2))
      (if ((2 * B + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE then
         ampScale * (nRem : ℝ) *
           (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * B + 1 : ℕ) : ℝ)) / Real.log 2)
       else 0)

/-- Exact discrete-Gaussian PMF version of `tailCutAlgebraicCostLowerReal`, replacing the
Poisson-summation peak-density proxy with the exact negative log₂ survival probability
`-Real.logb 2 (discreteGaussianAbsLeProb sigmaE B)`. -/
noncomputable def tailCutPMFAlgebraicCostLowerReal (nRem : ℕ) (maxVarExp : Option ℕ)
    (kGuess B dSolv : ℕ) (sigmaE hSplit guessScale omega ampScale : ℝ) : ℝ :=
  guessScale * (kGuess : ℝ) * hSplit +
    max (omega * (Real.log (AroraGB.natMonomialCount maxVarExp nRem dSolv : ℝ) / Real.log 2))
      (ampScale * (nRem : ℝ) * (-Real.logb 2 (discreteGaussianAbsLeProb sigmaE B)))

/-- Bridges `tailCutAlgebraicCostLowerReal` directly to `tailCutPMFAlgebraicCostLowerReal`
using `discreteGaussian_abs_le_prob_le`. -/
theorem tailCutAlgebraicCostLowerReal_le_pmf
    {nRem kGuess B dSolv : ℕ} {maxVarExp : Option ℕ}
    {sigmaE hSplit guessScale omega ampScale : ℝ}
    (hsig : 0 < sigmaE) (hamp : 0 ≤ ampScale) :
    tailCutAlgebraicCostLowerReal nRem maxVarExp kGuess B dSolv
      sigmaE hSplit guessScale omega ampScale ≤
    tailCutPMFAlgebraicCostLowerReal nRem maxVarExp kGuess B dSolv
      sigmaE hSplit guessScale omega ampScale := by
  obtain ⟨hPos, hLe1, _, hLogb⟩ := AroraGB.discreteGaussian_abs_le_prob_le hsig B
  unfold tailCutAlgebraicCostLowerReal tailCutPMFAlgebraicCostLowerReal
  apply add_le_add le_rfl
  apply max_le_max_left
  split_ifs with hlt
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hamp (Nat.cast_nonneg _))
    have hCast : ((2 * B + 1 : ℕ) : ℝ) = 2 * (B : ℝ) + 1 := by push_cast; ring
    rw [hCast]
    simpa [Real.logb] using hLogb
  · have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnegLogbNn : 0 ≤ -Real.logb 2 (discreteGaussianAbsLeProb sigmaE B) := by
      simp only [Real.logb]
      have hlogLe0 : Real.log (discreteGaussianAbsLeProb sigmaE B) ≤ 0 :=
        Real.log_nonpos hPos.le hLe1
      have hdivLe0 : Real.log (discreteGaussianAbsLeProb sigmaE B) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlogLe0 hln2.le
      linarith
    exact mul_nonneg (mul_nonneg hamp (Nat.cast_nonneg _)) hnegLogbNn

private theorem buildTailCutAmpTable_getD_le
    {wLo : ℚ} {wReal : ℝ} (hwLe : (wLo : ℝ) ≤ wReal) (iprec : ℕ) :
    ∀ (fuel bCur idx : ℕ),
      (((2 * (bCur + idx) + 1 : ℕ) : ℚ) < wLo) →
      (((AroraGB.buildTailCutAmpTable wLo iprec bCur fuel).getD idx 0 : ℚ) : ℝ) ≤
        Real.log (wReal / ((2 * (bCur + idx) + 1 : ℕ) : ℝ)) / Real.log 2 := by
  intro fuel
  induction fuel with
  | zero =>
    intro bCur idx hltQ
    simp only [AroraGB.buildTailCutAmpTable, List.getD_nil, Rat.cast_zero]
    have hdenPos : (0 : ℝ) < ((2 * (bCur + idx) + 1 : ℕ) : ℝ) := by positivity
    have hltR : ((2 * (bCur + idx) + 1 : ℕ) : ℝ) < wReal :=
      lt_of_lt_of_le (by exact_mod_cast hltQ) hwLe
    apply div_nonneg _ (Real.log_pos (by norm_num)).le
    exact Real.log_nonneg ((one_le_div hdenPos).mpr hltR.le)
  | succ rem ih =>
    intro bCur idx hltQ
    cases idx with
    | zero =>
      simp only [Nat.add_zero, AroraGB.buildTailCutAmpTable, List.getD_cons_zero] at hltQ ⊢
      rw [ite_eq_left hltQ]
      have hdenPosQ : (0 : ℚ) < ((2 * bCur + 1 : ℕ) : ℚ) := by positivity
      have hdenPosR : (0 : ℝ) < ((2 * bCur + 1 : ℕ) : ℝ) := by positivity
      have hltR : ((2 * bCur + 1 : ℕ) : ℝ) < wReal :=
        lt_of_lt_of_le (by exact_mod_cast hltQ) hwLe
      have hlogNn : 0 ≤ Real.log (wReal / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2 := by
        apply div_nonneg _ (Real.log_pos (by norm_num)).le
        exact Real.log_nonneg ((one_le_div hdenPosR).mpr hltR.le)
      have hratPosQ : (0 : ℚ) < wLo / ((2 * bCur + 1 : ℕ) : ℚ) :=
        div_pos (lt_trans hdenPosQ hltQ) hdenPosQ
      have hlogC := (point_contains (wLo / ((2 * bCur + 1 : ℕ) : ℚ))).log2
        (by simpa [point] using hratPosQ) iprec
      have hlogMono :
          Real.log (((wLo / ((2 * bCur + 1 : ℕ) : ℚ) : ℚ) : ℝ)) / Real.log 2 ≤
            Real.log (wReal / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2 := by
        apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
        apply Real.log_le_log (by exact_mod_cast hratPosQ)
        rw [Rat.cast_div, Rat.cast_natCast]
        exact div_le_div_of_nonneg_right hwLe hdenPosR.le
      rw [Rat.cast_max, Rat.cast_zero]
      exact max_le hlogNn (le_trans hlogC.1 hlogMono)
    | succ u =>
      simp only [AroraGB.buildTailCutAmpTable, List.getD_cons_succ]
      have hidx : bCur + (u + 1) = (bCur + 1) + u := by omega
      rw [hidx] at hltQ ⊢
      exact ih (bCur + 1) u hltQ

/-- **End-to-End Soundness of `AroraGB.certifyTailCutGaussianAlgebraicLowerBound`
(`∀ kGuess ≤ p.n, ∀ B : ℕ, ∀ dSolv ≥ 2B + 1`, with explicit centered discrete-Gaussian guard &
exact PMF bridge)**:
Whenever `AroraGB.certifyTailCutGaussianAlgebraicLowerBound` returns `true` (`decide +kernel`),
`p.xe` is certified to be a centered discrete Gaussian (`AroraGB.isDiscreteGaussian p.xe = true`),
and every hybrid secret-guessing count `kGuess ≤ p.n`, every tail-cut half-width `B : ℕ`, and every
solving degree `dSolv ≥ 2B + 1` satisfies BOTH `(targetBits : ℝ) ≤ tailCutAlgebraicCostLowerReal ...`
AND `(targetBits : ℝ) ≤ tailCutPMFAlgebraicCostLowerReal ...` (via `discreteGaussian_abs_le_prob_le`)! -/
theorem AroraGB.certifyTailCutGaussianAlgebraicLowerBound_sound
    {rawParams : LWEParams} {targetBits hSplitBits guessScale omega ampScale : ℚ}
    {hSplitReal : ℝ} (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {iprec : ℕ}
    (hvarNn : 0 ≤ ((rawParams.normalize iprec).xe.varianceInterval
      ((rawParams.normalize iprec).m.getD (rawParams.normalize iprec).n) iprec).lo)
    (hcert : AroraGB.certifyTailCutGaussianAlgebraicLowerBound rawParams targetBits hSplitBits
      guessScale omega ampScale iprec = true) :
    let p := rawParams.normalize iprec
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    AroraGB.isDiscreteGaussian p.xe = true ∧
      ∀ kGuess B dSolv : ℕ, kGuess ≤ p.n → 2 * B + 1 ≤ dSolv →
        (targetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) ∧
        (targetBits : ℝ) ≤
          tailCutPMFAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
  intro p maxExpOpt sigmaE
  unfold AroraGB.certifyTailCutGaussianAlgebraicLowerBound at hcert
  by_cases hbad : (decide (omega < 0) || decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0) || decide (ampScale < 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have homegaNn : (0 : ℚ) ≤ omega := hbad.1.1.1
  have hhPos : (0 : ℚ) < hSplitBits := hbad.1.1.2
  have hgPos : (0 : ℚ) < guessScale := hbad.1.2
  have hampNn : (0 : ℚ) ≤ ampScale := hbad.2
  have homegaNnR : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast homegaNn
  have hhNnR : (0 : ℝ) ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
  have hgNnR : (0 : ℝ) ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
  have hampNnR : (0 : ℝ) ≤ (ampScale : ℝ) := by exact_mod_cast hampNn
  by_cases hpnBad : ((p.n == 0) || !AroraGB.isDiscreteGaussian p.xe ||
      !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true
  · change (if ((p.n == 0) || !AroraGB.isDiscreteGaussian p.xe ||
        !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true then false else _) = true at hcert
    rw [ite_eq_left hpnBad] at hcert; simp at hcert
  change (if ((p.n == 0) || !AroraGB.isDiscreteGaussian p.xe ||
      !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true then false else _) = true at hcert
  rw [ite_eq_right hpnBad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hpnBad
  have hdg : AroraGB.isDiscreteGaussian p.xe = true := by
    cases h : AroraGB.isDiscreteGaussian p.xe
    · exact absurd h hpnBad.1.2
    · rfl
  have htbPn : targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits := hpnBad.2
  dsimp only at hcert
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) iprec
  by_cases hsigBad : sigEI.lo ≤ 0
  · rw [ite_eq_left hsigBad] at hcert; simp at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hsigC : sigEI.Contains sigmaE := stddevInterval_contains p.xe (p.m.getD p.n) iprec hvarNn
  have hsigPos : 0 < sigmaE := lt_of_lt_of_le (by exact_mod_cast (not_le.mp hsigBad)) hsigC.1
  refine ⟨hdg, fun kGuess B dSolv hkLe hdSolv => ?_⟩
  suffices hmain : (targetBits : ℝ) ≤
      tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
        sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) from
    ⟨hmain, le_trans hmain (tailCutAlgebraicCostLowerReal_le_pmf hsigPos hampNnR)⟩
  have hwC : (Interval.mulRound Interval.sqrtTwoPi sigEI iprec).Contains
      (Real.sqrt (2 * Real.pi) * sigmaE) :=
    sqrtTwoPi_contains.mulRound hsigC iprec
  set wLo : ℚ := (Interval.mulRound Interval.sqrtTwoPi sigEI iprec).lo
  have hwLoLe : (wLo : ℝ) ≤ Real.sqrt (2 * Real.pi) * sigmaE := hwC.1
  have hmonTermNn : 0 ≤ (omega : ℝ) *
      (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2) := by
    apply mul_nonneg homegaNnR
    apply div_nonneg _ (Real.log_pos (by norm_num)).le
    apply Real.log_nonneg
    exact_mod_cast AroraGB.natMonomialCount_pos maxExpOpt (p.n - kGuess) dSolv
  have hmaxTermNn : 0 ≤
      max ((omega : ℝ) * (Real.log (AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℝ) / Real.log 2))
        (if ((2 * B + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE then
           (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) *
             (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * B + 1 : ℕ) : ℝ)) / Real.log 2)
         else 0) :=
    le_trans hmonTermNn (le_max_left _ _)
  have hguessMono : ∀ {k₀ : ℕ}, k₀ ≤ kGuess →
      ((guessScale * (k₀ : ℚ) * hSplitBits : ℚ) : ℝ) ≤
        (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal := by
    intro k₀ hk₀
    push_cast
    have hkR : (k₀ : ℝ) ≤ (kGuess : ℝ) := by exact_mod_cast hk₀
    exact le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkR hgNnR) hhNnR)
      (mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgNnR (Nat.cast_nonneg kGuess)))
  by_cases hkEqPn : kGuess = p.n
  · subst hkEqPn
    unfold tailCutAlgebraicCostLowerReal
    have h1 : (targetBits : ℝ) ≤ ((guessScale * (p.n : ℚ) * hSplitBits : ℚ) : ℝ) := by exact_mod_cast htbPn
    have h2 := hguessMono le_rfl
    linarith
  have hkLt : kGuess < p.n := by omega
  set kCutNat : ℕ := (Interval.ratCeil (max 0 (targetBits / (guessScale * hSplitBits)))).toNat
  set kLim : ℕ := min (p.n - 1) kCutNat
  set nRemInit : ℕ := p.n - kLim
  set dCapSearch : ℕ := min (2 * p.n + 1) 129
  set dRaw : ℕ := AroraGB.findTargetRegDegree maxExpOpt nRemInit dCapSearch iprec targetBits 0 omega 1
  set dMax : ℕ := if dRaw % 2 == 1 then dRaw else dRaw + 1
  set wBMax : ℕ := (Interval.ratCeil (max 0 wLo)).toNat / 2 + 1
  set bFuel : ℕ := max (dMax / 2 + 2) (wBMax + 2)
  set dTableMax : ℕ := 2 * bFuel + 1
  set ampTable : List ℚ := AroraGB.buildTailCutAmpTable wLo iprec 0 wBMax
  obtain ⟨hcutOk, hloopOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hkGt : kLim < kGuess
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
    rcases hcutOk with hlimEq | htbCut
    · have hkLt' : kGuess < (rawParams.normalize iprec).n := hkLt
      have hkGt1 : (rawParams.normalize iprec).n - 1 < kGuess := hlimEq ▸ hkGt
      omega
    · unfold tailCutAlgebraicCostLowerReal
      have h1 : (targetBits : ℝ) ≤ ((guessScale * ((kLim + 1 : ℕ) : ℚ) * hSplitBits : ℚ) : ℝ) := by
        exact_mod_cast htbCut
      have h2 := hguessMono (show kLim + 1 ≤ kGuess by omega)
      linarith
  have hkLeLim : kGuess ≤ kLim := not_lt.mp hkGt
  have hScanB : ∀ (cfs : List ℕ),
      (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
        cfs = AroraGB.boundedVarDegIter maxExp dTableMax (p.n - kGuess) (1 :: List.replicate dTableMax 0)) →
      ∀ (rem bCur : ℕ), bCur ≤ B →
        AroraGB.checkTailCutScanB maxExpOpt dTableMax (p.n - kGuess) iprec cfs ampTable
          targetBits (guessScale * (kGuess : ℚ) * hSplitBits) omega ampScale wLo bCur rem = true →
        (targetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro cfs hcfs rem
    induction rem with
    | zero => intro _ _ h; simp [AroraGB.checkTailCutScanB] at h
    | succ r ih =>
      intro bCur hbLe hscan
      unfold AroraGB.checkTailCutScanB at hscan
      dsimp only at hscan
      set guessBits : ℚ := guessScale * (kGuess : ℚ) * hSplitBits
      set ampOk : Bool :=
        decide (((2 * bCur + 1 : ℕ) : ℚ) < wLo) &&
        decide (targetBits ≤ guessBits + ampScale * ((p.n - kGuess : ℕ) : ℚ) * ampTable.getD bCur 0)
      by_cases hamp : ampOk = true
      · rw [ite_eq_left hamp] at hscan
        by_cases hbEq : bCur = B
        · subst hbEq
          simp only [ampOk, Bool.and_eq_true, decide_eq_true_eq] at hamp
          obtain ⟨hltW, htbAmp⟩ := hamp
          have hltWR : ((2 * bCur + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE :=
            lt_of_lt_of_le (by exact_mod_cast hltW) hwLoLe
          have htblLe : ((ampTable.getD bCur 0 : ℚ) : ℝ) ≤
              Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2 := by
            simpa using buildTailCutAmpTable_getD_le hwLoLe iprec wBMax 0 bCur (by simpa using hltW)
          have htbAmpR : (targetBits : ℝ) ≤
              (guessBits : ℝ) + (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) * ((ampTable.getD bCur 0 : ℚ) : ℝ) := by
            have h1 : (targetBits : ℝ) ≤ ((guessBits + ampScale * ((p.n - kGuess : ℕ) : ℚ) * ampTable.getD bCur 0 : ℚ) : ℝ) := by
              exact_mod_cast htbAmp
            simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using h1
          have hampScaled :
              (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) * ((ampTable.getD bCur 0 : ℚ) : ℝ) ≤
                (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) *
                  (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2) :=
            mul_le_mul_of_nonneg_left htblLe (mul_nonneg hampNnR (Nat.cast_nonneg _))
          unfold tailCutAlgebraicCostLowerReal
          rw [ite_eq_left hltWR]
          have hg1 := hguessMono le_rfl
          have hmaxR := le_max_right
            ((omega : ℝ) * (Real.log (AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℝ) / Real.log 2))
            ((ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) *
              (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2))
          linarith
        · exact ih (bCur + 1) (by omega) hscan
      · rw [ite_eq_right hamp] at hscan
        set mon : ℕ := AroraGB.monomialCountWithTable maxExpOpt dTableMax cfs (p.n - kGuess) (2 * bCur + 1)
        by_cases hmon0 : (mon == 0) = true
        · rw [ite_eq_left hmon0] at hscan; simp at hscan
        rw [ite_eq_right hmon0] at hscan
        have htbMon : targetBits ≤ guessBits + (scaleNonneg omega ((ofNat mon).log2 iprec)).lo :=
          of_decide_eq_true hscan
        have hmonPos : 0 < mon := by
          have : mon ≠ 0 := fun h => hmon0 (beq_iff_eq.mpr h)
          omega
        have hlogC := ((ofNat_contains mon).log2
          (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hmonPos)) iprec).scaleNonneg homegaNn
        have hmonEq : mon = AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) (2 * bCur + 1) := by
          rw [show mon = AroraGB.monomialCountWithTable maxExpOpt dTableMax cfs (p.n - kGuess) (2 * bCur + 1) from rfl,
              monomialCountWithTable_eq maxExpOpt dTableMax (p.n - kGuess) (2 * bCur + 1) cfs hcfs]
          exact AroraGB.monomialCount_eq_natMonomialCount maxExpOpt (p.n - kGuess) (2 * bCur + 1)
        have hdMono : 2 * bCur + 1 ≤ dSolv := by omega
        have hmono := AroraGB.natMonomialCount_mono_d maxExpOpt (p.n - kGuess) hdMono
        have hlogMono : Real.log ((mon : ℕ) : ℝ) / Real.log 2 ≤
            Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
          apply Real.log_le_log (by exact_mod_cast hmonPos)
          rw [hmonEq]; exact_mod_cast hmono
        have htbMonR : (targetBits : ℝ) ≤ (guessBits : ℝ) + ((scaleNonneg omega ((ofNat mon).log2 iprec)).lo : ℝ) := by
          exact_mod_cast htbMon
        have hg1 := hguessMono le_rfl
        have hm1 := le_trans hlogC.1 (mul_le_mul_of_nonneg_left hlogMono homegaNnR)
        unfold tailCutAlgebraicCostLowerReal
        have hmaxL := le_max_left
          ((omega : ℝ) * (Real.log (AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℝ) / Real.log 2))
          (if ((2 * B + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE then
             (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) *
               (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * B + 1 : ℕ) : ℝ)) / Real.log 2)
           else 0)
        linarith
  have hOneK : ∀ (cfs : List ℕ),
      (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
        cfs = AroraGB.boundedVarDegIter maxExp dTableMax (p.n - kGuess) (1 :: List.replicate dTableMax 0)) →
      AroraGB.checkTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
        iprec dTableMax bFuel ampTable cfs kGuess = true →
      (targetBits : ℝ) ≤
        tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
          sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro cfs hcfs hok
    unfold AroraGB.checkTailCutOneK at hok
    rw [ite_eq_right (by omega : ¬ kGuess ≥ p.n)] at hok
    dsimp only at hok
    by_cases htbG : targetBits ≤ guessScale * (kGuess : ℚ) * hSplitBits
    · unfold tailCutAlgebraicCostLowerReal
      have h1 : (targetBits : ℝ) ≤ ((guessScale * (kGuess : ℚ) * hSplitBits : ℚ) : ℝ) := by exact_mod_cast htbG
      have h2 := hguessMono le_rfl
      linarith
    · rw [ite_eq_right htbG] at hok
      exact hScanB cfs hcfs bFuel 0 (Nat.zero_le B) hok
  have hDown : ∀ (k : ℕ) (cfs : List ℕ), k < p.n → kGuess ≤ k →
      (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
        cfs = AroraGB.boundedVarDegIter maxExp dTableMax (p.n - k) (1 :: List.replicate dTableMax 0)) →
      AroraGB.checkTailCutKDown p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
        iprec dTableMax bFuel ampTable cfs k = true →
      (targetBits : ℝ) ≤
        tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
          sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro cfs _ hk0 hcfs hok
      have hkEq0 : kGuess = 0 := by omega
      subst hkEq0
      exact hOneK cfs hcfs hok
    | succ kPrev ih =>
      intro cfs hkLtPn hkLeK hcfs hok
      unfold AroraGB.checkTailCutKDown at hok
      have hokHere : AroraGB.checkTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
          iprec dTableMax bFuel ampTable cfs (kPrev + 1) = true := by
        by_contra h
        have hf : (!AroraGB.checkTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
            iprec dTableMax bFuel ampTable cfs (kPrev + 1)) = true := by
          simp [Bool.eq_false_iff.mpr h]
        rw [ite_eq_left hf] at hok; simp at hok
      have hnotF : ¬ (!AroraGB.checkTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
          iprec dTableMax bFuel ampTable cfs (kPrev + 1)) = true := by
        simp [hokHere]
      rw [ite_eq_right hnotF] at hok
      dsimp only at hok
      by_cases heq : kGuess = kPrev + 1
      · subst heq
        exact hOneK cfs hcfs hokHere
      · rw [ite_eq_right (by omega : ¬ kPrev + 1 ≥ p.n)] at hok
        refine ih _ (by omega) (by omega) (fun maxExp hme hme2 => ?_) hok
        rw [hme]; dsimp only
        rw [ite_eq_left hme2, hcfs maxExp hme hme2,
            show p.n - kPrev = (p.n - (kPrev + 1)) + 1 by omega,
            boundedVarDegIter_succ_right]
  refine hDown kLim _ (by dsimp only [kLim]; omega) hkLeLim (fun maxExp hme hme2 => ?_) hloopOk
  change (match maxExpOpt with
    | some me => if me ≥ 2 then AroraGB.boundedVarDegIter me dTableMax nRemInit (1 :: List.replicate dTableMax 0) else []
    | none => []) = _
  rw [hme]; dsimp only
  exact ite_eq_left hme2

private theorem tailCutBoundedEquationsAt_deg_pos (p : LWEParams) (B nRem iprec : ℕ) :
    ∀ dm ∈ AroraGB.tailCutBoundedEquationsAt p B nRem iprec, 0 < dm.1 := by
  intro dm hmem
  unfold AroraGB.tailCutBoundedEquationsAt at hmem
  rcases List.mem_cons.mp hmem with rfl | hsec
  · dsimp only; omega
  · unfold AroraGB.equationsForSecretAt at hsec
    cases hxs : p.xs.bounds with
    | some ab =>
      rcases ab with ⟨a, b⟩
      rw [hxs] at hsec; dsimp only at hsec
      split_ifs at hsec with hds
      · rcases List.mem_singleton.mp hsec with rfl; dsimp only; omega
      · simp at hsec
    | none =>
      rw [hxs] at hsec; dsimp only at hsec
      split_ifs at hsec
      · rcases List.mem_singleton.mp hsec with rfl; dsimp only; omega
      · simp at hsec

private theorem hilbertSeries_prefix_eq_of_deg_pos (n dCap prec : ℕ) (D : List (ℕ × ℕ))
    (hD : ∀ dm ∈ D, 0 < dm.1) (hdCap : dCap ≤ prec) {j : ℕ} (hj : j < dCap) :
    (AroraGB.hilbertSeries n D dCap)[j]! = (AroraGB.hilbertSeries n D prec)[j]! := by
  rw [AroraGB.hilbertSeries_algebraic_spec n dCap D hD j hj,
      AroraGB.hilbertSeries_algebraic_spec n prec D hD j (lt_of_lt_of_le hj hdCap),
      Polynomial.coeff_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun uv huv => ?_
  have hsum : uv.1 + uv.2 = j := Finset.mem_antidiagonal.mp huv
  have huv1 : uv.2 < dCap := by omega
  have huv2 : uv.2 < prec := lt_of_lt_of_le huv1 hdCap
  rw [AroraGB.seriesToPoly_coeff, AroraGB.seriesToPoly_coeff,
      invOneMinusPow_size, invOneMinusPow_size,
      ite_eq_left huv1, ite_eq_left huv2,
      AroraGB.invOneMinusPow_coeff_eq n dCap uv.2 huv1,
      AroraGB.invOneMinusPow_coeff_eq n prec uv.2 huv2]

/-- **End-to-End Soundness of `AroraGB.certifyFiniteSampleTailCutGBLowerBound`
(`∀ kGuess ≤ p.n, ∀ B : ℕ, ∀ dSolv ≥ 2B + 1` valid Hilbert regularity degree, with explicit
centered discrete-Gaussian guard & exact PMF bridge)**:
Whenever `AroraGB.certifyFiniteSampleTailCutGBLowerBound` returns `true` (`decide +kernel`),
`p.xe` is certified to be a centered discrete Gaussian (`AroraGB.isDiscreteGaussian p.xe = true`),
and every hybrid secret-guessing count `kGuess ≤ p.n`, every tail-cut half-width `B : ℕ`, and every
valid solving / Hilbert regularity degree `dSolv ≥ 2B + 1` of the finite-sample (`p.m`) system
`tailCutBoundedEquationsAt p B (p.n - kGuess) iprec` satisfies BOTH
`(targetBits : ℝ) ≤ tailCutAlgebraicCostLowerReal ...` AND
`(targetBits : ℝ) ≤ tailCutPMFAlgebraicCostLowerReal ...`! -/
theorem AroraGB.certifyFiniteSampleTailCutGBLowerBound_sound
    {rawParams : LWEParams} {targetBits hSplitBits guessScale omega ampScale : ℚ}
    {hSplitReal : ℝ} (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {precOpt : Option ℕ} {iprec : ℕ}
    (hvarNn : 0 ≤ ((rawParams.normalize iprec).xe.varianceInterval
      ((rawParams.normalize iprec).m.getD (rawParams.normalize iprec).n) iprec).lo)
    (hcert : AroraGB.certifyFiniteSampleTailCutGBLowerBound rawParams targetBits hSplitBits
      guessScale omega ampScale precOpt iprec = true) :
    let p := rawParams.normalize iprec
    let prec := precOpt.getD (min (2 * p.n) 64)
    let maxExpOpt := AroraGB.secretMaxVarExp p.xs
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    AroraGB.isDiscreteGaussian p.xe = true ∧
      ∀ kGuess B dSolv : ℕ, kGuess ≤ p.n → 2 * B + 1 ≤ dSolv →
        AroraGB.isValidRegDegree (p.n - kGuess)
          (AroraGB.tailCutBoundedEquationsAt p B (p.n - kGuess) iprec) prec dSolv →
        (targetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) ∧
        (targetBits : ℝ) ≤
          tailCutPMFAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
  intro p prec maxExpOpt sigmaE
  unfold AroraGB.certifyFiniteSampleTailCutGBLowerBound at hcert
  by_cases hbad : (decide (omega < 0) || decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0) || decide (ampScale < 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  have homegaNn : (0 : ℚ) ≤ omega := hbad.1.1.1
  have hhPos : (0 : ℚ) < hSplitBits := hbad.1.1.2
  have hgPos : (0 : ℚ) < guessScale := hbad.1.2
  have hampNn : (0 : ℚ) ≤ ampScale := hbad.2
  have homegaNnR : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast homegaNn
  have hhNnR : (0 : ℝ) ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
  have hgNnR : (0 : ℝ) ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
  have hampNnR : (0 : ℝ) ≤ (ampScale : ℝ) := by exact_mod_cast hampNn
  by_cases hpnBad : ((p.n == 0) || !AroraGB.isDiscreteGaussian p.xe ||
      !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true
  · change (if ((p.n == 0) || !AroraGB.isDiscreteGaussian p.xe ||
        !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true then false else _) = true at hcert
    rw [ite_eq_left hpnBad] at hcert; simp at hcert
  change (if ((p.n == 0) || !AroraGB.isDiscreteGaussian p.xe ||
      !decide (targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits)) = true then false else _) = true at hcert
  rw [ite_eq_right hpnBad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hpnBad
  have hdg : AroraGB.isDiscreteGaussian p.xe = true := by
    cases h : AroraGB.isDiscreteGaussian p.xe
    · exact absurd h hpnBad.1.2
    · rfl
  have htbPn : targetBits ≤ guessScale * (p.n : ℚ) * hSplitBits := hpnBad.2
  dsimp only at hcert
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) iprec
  by_cases hsigBad : sigEI.lo ≤ 0
  · rw [ite_eq_left hsigBad] at hcert; simp at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hsigC : sigEI.Contains sigmaE := stddevInterval_contains p.xe (p.m.getD p.n) iprec hvarNn
  have hsigPos : 0 < sigmaE := lt_of_lt_of_le (by exact_mod_cast (not_le.mp hsigBad)) hsigC.1
  refine ⟨hdg, fun kGuess B dSolv hkLe hdSolv hvalReg => ?_⟩
  suffices hmain : (targetBits : ℝ) ≤
      tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
        sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) from
    ⟨hmain, le_trans hmain (tailCutAlgebraicCostLowerReal_le_pmf hsigPos hampNnR)⟩
  have hwC : (Interval.mulRound Interval.sqrtTwoPi sigEI iprec).Contains
      (Real.sqrt (2 * Real.pi) * sigmaE) :=
    sqrtTwoPi_contains.mulRound hsigC iprec
  set wLo : ℚ := (Interval.mulRound Interval.sqrtTwoPi sigEI iprec).lo
  have hwLoLe : (wLo : ℝ) ≤ Real.sqrt (2 * Real.pi) * sigmaE := hwC.1
  have hmonTermNn : 0 ≤ (omega : ℝ) *
      (Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2) := by
    apply mul_nonneg homegaNnR
    apply div_nonneg _ (Real.log_pos (by norm_num)).le
    apply Real.log_nonneg
    exact_mod_cast AroraGB.natMonomialCount_pos maxExpOpt (p.n - kGuess) dSolv
  have hmaxTermNn : 0 ≤
      max ((omega : ℝ) * (Real.log (AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℝ) / Real.log 2))
        (if ((2 * B + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE then
           (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) *
             (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * B + 1 : ℕ) : ℝ)) / Real.log 2)
         else 0) :=
    le_trans hmonTermNn (le_max_left _ _)
  have hguessMono : ∀ {k₀ : ℕ}, k₀ ≤ kGuess →
      ((guessScale * (k₀ : ℚ) * hSplitBits : ℚ) : ℝ) ≤
        (guessScale : ℝ) * (kGuess : ℝ) * hSplitReal := by
    intro k₀ hk₀
    push_cast
    have hkR : (k₀ : ℝ) ≤ (kGuess : ℝ) := by exact_mod_cast hk₀
    exact le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkR hgNnR) hhNnR)
      (mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgNnR (Nat.cast_nonneg kGuess)))
  by_cases hkEqPn : kGuess = p.n
  · subst hkEqPn
    unfold tailCutAlgebraicCostLowerReal
    have h1 : (targetBits : ℝ) ≤ ((guessScale * (p.n : ℚ) * hSplitBits : ℚ) : ℝ) := by exact_mod_cast htbPn
    have h2 := hguessMono le_rfl
    linarith
  have hkLt : kGuess < p.n := by omega
  set kCutNat : ℕ := (Interval.ratCeil (max 0 (targetBits / (guessScale * hSplitBits)))).toNat
  set kLim : ℕ := min (p.n - 1) kCutNat
  set nRemInit : ℕ := p.n - kLim
  set dCapSearch : ℕ := max prec (min (2 * p.n + 1) 129)
  set dRaw : ℕ := AroraGB.findTargetRegDegree maxExpOpt nRemInit dCapSearch iprec targetBits 0 omega 1
  set dMax : ℕ := if dRaw % 2 == 1 then dRaw else dRaw + 1
  set wBMax : ℕ := (Interval.ratCeil (max 0 wLo)).toNat / 2 + 1
  set bFuel : ℕ := max (dMax / 2 + 2) (wBMax + 2)
  set dTableMax : ℕ := max dRaw (2 * bFuel + 1)
  set ampTable : List ℚ := AroraGB.buildTailCutAmpTable wLo iprec 0 wBMax
  obtain ⟨hcutOk, hloopOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hkGt : kLim < kGuess
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
    rcases hcutOk with hlimEq | htbCut
    · have hkLt' : kGuess < (rawParams.normalize iprec).n := hkLt
      have hkGt1 : (rawParams.normalize iprec).n - 1 < kGuess := hlimEq ▸ hkGt
      omega
    · unfold tailCutAlgebraicCostLowerReal
      have h1 : (targetBits : ℝ) ≤ ((guessScale * ((kLim + 1 : ℕ) : ℚ) * hSplitBits : ℚ) : ℝ) := by
        exact_mod_cast htbCut
      have h2 := hguessMono (show kLim + 1 ≤ kGuess by omega)
      linarith
  have hkLeLim : kGuess ≤ kLim := not_lt.mp hkGt
  have hfindLe : ∀ (dM : ℕ) (cfs : List ℕ) (dCur : ℕ) {gb : ℚ} {nR : ℕ}, dCur ≤ prec →
      AroraGB.findTargetRegDegreeWithTable maxExpOpt dM cfs nR prec iprec targetBits gb omega dCur ≤ prec := by
    intro dM cfs dCur
    induction hrem : prec - dCur generalizing dCur with
    | zero =>
      intro gb nR hd
      rw [AroraGB.findTargetRegDegreeWithTable, ite_eq_left (by omega : dCur ≥ prec)]
    | succ r ih =>
      intro gb nR hd
      rw [AroraGB.findTargetRegDegreeWithTable, ite_eq_right (by omega : ¬ dCur ≥ prec)]
      dsimp only
      split_ifs
      · exact ih (dCur + 1) (by omega) (by omega)
      · omega
      · exact ih (dCur + 1) (by omega) (by omega)
  have hMonBoundFrom : ∀ (cfs : List ℕ),
      (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
        cfs = AroraGB.boundedVarDegIter maxExp dTableMax (p.n - kGuess) (1 :: List.replicate dTableMax 0)) →
      ∀ (dDeg : ℕ), dDeg ≤ dSolv →
        let mon := AroraGB.monomialCountWithTable maxExpOpt dTableMax cfs (p.n - kGuess) dDeg
        0 < mon →
        targetBits ≤ guessScale * (kGuess : ℚ) * hSplitBits + (scaleNonneg omega ((ofNat mon).log2 iprec)).lo →
        (targetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro cfs hcfs dDeg hdLeSolv mon hmonPos htbMon
    have hlogC := ((ofNat_contains mon).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hmonPos)) iprec).scaleNonneg homegaNn
    have hmonEq : mon = AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dDeg := by
      rw [show mon = AroraGB.monomialCountWithTable maxExpOpt dTableMax cfs (p.n - kGuess) dDeg from rfl,
          monomialCountWithTable_eq maxExpOpt dTableMax (p.n - kGuess) dDeg cfs hcfs]
      exact AroraGB.monomialCount_eq_natMonomialCount maxExpOpt (p.n - kGuess) dDeg
    have hmono := AroraGB.natMonomialCount_mono_d maxExpOpt (p.n - kGuess) hdLeSolv
    have hlogMono : Real.log ((mon : ℕ) : ℝ) / Real.log 2 ≤
        Real.log ((AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℕ) : ℝ) / Real.log 2 := by
      apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
      apply Real.log_le_log (by exact_mod_cast hmonPos)
      rw [hmonEq]; exact_mod_cast hmono
    have htbMonR : (targetBits : ℝ) ≤ ((guessScale * (kGuess : ℚ) * hSplitBits : ℚ) : ℝ) +
        ((scaleNonneg omega ((ofNat mon).log2 iprec)).lo : ℝ) := by
      exact_mod_cast htbMon
    have hg1 := hguessMono le_rfl
    have hm1 := le_trans hlogC.1 (mul_le_mul_of_nonneg_left hlogMono homegaNnR)
    unfold tailCutAlgebraicCostLowerReal
    have hmaxL := le_max_left
      ((omega : ℝ) * (Real.log (AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℝ) / Real.log 2))
      (if ((2 * B + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE then
         (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) *
           (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * B + 1 : ℕ) : ℝ)) / Real.log 2)
       else 0)
    linarith
  have hScanB : ∀ (cfs : List ℕ),
      (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
        cfs = AroraGB.boundedVarDegIter maxExp dTableMax (p.n - kGuess) (1 :: List.replicate dTableMax 0)) →
      ∀ (rem bCur : ℕ), bCur ≤ B →
        AroraGB.checkFiniteSampleTailCutScanB p maxExpOpt dTableMax (p.n - kGuess) prec iprec cfs ampTable
          targetBits (guessScale * (kGuess : ℚ) * hSplitBits) omega ampScale wLo bCur rem = true →
        (targetBits : ℝ) ≤
          tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
            sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro cfs hcfs rem
    induction rem with
    | zero => intro _ _ h; simp [AroraGB.checkFiniteSampleTailCutScanB] at h
    | succ r ih =>
      intro bCur hbLe hscan
      unfold AroraGB.checkFiniteSampleTailCutScanB at hscan
      dsimp only at hscan
      set guessBits : ℚ := guessScale * (kGuess : ℚ) * hSplitBits
      set ampOk : Bool :=
        decide (((2 * bCur + 1 : ℕ) : ℚ) < wLo) &&
        decide (targetBits ≤ guessBits + ampScale * ((p.n - kGuess : ℕ) : ℚ) * ampTable.getD bCur 0)
      by_cases hamp : ampOk = true
      · rw [ite_eq_left hamp] at hscan
        by_cases hbEq : bCur = B
        · subst hbEq
          simp only [ampOk, Bool.and_eq_true, decide_eq_true_eq] at hamp
          obtain ⟨hltW, htbAmp⟩ := hamp
          have hltWR : ((2 * bCur + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE :=
            lt_of_lt_of_le (by exact_mod_cast hltW) hwLoLe
          have htblLe : ((ampTable.getD bCur 0 : ℚ) : ℝ) ≤
              Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2 := by
            simpa using buildTailCutAmpTable_getD_le hwLoLe iprec wBMax 0 bCur (by simpa using hltW)
          have htbAmpR : (targetBits : ℝ) ≤
              (guessBits : ℝ) + (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) * ((ampTable.getD bCur 0 : ℚ) : ℝ) := by
            have h1 : (targetBits : ℝ) ≤ ((guessBits + ampScale * ((p.n - kGuess : ℕ) : ℚ) * ampTable.getD bCur 0 : ℚ) : ℝ) := by
              exact_mod_cast htbAmp
            simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using h1
          have hampScaled :
              (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) * ((ampTable.getD bCur 0 : ℚ) : ℝ) ≤
                (ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) *
                  (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2) :=
            mul_le_mul_of_nonneg_left htblLe (mul_nonneg hampNnR (Nat.cast_nonneg _))
          unfold tailCutAlgebraicCostLowerReal
          rw [ite_eq_left hltWR]
          have hg1 := hguessMono le_rfl
          have hmaxR := le_max_right
            ((omega : ℝ) * (Real.log (AroraGB.natMonomialCount maxExpOpt (p.n - kGuess) dSolv : ℝ) / Real.log 2))
            ((ampScale : ℝ) * ((p.n - kGuess : ℕ) : ℝ) *
              (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2))
          linarith
        · exact ih (bCur + 1) (by omega) hscan
      · rw [ite_eq_right hamp] at hscan
        set monRaw : ℕ := AroraGB.monomialCountWithTable maxExpOpt dTableMax cfs (p.n - kGuess) (2 * bCur + 1)
        set rawOk : Bool :=
          decide (monRaw > 0) &&
          decide (targetBits ≤ guessBits + (scaleNonneg omega ((ofNat monRaw).log2 iprec)).lo)
        by_cases hraw : rawOk = true
        · simp only [rawOk, Bool.and_eq_true, decide_eq_true_eq] at hraw
          exact hMonBoundFrom cfs hcfs (2 * bCur + 1) (by omega) hraw.1 hraw.2
        · rw [ite_eq_right hraw] at hscan
          set D := AroraGB.tailCutBoundedEquationsAt p bCur (p.n - kGuess) iprec
          set dCap : ℕ := AroraGB.findTargetRegDegreeWithTable maxExpOpt dTableMax cfs (p.n - kGuess) prec iprec targetBits guessBits omega (min 1 prec)
          set dCheck : ℕ := (AroraGB.degreeOfRegularity (p.n - kGuess) D dCap).getD dCap
          set mon : ℕ := AroraGB.monomialCountWithTable maxExpOpt dTableMax cfs (p.n - kGuess) dCheck
          set hilbOk : Bool :=
            decide (mon > 0) &&
            decide (targetBits ≤ guessBits + (scaleNonneg omega ((ofNat mon).log2 iprec)).lo)
          by_cases hhilb : hilbOk = true
          · rw [ite_eq_left hhilb] at hscan
            by_cases hbEq : bCur = B
            · subst hbEq
              simp only [hilbOk, Bool.and_eq_true, decide_eq_true_eq] at hhilb
              have hdCapLe : dCap ≤ prec := hfindLe dTableMax cfs (min 1 prec) (min_le_right 1 prec)
              have hDPos := tailCutBoundedEquationsAt_deg_pos p bCur (p.n - kGuess) iprec
              have hdLe : dCheck ≤ dSolv := by
                cases hreg : AroraGB.degreeOfRegularity (p.n - kGuess) D dCap with
                | none =>
                  have hall := degreeOfRegularity_eq_none hreg
                  simp only [dCheck, hreg, Option.getD_none]
                  by_contra hlt
                  have hltCap : dSolv < dCap := not_le.mp hlt
                  have h1 := hvalReg.1 (lt_of_lt_of_le hltCap hdCapLe)
                  have h2 := hall dSolv hltCap
                  rw [hilbertSeries_prefix_eq_of_deg_pos (p.n - kGuess) dCap prec D hDPos hdCapLe hltCap] at h2
                  dsimp only [D, p, prec] at h1 h2
                  omega
                | some d0 =>
                  have ⟨hd0Lt, _, h0nn⟩ := degreeOfRegularity_eq_some hreg
                  simp only [dCheck, hreg, Option.getD_some]
                  by_contra hlt
                  have hlt0 : dSolv < d0 := not_le.mp hlt
                  have hltCap : dSolv < dCap := lt_trans hlt0 hd0Lt
                  have h1 := hvalReg.1 (lt_of_lt_of_le hltCap hdCapLe)
                  have h2 := h0nn dSolv hlt0
                  rw [hilbertSeries_prefix_eq_of_deg_pos (p.n - kGuess) dCap prec D hDPos hdCapLe hltCap] at h2
                  dsimp only [D, p, prec] at h1 h2
                  omega
              exact hMonBoundFrom cfs hcfs dCheck hdLe hhilb.1 hhilb.2
            · exact ih (bCur + 1) (by omega) hscan
          · rw [ite_eq_right hhilb] at hscan; simp at hscan
  have hOneK : ∀ (cfs : List ℕ),
      (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
        cfs = AroraGB.boundedVarDegIter maxExp dTableMax (p.n - kGuess) (1 :: List.replicate dTableMax 0)) →
      AroraGB.checkFiniteSampleTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
        prec iprec dTableMax bFuel ampTable cfs kGuess = true →
      (targetBits : ℝ) ≤
        tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
          sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro cfs hcfs hok
    unfold AroraGB.checkFiniteSampleTailCutOneK at hok
    rw [ite_eq_right (by omega : ¬ kGuess ≥ p.n)] at hok
    dsimp only at hok
    by_cases htbG : targetBits ≤ guessScale * (kGuess : ℚ) * hSplitBits
    · unfold tailCutAlgebraicCostLowerReal
      have h1 : (targetBits : ℝ) ≤ ((guessScale * (kGuess : ℚ) * hSplitBits : ℚ) : ℝ) := by exact_mod_cast htbG
      have h2 := hguessMono le_rfl
      linarith
    · rw [ite_eq_right htbG] at hok
      exact hScanB cfs hcfs bFuel 0 (Nat.zero_le B) hok
  have hDown : ∀ (k : ℕ) (cfs : List ℕ), k < p.n → kGuess ≤ k →
      (∀ maxExp, maxExpOpt = some maxExp → 2 ≤ maxExp →
        cfs = AroraGB.boundedVarDegIter maxExp dTableMax (p.n - k) (1 :: List.replicate dTableMax 0)) →
      AroraGB.checkFiniteSampleTailCutKDown p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
        prec iprec dTableMax bFuel ampTable cfs k = true →
      (targetBits : ℝ) ≤
        tailCutAlgebraicCostLowerReal (p.n - kGuess) maxExpOpt kGuess B dSolv
          sigmaE hSplitReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro k
    induction k with
    | zero =>
      intro cfs _ hk0 hcfs hok
      have hkEq0 : kGuess = 0 := by omega
      subst hkEq0
      exact hOneK cfs hcfs hok
    | succ kPrev ih =>
      intro cfs hkLtPn hkLeK hcfs hok
      unfold AroraGB.checkFiniteSampleTailCutKDown at hok
      have hokHere : AroraGB.checkFiniteSampleTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
          prec iprec dTableMax bFuel ampTable cfs (kPrev + 1) = true := by
        by_contra h
        have hf : (!AroraGB.checkFiniteSampleTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
            prec iprec dTableMax bFuel ampTable cfs (kPrev + 1)) = true := by
          simp [Bool.eq_false_iff.mpr h]
        rw [ite_eq_left hf] at hok; simp at hok
      have hnotF : ¬ (!AroraGB.checkFiniteSampleTailCutOneK p maxExpOpt targetBits hSplitBits guessScale omega ampScale wLo
          prec iprec dTableMax bFuel ampTable cfs (kPrev + 1)) = true := by
        simp [hokHere]
      rw [ite_eq_right hnotF] at hok
      dsimp only at hok
      by_cases heq : kGuess = kPrev + 1
      · subst heq
        exact hOneK cfs hcfs hokHere
      · rw [ite_eq_right (by omega : ¬ kPrev + 1 ≥ p.n)] at hok
        refine ih _ (by omega) (by omega) (fun maxExp hme hme2 => ?_) hok
        rw [hme]; dsimp only
        rw [ite_eq_left hme2, hcfs maxExp hme hme2,
            show p.n - kPrev = (p.n - (kPrev + 1)) + 1 by omega,
            boundedVarDegIter_succ_right]
  refine hDown kLim _ (by dsimp only [kLim]; omega) hkLeLim (fun maxExp hme hme2 => ?_) hloopOk
  change (match maxExpOpt with
    | some me => if me ≥ 2 then AroraGB.boundedVarDegIter me dTableMax nRemInit (1 :: List.replicate dTableMax 0) else []
    | none => []) = _
  rw [hme]; dsimp only
  exact ite_eq_left hme2

/-! ### Wave 24 — Exact `Finset.card` Combinatorial Cardinality Proofs (`natMonomialCount` &
    `blockBinaryMonomials`) and `.blockBinary` Block-Simplex Quotient Algebraic Soundness -/

/-- Exact recursive sum identity for `AroraGB.blockBinaryMonomials`:
`blockBinaryMonomials k B d = ∑_{j=0}^{d} C(k, j) · (B - 1)^j`. -/
theorem AroraGB.blockBinaryMonomials_eq_sum (k B d : ℕ) :
    AroraGB.blockBinaryMonomials k B d =
      ∑ j ∈ Finset.range (d + 1), Nat.choose k j * (B - 1) ^ j := by
  unfold AroraGB.blockBinaryMonomials
  rw [blockBinaryMonomials_go_eq, Nat.zero_add]
  simp_rw [Nat.zero_add]
  by_cases hdk : d ≤ k
  · rw [Nat.min_eq_left hdk]
  · rw [Nat.min_eq_right (by omega : k ≤ d)]
    apply Finset.sum_subset (Finset.range_mono (by omega : k + 1 ≤ d + 1))
    intro j _ hjNot
    simp only [Finset.mem_range, not_lt] at hjNot
    rw [Nat.choose_eq_zero_of_lt (by omega : k < j), Nat.zero_mul]

/-- Monotonicity of `AroraGB.blockBinaryMonomials` in degree `d` and positivity (`≥ 1`). -/
theorem AroraGB.blockBinaryMonomials_pos (k B d : ℕ) :
    1 ≤ AroraGB.blockBinaryMonomials k B d := by
  rw [AroraGB.blockBinaryMonomials_eq_sum]
  have h0 : 0 ∈ Finset.range (d + 1) := Finset.mem_range.mpr (Nat.succ_pos d)
  have hle := Finset.single_le_sum (f := fun j => Nat.choose k j * (B - 1) ^ j)
    (fun _ _ => Nat.zero_le _) h0
  simpa using hle

theorem AroraGB.blockBinaryMonomials_mono_d (k B : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    AroraGB.blockBinaryMonomials k B d₁ ≤ AroraGB.blockBinaryMonomials k B d₂ := by
  rw [AroraGB.blockBinaryMonomials_eq_sum, AroraGB.blockBinaryMonomials_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega : d₁ + 1 ≤ d₂ + 1))

/-- **Exact `Finset.card` Combinatorial Cardinality of `AroraGB.blockBinaryMonomials`**:
For `k` blocks of length `B ≥ 1` and degree bound `d`, `blockBinaryMonomials k B d` equals the
EXACT cardinality of the finite set of block-simplex quotient monomials
`{ e : Fin k → Fin B | |{ r : Fin k | (e r : ℕ) ≠ 0 }| ≤ d }` (where `e r = 0` denotes degree `0`
in block `r` and `e r = u ∈ {1, …, B - 1}` denotes the unique variable `x_{r, u}` surviving
intra-block orthogonality `x_{r,u} x_{r,v} = 0` and block-sum `∑_{j=1}^B x_{r,j} = 1`)! -/
theorem AroraGB.blockBinaryMonomials_eq_card_blockSimplex (k B d : ℕ) (hB : 1 ≤ B) :
    AroraGB.blockBinaryMonomials k B d =
      (Finset.univ.filter (fun e : Fin k → Fin B =>
        (Finset.univ.filter (fun r : Fin k => (e r : ℕ) ≠ 0)).card ≤ d)).card := by
  have : NeZero B := ⟨by omega⟩
  induction k generalizing d with
  | zero =>
    rw [AroraGB.blockBinaryMonomials_eq_sum]
    have hlhs : ∑ j ∈ Finset.range (d + 1), Nat.choose 0 j * (B - 1) ^ j = 1 := by
      rw [Finset.sum_range_succ']
      simp
    rw [hlhs]
    have hfilt : (Finset.univ.filter (fun e : Fin 0 → Fin B =>
        (Finset.univ.filter (fun r : Fin 0 => (e r : ℕ) ≠ 0)).card ≤ d)) = Finset.univ := by
      ext e; simp
    rw [hfilt, Finset.card_univ]; simp
  | succ k ih =>
    -- Split `Fin (k + 1) → Fin B` via `(e 0, Fin.tail e)` into `Fin B × (Fin k → Fin B)`!
    let S := Finset.univ.filter (fun e : Fin (k + 1) → Fin B =>
      (Finset.univ.filter (fun r : Fin (k + 1) => (e r : ℕ) ≠ 0)).card ≤ d)
    let T := Finset.univ.filter (fun p : Fin B × (Fin k → Fin B) =>
      (if (p.1 : ℕ) = 0 then 0 else 1) +
        (Finset.univ.filter (fun r : Fin k => (p.2 r : ℕ) ≠ 0)).card ≤ d)
    have hcardST : S.card = T.card := by
      refine Finset.card_bij (fun e _ => (e 0, Fin.tail e)) ?_ ?_ ?_
      · intro e he
        simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have hsupp :
            (Finset.univ.filter (fun r : Fin (k + 1) => (e r : ℕ) ≠ 0)).card =
              (if (e 0 : ℕ) = 0 then 0 else 1) +
                (Finset.univ.filter (fun r : Fin k => (Fin.tail e r : ℕ) ≠ 0)).card := by
          rw [Fin.card_filter_univ_succ]
          by_cases h0 : (e 0 : ℕ) = 0
          · simp [Fin.tail, h0]
          · simp [Fin.tail, h0]; omega
        omega
      · intro e₁ _ e₂ _ heq
        have h0 : e₁ 0 = e₂ 0 := congrArg Prod.fst heq
        have ht : Fin.tail e₁ = Fin.tail e₂ := congrArg Prod.snd heq
        funext i
        refine Fin.cases h0 (fun j => congrFun ht j) i
      · intro p hp
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Fin.cons p.1 p.2, ?_, by simp [Fin.tail_cons]⟩
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [Fin.card_filter_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        split_ifs at hp ⊢ <;> omega
    rw [hcardST]
    -- Partition `T` by `p.1 = 0` vs `p.1 ≠ 0`!
    have hcardT : T.card =
        ∑ a : Fin B, (Finset.univ.filter (fun f : Fin k → Fin B =>
          (if (a : ℕ) = 0 then 0 else 1) +
            (Finset.univ.filter (fun r : Fin k => (f r : ℕ) ≠ 0)).card ≤ d)).card := by
      have hfib := Finset.card_eq_sum_card_fiberwise (s := T) (t := (Finset.univ : Finset (Fin B)))
        (f := Prod.fst) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun a _ => ?_
      refine Finset.card_bij (fun p _ => p.2) ?_ ?_ ?_
      · intro p hp
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨h1, rfl⟩; exact h1
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext (hp₁.2.trans hp₂.2.symm) heq
      · intro f hf
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
        exact ⟨(a, f), ⟨hf, rfl⟩, rfl⟩
    rw [hcardT]
    have hsumSplit :
        ∑ a : Fin B, (Finset.univ.filter (fun f : Fin k → Fin B =>
          (if (a : ℕ) = 0 then 0 else 1) +
            (Finset.univ.filter (fun r : Fin k => (f r : ℕ) ≠ 0)).card ≤ d)).card =
        (Finset.univ.filter (fun f : Fin k → Fin B =>
          (Finset.univ.filter (fun r : Fin k => (f r : ℕ) ≠ 0)).card ≤ d)).card +
        (B - 1) * (Finset.univ.filter (fun f : Fin k → Fin B =>
          1 + (Finset.univ.filter (fun r : Fin k => (f r : ℕ) ≠ 0)).card ≤ d)).card := by
      let z0 : Fin B := ⟨0, by omega⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z0)]
      have hz0 : (z0 : ℕ) = 0 := rfl
      simp only [hz0, ↓reduceIte, Nat.zero_add]
      congr 1
      have herase : ∀ a ∈ (Finset.univ : Finset (Fin B)).erase z0,
          (if (a : ℕ) = 0 then 0 else 1) = 1 := by
        intro a ha
        have hne : a ≠ z0 := (Finset.mem_erase.mp ha).1
        have hneN : (a : ℕ) ≠ 0 := fun h => hne (Fin.ext h)
        exact ite_eq_right hneN
      rw [Finset.sum_congr rfl (fun a ha => by rw [herase a ha]), Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ, Fintype.card_fin,
          smul_eq_mul]
    rw [hsumSplit, ← ih d]
    cases d with
    | zero =>
      have hempty : (Finset.univ.filter (fun f : Fin k → Fin B =>
          1 + (Finset.univ.filter (fun r : Fin k => (f r : ℕ) ≠ 0)).card ≤ 0)) = ∅ := by
        ext f; simp
      rw [hempty, Finset.card_empty, Nat.mul_zero, Nat.add_zero]
      rw [AroraGB.blockBinaryMonomials_eq_sum, AroraGB.blockBinaryMonomials_eq_sum]
      simp
    | succ m =>
      have hfiltEq : (Finset.univ.filter (fun f : Fin k → Fin B =>
          1 + (Finset.univ.filter (fun r : Fin k => (f r : ℕ) ≠ 0)).card ≤ m + 1)) =
        (Finset.univ.filter (fun f : Fin k → Fin B =>
          (Finset.univ.filter (fun r : Fin k => (f r : ℕ) ≠ 0)).card ≤ m)) := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
      rw [hfiltEq, ← ih m, AroraGB.blockBinaryMonomials_eq_sum,
          AroraGB.blockBinaryMonomials_eq_sum, AroraGB.blockBinaryMonomials_eq_sum]
      rw [Finset.sum_range_succ' (fun j => Nat.choose (k + 1) j * (B - 1) ^ j) (m + 1)]
      simp only [Nat.choose_zero_right, pow_zero, Nat.mul_one]
      have hterm : ∀ j,
          Nat.choose (k + 1) (j + 1) * (B - 1) ^ (j + 1) =
            (B - 1) * (Nat.choose k j * (B - 1) ^ j) + Nat.choose k (j + 1) * (B - 1) ^ (j + 1) := by
        intro j; rw [Nat.choose_succ_succ, pow_succ]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [Finset.sum_range_succ' (fun j => Nat.choose k j * (B - 1) ^ j) (m + 1)]
      simp only [Nat.choose_zero_right, pow_zero, Nat.mul_one]
      omega

/-- **Exact `Finset.card` Combinatorial Cardinality of `AroraGB.natMonomialCount`**:
Proves that `AroraGB.natMonomialCount maxExpOpt n d` equals the EXACT cardinality of the finite
multi-index set of monomials in `n` variables of total degree `≤ d`:
1. `maxExpOpt = some maxExp` (`1 ≤ maxExp`):
   `|{ e : Fin n → Fin (maxExp + 1) | ∑ i, (e i : ℕ) ≤ d }|`,
2. `maxExpOpt = none`:
   `|{ e : Fin n → Fin (d + 1) | ∑ i, (e i : ℕ) ≤ d }|` (`= C(n + d, d)`). -/
theorem AroraGB.natMonomialCount_eq_card_multiIndex (n d : ℕ) :
    (∀ maxExp : ℕ, 1 ≤ maxExp →
      AroraGB.natMonomialCount (some maxExp) n d =
        (Finset.univ.filter (fun e : Fin n → Fin (maxExp + 1) =>
          (∑ i : Fin n, (e i : ℕ)) ≤ d)).card) ∧
    (AroraGB.natMonomialCount none n d =
      (Finset.univ.filter (fun e : Fin n → Fin (d + 1) =>
        (∑ i : Fin n, (e i : ℕ)) ≤ d)).card) := by
  -- Helper: exact `Finset.card` of `{ e : Fin n → Fin (M + 1) | ∑ e i ≤ d }` satisfies
  -- the polynomial-convolution recurrence `C(n + 1, d) = ∑_{j=0}^{min d M} C(n, d - j)`!
  have hcardRec : ∀ (M m k : ℕ),
      (Finset.univ.filter (fun e : Fin (m + 1) → Fin (M + 1) =>
        (∑ i : Fin (m + 1), (e i : ℕ)) ≤ k)).card =
      ∑ j ∈ Finset.range (min k M + 1),
        (Finset.univ.filter (fun f : Fin m → Fin (M + 1) =>
          (∑ i : Fin m, (f i : ℕ)) ≤ k - j)).card := by
    intro M m k
    let S := Finset.univ.filter (fun e : Fin (m + 1) → Fin (M + 1) =>
      (∑ i : Fin (m + 1), (e i : ℕ)) ≤ k)
    have hfib := Finset.card_eq_sum_card_fiberwise (s := S) (t := (Finset.univ : Finset (Fin (M + 1))))
      (f := fun e => e 0) (fun _ _ => Finset.mem_univ _)
    rw [hfib]
    have hsumFin :
        ∑ a : Fin (M + 1), (S.filter (fun e => e 0 = a)).card =
        ∑ j ∈ Finset.range (M + 1),
          if j ≤ k then
            (Finset.univ.filter (fun f : Fin m → Fin (M + 1) =>
              (∑ i : Fin m, (f i : ℕ)) ≤ k - j)).card
          else 0 := by
      refine Finset.sum_bij (fun (a : Fin (M + 1)) _ => (a : ℕ)) ?_ ?_ ?_ ?_
      · intro a _; exact Finset.mem_range.mpr a.isLt
      · intro a₁ _ a₂ _ hEq; exact Fin.ext hEq
      · intro j hj; exact ⟨⟨j, Finset.mem_range.mp hj⟩, Finset.mem_univ _, rfl⟩
      · intro a _
        by_cases hjk : (a : ℕ) ≤ k
        · rw [ite_eq_left hjk]
          refine Finset.card_bij (fun e _ => Fin.tail e) ?_ ?_ ?_
          · intro e he
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            rcases he with ⟨hsum, h0⟩
            rw [Fin.sum_univ_succ, h0] at hsum
            simp only [Fin.tail]
            omega
          · intro e₁ he₁ e₂ he₂ heq
            simp only [Finset.mem_filter] at he₁ he₂
            funext i
            refine Fin.cases (he₁.2.trans he₂.2.symm) (fun r => congrFun heq r) i
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
            refine ⟨Fin.cons a f, ?_, by simp [Fin.tail_cons]⟩
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨?_, by simp⟩
            rw [Fin.sum_univ_succ]
            simp only [Fin.cons_zero, Fin.cons_succ]
            omega
        · rw [ite_eq_right hjk]
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro e he h0
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he
          rw [Fin.sum_univ_succ, h0] at he
          omega
    rw [hsumFin]
    rw [← Finset.sum_subset (Finset.range_mono (by omega : min k M + 1 ≤ M + 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjLe : j ≤ k := by have := Finset.mem_range.mp hj; omega
      exact ite_eq_left hjLe
    · intro j hjMem hjNot
      have hjLt : j < M + 1 := Finset.mem_range.mp hjMem
      simp only [Finset.mem_range, not_lt] at hjNot
      have hnotLe : ¬ j ≤ k := by omega
      exact ite_eq_right hnotLe
  -- Also exact polynomial-coefficient evaluation of `natMonomialCount (some maxExp) n d`:
  -- `natMonomialCount (some maxExp) n d = ∑_{u=0}^{d} ((1 + X + … + X^maxExp)^n).coeff u`!
  have hpolyEqCard : ∀ (M m k : ℕ),
      (∑ u ∈ Finset.range (k + 1),
        (((∑ j ∈ Finset.range (M + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ m)).coeff u) =
      (Finset.univ.filter (fun e : Fin m → Fin (M + 1) =>
        (∑ i : Fin m, (e i : ℕ)) ≤ k)).card := by
    intro M m
    induction m with
    | zero =>
      intro k
      simp only [pow_zero]
      rw [Finset.sum_range_succ']
      simp only [Polynomial.coeff_one]
      have hzeros : ∑ u ∈ Finset.range k, (if u + 1 = 0 then (1 : ℕ) else 0) = 0 := by simp
      rw [hzeros, Nat.zero_add]
      simp only [↓reduceIte]
      have hfilt : (Finset.univ.filter (fun e : Fin 0 → Fin (M + 1) =>
          (∑ i : Fin 0, (e i : ℕ)) ≤ k)) = Finset.univ := by ext e; simp
      rw [hfilt, Finset.card_univ]; simp
    | succ m ih =>
      intro k
      rw [hcardRec M m k]
      let P : Polynomial ℕ := ∑ j ∈ Finset.range (M + 1), (Polynomial.X : Polynomial ℕ) ^ j
      have hsumCoeffNat : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℕ) (u : ℕ),
          (∑ x ∈ s, f x).coeff u = ∑ x ∈ s, (f x).coeff u := by
        intro s f u
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ihs => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ihs]
      have hstep : ∀ u : ℕ, (P ^ (m + 1)).coeff u =
          ∑ j ∈ Finset.range (M + 1), if j ≤ u then (P ^ m).coeff (u - j) else 0 := by
        intro u
        rw [pow_succ, mul_comm, show P = ∑ j ∈ Finset.range (M + 1), (Polynomial.X : Polynomial ℕ) ^ j from rfl,
            Finset.sum_mul, hsumCoeffNat]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_comm, Polynomial.coeff_mul_X_pow']
      have hstep' : ∑ u ∈ Finset.range (k + 1), (P ^ (m + 1)).coeff u =
          ∑ u ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (M + 1),
            if j ≤ u then (P ^ m).coeff (u - j) else 0 :=
        Finset.sum_congr rfl fun u _ => hstep u
      rw [hstep', Finset.sum_comm]
      have hinner' : ∀ j ∈ Finset.range (M + 1),
          (∑ u ∈ Finset.range (k + 1), if j ≤ u then (P ^ m).coeff (u - j) else 0) =
          if j ≤ k then ∑ t ∈ Finset.range (k - j + 1), (P ^ m).coeff t else 0 := by
        intro j _
        rw [← Finset.sum_filter]
        by_cases hjk : j ≤ k
        · rw [ite_eq_left hjk]
          refine Finset.sum_bij (fun u _ => u - j) ?_ ?_ ?_ ?_
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
          · intro u₁ hu₁ u₂ hu₂ heq
            simp only [Finset.mem_filter] at hu₁ hu₂; omega
          · intro t ht
            simp only [Finset.mem_range] at ht
            exact ⟨t + j, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩
          · intro _ _; rfl
        · rw [ite_eq_right hjk]
          refine Finset.sum_eq_zero fun u hu => ?_
          simp only [Finset.mem_filter, Finset.mem_range] at hu; omega
      rw [Finset.sum_congr rfl hinner']
      rw [← Finset.sum_subset (Finset.range_mono (by omega : min k M + 1 ≤ M + 1))]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
        rw [ite_eq_left hjk, ih (k - j)]
      · intro j hjMem hjNot
        have hjLt : j < M + 1 := Finset.mem_range.mp hjMem
        simp only [Finset.mem_range, not_lt] at hjNot
        exact ite_eq_right (by omega : ¬ j ≤ k)
  -- Exact polynomial-coefficient evaluation of `boundedVarDegIter maxExp d m (1 :: replicate d 0)`:
  have hiterEqCoeff : ∀ (maxExp : ℕ) (m : ℕ),
      (AroraGB.boundedVarDegIter maxExp d m (1 :: List.replicate d 0)).length = d + 1 ∧
      ∀ u ≤ d, (AroraGB.boundedVarDegIter maxExp d m (1 :: List.replicate d 0)).getD u 0 =
        ((∑ j ∈ Finset.range (maxExp + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ m).coeff u := by
    intro maxExp m
    let P : Polynomial ℕ := ∑ j ∈ Finset.range (maxExp + 1), (Polynomial.X : Polynomial ℕ) ^ j
    have hsumCoeffNat : ∀ (s : Finset ℕ) (f : ℕ → Polynomial ℕ) (u : ℕ),
        (∑ x ∈ s, f x).coeff u = ∑ x ∈ s, (f x).coeff u := by
      intro s f u
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ihs => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ihs]
    induction m with
    | zero =>
      refine ⟨by simp [AroraGB.boundedVarDegIter], fun u _ => ?_⟩
      simp only [AroraGB.boundedVarDegIter, pow_zero, Polynomial.coeff_one]
      cases u with
      | zero => simp
      | succ r =>
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
        by_cases hr : r < d
        · rw [List.getElem?_replicate, ite_eq_left hr]; rfl
        · rw [List.getElem?_replicate, ite_eq_right hr]; rfl
    | succ m ih =>
      obtain ⟨hlen, hcoeff⟩ := ih
      rw [boundedVarDegIter_succ_right]
      refine ⟨boundedVarDegStep_length maxExp _ (d + 1) 0, fun u hu => ?_⟩
      rw [boundedVarDegStep_getD maxExp _ (d + 1) 0 u (by omega), Nat.zero_add]
      unfold AroraGB.boundedVarDegCoeff
      rw [foldl_add_eq_add_sum, Nat.zero_add,
          list_sum_drop_take_eq_Icc _ (if u > maxExp then u - maxExp else 0) u (by split_ifs <;> omega)]
      -- Evaluate `(P ^ (m + 1)).coeff u = ∑_{j=0}^{min u maxExp} (P ^ m).coeff (u - j)`!
      have hpolyStep : (P ^ (m + 1)).coeff u =
          ∑ j ∈ Finset.range (min u maxExp + 1), (P ^ m).coeff (u - j) := by
        rw [pow_succ, mul_comm, show P = ∑ j ∈ Finset.range (maxExp + 1), (Polynomial.X : Polynomial ℕ) ^ j from rfl,
            Finset.sum_mul, hsumCoeffNat]
        have hrew : ∀ j ∈ Finset.range (maxExp + 1),
            ((Polynomial.X : Polynomial ℕ) ^ j * P ^ m).coeff u =
              if j ≤ u then (P ^ m).coeff (u - j) else 0 := fun j _ => by
          rw [mul_comm, Polynomial.coeff_mul_X_pow']
        rw [Finset.sum_congr rfl hrew,
            ← Finset.sum_subset (Finset.range_mono (by omega : min u maxExp + 1 ≤ maxExp + 1))]
        · refine Finset.sum_congr rfl fun j hj => ite_eq_left (by have := Finset.mem_range.mp hj; omega)
        · intro j hjMem hjNot
          have hjLt : j < maxExp + 1 := Finset.mem_range.mp hjMem
          simp only [Finset.mem_range, not_lt] at hjNot
          exact ite_eq_right (by omega : ¬ j ≤ u)
      rw [hpolyStep]
      refine Finset.sum_bij (fun t _ => u - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht; simp only [Finset.mem_range]; split_ifs at ht <;> omega
      · intro t₁ ht₁ t₂ ht₂ heq; simp only [Finset.mem_Icc] at ht₁ ht₂; omega
      · intro j hj
        simp only [Finset.mem_range] at hj
        exact ⟨u - j, by simp only [Finset.mem_Icc]; split_ifs <;> omega, by omega⟩
      · intro t ht
        simp only [Finset.mem_Icc] at ht
        rw [hcoeff t (by omega), show u - (u - t) = t by omega]
  refine ⟨fun maxExp hme => ?_, ?_⟩
  · have hnatEq : AroraGB.natMonomialCount (some maxExp) n d =
        ∑ u ∈ Finset.range (d + 1),
          ((∑ j ∈ Finset.range (maxExp + 1), (Polynomial.X : Polynomial ℕ) ^ j) ^ n).coeff u := by
      unfold AroraGB.natMonomialCount
      dsimp only
      unfold AroraGB.boundedVarDegMonomialsList
      rw [ite_eq_right (by simp [beq_iff_eq]; omega : ¬ (maxExp == 0) = true)]
      by_cases h1 : maxExp = 1
      · subst h1
        rw [ite_eq_left (by rfl : (1 == 1) = true)]
        unfold AroraGB.squareFreeMonomials
        rw [squareFreeMonomials_go_eq, Nat.zero_add]
        simp_rw [Nat.zero_add]
        have hP1 : ∑ j ∈ Finset.range 2, (Polynomial.X : Polynomial ℕ) ^ j = Polynomial.X + 1 := by
          rw [Finset.sum_range_succ, Finset.sum_range_one]; ring
        rw [hP1]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Polynomial.coeff_X_add_one_pow]; simp
      · rw [ite_eq_right (by simp [beq_iff_eq, h1] : ¬ (maxExp == 1) = true)]
        obtain ⟨hlen, hcoeff⟩ := hiterEqCoeff maxExp n
        rw [foldl_add_eq_add_sum, Nat.zero_add]
        have hsumList : ∀ (l : List ℕ), l.sum = ∑ u ∈ Finset.range l.length, l.getD u 0 := by
          intro l
          have h := list_sum_drop_take_eq_Icc l 0 (l.length - 1) (Nat.zero_le _)
          cases l with
          | nil => simp
          | cons a rest =>
            simp only [List.length_cons, List.drop_zero, Nat.sub_zero, Nat.add_sub_cancel] at h
            have htake : List.take (rest.length + 1) (a :: rest) = a :: rest :=
              List.take_of_length_le (by simp)
            rw [htake] at h
            rw [h]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext u; simp only [Finset.mem_Icc, Finset.mem_range, List.length_cons]; omega
        rw [hsumList, hlen]
        refine Finset.sum_congr rfl fun u hu => hcoeff u (by have := Finset.mem_range.mp hu; omega)
    rw [hnatEq]
    exact hpolyEqCard maxExp n d
  · -- `maxExpOpt = none`: `Nat.choose (n + d) d = card { e : Fin n → Fin (d + 1) | ∑ e i ≤ d }`!
    unfold AroraGB.natMonomialCount
    have hchooseCard : ∀ (m k : ℕ),
        Nat.choose (m + k) k =
          (Finset.univ.filter (fun e : Fin m → Fin (k + 1) =>
            (∑ i : Fin m, (e i : ℕ)) ≤ k)).card := by
      intro m
      induction m with
      | zero =>
        intro k
        simp only [Nat.zero_add, Nat.choose_self]
        have hfilt : (Finset.univ.filter (fun e : Fin 0 → Fin (k + 1) =>
            (∑ i : Fin 0, (e i : ℕ)) ≤ k)) = Finset.univ := by ext e; simp
        rw [hfilt, Finset.card_univ]; simp
      | succ m ih =>
        intro k
        rw [hcardRec k m k, min_self]
        have hshrink : ∀ j ∈ Finset.range (k + 1),
            (Finset.univ.filter (fun f : Fin m → Fin (k + 1) =>
              (∑ i : Fin m, (f i : ℕ)) ≤ k - j)).card =
            (Finset.univ.filter (fun f : Fin m → Fin (k - j + 1) =>
              (∑ i : Fin m, (f i : ℕ)) ≤ k - j)).card := by
          intro j hj
          have hjk : j ≤ k := by have := Finset.mem_range.mp hj; omega
          refine Finset.card_bij
            (fun f hf i => ⟨(f i : ℕ), by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
              have hle := Finset.single_le_sum (f := fun r : Fin m => (f r : ℕ))
                (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
              omega⟩) ?_ ?_ ?_
          · intro f hf
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢
            exact hf
          · intro f₁ _ f₂ _ heq
            funext i
            have hi := congrFun heq i
            exact Fin.ext (congrArg (fun x : Fin (k - j + 1) => x.val) hi)
          · intro g hg
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
            refine ⟨fun i => ⟨(g i : ℕ), by omega⟩, ?_, by funext i; exact Fin.ext rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hg
        rw [Finset.sum_congr rfl hshrink]
        have hsumChoose : ∀ t : ℕ,
            ∑ u ∈ Finset.range (t + 1), Nat.choose (m + u) u = Nat.choose (m + 1 + t) t := by
          intro t
          induction t with
          | zero => simp
          | succ r ihr =>
            rw [Finset.sum_range_succ, ihr,
                show m + 1 + (r + 1) = (m + 1 + r) + 1 by omega,
                Nat.choose_succ_succ, show m + (r + 1) = m + 1 + r by omega]
        rw [← hsumChoose k]
        refine (Finset.sum_bij (fun u _ => k - u) ?_ ?_ ?_ ?_).symm
        · intro u hu; simp only [Finset.mem_range] at hu ⊢; omega
        · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_range] at hu₁ hu₂; omega
        · intro j hj; simp only [Finset.mem_range] at hj
          exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro u _
          exact (ih (k - u)).symm
    exact hchooseCard n d

/-- Exact real `log₂` cost model for `.blockBinary numBlocks blockLen` tail-cut algebraic
attacks using the exact block-simplex quotient monomial count
`blockBinaryMonomials (numBlocks - kGuess) blockLen dSolv` (strictly tighter/more conservative
than `squareFreeMonomials`!). -/
noncomputable def blockBinaryTailCutAlgebraicCostLowerReal (numBlocks blockLen kGuess B dSolv : ℕ)
    (sigmaE hBlockReal guessScale omega ampScale : ℝ) : ℝ :=
  let kRem : ℕ := numBlocks - kGuess
  guessScale * (kGuess : ℝ) * hBlockReal +
    max (omega * (Real.log (AroraGB.blockBinaryMonomials kRem blockLen dSolv : ℝ) / Real.log 2))
      (if ((2 * B + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE then
         ampScale * ((kRem * (blockLen - 1) : ℕ) : ℝ) *
           (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * B + 1 : ℕ) : ℝ)) / Real.log 2)
       else 0)

/-- Exact discrete-Gaussian PMF version of `blockBinaryTailCutAlgebraicCostLowerReal`. -/
noncomputable def blockBinaryTailCutPMFAlgebraicCostLowerReal (numBlocks blockLen kGuess B dSolv : ℕ)
    (sigmaE hBlockReal guessScale omega ampScale : ℝ) : ℝ :=
  let kRem : ℕ := numBlocks - kGuess
  guessScale * (kGuess : ℝ) * hBlockReal +
    max (omega * (Real.log (AroraGB.blockBinaryMonomials kRem blockLen dSolv : ℝ) / Real.log 2))
      (ampScale * ((kRem * (blockLen - 1) : ℕ) : ℝ) *
        (-Real.logb 2 (discreteGaussianAbsLeProb sigmaE B)))

/-- Bridges `blockBinaryTailCutAlgebraicCostLowerReal` directly to the exact discrete Gaussian PMF
via `discreteGaussian_abs_le_prob_le`. -/
theorem blockBinaryTailCutAlgebraicCostLowerReal_le_pmf
    {numBlocks blockLen kGuess B dSolv : ℕ}
    {sigmaE hBlockReal guessScale omega ampScale : ℝ}
    (hsig : 0 < sigmaE) (hamp : 0 ≤ ampScale) :
    blockBinaryTailCutAlgebraicCostLowerReal numBlocks blockLen kGuess B dSolv
      sigmaE hBlockReal guessScale omega ampScale ≤
    blockBinaryTailCutPMFAlgebraicCostLowerReal numBlocks blockLen kGuess B dSolv
      sigmaE hBlockReal guessScale omega ampScale := by
  obtain ⟨hPos, hLe1, _, hLogb⟩ := AroraGB.discreteGaussian_abs_le_prob_le hsig B
  unfold blockBinaryTailCutAlgebraicCostLowerReal blockBinaryTailCutPMFAlgebraicCostLowerReal
  dsimp only
  apply add_le_add le_rfl
  apply max_le_max_left
  split_ifs with hlt
  · apply mul_le_mul_of_nonneg_left _ (mul_nonneg hamp (Nat.cast_nonneg _))
    have hCast : ((2 * B + 1 : ℕ) : ℝ) = 2 * (B : ℝ) + 1 := by push_cast; ring
    rw [hCast]
    simpa [Real.logb] using hLogb
  · have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hnegLogbNn : 0 ≤ -Real.logb 2 (discreteGaussianAbsLeProb sigmaE B) := by
      simp only [Real.logb]
      have hlogLe0 : Real.log (discreteGaussianAbsLeProb sigmaE B) ≤ 0 :=
        Real.log_nonpos hPos.le hLe1
      have hdivLe0 : Real.log (discreteGaussianAbsLeProb sigmaE B) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlogLe0 hln2.le
      linarith
    exact mul_nonneg (mul_nonneg hamp (Nat.cast_nonneg _)) hnegLogbNn

/-- **End-to-End Soundness of `AroraGB.certifyBlockBinaryTailCutGBLowerBound`**:
Certifies `.blockBinary numBlocks blockLen` secrets with centered discrete-Gaussian error
(`AroraGB.isDiscreteGaussian p.xe = true`) across ALL block-guessing counts `kGuess ≤ numBlocks`,
ALL tail-cut half-widths `B : ℕ`, and ALL solving degrees `dSolv ≥ 2B + 1` using the EXACT
block-simplex quotient monomial count `blockBinaryMonomials (numBlocks - kGuess) blockLen dSolv`
and connecting directly to the discrete-Gaussian PMF via `discreteGaussian_abs_le_prob_le`! -/
theorem AroraGB.certifyBlockBinaryTailCutGBLowerBound_sound
    {rawParams : LWEParams} {numBlocks blockLen : ℕ}
    {targetBits hBlockBits guessScale omega ampScale : ℚ}
    {hBlockReal : ℝ} (hBlockLe : (hBlockBits : ℝ) ≤ hBlockReal)
    {iprec : ℕ}
    (hvarNn : 0 ≤ ((rawParams.normalize iprec).xe.varianceInterval
      ((rawParams.normalize iprec).m.getD (rawParams.normalize iprec).n) iprec).lo)
    (hcert : AroraGB.certifyBlockBinaryTailCutGBLowerBound rawParams numBlocks blockLen
      targetBits hBlockBits guessScale omega ampScale iprec = true) :
    let p := rawParams.normalize iprec
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    AroraGB.isDiscreteGaussian p.xe = true ∧
      ∀ kGuess B dSolv : ℕ, kGuess ≤ numBlocks → 2 * B + 1 ≤ dSolv →
        (targetBits : ℝ) ≤
          blockBinaryTailCutAlgebraicCostLowerReal numBlocks blockLen kGuess B dSolv
            sigmaE hBlockReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) ∧
        (targetBits : ℝ) ≤
          blockBinaryTailCutPMFAlgebraicCostLowerReal numBlocks blockLen kGuess B dSolv
            sigmaE hBlockReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
  intro p sigmaE
  unfold AroraGB.certifyBlockBinaryTailCutGBLowerBound at hcert
  by_cases hbad : (decide (omega < 0) || decide (hBlockBits ≤ 0) || decide (guessScale ≤ 0) ||
      decide (ampScale < 0) || (numBlocks == 0) || decide (blockLen < 2)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_lt, not_le] at hbad
  have homegaNn : (0 : ℚ) ≤ omega := hbad.1.1.1.1.1
  have hhPos : (0 : ℚ) < hBlockBits := hbad.1.1.1.1.2
  have hgPos : (0 : ℚ) < guessScale := hbad.1.1.1.2
  have hampNn : (0 : ℚ) ≤ ampScale := hbad.1.1.2
  have hnbNe : numBlocks ≠ 0 := hbad.1.2
  have homegaNnR : (0 : ℝ) ≤ (omega : ℝ) := by exact_mod_cast homegaNn
  have hhNnR : (0 : ℝ) ≤ (hBlockBits : ℝ) := by exact_mod_cast hhPos.le
  have hgNnR : (0 : ℝ) ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
  have hampNnR : (0 : ℝ) ≤ (ampScale : ℝ) := by exact_mod_cast hampNn
  dsimp only at hcert
  by_cases hnbBad : (!AroraGB.isDiscreteGaussian p.xe ||
      !decide (targetBits ≤ guessScale * (numBlocks : ℚ) * hBlockBits)) = true
  · rw [ite_eq_left hnbBad] at hcert; simp at hcert
  rw [ite_eq_right hnbBad] at hcert
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_or, not_not] at hnbBad
  have hdg : AroraGB.isDiscreteGaussian p.xe = true := by
    cases h : AroraGB.isDiscreteGaussian p.xe
    · exact absurd h hnbBad.1
    · rfl
  have htbNb : targetBits ≤ guessScale * (numBlocks : ℚ) * hBlockBits := hnbBad.2
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) iprec
  by_cases hsigBad : sigEI.lo ≤ 0
  · rw [ite_eq_left hsigBad] at hcert; simp at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hsigC : sigEI.Contains sigmaE := stddevInterval_contains p.xe (p.m.getD p.n) iprec hvarNn
  have hsigPos : 0 < sigmaE := lt_of_lt_of_le (by exact_mod_cast (not_le.mp hsigBad)) hsigC.1
  refine ⟨hdg, fun kGuess B dSolv hkLe hdSolv => ?_⟩
  suffices hmain : (targetBits : ℝ) ≤
      blockBinaryTailCutAlgebraicCostLowerReal numBlocks blockLen kGuess B dSolv
        sigmaE hBlockReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) from
    ⟨hmain, le_trans hmain (blockBinaryTailCutAlgebraicCostLowerReal_le_pmf hsigPos hampNnR)⟩
  have hwC := sqrtTwoPi_contains.mulRound hsigC iprec
  set wLo : ℚ := (Interval.mulRound Interval.sqrtTwoPi sigEI iprec).lo
  have hwLoLe : (wLo : ℝ) ≤ Real.sqrt (2 * Real.pi) * sigmaE := hwC.1
  have hmonTermNn : 0 ≤ (omega : ℝ) *
      (Real.log ((AroraGB.blockBinaryMonomials (numBlocks - kGuess) blockLen dSolv : ℕ) : ℝ) / Real.log 2) := by
    apply mul_nonneg homegaNnR
    apply div_nonneg _ (Real.log_pos (by norm_num)).le
    apply Real.log_nonneg
    exact_mod_cast AroraGB.blockBinaryMonomials_pos (numBlocks - kGuess) blockLen dSolv
  have hmaxTermNn : 0 ≤
      max ((omega : ℝ) * (Real.log (AroraGB.blockBinaryMonomials (numBlocks - kGuess) blockLen dSolv : ℝ) / Real.log 2))
        (if ((2 * B + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE then
           (ampScale : ℝ) * (((numBlocks - kGuess) * (blockLen - 1) : ℕ) : ℝ) *
             (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * B + 1 : ℕ) : ℝ)) / Real.log 2)
         else 0) :=
    le_trans hmonTermNn (le_max_left _ _)
  have hguessMono : ∀ {k₀ : ℕ}, k₀ ≤ kGuess →
      ((guessScale * (k₀ : ℚ) * hBlockBits : ℚ) : ℝ) ≤
        (guessScale : ℝ) * (kGuess : ℝ) * hBlockReal := by
    intro k₀ hk₀
    push_cast
    have hkR : (k₀ : ℝ) ≤ (kGuess : ℝ) := by exact_mod_cast hk₀
    exact le_trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkR hgNnR) hhNnR)
      (mul_le_mul_of_nonneg_left hBlockLe (mul_nonneg hgNnR (Nat.cast_nonneg kGuess)))
  by_cases hkEqNb : kGuess = numBlocks
  · subst hkEqNb
    unfold blockBinaryTailCutAlgebraicCostLowerReal
    dsimp only
    have h1 : (targetBits : ℝ) ≤ ((guessScale * (kGuess : ℚ) * hBlockBits : ℚ) : ℝ) := by exact_mod_cast htbNb
    have h2 := hguessMono le_rfl
    linarith
  have hkLt : kGuess < numBlocks := by omega
  set kCutNat : ℕ := (Interval.ratCeil (max 0 (targetBits / (guessScale * hBlockBits)))).toNat
  set kLim : ℕ := min (numBlocks - 1) kCutNat
  set wBMax : ℕ := (Interval.ratCeil (max 0 wLo)).toNat / 2 + 1
  set bFuel : ℕ := max (min numBlocks 64 + 2) (wBMax + 2)
  set ampTable : List ℚ := AroraGB.buildTailCutAmpTable wLo iprec 0 wBMax
  obtain ⟨hcutOk, hloopOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hkGt : kLim < kGuess
  · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
    rcases hcutOk with hlimEq | htbCut
    · omega
    · unfold blockBinaryTailCutAlgebraicCostLowerReal
      dsimp only
      have h1 : (targetBits : ℝ) ≤ ((guessScale * ((kLim + 1 : ℕ) : ℚ) * hBlockBits : ℚ) : ℝ) := by
        exact_mod_cast htbCut
      have h2 := hguessMono (show kLim + 1 ≤ kGuess by omega)
      linarith
  have hkLeLim : kGuess ≤ kLim := not_lt.mp hkGt
  have hScanB : ∀ (rem bCur : ℕ), bCur ≤ B →
      AroraGB.checkBlockBinaryTailCutScanB (numBlocks - kGuess) blockLen iprec ampTable
        targetBits (guessScale * (kGuess : ℚ) * hBlockBits) omega ampScale wLo bCur rem = true →
      (targetBits : ℝ) ≤
        blockBinaryTailCutAlgebraicCostLowerReal numBlocks blockLen kGuess B dSolv
          sigmaE hBlockReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro rem
    induction rem with
    | zero => intro _ _ h; simp [AroraGB.checkBlockBinaryTailCutScanB] at h
    | succ r ih =>
      intro bCur hbLe hscan
      unfold AroraGB.checkBlockBinaryTailCutScanB at hscan
      dsimp only at hscan
      set guessBits : ℚ := guessScale * (kGuess : ℚ) * hBlockBits
      set ampOk : Bool :=
        decide (((2 * bCur + 1 : ℕ) : ℚ) < wLo) &&
        decide (targetBits ≤ guessBits + ampScale * (((numBlocks - kGuess) * (blockLen - 1) : ℕ) : ℚ) * ampTable.getD bCur 0)
      by_cases hamp : ampOk = true
      · rw [ite_eq_left hamp] at hscan
        by_cases hbEq : bCur = B
        · subst hbEq
          simp only [ampOk, Bool.and_eq_true, decide_eq_true_eq] at hamp
          obtain ⟨hltW, htbAmp⟩ := hamp
          have hltWR : ((2 * bCur + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE :=
            lt_of_lt_of_le (by exact_mod_cast hltW) hwLoLe
          have htblLe : ((ampTable.getD bCur 0 : ℚ) : ℝ) ≤
              Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2 := by
            simpa using buildTailCutAmpTable_getD_le hwLoLe iprec wBMax 0 bCur (by simpa using hltW)
          have htbAmpR : (targetBits : ℝ) ≤
              (guessBits : ℝ) + (ampScale : ℝ) * (((numBlocks - kGuess) * (blockLen - 1) : ℕ) : ℝ) *
                ((ampTable.getD bCur 0 : ℚ) : ℝ) := by
            have h1 : (targetBits : ℝ) ≤ ((guessBits + ampScale * (((numBlocks - kGuess) * (blockLen - 1) : ℕ) : ℚ) * ampTable.getD bCur 0 : ℚ) : ℝ) := by
              exact_mod_cast htbAmp
            simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using h1
          have hampScaled :=
            mul_le_mul_of_nonneg_left htblLe (mul_nonneg hampNnR (Nat.cast_nonneg ((numBlocks - kGuess) * (blockLen - 1))))
          unfold blockBinaryTailCutAlgebraicCostLowerReal
          dsimp only
          rw [ite_eq_left hltWR]
          have hg1 := hguessMono le_rfl
          have hmaxR := le_max_right
            ((omega : ℝ) * (Real.log (AroraGB.blockBinaryMonomials (numBlocks - kGuess) blockLen dSolv : ℝ) / Real.log 2))
            ((ampScale : ℝ) * (((numBlocks - kGuess) * (blockLen - 1) : ℕ) : ℝ) *
              (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * bCur + 1 : ℕ) : ℝ)) / Real.log 2))
          linarith
        · exact ih (bCur + 1) (by omega) hscan
      · rw [ite_eq_right hamp] at hscan
        set mon := AroraGB.blockBinaryMonomials (numBlocks - kGuess) blockLen (2 * bCur + 1)
        have hmonPos : 0 < mon := AroraGB.blockBinaryMonomials_pos _ _ _
        rw [ite_eq_right (by simp [beq_iff_eq]; omega : ¬ (mon == 0) = true)] at hscan
        have htbMon := of_decide_eq_true hscan
        have hlogC := ((ofNat_contains mon).log2
          (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hmonPos)) iprec).scaleNonneg homegaNn
        have hmono := AroraGB.blockBinaryMonomials_mono_d (numBlocks - kGuess) blockLen (by omega : 2 * bCur + 1 ≤ dSolv)
        have hlogMono : Real.log ((mon : ℕ) : ℝ) / Real.log 2 ≤
            Real.log ((AroraGB.blockBinaryMonomials (numBlocks - kGuess) blockLen dSolv : ℕ) : ℝ) / Real.log 2 := by
          apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
          exact Real.log_le_log (by exact_mod_cast hmonPos) (by exact_mod_cast hmono)
        have htbMonR : (targetBits : ℝ) ≤ (guessBits : ℝ) +
            ((scaleNonneg omega ((ofNat mon).log2 iprec)).lo : ℝ) := by exact_mod_cast htbMon
        have hg1 := hguessMono le_rfl
        have hm1 := le_trans hlogC.1 (mul_le_mul_of_nonneg_left hlogMono homegaNnR)
        unfold blockBinaryTailCutAlgebraicCostLowerReal
        have hmaxL := le_max_left
          ((omega : ℝ) * (Real.log (AroraGB.blockBinaryMonomials (numBlocks - kGuess) blockLen dSolv : ℝ) / Real.log 2))
          (if ((2 * B + 1 : ℕ) : ℝ) < Real.sqrt (2 * Real.pi) * sigmaE then
             (ampScale : ℝ) * (((numBlocks - kGuess) * (blockLen - 1) : ℕ) : ℝ) *
               (Real.log (Real.sqrt (2 * Real.pi) * sigmaE / ((2 * B + 1 : ℕ) : ℝ)) / Real.log 2)
           else 0)
        linarith
  have hLoop : ∀ (rem k0 : ℕ), k0 ≤ kGuess → kGuess < k0 + rem →
      AroraGB.checkBlockBinaryTailCutLoopK numBlocks blockLen iprec bFuel ampTable
        targetBits hBlockBits guessScale omega ampScale wLo k0 rem = true →
      (targetBits : ℝ) ≤
        blockBinaryTailCutAlgebraicCostLowerReal numBlocks blockLen kGuess B dSolv
          sigmaE hBlockReal (guessScale : ℝ) (omega : ℝ) (ampScale : ℝ) := by
    intro rem
    induction rem with
    | zero => intro k0 h1 h2 _; omega
    | succ r ih =>
      intro k0 h1 h2 hlp
      unfold AroraGB.checkBlockBinaryTailCutLoopK at hlp
      dsimp only at hlp
      by_cases heq : kGuess = k0
      · subst heq
        have hokHere : (if kGuess ≥ numBlocks then decide (targetBits ≤ guessScale * (kGuess : ℚ) * hBlockBits)
            else if targetBits ≤ guessScale * (kGuess : ℚ) * hBlockBits then true
            else AroraGB.checkBlockBinaryTailCutScanB (numBlocks - kGuess) blockLen iprec ampTable
              targetBits (guessScale * (kGuess : ℚ) * hBlockBits) omega ampScale wLo 0 bFuel) = true := by
          by_contra h
          rw [ite_eq_right h] at hlp; simp at hlp
        rw [ite_eq_right (by omega : ¬ kGuess ≥ numBlocks)] at hokHere
        by_cases htbG : targetBits ≤ guessScale * (kGuess : ℚ) * hBlockBits
        · unfold blockBinaryTailCutAlgebraicCostLowerReal
          dsimp only
          have h1' : (targetBits : ℝ) ≤ ((guessScale * (kGuess : ℚ) * hBlockBits : ℚ) : ℝ) := by exact_mod_cast htbG
          have h2' := hguessMono le_rfl
          linarith
        · rw [ite_eq_right htbG] at hokHere
          exact hScanB bFuel 0 (Nat.zero_le B) hokHere
      · have hokHere : (if k0 ≥ numBlocks then decide (targetBits ≤ guessScale * (k0 : ℚ) * hBlockBits)
            else if targetBits ≤ guessScale * (k0 : ℚ) * hBlockBits then true
            else AroraGB.checkBlockBinaryTailCutScanB (numBlocks - k0) blockLen iprec ampTable
              targetBits (guessScale * (k0 : ℚ) * hBlockBits) omega ampScale wLo 0 bFuel) = true := by
          by_contra h
          rw [ite_eq_right h] at hlp; simp at hlp
        rw [ite_eq_left hokHere] at hlp
        exact ih (k0 + 1) (by omega) (by omega) hlp
  exact hLoop (kLim + 1) 0 (Nat.zero_le _) (by omega) hloopOk

end AroraGBCert

end FormalProof4FHE.LWE.Estimator
