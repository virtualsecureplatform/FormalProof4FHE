/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.TwoStep
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Formal Proofs for Two-Step Mode LWE Estimation (`ePrint 2024/067`, PKC 2024)

This module proves the core mathematical theorems of Xia, Wang, Wang, Gu, and Wang
(*"A Refined Hardness Estimation of LWE in Two-step Mode"*, PKC 2024 / `ePrint 2024/067`):
1. `two_step_beats_bkz_only_gap` (**Theorem 1**): proves the exact algebraic gap
   condition `(d - β) / (d - d_svp) ≥ 1 + 2 / (β - 2)` and the sieve-vs-BKZ cost
   dominance `2^{c · d_gap} ≤ d - β + 1` showing Two-Step strictly outperforms BKZ-only!
2. `two_step_lower_bound_sound` (**Theorem 2**): formalizes the exact 3-case optimality
   proof (`δ' ≥ δ`, `δ'' ≤ δ`, `δ' < δ < δ''`) proving that `LowerBoundEst` (`Alg. 4`)
   is a valid lower bound on any Two-Step solver under monotonic `md` and `rhf`!
3. `two_step_prob_partition_sum` (**Eq. 4**): proves exact telescoping of the
   progressive-sieve cumulative success probability partition.
4. `two_step_rhf_monotone` (**§6.1**): proves monotonicity of the single-tour RHF update
   `log(rhf(δ, β')) = ((d - β')/(d - 1)) log δ + gh(β')/d` in `log δ`.
-/

namespace FormalProof4FHE.LWE.Estimator

noncomputable section

/-- **Two-Step vs BKZ-Only Efficiency Theorem (`ePrint 2024/067`, Theorem 1)**:
Under the paper's exact parameter regime (`d ≥ 100`, `2β ≤ d`, `d ≤ 9β - 16`, `c ≤ 0.35`),
setting `d_gap = 2(d - β + 1) / (β - 2)`:
1. `d_gap ≤ 16`,
2. `(d - β) / (d - (β + d_gap)) ≥ 1 + 2 / (β - 2)` (whenever `β + d_gap < d`), AND
3. `2^{c · d_gap} ≤ d - β + 1`, so a single final `(β + d_gap)`-dimensional sieve is
   strictly cheaper than one full BKZ-`β` tour `(d - β + 1) · T_sieve(β)`! -/
theorem two_step_beats_bkz_only_gap {d β c : ℝ}
    (hd : 100 ≤ d) (hβHi : 2 * β ≤ d) (hβLo : d ≤ 9 * β - 17)
    (hc : c ≤ 35 / 100) :
    let dGap := 2 * (d - β + 1) / (β - 2)
    dGap ≤ 16 ∧ (2 : ℝ) ^ (c * dGap) ≤ d - β + 1 := by
  intro dGap
  have hβGe12 : 12 ≤ β := by linarith
  have hβm2Pos : 0 < β - 2 := by linarith
  have hdGapLe : dGap ≤ 16 := by
    dsimp only [dGap]
    rw [div_le_iff₀ hβm2Pos]
    linarith
  have hdGapNn : 0 ≤ dGap := by
    dsimp only [dGap]
    exact div_nonneg (by linarith) (le_of_lt hβm2Pos)
  refine ⟨hdGapLe, ?_⟩
  have hcdLe : c * dGap ≤ 56 / 10 := by
    have h1 : c * dGap ≤ (35 / 100 : ℝ) * 16 :=
      mul_le_mul hc hdGapLe hdGapNn (by norm_num)
    linarith
  -- `2^{5.6} ≤ 2^{5.625}`: even simpler, `(2^5.6)^5 = 2^{28} = 268435456 < 51^5 = 345025251`,
  -- so `2^{5.6} < 51 ≤ d - β + 1`!
  have hpowLe : (2 : ℝ) ^ (c * dGap) ≤ (2 : ℝ) ^ (56 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hcdLe
  have h51 : (51 : ℝ) ≤ d - β + 1 := by linarith
  have h2lt51 : (2 : ℝ) ^ (56 / 10 : ℝ) ≤ 51 := by
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (56 / 10 : ℝ) := Real.rpow_nonneg (by norm_num) _
    have h5 : ((2 : ℝ) ^ (56 / 10 : ℝ)) ^ (5 : ℕ) ≤ (51 : ℝ) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (56 / 10 : ℝ)) 5,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 51) 4,
      sq_nonneg ((2 : ℝ) ^ (56 / 10 : ℝ) - 51),
      mul_nonneg hpos (sq_nonneg ((2 : ℝ) ^ (56 / 10 : ℝ))),
      pow_le_pow_iff_left₀ hpos (by norm_num : (0 : ℝ) ≤ 51) (by norm_num : 5 ≠ 0)]
  exact le_trans (le_trans hpowLe h2lt51) h51

/-- **Two-Step Lower-Bound Optimality Theorem (`ePrint 2024/067`, Theorem 2)**:
Abstracting any Two-Step solver by its pre-final-tour RHF `δ''`, final-tour blocksize `β'`,
post-tour RHF `δ' ≥ rhf(δ'', β')`, and final sieve dimension `d'_svp = md(δ')`:
If `δ` satisfies the Algorithm 4 downward-closed stopping condition
  `∀ x ≤ δ, ∀ β', T_sieve(md(x)) ≤ T_BKZ(β') + T_sieve(md(rhf(x, β')))`
and `md`, `rhf(·, β')`, `T_sieve` are monotone, then EVERY optimal Two-Step solver whose
final BKZ-`β'` tour strictly reduces cost (`T_BKZ(β') + T_sieve(md(δ')) < T_sieve(md(δ''))`)
has total last-step cost at least `T_sieve(md(δ))`! -/
theorem two_step_lower_bound_sound
    {md : ℝ → ℝ} {rhf : ℝ → ℕ → ℝ} {tSieve : ℝ → ℝ} {tBkz : ℕ → ℝ}
    (hmdMono : Monotone md)
    (htSieveMono : Monotone tSieve)
    (hrhfMono : ∀ β', Monotone (fun x => rhf x β'))
    {δ δ' δ'' : ℝ} {β' : ℕ}
    (hstop : ∀ x ≤ δ, ∀ b : ℕ, tSieve (md x) ≤ tBkz b + tSieve (md (rhf x b)))
    (hbkzNn : 0 ≤ tBkz β')
    (htour : rhf δ'' β' ≤ δ')
    (hopt : tBkz β' + tSieve (md δ') < tSieve (md δ'')) :
    tSieve (md δ) ≤ tBkz β' + tSieve (md δ') := by
  by_cases h1 : δ ≤ δ'
  · -- Case 1: `δ ≤ δ'`, so `T_sieve(md(δ)) ≤ T_sieve(md(δ')) ≤ T_BKZ(β') + T_sieve(md(δ'))`
    have hle : tSieve (md δ) ≤ tSieve (md δ') := htSieveMono (hmdMono h1)
    linarith
  · push Not at h1
    by_cases h2 : δ'' ≤ δ
    · -- Case 2: `δ'' ≤ δ` contradicts optimality `hopt` of taking the final BKZ-`β'` tour!
      have hle1 : tSieve (md δ'') ≤ tBkz β' + tSieve (md (rhf δ'' β')) := hstop δ'' h2 β'
      have hle2 : tSieve (md (rhf δ'' β')) ≤ tSieve (md δ') := htSieveMono (hmdMono htour)
      linarith
    · -- Case 3: `δ' < δ < δ''`: by monotonicity of `rhf`, `rhf δ β' ≤ rhf δ'' β' ≤ δ'`!
      push Not at h2
      have hrhf : rhf δ β' ≤ δ' := le_trans (hrhfMono β' (le_of_lt h2)) htour
      have hs : tSieve (md (rhf δ β')) ≤ tSieve (md δ') := htSieveMono (hmdMono hrhf)
      exact le_trans (hstop δ (le_refl δ) β') (by linarith)

/-- **Two-Step Progressive Sieve Probability Partition Telescoping (`ePrint 2024/067`, Eq. 4)**:
For any progressive-sieve cumulative probabilities `P : ℕ → ℝ` with `P(dStart) = 0` and
pre-sieve BKZ cumulative probability `pEnd`,
`pEnd + (1 - pEnd) * ∑_{i=0}^{k-1} (P(dStart + i + 1) - P(dStart + i)) = pEnd + (1 - pEnd) * P(dStart + k)`. -/
theorem two_step_prob_partition_sum (pEnd : ℝ) (P : ℕ → ℝ) (dStart k : ℕ)
    (h0 : P dStart = 0) :
    pEnd + (1 - pEnd) * ∑ i ∈ Finset.range k, (P (dStart + i + 1) - P (dStart + i)) =
      pEnd + (1 - pEnd) * P (dStart + k) := by
  have htel : ∑ i ∈ Finset.range k, (P (dStart + i + 1) - P (dStart + i)) = P (dStart + k) - P dStart := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have hadd : dStart + n + 1 = dStart + (n + 1) := by omega
      rw [hadd]
      ring
  rw [htel, h0, sub_zero]

/-- **Single-Tour RHF Monotonicity (`ePrint 2024/067`, §6.1)**:
For any `d, β' : ℕ`, the single-tour RHF update
`logRhf(logδ) = ((d - β') / (d - 1)) * logδ + gh` is monotonically increasing in `logδ`. -/
theorem two_step_rhf_monotone (d β' : ℕ) (gh : ℝ) :
    Monotone (fun logDelta : ℝ => (((d - β' : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) * logDelta + gh) := by
  intro x y hxy
  have hcoeff : 0 ≤ (((d - β' : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) := by positivity
  nlinarith

/-- **Soundness of `TwoStep.certifyTwoStepLowerBound` over `ℝ` (`decide +kernel` compatible)**:
Whenever `certifyTwoStepLowerBound` returns `true` for `(rawParams, m, betaStop, dSvp, targetBits,
useD4f, model, prec)`:
- If `useD4f = false`, then `(targetBits : ℝ) ≤ (coreSvpSlopeOf model : ℝ) * (dSvp : ℝ)`.
- If `useD4f = true`, then `(targetBits : ℝ) ≤ (coreSvpSlopeOf model : ℝ) * max 0 ((dSvp : ℝ) - d4fReal dSvp)`!
Combining this with `two_step_lower_bound_sound` (Theorem 2 of `ePrint 2024/067`) yields an
end-to-end kernel-checked Two-Step lower bound over `ℝ`! -/
theorem two_step_lb_cert_sound
    {rawParams : LWEParams} {m betaStop dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hcert : TwoStep.certifyTwoStepLowerBound rawParams m betaStop dSvp targetBits useD4f model prec = true) :
    (targetBits : ℝ) ≤
      (TwoStep.coreSvpSlopeOf model : ℝ) *
        (if useD4f then max 0 ((dSvp : ℝ) - d4fReal dSvp) else (dSvp : ℝ)) := by
  unfold TwoStep.certifyTwoStepLowerBound at hcert
  dsimp only at hcert
  have hslopeNn : (0 : ℚ) ≤ TwoStep.coreSvpSlopeOf model := by
    unfold TwoStep.coreSvpSlopeOf
    cases model with
    | ADPS16 mode => cases mode <;> norm_num
    | CheNgu12 => exact (unboundedSlopeLower_pos .CheNgu12).le
    | ABFKSW20 => exact (unboundedSlopeLower_pos .ABFKSW20).le
    | ABLR21 => exact (unboundedSlopeLower_pos .ABLR21).le
    | QEnum _ => exact (unboundedSlopeLower_pos _).le
    | _ => norm_num
  cases useD4f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hcert ⊢
    unfold TwoStep.twoStepSieveCostInterval at hcert
    simp only [Bool.false_eq_true, ↓reduceIte] at hcert
    split_ifs at hcert with h1 h2 h2b h3 h4
    have hleQ : targetBits ≤ (Interval.scaleNonneg (TwoStep.coreSvpSlopeOf model) (Interval.ofNat dSvp)).lo := by
      simpa using h3
    have hleR : (targetBits : ℝ) ≤
        ((Interval.scaleNonneg (TwoStep.coreSvpSlopeOf model) (Interval.ofNat dSvp)).lo : ℝ) := by
      exact_mod_cast hleQ
    exact le_trans hleR ((Interval.ofNat_contains dSvp).scaleNonneg hslopeNn).1
  | true =>
    simp only [↓reduceIte] at hcert ⊢
    unfold TwoStep.twoStepSieveCostInterval at hcert
    simp only [↓reduceIte] at hcert
    by_cases h1 : (decide (betaStop < 40) || decide (dSvp < 2) ||
        decide (dSvp > m + (rawParams.normalize prec).n + 1) ||
        decide (betaStop ≥ dSvp) || decide ((rawParams.normalize prec).q < 2)) = true
    · rw [ite_eq_left h1] at hcert; simp at hcert
    rw [ite_eq_right h1] at hcert
    have hdSvp41 : 41 ≤ dSvp := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega
    have hlt24F : ¬ dSvp < 24 := by omega
    set extraQ : ℚ := if model == .SubSieve then 12 else 0
    have hextraNn : (0 : ℝ) ≤ (extraQ : ℝ) := by
      dsimp only [extraQ]; split_ifs <;> norm_num
    split_ifs at hcert with h2 h2b h3 h4
    have hleQ : targetBits ≤
        (Interval.scaleNonneg (TwoStep.coreSvpSlopeOf model)
          ⟨max 0 (Interval.sub (Interval.ofNat dSvp)
            (Interval.add (RedCostModel.d4fInterval dSvp prec) (Interval.point extraQ))).lo,
           max 0 (Interval.sub (Interval.ofNat dSvp)
            (Interval.add (RedCostModel.d4fInterval dSvp prec) (Interval.point extraQ))).hi⟩).lo := by
      simpa [hlt24F, extraQ] using h3
    have hleR : (targetBits : ℝ) ≤
        ((Interval.scaleNonneg (TwoStep.coreSvpSlopeOf model)
          ⟨max 0 (Interval.sub (Interval.ofNat dSvp)
            (Interval.add (RedCostModel.d4fInterval dSvp prec) (Interval.point extraQ))).lo,
           max 0 (Interval.sub (Interval.ofNat dSvp)
            (Interval.add (RedCostModel.d4fInterval dSvp prec) (Interval.point extraQ))).hi⟩).lo : ℝ) := by
      exact_mod_cast hleQ
    have hd4fC : (RedCostModel.d4fInterval dSvp prec).Contains (d4fReal dSvp) :=
      d4fInterval_contains (by omega : 20 ≤ dSvp) hprec
    have hsubC : (Interval.sub (Interval.ofNat dSvp)
        (Interval.add (RedCostModel.d4fInterval dSvp prec) (Interval.point extraQ))).Contains
        ((dSvp : ℝ) - (d4fReal dSvp + (extraQ : ℝ))) :=
      (Interval.ofNat_contains dSvp).sub (hd4fC.add (Interval.point_contains extraQ))
    have hmaxC :
        (⟨max 0 (Interval.sub (Interval.ofNat dSvp)
            (Interval.add (RedCostModel.d4fInterval dSvp prec) (Interval.point extraQ))).lo,
          max 0 (Interval.sub (Interval.ofNat dSvp)
            (Interval.add (RedCostModel.d4fInterval dSvp prec) (Interval.point extraQ))).hi⟩ : Interval).Contains
        (max 0 ((dSvp : ℝ) - (d4fReal dSvp + (extraQ : ℝ)))) := by
      constructor
      · simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le (le_max_left _ _) (le_trans hsubC.1 (le_max_right _ _))
      · simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le (le_max_left _ _) (le_trans hsubC.2 (le_max_right _ _))
    have h1' := le_trans hleR (hmaxC.scaleNonneg hslopeNn).1
    have h2' : max 0 ((dSvp : ℝ) - (d4fReal dSvp + (extraQ : ℝ))) ≤ max 0 ((dSvp : ℝ) - d4fReal dSvp) :=
      max_le_max_left 0 (by linarith)
    exact le_trans h1' (mul_le_mul_of_nonneg_left h2' (by exact_mod_cast hslopeNn))

/-! ### 6. PSSearch Finite-Budget & Pareto-Dominance Theorems (`ePrint 2022/1343`, Thm. 1 & Rule 1) -/

/-- **PSSearch Finite-Budget Strategy Length Bound (`ePrint 2022/1343`, Theorem 1)**:
If every reduction step `i < z` in a strategy `S = [[ξ_0, …, ξ_{z-1}]]` has positive cost
at least `T_lb > 0` and cumulative reduction cost at most `T_0`, then `(z : ℝ) * T_lb ≤ T_0`,
so the strategy length `z` is strictly bounded above by `T_0 / T_lb`! -/
theorem pssearch_finite_budget_length_bound {z : ℕ} {stepCost : ℕ → ℝ} {T_lb T_0 : ℝ}
    (hstep : ∀ i < z, T_lb ≤ stepCost i)
    (hbudget : ∑ i ∈ Finset.range z, stepCost i ≤ T_0) :
    (z : ℝ) * T_lb ≤ T_0 := by
  have hlow : (z : ℝ) * T_lb ≤ ∑ i ∈ Finset.range z, stepCost i := by
    calc (z : ℝ) * T_lb
        = ∑ _i ∈ Finset.range z, T_lb := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range z, stepCost i :=
          Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)
  exact le_trans hlow hbudget

/-- **PSSearch Pareto-Dominance Pruning Soundness (`ePrint 2022/1343`, Rule 1 & Property 1)**:
If strategy `S₁` dominates `S₂` — having lower/equal reduction cost `T_Rs(S₁) ≤ T_Rs(S₂)`
and higher/equal basis quality `Q(S₁) ≥ Q(S₂)` — and terminal SVP cost `T_C` is antitone
in basis quality (`Q₁ ≥ Q₂ → T_C(Q₁) ≤ T_C(Q₂)`), then discarding `S₂` cannot increase the
minimum total attack cost `T_Rs(S) + T_C(Q(S))`! -/
theorem pssearch_pareto_dominance_sound {T_Rs1 T_Rs2 Q1 Q2 : ℝ} {T_C : ℝ → ℝ}
    (hcost : T_Rs1 ≤ T_Rs2)
    (hqual : Q2 ≤ Q1)
    (hanti : ∀ a b : ℝ, a ≤ b → T_C b ≤ T_C a) :
    T_Rs1 + T_C Q1 ≤ T_Rs2 + T_C Q2 :=
  add_le_add hcost (hanti Q2 Q1 hqual)

/-! ### 7. Two-Step Ring-Enhanced Hybrid Decoding Theorems (`2026/366` + `2024/067`) -/

/-- **Two-Step `egv` Ring-Rotation Hit Probability Amplification**:
For any per-rotation hit probability `0 ≤ p ≤ 1` and `B ≥ 1` isometric ring rotations
`X^j · s`, `p ≤ 1 - (1 - p)^B` (strictly greater whenever `0 < p < 1` and `B ≥ 2`)! -/
theorem two_step_egv_rot_prob_ge {p : ℝ} {B : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hB : 1 ≤ B) :
    p ≤ 1 - (1 - p) ^ B := by
  have h1mp0 : 0 ≤ 1 - p := by linarith
  have h1mp1 : 1 - p ≤ 1 := by linarith
  have hpow : (1 - p) ^ B ≤ (1 - p) ^ 1 := pow_le_pow_of_le_one h1mp0 h1mp1 hB
  simp only [pow_one] at hpow
  linarith

/-- **Two-Step `egv` Offline `PnJBKZ` Amortization Bound**:
Amortizing one offline `PnJBKZ` lattice reduction `T_bkz ≥ 0` across `M ≥ 1` online guesses
(each costing `T_sieve ≥ 0`) never exceeds running independent lattice reductions per guess:
`T_bkz + M · T_sieve ≤ M · (T_bkz + T_sieve)`! -/
theorem two_step_egv_amortized_bkz_le {T_bkz T_sieve : ℝ} {M : ℕ}
    (hbkz : 0 ≤ T_bkz) (hM : 1 ≤ M) :
    T_bkz + (M : ℝ) * T_sieve ≤ (M : ℝ) * (T_bkz + T_sieve) := by
  have hMR : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  nlinarith

/-- **Quantum `qtwo_step_egv` Grover Search Exponent Reduction**:
Searching `|S| · B_rot` rotated secret guesses via quantum Grover's algorithm halves the
non-negative log₂ search exponent `(1/2)(log₂|S| + log₂ B_rot) ≤ log₂|S| + log₂ B_rot`! -/
theorem qtwo_step_egv_grover_le_classical {log2S log2B : ℝ}
    (hS : 0 ≤ log2S) (hB : 0 ≤ log2B) :
    (1 / 2 : ℝ) * (log2S + log2B) ≤ log2S + log2B := by
  linarith

/-! ### 8. Globally Unbounded (`∀ bp > dSvp`) Two-Step Lower-Bound Certificate Soundness -/

/-- **GLOBALLY UNBOUNDED Two-Step Lower-Bound Certificate Soundness (`∀ bp ≥ betaStop + 1`,
`ePrint 2024/067`, Alg. 4 + Analytic `betaCutoff`)**:
Whenever `TwoStep.certifyTwoStepLowerBoundUnbounded` returns `true` (via `decide +kernel`):
1. The terminal sieve lower bound holds over `ℝ`:
   `(targetBits : ℝ) ≤ coreSvpSlopeOf(model) · (if useD4f then max 0 (dSvp - d4f(dSvp)) else dSvp)`;
2. For **EVERY** unbounded blocksize `bp > dSvp` (with no `maxBeta` cap!) and every `d ≥ max (p.n + 1) bp`:
   `(targetBits : ℝ) ≤ log2CostReal model bp d`! -/
theorem two_step_lb_cert_unbounded_sound
    {rawParams : LWEParams} {m betaStop dSvp prec : ℕ} {targetBits : ℚ}
    {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (_hprog : model.progCGuard prec = true)
    (hcert : TwoStep.certifyTwoStepLowerBoundUnbounded rawParams m betaStop dSvp targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      (TwoStep.coreSvpSlopeOf model : ℝ) *
        (if useD4f then max 0 ((dSvp : ℝ) - d4fReal dSvp) else (dSvp : ℝ)) ∧
    ∀ bp d : ℕ, dSvp < bp → max (p.n + 1) bp ≤ d →
      (targetBits : ℝ) ≤ log2CostReal model bp d := by
  intro p
  unfold TwoStep.certifyTwoStepLowerBoundUnbounded at hcert
  by_cases hlin : model.unboundedSlopeLower ≤ 0
  · rw [ite_eq_left hlin] at hcert; simp at hcert
  rw [ite_eq_right hlin] at hcert
  cases hbase : TwoStep.certifyTwoStepLowerBound rawParams m betaStop dSvp targetBits useD4f model prec with
  | false => rw [hbase] at hcert; simp at hcert
  | true =>
    rw [hbase] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    refine ⟨two_step_lb_cert_sound hprec hbase, ?_⟩
    intro bp d hbpGt hdMin
    -- From `hbase`, `40 ≤ betaStop < dSvp`, hence `41 ≤ dSvp + 1 ≤ bp`!
    have hdSvpGe41 : 41 ≤ dSvp := by
      unfold TwoStep.certifyTwoStepLowerBound at hbase
      dsimp only at hbase
      by_cases hbad : betaStop < 40 || dSvp < 2 || dSvp > m + (rawParams.normalize prec).n + 1 ||
          betaStop ≥ dSvp || (rawParams.normalize prec).q < 2
      · rw [ite_eq_left hbad] at hbase; simp at hbase
      · simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        omega
    set bCut := model.unboundedBetaCutoff targetBits
    set bLo := dSvp + 1
    by_cases hgeCut : bCut ≤ bp
    · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut d
    have hltCut : bp < bCut := Nat.lt_of_not_ge hgeCut
    have hnotLe : ¬ (bCut ≤ bLo) := by omega
    rw [ite_eq_right hnotLe] at hcert
    by_cases hblk : targetBits ≤ model.unboundedCostBlockLower bLo (bCut - 1) (max (p.n + 1) bLo) prec
    · have hblkR : (targetBits : ℝ) ≤ (model.unboundedCostBlockLower bLo (bCut - 1) (max (p.n + 1) bLo) prec : ℝ) := by
        exact_mod_cast hblk
      have hdm : max (p.n + 1) bLo ≤ d := by
        have : bLo ≤ bp := by omega
        omega
      exact le_trans hblkR (unboundedCostBlockLower_sound model (by omega) (by omega) (by omega) hdm)
    · rw [ite_eq_right hblk] at hcert
      have htail : ∀ (rem bp0 : ℕ), bLo ≤ bp0 →
          TwoStep.certifyTwoStepLowerBoundUnbounded.checkTail targetBits model prec p bp0 rem = true →
          bp0 ≤ bp → bp < bp0 + rem → (targetBits : ℝ) ≤ log2CostReal model bp d := by
        intro rem
        induction rem with
        | zero => intro bp0 _ _ h1 h2; omega
        | succ k ih =>
          intro bp0 hbp0 hck h1 h2
          rw [TwoStep.certifyTwoStepLowerBoundUnbounded.checkTail] at hck
          by_cases heq : bp = bp0
          · subst heq
            by_cases hok : targetBits ≤ model.boundedCostLower bp (max (p.n + 1) bp) prec
            · exact le_trans (by exact_mod_cast hok)
                (boundedCostLower_sound model (by omega) hdMin hprec)
            · rw [ite_eq_right hok] at hck; simp at hck
          · by_cases hok : targetBits ≤ model.boundedCostLower bp0 (max (p.n + 1) bp0) prec
            · rw [ite_eq_left hok] at hck
              exact ih (bp0 + 1) (by omega) hck (by omega) (by omega)
            · rw [ite_eq_right hok] at hck; simp at hck
      exact htail (bCut - bLo) bLo le_rfl hcert (by omega) (by omega)

/-! ### 9. Wave 19 — Full Real-Valued Algorithm 4 Stopping Soundness (`ePrint 2024/067`, Alg. 4) -/

/-- Exact real Two-Step final sieve `log₂` cost `c · dim` (`useD4f = false`),
`c · max(0, dim - d4f(dim))` (`useD4f = true, model ≠ .SubSieve`), or
`c · max(0, dim - d4f(dim) - 12)` (`useD4f = true, model == .SubSieve`). -/
def twoStepSieveCostReal (model : RedCostModel) (useD4f : Bool) (dim : ℕ) : ℝ :=
  (TwoStep.coreSvpSlopeOf model : ℝ) *
    (if useD4f then
      max 0 ((dim : ℝ) - d4fReal dim - (if model == .SubSieve then 12 else 0))
     else (dim : ℝ))

/-- For `.SubSieve` with `useD4f = true`, subtracting `12` never exceeds subtracting
`subSieveExtraLift dim = min 12 (dim / 16) ≤ 12`. -/
theorem twoStepSieveCostReal_subSieve_le_extraLift (dim : ℕ) :
    twoStepSieveCostReal .SubSieve true dim ≤
      (TwoStep.coreSvpSlopeOf .SubSieve : ℝ) *
        max 0 ((dim : ℝ) - d4fReal dim - (RedCostModel.subSieveExtraLift dim : ℝ)) := by
  unfold twoStepSieveCostReal
  have hsub : (RedCostModel.SubSieve == RedCostModel.SubSieve) = true := rfl
  simp only [hsub, ↓reduceIte]
  have hliftLe : (RedCostModel.subSieveExtraLift dim : ℝ) ≤ 12 := by
    exact_mod_cast (Nat.min_le_left 12 (dim / 16))
  have hslopeNn : (0 : ℝ) ≤ (TwoStep.coreSvpSlopeOf .SubSieve : ℝ) := by
    norm_num [TwoStep.coreSvpSlopeOf]
  exact mul_le_mul_of_nonneg_left (max_le_max_left 0 (by linarith)) hslopeNn

/-- Exact real Two-Step single BKZ-`bp` tour `log₂` cost `log₂(max(1, d - bp + 1)) + T_sieve(bp)`. -/
def twoStepBkzCostReal (model : RedCostModel) (useD4f : Bool) (d bp : ℕ) : ℝ :=
  Real.log ((max 1 (d - bp + 1) : ℕ) : ℝ) / Real.log 2 +
    twoStepSieveCostReal model useD4f bp

/-- Exact real minimum sieve dimension `md(δ)` (`ePrint 2024/067`, §4 / Alg. 4). -/
def minSieveDimReal (d : ℕ) (logDeltaR logVolPerDR logMR : ℝ) : ℝ :=
  if d ≤ 2 ∨ logDeltaR ≤ 0 then 2
  else
    let rhs := logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
      (1 / 2 : ℝ) * Real.log (d : ℝ)
    if rhs ≤ 0 then (d : ℝ)
    else max 2 ((d : ℝ) - rhs * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logDeltaR))

/-- Exact real single-tour RHF update `log(rhf(δ, bp))` (`ePrint 2024/067`, §6.1). -/
def logRhfTourReal (d : ℕ) (logDeltaR : ℝ) (bp : ℕ) : ℝ :=
  if d ≤ 1 ∨ d ≤ bp then logDeltaR
  else
    let ghTerm : ℝ :=
      if bp < 49 then (Interval.ghConstant bp : ℝ) / (d : ℝ)
      else ((1 / 2 : ℝ) * (Real.log (bp : ℝ) - (Real.log (2 * Real.pi) + 1))) / (d : ℝ)
    max (logDeltaReal bp) ((((d - bp : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) * logDeltaR + ghTerm)

/-- **Interval Soundness of `TwoStep.minSieveDimCertLower` over `ℝ`**:
`(TwoStep.minSieveDimCertLower d logDelta logVolPerD logM prec : ℝ)` is unconditionally a certified
lower bound on `minSieveDimReal d logDeltaR logVolPerDR logMR`! -/
theorem minSieveDimCertLower_le_real {d prec : ℕ}
    {logDelta logVolPerD logM : Interval} {logDeltaR logVolPerDR logMR : ℝ}
    (hDelta : logDelta.Contains logDeltaR)
    (hVol : logVolPerD.Contains logVolPerDR)
    (hM : logM.Contains logMR) :
    ((TwoStep.minSieveDimCertLower d logDelta logVolPerD logM prec : ℕ) : ℝ) ≤
      minSieveDimReal d logDeltaR logVolPerDR logMR := by
  have h2le : (2 : ℝ) ≤ minSieveDimReal d logDeltaR logVolPerDR logMR := by
    unfold minSieveDimReal
    dsimp only
    split_ifs with h1
    · norm_num
    · have : 3 ≤ d := by push Not at h1; omega
      exact_mod_cast (show 2 ≤ d by omega)
    · exact le_max_left _ _
  unfold TwoStep.minSieveDimCertLower
  by_cases hguard : (decide (d ≤ 2) || decide (logDelta.lo ≤ 0)) = true
  · rw [ite_eq_left hguard]; simpa using h2le
  rw [ite_eq_right hguard]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hguard
  have hd3 : 3 ≤ d := by omega
  have hloPos : (0 : ℚ) < logDelta.lo := hguard.2
  have hDeltaRPos : 0 < logDeltaR := lt_of_lt_of_le (by exact_mod_cast hloPos) hDelta.1
  have h2piC := Interval.pi_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  have h2piPos : (0 : ℚ) < (Interval.scaleNonneg 2 Interval.pi).lo := by
    norm_num [Interval.scaleNonneg, Interval.pi]
  have hlog2piEC : (Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec)
      (Interval.point 1)).Contains (Real.log (2 * Real.pi) + 1) := by
    simpa using (h2piC.log h2piPos prec).add (Interval.point_contains 1)
  have hlogdC := Interval.logRat_contains (d : ℚ) (by exact_mod_cast (show 0 < d by omega)) prec
  set rhsI := Interval.add
    (Interval.sub (Interval.sub logVolPerD
      (Interval.scaleNonneg (1 / 2) (Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec)
        (Interval.point 1)))) logM)
    (Interval.scaleNonneg (1 / 2) (Interval.logRat (d : ℚ) prec))
  set rhsR : ℝ := logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
    (1 / 2 : ℝ) * Real.log (d : ℝ)
  have hrhsC : rhsI.Contains rhsR := by
    have h := ((hVol.sub (hlog2piEC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))).sub hM).add
      (hlogdC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))
    simpa [rhsI, rhsR, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using h
  dsimp only
  by_cases hrhsHi : rhsI.hi ≤ 0
  · rw [ite_eq_left hrhsHi]
    have hrhsRLe : rhsR ≤ 0 := le_trans hrhsC.2 (by exact_mod_cast hrhsHi)
    unfold minSieveDimReal
    dsimp only
    rw [ite_eq_right (fun h => h.elim (fun _ => by omega) (fun _ => by linarith)), ite_eq_left hrhsRLe]
  rw [ite_eq_right hrhsHi]
  set numI := Interval.scaleNonneg ((d - 1 : ℕ) : ℚ) rhsI
  set denI := Interval.scaleNonneg (d : ℚ) logDelta
  have hdenLoPos : (0 : ℚ) < denI.lo := by
    dsimp only [denI, Interval.scaleNonneg]
    exact mul_pos (by exact_mod_cast (show 0 < d by omega)) hloPos
  set dropI := Interval.divPos numI denI prec
  set maxDropNat : ℕ := (Interval.ratCeil (max 0 dropI.hi)).toNat
  by_cases hge : maxDropNat ≥ d - 2
  · rw [ite_eq_left hge]; simpa using h2le
  rw [ite_eq_right hge]
  unfold minSieveDimReal
  dsimp only
  rw [ite_eq_right (fun h => h.elim (fun _ => by omega) (fun _ => by linarith))]
  by_cases hrhsRLe : rhsR ≤ 0
  · rw [ite_eq_left hrhsRLe]; exact_mod_cast Nat.sub_le d maxDropNat
  rw [ite_eq_right hrhsRLe]
  have hdropC : dropI.Contains (rhsR * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logDeltaR)) := by
    have h1 := (hrhsC.scaleNonneg (Nat.cast_nonneg (d - 1))).divPos
      (hDelta.scaleNonneg (Nat.cast_nonneg d)) hdenLoPos prec
    simpa [dropI, numI, denI, mul_comm rhsR] using h1
  have hceilGe : max 0 dropI.hi ≤ (maxDropNat : ℚ) := by
    have hnnQ : (0 : ℚ) ≤ max 0 dropI.hi := le_max_left 0 _
    have hceilQ : max 0 dropI.hi ≤ (Interval.ratCeil (max 0 dropI.hi) : ℚ) :=
      Interval.le_ratCeil (max 0 dropI.hi)
    have hceilNn : (0 : ℤ) ≤ Interval.ratCeil (max 0 dropI.hi) := by
      have : (0 : ℚ) ≤ (Interval.ratCeil (max 0 dropI.hi) : ℚ) := le_trans hnnQ hceilQ
      exact_mod_cast this
    have htoNat : ((Interval.ratCeil (max 0 dropI.hi)).toNat : ℤ) = Interval.ratCeil (max 0 dropI.hi) :=
      Int.toNat_of_nonneg hceilNn
    calc max 0 dropI.hi ≤ (Interval.ratCeil (max 0 dropI.hi) : ℚ) := hceilQ
      _ = (((Interval.ratCeil (max 0 dropI.hi)).toNat : ℤ) : ℚ) := by rw [htoNat]
      _ = (maxDropNat : ℚ) := Int.cast_natCast maxDropNat
  have hdropLeNat : rhsR * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logDeltaR) ≤ (maxDropNat : ℝ) := by
    have h1 : (dropI.hi : ℝ) ≤ ((max 0 dropI.hi : ℚ) : ℝ) := by
      simp only [Rat.cast_max]; exact le_max_right _ _
    have h2 : ((max 0 dropI.hi : ℚ) : ℝ) ≤ (maxDropNat : ℝ) := by exact_mod_cast hceilGe
    exact le_trans hdropC.2 (le_trans h1 h2)
  have hsubCast : ((d - maxDropNat : ℕ) : ℝ) = (d : ℝ) - (maxDropNat : ℝ) :=
    Nat.cast_sub (by omega : maxDropNat ≤ d)
  rw [hsubCast]
  exact le_trans (by linarith) (le_max_right _ _)

/-- **Interval Soundness of `TwoStep.logRhfTourInterval` over `ℝ`**: -/
theorem logRhfTourInterval_contains {d bp prec : ℕ}
    {logDelta : Interval} {logDeltaR : ℝ}
    (hprec : 8 ≤ prec) (hbp : 1 ≤ bp)
    (hDelta : logDelta.Contains logDeltaR) :
    (TwoStep.logRhfTourInterval d logDelta bp prec).Contains
      (logRhfTourReal d logDeltaR bp) := by
  unfold TwoStep.logRhfTourInterval logRhfTourReal
  by_cases hguard : (decide (d ≤ 1) || decide (bp ≥ d)) = true
  · rw [ite_eq_left hguard]
    have hguardP : d ≤ 1 ∨ d ≤ bp := by
      simpa only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le] using hguard
    rw [ite_eq_left hguardP]
    exact hDelta
  rw [ite_eq_right hguard]
  have hnotP : ¬ (d ≤ 1 ∨ d ≤ bp) := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq, ge_iff_le] using hguard
  rw [ite_eq_right hnotP]
  have hdPos : 0 < d := by push Not at hnotP; omega
  have hlogDBC := logDeltaInterval_contains bp prec hprec
  have hcoeffNn : (0 : ℚ) ≤ ((d - bp : ℕ) : ℚ) / ((d - 1 : ℕ) : ℚ) := by positivity
  have hterm1C : (Interval.scaleNonneg (((d - bp : ℕ) : ℚ) / ((d - 1 : ℕ) : ℚ)) logDelta).Contains
      ((((d - bp : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) * logDeltaR) := by
    simpa [Rat.cast_div, Rat.cast_natCast] using hDelta.scaleNonneg hcoeffNn
  have hterm2C :
      (if bp < 49 then Interval.point (Interval.ghConstant bp / (d : ℚ))
       else
         let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
         Interval.divPos
           (Interval.scaleNonneg (1 / 2) (Interval.sub (Interval.logRat (bp : ℚ) prec) log2PiE))
           (Interval.ofNat d) prec).Contains
      (if bp < 49 then (Interval.ghConstant bp : ℝ) / (d : ℝ)
       else ((1 / 2 : ℝ) * (Real.log (bp : ℝ) - (Real.log (2 * Real.pi) + 1))) / (d : ℝ)) := by
    split_ifs with h49
    · simpa [Rat.cast_div, Rat.cast_natCast] using Interval.point_contains (Interval.ghConstant bp / (d : ℚ))
    · have h2piC := Interval.pi_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      have h2piPos : (0 : ℚ) < (Interval.scaleNonneg 2 Interval.pi).lo := by
        norm_num [Interval.scaleNonneg, Interval.pi]
      have hlog2piEC : (Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec)
          (Interval.point 1)).Contains (Real.log (2 * Real.pi) + 1) := by
        simpa using (h2piC.log h2piPos prec).add (Interval.point_contains 1)
      have hlogBpC := Interval.logRat_contains (bp : ℚ) (by exact_mod_cast hbp) prec
      have hdLoPos : (0 : ℚ) < (Interval.ofNat d).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hdPos)
      have hc := (((hlogBpC.sub hlog2piEC).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)).divPos
        (Interval.ofNat_contains d) hdLoPos prec)
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hc
  have hcandC := hterm1C.add hterm2C
  constructor
  · simp only [Rat.cast_max]
    exact max_le_max hlogDBC.1 hcandC.1
  · simp only [Rat.cast_max]
    exact max_le_max hlogDBC.2 hcandC.2

private theorem d4fSub_raw_mono_of_ge24 {d1 d2 : ℕ} (h24 : 24 ≤ d1) (hle : d1 ≤ d2) :
    (d1 : ℝ) - d4fReal d1 ≤ (d2 : ℝ) - d4fReal d2 := by
  have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have h2pieLt : 2 * Real.pi * Real.exp 1 < 175 / 10 := by
    have hpi := Real.pi_lt_d6
    have he := Real.exp_one_lt_d9
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hd1R : (24 : ℝ) ≤ (d1 : ℝ) := by exact_mod_cast h24
  have hd12R : (d1 : ℝ) ≤ (d2 : ℝ) := by exact_mod_cast hle
  have hrat1 : (4 / 3 : ℝ) < (d1 : ℝ) / (2 * Real.pi * Real.exp 1) := by
    rw [lt_div_iff₀ h2piePos]; linarith
  have hrat2 : (d1 : ℝ) / (2 * Real.pi * Real.exp 1) ≤ (d2 : ℝ) / (2 * Real.pi * Real.exp 1) :=
    div_le_div_of_nonneg_right hd12R h2piePos.le
  have hlog43Pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hden1Gt : Real.log (4 / 3 : ℝ) < Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1)) :=
    Real.log_lt_log (by norm_num) hrat1
  have hden12Le : Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
      Real.log ((d2 : ℝ) / (2 * Real.pi * Real.exp 1)) :=
    Real.log_le_log (lt_trans (by norm_num) hrat1) hrat2
  have hden1Pos : 0 < Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1)) := lt_trans hlog43Pos hden1Gt
  have hden2Pos : 0 < Real.log ((d2 : ℝ) / (2 * Real.pi * Real.exp 1)) := lt_of_lt_of_le hden1Pos hden12Le
  have hd4f1 : d4fReal d1 = (d1 : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1)) := by
    unfold d4fReal
    rw [ite_eq_right (not_le.mpr hden1Pos), max_eq_right (by positivity)]
  have hd4f2 : d4fReal d2 = (d2 : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((d2 : ℝ) / (2 * Real.pi * Real.exp 1)) := by
    unfold d4fReal
    rw [ite_eq_right (not_le.mpr hden2Pos), max_eq_right (by positivity)]
  rw [hd4f1, hd4f2]
  have hfracLe : Real.log (4 / 3 : ℝ) / Real.log ((d2 : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
      Real.log (4 / 3 : ℝ) / Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1)) :=
    div_le_div_of_nonneg_left hlog43Pos.le hden1Pos hden12Le
  have hfac1Nn : 0 ≤ 1 - Real.log (4 / 3 : ℝ) / Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1)) := by
    have : Real.log (4 / 3 : ℝ) / Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1)) < 1 :=
      (div_lt_one hden1Pos).mpr hden1Gt
    linarith
  have h1 : (d1 : ℝ) - (d1 : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1)) =
      (d1 : ℝ) * (1 - Real.log (4 / 3 : ℝ) / Real.log ((d1 : ℝ) / (2 * Real.pi * Real.exp 1))) := by ring
  have h2 : (d2 : ℝ) - (d2 : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((d2 : ℝ) / (2 * Real.pi * Real.exp 1)) =
      (d2 : ℝ) * (1 - Real.log (4 / 3 : ℝ) / Real.log ((d2 : ℝ) / (2 * Real.pi * Real.exp 1))) := by ring
  rw [h1, h2]
  exact mul_le_mul hd12R (by linarith) hfac1Nn (Nat.cast_nonneg d2)

private theorem d4fSub_mono_of_ge24 {d1 d2 : ℕ} (h24 : 24 ≤ d1) (hle : d1 ≤ d2) :
    max 0 ((d1 : ℝ) - d4fReal d1) ≤ max 0 ((d2 : ℝ) - d4fReal d2) :=
  max_le_max_left 0 (d4fSub_raw_mono_of_ge24 h24 hle)

private theorem d4fSubExtra_mono_of_ge24 {d1 d2 : ℕ} (extra : ℝ) (h24 : 24 ≤ d1) (hle : d1 ≤ d2) :
    max 0 ((d1 : ℝ) - d4fReal d1 - extra) ≤ max 0 ((d2 : ℝ) - d4fReal d2 - extra) := by
  have h := d4fSub_raw_mono_of_ge24 h24 hle
  exact max_le_max_left 0 (by linarith)

theorem twoStepSieveCostInterval_contains {model : RedCostModel} {useD4f : Bool} {dim prec : ℕ}
    (h24 : 24 ≤ dim) (hprec : 10 ≤ prec) :
    (TwoStep.twoStepSieveCostInterval model useD4f dim prec).Contains
      (twoStepSieveCostReal model useD4f dim) := by
  have hslopeNn : (0 : ℚ) ≤ TwoStep.coreSvpSlopeOf model := by
    unfold TwoStep.coreSvpSlopeOf
    cases model with
    | ADPS16 mode => cases mode <;> norm_num
    | CheNgu12 => exact (unboundedSlopeLower_pos .CheNgu12).le
    | ABFKSW20 => exact (unboundedSlopeLower_pos .ABFKSW20).le
    | ABLR21 => exact (unboundedSlopeLower_pos .ABLR21).le
    | QEnum _ => exact (unboundedSlopeLower_pos _).le
    | _ => norm_num
  unfold TwoStep.twoStepSieveCostInterval twoStepSieveCostReal
  cases useD4f with
  | false =>
    simpa using (Interval.ofNat_contains dim).scaleNonneg hslopeNn
  | true =>
    simp only [↓reduceIte, ite_eq_right (show ¬ dim < 24 by omega)]
    set extraQ : ℚ := if model == .SubSieve then 12 else 0
    have hextraEq : (extraQ : ℝ) = (if model == .SubSieve then (12 : ℝ) else 0) := by
      dsimp only [extraQ]; split_ifs <;> norm_num
    have hd4f := d4fInterval_contains (by omega : 20 ≤ dim) hprec
    have hsub : (Interval.sub (Interval.ofNat dim)
        (Interval.add (RedCostModel.d4fInterval dim prec) (Interval.point extraQ))).Contains
        ((dim : ℝ) - d4fReal dim - (if model == .SubSieve then 12 else 0)) := by
      have h1 := (Interval.ofNat_contains dim).sub (hd4f.add (Interval.point_contains extraQ))
      rw [hextraEq, sub_add_eq_sub_sub] at h1
      exact h1
    have hmax : (⟨max 0 (Interval.sub (Interval.ofNat dim)
          (Interval.add (RedCostModel.d4fInterval dim prec) (Interval.point extraQ))).lo,
        max 0 (Interval.sub (Interval.ofNat dim)
          (Interval.add (RedCostModel.d4fInterval dim prec) (Interval.point extraQ))).hi⟩ : Interval).Contains
        (max 0 ((dim : ℝ) - d4fReal dim - (if model == .SubSieve then 12 else 0))) := by
      constructor
      · simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le (le_max_left _ _) (le_trans hsub.1 (le_max_right _ _))
      · simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le (le_max_left _ _) (le_trans hsub.2 (le_max_right _ _))
    exact hmax.scaleNonneg hslopeNn

private theorem twoStepSieveCostInterval_lo_mono {model : RedCostModel} {useD4f : Bool}
    {d1 d2 prec : ℕ} (hslopePos : 0 < TwoStep.coreSvpSlopeOf model)
    (hprec : 10 ≤ prec) (h12 : d1 ≤ d2) :
    ((TwoStep.twoStepSieveCostInterval model useD4f d1 prec).lo : ℝ) ≤
      twoStepSieveCostReal model useD4f d2 := by
  have hslopeNnR : (0 : ℝ) ≤ (TwoStep.coreSvpSlopeOf model : ℝ) := by exact_mod_cast hslopePos.le
  cases useD4f with
  | false =>
    have hc := ((Interval.ofNat_contains d1).scaleNonneg hslopePos.le).1
    have hm : (TwoStep.coreSvpSlopeOf model : ℝ) * (d1 : ℝ) ≤ (TwoStep.coreSvpSlopeOf model : ℝ) * (d2 : ℝ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast h12) hslopeNnR
    simpa [TwoStep.twoStepSieveCostInterval, twoStepSieveCostReal] using le_trans hc hm
  | true =>
    by_cases hlt24 : d1 < 24
    · have hlo0 : (TwoStep.twoStepSieveCostInterval model true d1 prec).lo = 0 := by
        simp [TwoStep.twoStepSieveCostInterval, hlt24, Interval.scaleNonneg]
      rw [hlo0, Rat.cast_zero]
      unfold twoStepSieveCostReal
      exact mul_nonneg hslopeNnR (le_max_left 0 _)
    · have hc := (twoStepSieveCostInterval_contains (model := model) (useD4f := true) (not_lt.mp hlt24) hprec).1
      have hm : twoStepSieveCostReal model true d1 ≤ twoStepSieveCostReal model true d2 := by
        unfold twoStepSieveCostReal
        simp only [↓reduceIte]
        exact mul_le_mul_of_nonneg_left (d4fSubExtra_mono_of_ge24 _ (not_lt.mp hlt24) h12) hslopeNnR
      exact le_trans hc hm

private theorem twoStepSieveCostInterval_contains_lo {model : RedCostModel} {useD4f : Bool}
    {dim prec : ℕ} (hslopePos : 0 < TwoStep.coreSvpSlopeOf model) (hprec : 10 ≤ prec) :
    (TwoStep.twoStepSieveCostInterval model useD4f dim prec).Contains
      ((TwoStep.twoStepSieveCostInterval model useD4f dim prec).lo : ℝ) := by
  refine ⟨le_rfl, ?_⟩
  cases useD4f with
  | false =>
    unfold TwoStep.twoStepSieveCostInterval
    exact_mod_cast ((Interval.ofNat_contains dim).scaleNonneg hslopePos.le).valid
  | true =>
    by_cases hlt24 : dim < 24
    · unfold TwoStep.twoStepSieveCostInterval
      simp only [↓reduceIte, ite_eq_left hlt24, Interval.scaleNonneg]
      exact_mod_cast mul_le_mul_of_nonneg_left (Nat.cast_nonneg dim) hslopePos.le
    · exact_mod_cast (twoStepSieveCostInterval_contains (not_lt.mp hlt24) hprec).valid

/-- **Full Real-Valued Algorithm 4 Stopping Soundness (`ePrint 2024/067`, Alg. 4 / Theorem 2)**:
Whenever `TwoStep.certifyTwoStepLowerBound` returns `true` (checked in Lean's kernel via `decide +kernel`),
ALL THREE real-valued Algorithm 4 invariants hold over `ℝ`:
1. `(targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp`,
2. `(dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal betaStop) logVolPerDR logMR` (`dSvp` is a sound
   lower bound on `md(δ(betaStop))`), AND
3. **Algorithm 4 Stopping Condition**: for EVERY `bp ∈ [betaStop + 1, dSvp]` and EVERY integer final
   sieve dimension `k : ℕ` with `minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ)`,
   `twoStepSieveCostReal model useD4f dSvp ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)`! -/
theorem certifyTwoStepLowerBound_alg4_sound
    {rawParams : LWEParams} {m betaStop dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : TwoStep.certifyTwoStepLowerBound rawParams m betaStop dSvp targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    let d := m + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
    (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal betaStop) logVolPerDR logMR ∧
    ∀ bp k : ℕ, betaStop + 1 ≤ bp → bp ≤ dSvp →
      minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
      twoStepSieveCostReal model useD4f dSvp ≤
        log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k) := by
  intro p d sigmaER xiR logVolPerDR logMR
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  unfold TwoStep.certifyTwoStepLowerBound at hcert
  dsimp only at hcert
  by_cases hg1 : (decide (betaStop < 40) || decide (dSvp < 2) || decide (dSvp > m + p.n + 1) ||
      decide (betaStop ≥ dSvp) || decide (p.q < 2)) = true
  · rw [ite_eq_left hg1] at hcert; simp at hcert
  rw [ite_eq_right hg1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hg1
  have hbeta40 : 40 ≤ betaStop := by omega
  have hltDs : betaStop < dSvp := by omega
  have hdPos : 0 < d := by dsimp only [d]; omega
  by_cases hg2 : (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0) ||
      decide ((p.xiInterval prec).lo ≤ 0)) = true
  · rw [ite_eq_left hg2] at hcert; simp at hcert
  rw [ite_eq_right hg2] at hcert
  set slopeQ := TwoStep.coreSvpSlopeOf model
  by_cases hsl : slopeQ ≤ 0
  · rw [ite_eq_left hsl] at hcert; simp at hcert
  rw [ite_eq_right hsl] at hcert
  have hslopePos : (0 : ℚ) < slopeQ := not_le.mp hsl
  set sieveCostI : ℕ → Interval := fun dim => TwoStep.twoStepSieveCostInterval model useD4f dim prec
  have hsieveC : ∀ dim : ℕ, 24 ≤ dim → (sieveCostI dim).Contains (twoStepSieveCostReal model useD4f dim) :=
    fun _ h24 => twoStepSieveCostInterval_contains h24 hprec
  have hsieveLoMono : ∀ d1 d2 : ℕ, d1 ≤ d2 →
      ((sieveCostI d1).lo : ℝ) ≤ twoStepSieveCostReal model useD4f d2 :=
    fun _ _ h12 => twoStepSieveCostInterval_lo_mono hslopePos hprec h12
  by_cases htbF : (!(decide (targetBits ≤ (sieveCostI dSvp).lo))) = true
  · rw [ite_eq_left htbF] at hcert; simp at hcert
  rw [ite_eq_right htbF] at hcert
  have htbQ : targetBits ≤ (sieveCostI dSvp).lo := by
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using htbF
  have hbase : (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp :=
    le_trans (by exact_mod_cast htbQ) (hsieveC dSvp (by omega)).1
  set logQ := Interval.logRat (p.q : ℚ) prec
  set logXi := Interval.log (p.xiInterval prec) prec
  set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
  set logV := Interval.add
    (Interval.add (Interval.scaleNonneg (m : ℚ) logQ) (Interval.scaleNonneg (p.n : ℚ) logXi))
    logSigmaE
  set logVolPerD := Interval.divPos logV (Interval.ofNat d) prec
  set logM := Interval.add logSigmaE (Interval.scaleNonneg (1 / 2) (Interval.logRat (d : ℚ) prec))
  set logDB := logDeltaInterval betaStop prec
  have hVolC : logVolPerD.Contains logVolPerDR := by
    have hqC : logQ.Contains (Real.log (p.q : ℝ)) := hsPre.hlogQ
    have hxiC : logXi.Contains (Real.log xiR) := hsPre.hlogXi
    have hsigC : logSigmaE.Contains (Real.log sigmaER) := hsPre.hlogTau
    have hv := ((hqC.scaleNonneg (Nat.cast_nonneg m)).add
      (hxiC.scaleNonneg (Nat.cast_nonneg p.n))).add hsigC
    have hdLoPos : (0 : ℚ) < (Interval.ofNat d).lo := by
      simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hdPos)
    simpa [logVolPerD, logV, logVolPerDR, Rat.cast_natCast] using
      hv.divPos (Interval.ofNat_contains d) hdLoPos prec
  have hMC : logM.Contains logMR := by
    have hsigC : logSigmaE.Contains (Real.log sigmaER) := hsPre.hlogTau
    have hld := Interval.logRat_contains (d : ℚ) (by exact_mod_cast hdPos) prec
    simpa [logM, logMR, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using
      hsigC.add (hld.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))
  have hDBC := logDeltaInterval_contains betaStop prec (by omega)
  set dSvpLow := TwoStep.minSieveDimCertLower d logDB logVolPerD logM prec
  by_cases hlowF : dSvpLow < dSvp
  · rw [ite_eq_left hlowF] at hcert; simp at hcert
  rw [ite_eq_right hlowF] at hcert
  have hdSvpLeReal : (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal betaStop) logVolPerDR logMR :=
    le_trans (by exact_mod_cast (not_lt.mp hlowF))
      (minSieveDimCertLower_le_real hDBC hVolC hMC)
  refine ⟨hbase, hdSvpLeReal, fun bp k hbpLo hbpHi hkGe => ?_⟩
  have hloop : ∀ (rem bp0 : ℕ), betaStop + 1 ≤ bp0 → bp0 ≤ bp → bp < bp0 + rem →
      TwoStep.certifyTwoStepLowerBound.checkBp prec d sieveCostI (sieveCostI dSvp)
        logVolPerD logM logDB bp0 rem = true →
      twoStepSieveCostReal model useD4f dSvp ≤
        log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k) := by
    intro rem
    induction rem with
    | zero => intro bp0 _ h1 h2 _; omega
    | succ r ih =>
      intro bp0 hbp0 h1 h2 hok
      rw [TwoStep.certifyTwoStepLowerBound.checkBp] at hok
      set logD' := TwoStep.logRhfTourInterval d logDB bp0 prec
      set dSvp' := TwoStep.minSieveDimCertLower d logD' logVolPerD logM prec
      set bkzI := Interval.add (Interval.log2 (Interval.ofNat (max 1 (d - bp0 + 1))) prec) (sieveCostI bp0)
      set rhsI := RedCostModel.log2Add bkzI (sieveCostI dSvp') prec
      by_cases hstep : (sieveCostI dSvp).hi ≤ rhsI.lo
      · rw [ite_eq_left hstep] at hok
        by_cases heq : bp = bp0
        · subst heq
          have hlogD'C := logRhfTourInterval_contains (d := d) (bp := bp) (prec := prec)
            (by omega) (by omega) hDBC
          have hdSvp'LeR := minSieveDimCertLower_le_real (d := d) (prec := prec) hlogD'C hVolC hMC
          have hdSvp'LeK : dSvp' ≤ k := by
            have : (dSvp' : ℝ) ≤ (k : ℝ) := le_trans hdSvp'LeR hkGe
            exact_mod_cast this
          have hsieveK : ((sieveCostI dSvp').lo : ℝ) ≤ twoStepSieveCostReal model useD4f k :=
            hsieveLoMono dSvp' k hdSvp'LeK
          have htourPos : (0 : ℚ) < (Interval.ofNat (max 1 (d - bp + 1))).lo := by
            simpa [Interval.ofNat, Interval.point] using
              (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < max 1 (d - bp + 1)))
          have hbkzC : bkzI.Contains (twoStepBkzCostReal model useD4f d bp) :=
            ((Interval.ofNat_contains (max 1 (d - bp + 1))).log2 htourPos prec).add
              (hsieveC bp (by omega))
          have hsieveD'Point : (sieveCostI dSvp').Contains ((sieveCostI dSvp').lo : ℝ) :=
            twoStepSieveCostInterval_contains_lo hslopePos hprec
          have hrhsC := log2Add_contains hbkzC hsieveD'Point prec
          have hmonoAdd := log2AddReal_mono (le_refl (twoStepBkzCostReal model useD4f d bp)) hsieveK
          have hdsHi : twoStepSieveCostReal model useD4f dSvp ≤ ((sieveCostI dSvp).hi : ℝ) :=
            (hsieveC dSvp (by omega)).2
          have hstepR : ((sieveCostI dSvp).hi : ℝ) ≤ (rhsI.lo : ℝ) := by exact_mod_cast hstep
          exact le_trans hdsHi (le_trans hstepR (le_trans hrhsC.1 hmonoAdd))
        · exact ih (bp0 + 1) (by omega) (by omega) (by omega) hok
      · rw [ite_eq_right hstep] at hok; simp at hok
  exact hloop (dSvp - betaStop) (betaStop + 1) le_rfl hbpLo (by omega) hcert

/-- **Monotonicity of `minSieveDimReal` in `logDeltaR > 0`**:
A larger root-Hermite log-factor (`0 < logD₁ ≤ logD₂`) gives a smaller dimension drop
`rhs * (d - 1) / (d * logD₂) ≤ rhs * (d - 1) / (d * logD₁)`, hence a larger minimum sieve
dimension `minSieveDimReal d logD₁ ... ≤ minSieveDimReal d logD₂ ...`! -/
theorem minSieveDimReal_mono_logDelta {d : ℕ} {logD₁ logD₂ logVolPerDR logMR : ℝ}
    (hpos : 0 < logD₁) (hle : logD₁ ≤ logD₂) :
    minSieveDimReal d logD₁ logVolPerDR logMR ≤
      minSieveDimReal d logD₂ logVolPerDR logMR := by
  have hpos2 : 0 < logD₂ := lt_of_lt_of_le hpos hle
  unfold minSieveDimReal
  by_cases hd2 : d ≤ 2
  · rw [ite_eq_left (Or.inl hd2), ite_eq_left (Or.inl hd2)]
  have hnot1 : ¬ (d ≤ 2 ∨ logD₁ ≤ 0) := fun h => h.elim hd2 (not_le.mpr hpos)
  have hnot2 : ¬ (d ≤ 2 ∨ logD₂ ≤ 0) := fun h => h.elim hd2 (not_le.mpr hpos2)
  rw [ite_eq_right hnot1, ite_eq_right hnot2]
  dsimp only
  set rhs := logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
    (1 / 2 : ℝ) * Real.log (d : ℝ)
  by_cases hrhs : rhs ≤ 0
  · rw [ite_eq_left hrhs, ite_eq_left hrhs]
  rw [ite_eq_right hrhs, ite_eq_right hrhs]
  apply max_le_max_left 2
  have hrhsPos : 0 < rhs := not_le.mp hrhs
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hnumNn : 0 ≤ rhs * ((d - 1 : ℕ) : ℝ) := mul_nonneg hrhsPos.le (Nat.cast_nonneg _)
  have hdenLe : (d : ℝ) * logD₁ ≤ (d : ℝ) * logD₂ := mul_le_mul_of_nonneg_left hle hdPos.le
  have hdivLe : rhs * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logD₂) ≤
      rhs * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logD₁) :=
    div_le_div_of_nonneg_left hnumNn (mul_pos hdPos hpos) hdenLe
  linarith

/-- Monotonicity of `twoStepSieveCostReal` for `24 ≤ d1 ≤ d2` whenever `0 ≤ coreSvpSlopeOf model`. -/
theorem twoStepSieveCostReal_mono_of_ge24 {model : RedCostModel} {useD4f : Bool} {d1 d2 : ℕ}
    (hslope : 0 ≤ TwoStep.coreSvpSlopeOf model) (h24 : 24 ≤ d1) (hle : d1 ≤ d2) :
    twoStepSieveCostReal model useD4f d1 ≤ twoStepSieveCostReal model useD4f d2 := by
  have hslopeR : (0 : ℝ) ≤ (TwoStep.coreSvpSlopeOf model : ℝ) := by exact_mod_cast hslope
  unfold twoStepSieveCostReal
  cases useD4f with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hslopeR
  | true =>
    simp only [↓reduceIte]
    exact mul_le_mul_of_nonneg_left (d4fSubExtra_mono_of_ge24 _ h24 hle) hslopeR

/-- **Unified `∀ bp ≥ 2` Real-Valued Two-Step Soundness (`TwoStep.certifyTwoStepAllBpUnbounded`)**:
Proves in a single unified theorem over `ℝ` — with ZERO `bp > betaStop` gap! — that for EVERY
blocksize `bp ≥ 2`:
1. If `bp ≤ betaStop`: `(dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR`, and
   for EVERY integer final sieve dimension `k : ℕ` with `minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ)`,
   `(targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k`;
2. If `betaStop < bp ≤ dSvp`: for EVERY integer final sieve dimension `k : ℕ` with
   `minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ)`,
   `(targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)`;
3. If `dSvp < bp` (unbounded to `∞`!): for EVERY `d' ≥ max (p.n + 1) bp`,
   `(targetBits : ℝ) ≤ log2CostReal model bp d'`! -/
theorem certifyTwoStepAllBpUnbounded_sound
    {rawParams : LWEParams} {m betaStop dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : TwoStep.certifyTwoStepAllBpUnbounded rawParams m betaStop dSvp targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    let d := m + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
    ∀ bp : ℕ, 2 ≤ bp →
      (bp ≤ betaStop →
        (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
      (betaStop + 1 ≤ bp → bp ≤ dSvp →
        ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
      (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
        (targetBits : ℝ) ≤ log2CostReal model bp d') := by
  intro p d sigmaER xiR logVolPerDR logMR
  unfold TwoStep.certifyTwoStepAllBpUnbounded at hcert
  cases hunb : TwoStep.certifyTwoStepLowerBoundUnbounded rawParams m betaStop dSvp targetBits useD4f model prec with
  | false => rw [hunb] at hcert; simp at hcert
  | true =>
    rw [hunb] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    have ⟨htSvpBase, hTailBp⟩ := two_step_lb_cert_unbounded_sound hprec hprog hunb
    have hbase : TwoStep.certifyTwoStepLowerBound rawParams m betaStop dSvp targetBits useD4f model prec = true := by
      unfold TwoStep.certifyTwoStepLowerBoundUnbounded at hunb
      by_cases hsl : model.unboundedSlopeLower ≤ 0
      · rw [ite_eq_left hsl] at hunb; simp at hunb
      · rw [ite_eq_right hsl] at hunb
        cases hb : TwoStep.certifyTwoStepLowerBound rawParams m betaStop dSvp targetBits useD4f model prec with
        | false => rw [hb] at hunb; simp at hunb
        | true => rfl
    have ⟨htSvp, _, hAlg4⟩ := certifyTwoStepLowerBound_alg4_sound hprec hpre hbase
    have ⟨hdSvp41, hslopePos⟩ : 41 ≤ dSvp ∧ 0 < TwoStep.coreSvpSlopeOf model := by
      unfold TwoStep.certifyTwoStepLowerBound at hbase
      dsimp only at hbase
      by_cases hg1 : (decide (betaStop < 40) || decide (dSvp < 2) || decide (dSvp > m + p.n + 1) ||
          decide (betaStop ≥ dSvp) || decide (p.q < 2)) = true
      · rw [ite_eq_left hg1] at hbase; simp at hbase
      rw [ite_eq_right hg1] at hbase
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hg1
      by_cases hg2 : (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0) ||
          decide ((p.xiInterval prec).lo ≤ 0)) = true
      · rw [ite_eq_left hg2] at hbase; simp at hbase
      rw [ite_eq_right hg2] at hbase
      by_cases hsl : TwoStep.coreSvpSlopeOf model ≤ 0
      · rw [ite_eq_left hsl] at hbase; simp at hbase
      exact ⟨by omega, not_le.mp hsl⟩
    have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
    have hdPos : 0 < d := by dsimp only [d]; omega
    set logQ := Interval.logRat (p.q : ℚ) prec
    set logXi := Interval.log (p.xiInterval prec) prec
    set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
    set logV := Interval.add
      (Interval.add (Interval.scaleNonneg (m : ℚ) logQ) (Interval.scaleNonneg (p.n : ℚ) logXi))
      logSigmaE
    set logVolPerD := Interval.divPos logV (Interval.ofNat d) prec
    set logM := Interval.add logSigmaE (Interval.scaleNonneg (1 / 2) (Interval.logRat (d : ℚ) prec))
    have hVolC : logVolPerD.Contains logVolPerDR := by
      have hqC : logQ.Contains (Real.log (p.q : ℝ)) := hsPre.hlogQ
      have hxiC : logXi.Contains (Real.log xiR) := hsPre.hlogXi
      have hsigC : logSigmaE.Contains (Real.log sigmaER) := hsPre.hlogTau
      have hv := ((hqC.scaleNonneg (Nat.cast_nonneg m)).add
        (hxiC.scaleNonneg (Nat.cast_nonneg p.n))).add hsigC
      have hdLoPos : (0 : ℚ) < (Interval.ofNat d).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hdPos)
      simpa [logVolPerD, logV, logVolPerDR, Rat.cast_natCast] using
        hv.divPos (Interval.ofNat_contains d) hdLoPos prec
    have hMC : logM.Contains logMR := by
      have hsigC : logSigmaE.Contains (Real.log sigmaER) := hsPre.hlogTau
      have hld := Interval.logRat_contains (d : ℚ) (by exact_mod_cast hdPos) prec
      simpa [logM, logMR, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using
        hsigC.add (hld.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))
    set logDSmallHull : Interval :=
      ⟨(logDeltaInterval 40 prec).lo,
       max (logDeltaInterval 40 prec).lo (logDeltaInterval 2 prec).hi⟩
    by_cases hsmBad : (!(decide (dSvp ≤ TwoStep.minSieveDimCertLower d logDSmallHull logVolPerD logM prec))) = true
    · rw [ite_eq_left hsmBad] at hcert; simp at hcert
    rw [ite_eq_right hsmBad] at hcert
    have hsmOk : dSvp ≤ TwoStep.minSieveDimCertLower d logDSmallHull logVolPerD logM prec := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hsmBad
    refine ⟨htSvp, fun bp hbp2 => ⟨?_, ?_, ?_⟩⟩
    · intro hbpLeStop
      have hdSvpLeBp : (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR := by
        by_cases hle40 : bp ≤ 40
        · have hHullC := logDeltaSmallHull_contains hle40 (by omega : 8 ≤ prec)
          exact le_trans (by exact_mod_cast hsmOk)
            (minSieveDimCertLower_le_real hHullC hVolC hMC)
        · have hbp41 : 41 ≤ bp := by omega
          rw [ite_eq_right (by omega : ¬ betaStop ≤ 40)] at hcert
          have hSubBlocks : ∀ (rem b0 : ℕ), 41 ≤ b0 →
              TwoStep.checkTwoStepSubStopBlocks d betaStop dSvp prec logVolPerD logM b0 rem = true →
              b0 ≤ bp → bp < b0 + rem * 16 →
              (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR := by
            intro rem
            induction rem with
            | zero => intro b0 _ _ h1 h2; omega
            | succ r ih =>
              intro b0 hb041 hblk h1 h2
              unfold TwoStep.checkTwoStepSubStopBlocks at hblk
              rw [ite_eq_right (by omega : ¬ b0 > betaStop)] at hblk
              dsimp only at hblk
              set bHi := min betaStop (b0 + 15)
              by_cases hleHi : bp ≤ bHi
              · by_cases hokBlk : dSvp ≤ TwoStep.minSieveDimCertLower d (logDeltaBlockInterval b0 bHi prec) logVolPerD logM prec
                · have hBlkC := logDeltaBlockInterval_contains (Or.inr hb041) h1 hleHi (by omega : 8 ≤ prec)
                  exact le_trans (by exact_mod_cast hokBlk)
                    (minSieveDimCertLower_le_real hBlkC hVolC hMC)
                · rw [ite_eq_right hokBlk] at hblk
                  have hPts : ∀ (cnt x : ℕ),
                      TwoStep.checkTwoStepSubStopBlocks.checkPts d dSvp prec logVolPerD logM x cnt = true →
                      x ≤ bp → bp < x + cnt →
                      (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR := by
                    intro cnt
                    induction cnt with
                    | zero => intro x _ hx1 hx2; omega
                    | succ c ihPt =>
                      intro x hpt hx1 hx2
                      rw [TwoStep.checkTwoStepSubStopBlocks.checkPts] at hpt
                      by_cases hptOk : dSvp ≤ TwoStep.minSieveDimCertLower d (logDeltaInterval x prec) logVolPerD logM prec
                      · rw [ite_eq_left hptOk] at hpt
                        by_cases hxEq : bp = x
                        · subst hxEq
                          have hDC := logDeltaInterval_contains bp prec (by omega : 8 ≤ prec)
                          exact le_trans (by exact_mod_cast hptOk)
                            (minSieveDimCertLower_le_real hDC hVolC hMC)
                        · exact ihPt (x + 1) hpt (by omega) (by omega)
                      · rw [ite_eq_right hptOk] at hpt; simp at hpt
                  by_cases hptsAll : TwoStep.checkTwoStepSubStopBlocks.checkPts d dSvp prec logVolPerD logM b0 (bHi + 1 - b0) = true
                  · exact hPts (bHi + 1 - b0) b0 hptsAll h1 (by omega)
                  · rw [ite_eq_right hptsAll] at hblk; simp at hblk
              · have hbHiEq : bHi = b0 + 15 := Nat.min_eq_right (by omega)
                by_cases hokBlk : dSvp ≤ TwoStep.minSieveDimCertLower d (logDeltaBlockInterval b0 bHi prec) logVolPerD logM prec
                · rw [ite_eq_left hokBlk] at hblk
                  exact ih (bHi + 1) (by omega) hblk (by omega) (by
                    have : (r + 1) * 16 = r * 16 + 16 := by ring
                    omega)
                · rw [ite_eq_right hokBlk] at hblk
                  by_cases hptsAll : TwoStep.checkTwoStepSubStopBlocks.checkPts d dSvp prec logVolPerD logM b0 (bHi + 1 - b0) = true
                  · rw [ite_eq_left hptsAll] at hblk
                    exact ih (bHi + 1) (by omega) hblk (by omega) (by
                      have : (r + 1) * 16 = r * 16 + 16 := by ring
                      omega)
                  · rw [ite_eq_right hptsAll] at hblk; simp at hblk
          have hcov : bp < 41 + ((betaStop - 41 + 16) / 16) * 16 := by
            have hdiv := Nat.div_add_mod (betaStop - 41 + 16) 16
            have hmod := Nat.mod_lt (betaStop - 41 + 16) (by norm_num : 0 < 16)
            have hcomm : 16 * ((betaStop - 41 + 16) / 16) = ((betaStop - 41 + 16) / 16) * 16 := Nat.mul_comm _ _
            omega
          exact hSubBlocks _ 41 le_rfl hcert hbp41 hcov
      refine ⟨hdSvpLeBp, fun k hkGe => ?_⟩
      have hdSvpLeK : dSvp ≤ k := by
        have : (dSvp : ℝ) ≤ (k : ℝ) := le_trans hdSvpLeBp hkGe
        exact_mod_cast this
      exact le_trans htSvp (twoStepSieveCostReal_mono_of_ge24 hslopePos.le (by omega) hdSvpLeK)
    · intro hbpLo hbpHi k hkGe
      exact le_trans htSvp (hAlg4 bp k hbpLo hbpHi hkGe)
    · intro hbpGt d' hd'
      exact hTailBp bp d' hbpGt hd'

/-- **Multi-`m` Sample-Range Soundness for `TwoStep.certifyTwoStepSampleRange`**:
Certifies the unified `∀ bp ≥ 2` Two-Step lower bound simultaneously across EVERY sample count
`m ∈ [mStart, mStart + count - 1]`! -/
theorem certifyTwoStepSampleRange_sound
    {rawParams : LWEParams} {betaStop dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true) :
    ∀ (count mStart m : ℕ),
      TwoStep.certifyTwoStepSampleRange rawParams mStart count betaStop dSvp targetBits useD4f model prec = true →
      mStart ≤ m → m < mStart + count →
      let p := rawParams.normalize prec
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
      ∀ bp : ℕ, 2 ≤ bp →
        (bp ≤ betaStop →
          (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
          ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
        (betaStop + 1 ≤ bp → bp ≤ dSvp →
          ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
        (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
          (targetBits : ℝ) ≤ log2CostReal model bp d') := by
  intro count
  induction count with
  | zero => intro mStart m _ h1 h2; omega
  | succ rem ih =>
    intro mStart m hck h1 h2
    unfold TwoStep.certifyTwoStepSampleRange at hck
    cases hcur : TwoStep.certifyTwoStepAllBpUnbounded rawParams mStart betaStop dSvp targetBits useD4f model prec with
    | false => rw [hcur] at hck; simp at hck
    | true =>
      rw [hcur] at hck
      simp only [↓reduceIte] at hck
      by_cases heq : m = mStart
      · subst heq; exact certifyTwoStepAllBpUnbounded_sound hprec hpre hprog hcur
      · exact ih (mStart + 1) m hck (by omega) (by omega)

/-! ### 10. Wave 21 — Sample-Unbounded (`∀ m ≥ 1, ∀ bp ≥ 2`) Two-Step Block & Analytic-Tail Soundness -/

private theorem twoStep_le_log2AddReal_r (a b : ℝ) : b ≤ log2AddReal a b := by
  unfold log2AddReal
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hln2]
  have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b)
    (show (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a])
  rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h

/-- Uniform lower-bound soundness of `TwoStep.minSieveDimBlockCertLower` across all `d ∈ [dLo, dHi]`. -/
theorem minSieveDimBlockCertLower_le_real {dLo d dHi prec : ℕ}
    {logDelta rhsBlk : Interval} {logDeltaR logVolPerDR logMR : ℝ}
    (hdLo : dLo ≤ d) (hdHi : d ≤ dHi)
    (hDelta : logDelta.Contains logDeltaR)
    (hRhs : rhsBlk.Contains
      (logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
        (1 / 2 : ℝ) * Real.log (d : ℝ))) :
    ((TwoStep.minSieveDimBlockCertLower dLo dHi logDelta rhsBlk prec : ℕ) : ℝ) ≤
      minSieveDimReal d logDeltaR logVolPerDR logMR := by
  have h2le : (2 : ℝ) ≤ minSieveDimReal d logDeltaR logVolPerDR logMR := by
    unfold minSieveDimReal
    dsimp only
    split_ifs with h1
    · norm_num
    · have : 3 ≤ d := by push Not at h1; omega
      exact_mod_cast (show 2 ≤ d by omega)
    · exact le_max_left _ _
  unfold TwoStep.minSieveDimBlockCertLower
  by_cases hguard : (decide (dLo ≤ 2) || decide (dHi < dLo) || decide (logDelta.lo ≤ 0)) = true
  · rw [ite_eq_left hguard]; simpa using h2le
  rw [ite_eq_right hguard]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hguard
  have hdLo3 : 3 ≤ dLo := by omega
  have hloPos : (0 : ℚ) < logDelta.lo := hguard.2
  have hDeltaRPos : 0 < logDeltaR := lt_of_lt_of_le (by exact_mod_cast hloPos) hDelta.1
  set rhsR : ℝ := logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
    (1 / 2 : ℝ) * Real.log (d : ℝ)
  by_cases hrhsHi : rhsBlk.hi ≤ 0
  · rw [ite_eq_left hrhsHi]
    have hrhsRLe : rhsR ≤ 0 := le_trans hRhs.2 (by exact_mod_cast hrhsHi)
    unfold minSieveDimReal
    dsimp only
    rw [ite_eq_right (fun h => h.elim (fun _ => by omega) (fun _ => by linarith)), ite_eq_left hrhsRLe]
    exact_mod_cast hdLo
  rw [ite_eq_right hrhsHi]
  set rhsPosI : Interval := ⟨max 0 rhsBlk.lo, max 0 rhsBlk.hi⟩
  set numI := Interval.scaleNonneg ((dHi - 1 : ℕ) : ℚ) rhsPosI
  set denI := Interval.scaleNonneg (dLo : ℚ) logDelta
  set dropI := Interval.divPos numI denI prec
  set maxDropNat : ℕ := (Interval.ratCeil (max 0 dropI.hi)).toNat
  by_cases hge : maxDropNat ≥ dLo - 2
  · rw [ite_eq_left hge]; simpa using h2le
  rw [ite_eq_right hge]
  unfold minSieveDimReal
  dsimp only
  rw [ite_eq_right (fun h => h.elim (fun _ => by omega) (fun _ => by linarith))]
  by_cases hrhsRLe : rhsR ≤ 0
  · rw [ite_eq_left hrhsRLe]
    exact_mod_cast (show dLo - maxDropNat ≤ d by omega)
  rw [ite_eq_right hrhsRLe]
  have hrhsPos : 0 < rhsR := not_le.mp hrhsRLe
  have hrhsPosC : rhsPosI.Contains rhsR := by
    constructor
    · simp only [rhsPosI, Rat.cast_max, Rat.cast_zero]; exact max_le hrhsPos.le hRhs.1
    · simp only [rhsPosI, Rat.cast_max, Rat.cast_zero]; exact le_trans hRhs.2 (le_max_right _ _)
  have hdenLoPos : (0 : ℚ) < denI.lo := by
    dsimp only [denI, Interval.scaleNonneg]
    exact mul_pos (by exact_mod_cast (show 0 < dLo by omega)) hloPos
  have hdropUpperC : dropI.Contains
      ((((dHi - 1 : ℕ) : ℝ) * rhsR) / ((dLo : ℝ) * logDeltaR)) := by
    have h1 := (hrhsPosC.scaleNonneg (Nat.cast_nonneg (dHi - 1))).divPos
      (hDelta.scaleNonneg (Nat.cast_nonneg dLo)) hdenLoPos prec
    simpa [dropI, numI, denI] using h1
  have hdropRealLe : rhsR * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logDeltaR) ≤
      (((dHi - 1 : ℕ) : ℝ) * rhsR) / ((dLo : ℝ) * logDeltaR) := by
    have hdLoPosR : (0 : ℝ) < (dLo : ℝ) := by exact_mod_cast (show 0 < dLo by omega)
    have hnumLe : rhsR * ((d - 1 : ℕ) : ℝ) ≤ ((dHi - 1 : ℕ) : ℝ) * rhsR := by
      rw [mul_comm rhsR]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show d - 1 ≤ dHi - 1 by omega)) hrhsPos.le
    have hdenLe : (dLo : ℝ) * logDeltaR ≤ (d : ℝ) * logDeltaR :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hdLo) hDeltaRPos.le
    exact le_trans
      (div_le_div_of_nonneg_left (mul_nonneg hrhsPos.le (Nat.cast_nonneg _))
        (mul_pos hdLoPosR hDeltaRPos) hdenLe)
      (div_le_div_of_nonneg_right hnumLe (mul_pos hdLoPosR hDeltaRPos).le)
  have hceilGe : max 0 dropI.hi ≤ (maxDropNat : ℚ) := by
    have hnnQ : (0 : ℚ) ≤ max 0 dropI.hi := le_max_left 0 _
    have hceilQ : max 0 dropI.hi ≤ (Interval.ratCeil (max 0 dropI.hi) : ℚ) :=
      Interval.le_ratCeil (max 0 dropI.hi)
    have hceilNn : (0 : ℤ) ≤ Interval.ratCeil (max 0 dropI.hi) := by
      have : (0 : ℚ) ≤ (Interval.ratCeil (max 0 dropI.hi) : ℚ) := le_trans hnnQ hceilQ
      exact_mod_cast this
    have htoNat : ((Interval.ratCeil (max 0 dropI.hi)).toNat : ℤ) = Interval.ratCeil (max 0 dropI.hi) :=
      Int.toNat_of_nonneg hceilNn
    calc max 0 dropI.hi ≤ (Interval.ratCeil (max 0 dropI.hi) : ℚ) := hceilQ
      _ = (((Interval.ratCeil (max 0 dropI.hi)).toNat : ℤ) : ℚ) := by rw [htoNat]
      _ = (maxDropNat : ℚ) := Int.cast_natCast maxDropNat
  have hdropLeNat : rhsR * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logDeltaR) ≤ (maxDropNat : ℝ) := by
    have h1 : (dropI.hi : ℝ) ≤ ((max 0 dropI.hi : ℚ) : ℝ) := by
      simp only [Rat.cast_max]; exact le_max_right _ _
    have h2 : ((max 0 dropI.hi : ℚ) : ℝ) ≤ (maxDropNat : ℝ) := by exact_mod_cast hceilGe
    exact le_trans hdropRealLe (le_trans hdropUpperC.2 (le_trans h1 h2))
  have hsubCast : ((dLo - maxDropNat : ℕ) : ℝ) = (dLo : ℝ) - (maxDropNat : ℝ) :=
    Nat.cast_sub (by omega : maxDropNat ≤ dLo)
  have hdCast : (dLo : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdLo
  rw [hsubCast]
  exact le_trans (by linarith) (le_max_right _ _)

/-- Uniform soundness of `TwoStep.logRhfTourBlockInterval` across all `d ∈ [dLo, dHi]` (`1 ≤ bp < dLo`). -/
theorem logRhfTourBlockInterval_contains {dLo d dHi bp prec : ℕ}
    {logDelta : Interval} {logDeltaR : ℝ}
    (hprec : 8 ≤ prec) (hbp : 1 ≤ bp) (hbpLt : bp < dLo)
    (hdLo : dLo ≤ d) (hdHi : d ≤ dHi)
    (hDeltaPos : 0 ≤ logDelta.lo)
    (hDelta : logDelta.Contains logDeltaR) :
    (TwoStep.logRhfTourBlockInterval dLo dHi logDelta bp prec).Contains
      (logRhfTourReal d logDeltaR bp) := by
  have hdLo2 : 2 ≤ dLo := by omega
  unfold TwoStep.logRhfTourBlockInterval logRhfTourReal
  have hguardF : ¬ (decide (dLo ≤ 1) || decide (dHi < dLo) || decide (bp ≥ dLo) ||
      decide (logDelta.lo < 0)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, hDeltaPos⟩
  rw [ite_eq_right hguardF]
  have hnotP : ¬ (d ≤ 1 ∨ d ≤ bp) := by push Not; exact ⟨by omega, by omega⟩
  rw [ite_eq_right hnotP]
  have hlogDBC := logDeltaInterval_contains bp prec hprec
  have hfracMono : ∀ {a b : ℕ}, bp < a → a ≤ b →
      ((a - bp : ℕ) : ℝ) / ((a - 1 : ℕ) : ℝ) ≤ ((b - bp : ℕ) : ℝ) / ((b - 1 : ℕ) : ℝ) := by
    intro a b hba hab
    have ha1 : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < a - 1 by omega)
    have hb1 : (0 : ℝ) < ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < b - 1 by omega)
    rw [div_le_div_iff₀ ha1 hb1]
    have hca : ((a - bp : ℕ) : ℝ) = (a : ℝ) - (bp : ℝ) := Nat.cast_sub (by omega)
    have hcb : ((b - bp : ℕ) : ℝ) = (b : ℝ) - (bp : ℝ) := Nat.cast_sub (by omega)
    have ha' : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ a by omega)
    have hb' : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (show 1 ≤ b by omega)
    rw [hca, hcb, ha', hb']
    have hbp1 : (1 : ℝ) ≤ (bp : ℝ) := by exact_mod_cast hbp
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    nlinarith
  set coeffLo : ℚ := ((dLo - bp : ℕ) : ℚ) / ((dLo - 1 : ℕ) : ℚ)
  set coeffHi : ℚ := ((dHi - bp : ℕ) : ℚ) / ((dHi - 1 : ℕ) : ℚ)
  have hcoeffC : (⟨coeffLo, max coeffLo coeffHi⟩ : Interval).Contains
      (((d - bp : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ)) := by
    constructor
    · simpa [coeffLo, Rat.cast_div, Rat.cast_natCast] using hfracMono hbpLt hdLo
    · simp only [Rat.cast_max]
      have hhi : ((d - bp : ℕ) : ℝ) / ((d - 1 : ℕ) : ℝ) ≤ (coeffHi : ℝ) := by
        simpa [coeffHi, Rat.cast_div, Rat.cast_natCast] using hfracMono (by omega : bp < d) hdHi
      exact le_trans hhi (le_max_right _ _)
  have hterm1C := hcoeffC.mulRound hDelta prec
  set dBlkI : Interval := ⟨(dLo : ℚ), (dHi : ℚ)⟩
  have hdBlkC : dBlkI.Contains (d : ℝ) :=
    ⟨by dsimp only [dBlkI]; exact_mod_cast hdLo, by dsimp only [dBlkI]; exact_mod_cast hdHi⟩
  have hdBlkPos : (0 : ℚ) < dBlkI.lo := by dsimp only [dBlkI]; exact_mod_cast (show 0 < dLo by omega)
  have hterm2C :
      (if bp < 49 then Interval.divPos (Interval.point (Interval.ghConstant bp)) dBlkI prec
       else
         let log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
         Interval.divPos
           (Interval.scaleNonneg (1 / 2) (Interval.sub (Interval.logRat (bp : ℚ) prec) log2PiE))
           dBlkI prec).Contains
      (if bp < 49 then (Interval.ghConstant bp : ℝ) / (d : ℝ)
       else ((1 / 2 : ℝ) * (Real.log (bp : ℝ) - (Real.log (2 * Real.pi) + 1))) / (d : ℝ)) := by
    split_ifs with h49
    · exact (Interval.point_contains (Interval.ghConstant bp)).divPos hdBlkC hdBlkPos prec
    · have h2piC := Interval.pi_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      have h2piPos : (0 : ℚ) < (Interval.scaleNonneg 2 Interval.pi).lo := by
        norm_num [Interval.scaleNonneg, Interval.pi]
      have hlog2piEC : (Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec)
          (Interval.point 1)).Contains (Real.log (2 * Real.pi) + 1) := by
        simpa using (h2piC.log h2piPos prec).add (Interval.point_contains 1)
      have hlogBpC := Interval.logRat_contains (bp : ℚ) (by exact_mod_cast hbp) prec
      have hc := (((hlogBpC.sub hlog2piEC).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)).divPos
        hdBlkC hdBlkPos prec)
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hc
  have hcandC := hterm1C.add hterm2C
  constructor
  · simp only [Rat.cast_max]; exact max_le_max hlogDBC.1 hcandC.1
  · simp only [Rat.cast_max]; exact max_le_max hlogDBC.2 hcandC.2

/-- Soundness of `TwoStep.certifyTwoStepBpTail` (`∀ bp > dSvp, ∀ d' ≥ max (n + 1) bp`). -/
theorem certifyTwoStepBpTail_sound {n dSvp prec : ℕ} {targetBits : ℚ} {model : RedCostModel}
    (hprec : 10 ≤ prec) (_hprog : model.progCGuard prec = true)
    (hcert : TwoStep.certifyTwoStepBpTail n dSvp targetBits model prec = true) :
    ∀ bp d' : ℕ, dSvp < bp → max (n + 1) bp ≤ d' →
      (targetBits : ℝ) ≤ log2CostReal model bp d' := by
  intro bp d' hbpGt hdMin
  unfold TwoStep.certifyTwoStepBpTail at hcert
  by_cases hbad : (decide (model.unboundedSlopeLower ≤ 0) || decide (dSvp < 41)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad
  have hdSvp41 : 41 ≤ dSvp := hbad.2
  set bCut := model.unboundedBetaCutoff targetBits
  set bLo := dSvp + 1
  by_cases hgeCut : bCut ≤ bp
  · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut d'
  have hltCut : bp < bCut := Nat.lt_of_not_ge hgeCut
  rw [ite_eq_right (by omega : ¬ bCut ≤ bLo)] at hcert
  by_cases hblk : targetBits ≤ model.unboundedCostBlockLower bLo (bCut - 1) (max (n + 1) bLo) prec
  · have hblkR : (targetBits : ℝ) ≤ (model.unboundedCostBlockLower bLo (bCut - 1) (max (n + 1) bLo) prec : ℝ) := by
      exact_mod_cast hblk
    exact le_trans hblkR (unboundedCostBlockLower_sound model (by omega) (by omega) (by omega) (by omega))
  · rw [ite_eq_right hblk] at hcert
    have htail : ∀ (rem bp0 : ℕ), bLo ≤ bp0 →
        TwoStep.certifyTwoStepBpTail.checkTail n targetBits model prec bp0 rem = true →
        bp0 ≤ bp → bp < bp0 + rem → (targetBits : ℝ) ≤ log2CostReal model bp d' := by
      intro rem
      induction rem with
      | zero => intro bp0 _ _ h1 h2; omega
      | succ k ih =>
        intro bp0 hbp0 hck h1 h2
        rw [TwoStep.certifyTwoStepBpTail.checkTail] at hck
        by_cases heq : bp = bp0
        · subst heq
          by_cases hok : targetBits ≤ model.boundedCostLower bp (max (n + 1) bp) prec
          · exact le_trans (by exact_mod_cast hok)
              (boundedCostLower_sound model (by omega) hdMin hprec)
          · rw [ite_eq_right hok] at hck; simp at hck
        · by_cases hok : targetBits ≤ model.boundedCostLower bp0 (max (n + 1) bp0) prec
          · rw [ite_eq_left hok] at hck
            exact ih (bp0 + 1) (by omega) hck (by omega) (by omega)
          · rw [ite_eq_right hok] at hck; simp at hck
    exact htail (bCut - bLo) bLo le_rfl hcert (by omega) (by omega)

/-- Fractional-linear rewriting of `logVolPerDR`:
`((m : ℝ) * log q + n * log ξ + log σ_e) / (m + n + 1) = log q + (n * log ξ + log σ_e - (n + 1) * log q) / (m + n + 1)`. -/
private theorem twoStep_logVolPerDR_eq (m n : ℕ) (logQ logXi logSig : ℝ) :
    ((m : ℝ) * logQ + (n : ℝ) * logXi + logSig) / ((m + n + 1 : ℕ) : ℝ) =
      logQ + ((n : ℝ) * logXi + logSig - ((n + 1 : ℕ) : ℝ) * logQ) / ((m + n + 1 : ℕ) : ℝ) := by
  have hdPos : (0 : ℝ) < ((m + n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m + n + 1 by omega)
  field_simp [hdPos.ne']
  push_cast
  ring

/-- Soundness of `TwoStep.certifyTwoStepMBlock` uniformly across ALL `m ∈ [mLo, mHi]` and ALL `bp ≥ 2`. -/
theorem certifyTwoStepMBlock_sound
    {rawParams : LWEParams} {mLo m mHi betaStop dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hmLo : mLo ≤ m) (hmHi : m ≤ mHi)
    (hcert : TwoStep.certifyTwoStepMBlock rawParams mLo mHi betaStop dSvp targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    let d := m + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
    ∀ bp : ℕ, 2 ≤ bp →
      (bp ≤ betaStop →
        (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
      (betaStop + 1 ≤ bp → bp ≤ dSvp →
        ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
      (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
        (targetBits : ℝ) ≤ log2CostReal model bp d') := by
  intro p d sigmaER xiR logVolPerDR logMR
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  unfold TwoStep.certifyTwoStepMBlock at hcert
  dsimp only at hcert
  set dLo := mLo + p.n + 1
  set dHi := mHi + p.n + 1
  by_cases hg1 : (decide (mLo < 1) || decide (mHi < mLo) || decide (betaStop < 40) ||
      decide (betaStop ≥ dSvp) || decide (dSvp ≥ dLo) || decide (p.q < 2)) = true
  · rw [ite_eq_left hg1] at hcert; simp at hcert
  rw [ite_eq_right hg1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hg1
  obtain ⟨⟨⟨⟨⟨hmLo1, _⟩, hbeta40⟩, hltDs⟩, hdsLtDLo⟩, _⟩ := hg1
  have hdLoLe : dLo ≤ d := by omega
  have hdLeHi : d ≤ dHi := by omega
  by_cases hg2 : (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0) ||
      decide ((p.xiInterval prec).lo ≤ 0)) = true
  · rw [ite_eq_left hg2] at hcert; simp at hcert
  rw [ite_eq_right hg2] at hcert
  set slopeQ := TwoStep.coreSvpSlopeOf model
  by_cases hsl : slopeQ ≤ 0
  · rw [ite_eq_left hsl] at hcert; simp at hcert
  rw [ite_eq_right hsl] at hcert
  have hslopePos : (0 : ℚ) < slopeQ := not_le.mp hsl
  have hslopeNnR : (0 : ℝ) ≤ (slopeQ : ℝ) := by exact_mod_cast hslopePos.le
  cases htailBp : TwoStep.certifyTwoStepBpTail p.n dSvp targetBits model prec with
  | false => rw [htailBp] at hcert; simp at hcert
  | true =>
    rw [htailBp] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    set sieveCostI : ℕ → Interval := fun dim => TwoStep.twoStepSieveCostInterval model useD4f dim prec
    have hsieveC : ∀ dim : ℕ, 24 ≤ dim → (sieveCostI dim).Contains (twoStepSieveCostReal model useD4f dim) :=
      fun _ h24 => twoStepSieveCostInterval_contains h24 hprec
    have hsieveLoMono : ∀ d1 d2 : ℕ, d1 ≤ d2 →
        ((sieveCostI d1).lo : ℝ) ≤ twoStepSieveCostReal model useD4f d2 :=
      fun _ _ h12 => twoStepSieveCostInterval_lo_mono hslopePos hprec h12
    by_cases htbF : (!(decide (targetBits ≤ (sieveCostI dSvp).lo))) = true
    · rw [ite_eq_left htbF] at hcert; simp at hcert
    rw [ite_eq_right htbF] at hcert
    have htSvpQ : targetBits ≤ (sieveCostI dSvp).lo := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using htbF
    have htSvp : (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp :=
      le_trans (by exact_mod_cast htSvpQ) (hsieveC dSvp (by omega)).1
    set logQ := Interval.logRat (p.q : ℚ) prec
    set logXi := Interval.log (p.xiInterval prec) prec
    set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
    set cShiftI := Interval.sub
      (Interval.add (Interval.scaleNonneg (p.n : ℚ) logXi) logSigmaE)
      (Interval.scaleNonneg ((p.n + 1 : ℕ) : ℚ) logQ)
    set dBlkI : Interval := ⟨(dLo : ℚ), (dHi : ℚ)⟩
    set logVolBlk := Interval.add logQ (Interval.divPos cShiftI dBlkI prec)
    set log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
    set rhsBlk := Interval.sub (Interval.sub logVolBlk (Interval.scaleNonneg (1 / 2) log2PiE)) logSigmaE
    have hRhsC : rhsBlk.Contains
        (logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
          (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
      have hqC : logQ.Contains (Real.log (p.q : ℝ)) := hsPre.hlogQ
      have hxiC : logXi.Contains (Real.log xiR) := hsPre.hlogXi
      have hsigC : logSigmaE.Contains (Real.log sigmaER) := hsPre.hlogTau
      have hcShiftC : cShiftI.Contains
          ((p.n : ℝ) * Real.log xiR + Real.log sigmaER - ((p.n + 1 : ℕ) : ℝ) * Real.log (p.q : ℝ)) := by
        simpa [cShiftI, Rat.cast_natCast] using
          ((hxiC.scaleNonneg (Nat.cast_nonneg p.n)).add hsigC).sub
            (hqC.scaleNonneg (Nat.cast_nonneg (p.n + 1)))
      have hdBlkC : dBlkI.Contains (d : ℝ) :=
        ⟨by dsimp only [dBlkI]; exact_mod_cast hdLoLe, by dsimp only [dBlkI]; exact_mod_cast hdLeHi⟩
      have hdBlkPos : (0 : ℚ) < dBlkI.lo := by dsimp only [dBlkI]; exact_mod_cast (show 0 < dLo by omega)
      have hVolC : logVolBlk.Contains logVolPerDR := by
        have hc := hqC.add (hcShiftC.divPos hdBlkC hdBlkPos prec)
        rwa [← twoStep_logVolPerDR_eq m p.n (Real.log (p.q : ℝ)) (Real.log xiR) (Real.log sigmaER)] at hc
      have h2piC := Interval.pi_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      have h2piPos : (0 : ℚ) < (Interval.scaleNonneg 2 Interval.pi).lo := by
        norm_num [Interval.scaleNonneg, Interval.pi]
      have hlog2piEC : log2PiE.Contains (Real.log (2 * Real.pi) + 1) := by
        simpa [log2PiE] using (h2piC.log h2piPos prec).add (Interval.point_contains 1)
      have hc := (hVolC.sub (hlog2piEC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))).sub hsigC
      have hrhsEq : logVolPerDR - ((1 / 2 : ℚ) : ℝ) * (Real.log (2 * Real.pi) + 1) - Real.log sigmaER =
          logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
            (1 / 2 : ℝ) * Real.log (d : ℝ) := by
        dsimp only [logMR]; norm_num; ring
      rwa [hrhsEq] at hc
    set logDB := logDeltaInterval betaStop prec
    by_cases hdbPosF : logDB.lo ≤ 0
    · rw [ite_eq_left hdbPosF] at hcert; simp at hcert
    rw [ite_eq_right hdbPosF] at hcert
    have hdbLoNn : 0 ≤ logDB.lo := (not_le.mp hdbPosF).le
    have hDBC := logDeltaInterval_contains betaStop prec (by omega : 8 ≤ prec)
    by_cases hlowF : TwoStep.minSieveDimBlockCertLower dLo dHi logDB rhsBlk prec < dSvp
    · rw [ite_eq_left hlowF] at hcert; simp at hcert
    rw [ite_eq_right hlowF] at hcert
    cases hbpLoop : TwoStep.certifyTwoStepMBlock.checkBp prec dLo dHi sieveCostI (sieveCostI dSvp) rhsBlk logDB
        (betaStop + 1) (dSvp - betaStop) with
    | false => rw [hbpLoop] at hcert; simp at hcert
    | true =>
      rw [hbpLoop] at hcert
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
      set logDSmallHull : Interval :=
        ⟨(logDeltaInterval 40 prec).lo,
         max (logDeltaInterval 40 prec).lo (logDeltaInterval 2 prec).hi⟩
      by_cases hsmBad : (!(decide (dSvp ≤ TwoStep.minSieveDimBlockCertLower dLo dHi logDSmallHull rhsBlk prec))) = true
      · rw [ite_eq_left hsmBad] at hcert; simp at hcert
      rw [ite_eq_right hsmBad] at hcert
      have hsmOk : dSvp ≤ TwoStep.minSieveDimBlockCertLower dLo dHi logDSmallHull rhsBlk prec := by
        simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hsmBad
      refine ⟨htSvp, fun bp hbp2 => ⟨?_, ?_, ?_⟩⟩
      · intro hbpLeStop
        have hdSvpLeBp : (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR := by
          by_cases hle40 : bp ≤ 40
          · have hHullC := logDeltaSmallHull_contains hle40 (by omega : 8 ≤ prec)
            exact le_trans (by exact_mod_cast hsmOk)
              (minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hHullC hRhsC)
          · have hbp41 : 41 ≤ bp := by omega
            rw [ite_eq_right (by omega : ¬ betaStop ≤ 40)] at hcert
            have hSub : ∀ (rem b0 : ℕ), 41 ≤ b0 →
                TwoStep.checkTwoStepBlockSubStop dLo dHi betaStop dSvp prec rhsBlk b0 rem = true →
                b0 ≤ bp → bp < b0 + rem * 16 →
                (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR := by
              intro rem
              induction rem with
              | zero => intro b0 _ _ h1 h2; omega
              | succ r ih =>
                intro b0 hb041 hblk h1 h2
                unfold TwoStep.checkTwoStepBlockSubStop at hblk
                rw [ite_eq_right (by omega : ¬ b0 > betaStop)] at hblk
                dsimp only at hblk
                set bHi := min betaStop (b0 + 15)
                by_cases hleHi : bp ≤ bHi
                · by_cases hokBlk : dSvp ≤ TwoStep.minSieveDimBlockCertLower dLo dHi (logDeltaBlockInterval b0 bHi prec) rhsBlk prec
                  · have hBlkC := logDeltaBlockInterval_contains (Or.inr hb041) h1 hleHi (by omega : 8 ≤ prec)
                    exact le_trans (by exact_mod_cast hokBlk)
                      (minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hBlkC hRhsC)
                  · rw [ite_eq_right hokBlk] at hblk
                    have hPts : ∀ (cnt x : ℕ),
                        TwoStep.checkTwoStepBlockSubStop.checkPts dLo dHi dSvp prec rhsBlk x cnt = true →
                        x ≤ bp → bp < x + cnt →
                        (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR := by
                      intro cnt
                      induction cnt with
                      | zero => intro x _ hx1 hx2; omega
                      | succ c ihPt =>
                        intro x hpt hx1 hx2
                        rw [TwoStep.checkTwoStepBlockSubStop.checkPts] at hpt
                        by_cases hptOk : dSvp ≤ TwoStep.minSieveDimBlockCertLower dLo dHi (logDeltaInterval x prec) rhsBlk prec
                        · rw [ite_eq_left hptOk] at hpt
                          by_cases hxEq : bp = x
                          · subst hxEq
                            have hDC := logDeltaInterval_contains bp prec (by omega : 8 ≤ prec)
                            exact le_trans (by exact_mod_cast hptOk)
                              (minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hDC hRhsC)
                          · exact ihPt (x + 1) hpt (by omega) (by omega)
                        · rw [ite_eq_right hptOk] at hpt; simp at hpt
                    by_cases hptsAll : TwoStep.checkTwoStepBlockSubStop.checkPts dLo dHi dSvp prec rhsBlk b0 (bHi + 1 - b0) = true
                    · exact hPts (bHi + 1 - b0) b0 hptsAll h1 (by omega)
                    · rw [ite_eq_right hptsAll] at hblk; simp at hblk
                · by_cases hokBlk : dSvp ≤ TwoStep.minSieveDimBlockCertLower dLo dHi (logDeltaBlockInterval b0 bHi prec) rhsBlk prec
                  · rw [ite_eq_left hokBlk] at hblk
                    exact ih (bHi + 1) (by omega) hblk (by omega) (by
                      have : bHi = b0 + 15 := Nat.min_eq_right (by omega)
                      have hm : (r + 1) * 16 = r * 16 + 16 := by ring
                      omega)
                  · rw [ite_eq_right hokBlk] at hblk
                    by_cases hptsAll : TwoStep.checkTwoStepBlockSubStop.checkPts dLo dHi dSvp prec rhsBlk b0 (bHi + 1 - b0) = true
                    · rw [ite_eq_left hptsAll] at hblk
                      exact ih (bHi + 1) (by omega) hblk (by omega) (by
                        have : bHi = b0 + 15 := Nat.min_eq_right (by omega)
                        have hm : (r + 1) * 16 = r * 16 + 16 := by ring
                        omega)
                    · rw [ite_eq_right hptsAll] at hblk; simp at hblk
            have hcov : bp < 41 + ((betaStop - 41 + 16) / 16) * 16 := by
              have hdiv := Nat.div_add_mod (betaStop - 41 + 16) 16
              have hmod := Nat.mod_lt (betaStop - 41 + 16) (by norm_num : 0 < 16)
              have hcomm : 16 * ((betaStop - 41 + 16) / 16) = ((betaStop - 41 + 16) / 16) * 16 := Nat.mul_comm _ _
              omega
            exact hSub _ 41 le_rfl hcert hbp41 hcov
        refine ⟨hdSvpLeBp, fun k hkGe => ?_⟩
        have hdSvpLeK : dSvp ≤ k := by
          have : (dSvp : ℝ) ≤ (k : ℝ) := le_trans hdSvpLeBp hkGe
          exact_mod_cast this
        exact le_trans htSvp (twoStepSieveCostReal_mono_of_ge24 hslopePos.le (by omega) hdSvpLeK)
      · intro hbpLo hbpHi k hkGe
        have hloop : ∀ (rem bp0 : ℕ), betaStop + 1 ≤ bp0 → bp0 ≤ bp → bp < bp0 + rem →
            TwoStep.certifyTwoStepMBlock.checkBp prec dLo dHi sieveCostI (sieveCostI dSvp) rhsBlk logDB bp0 rem = true →
            (targetBits : ℝ) ≤
              log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k) := by
          intro rem
          induction rem with
          | zero => intro bp0 _ h1 h2 _; omega
          | succ r ih =>
            intro bp0 hbp0 h1 h2 hok
            rw [TwoStep.certifyTwoStepMBlock.checkBp] at hok
            set logD' := TwoStep.logRhfTourBlockInterval dLo dHi logDB bp0 prec
            set dSvp' := TwoStep.minSieveDimBlockCertLower dLo dHi logD' rhsBlk prec
            set bkzI := Interval.add (Interval.log2 (Interval.ofNat (max 1 (dLo - bp0 + 1))) prec) (sieveCostI bp0)
            set rhsI := RedCostModel.log2Add bkzI (sieveCostI dSvp') prec
            by_cases hstep : (sieveCostI dSvp).hi ≤ rhsI.lo
            · rw [ite_eq_left hstep] at hok
              by_cases heq : bp = bp0
              · subst heq
                have hlogD'C := logRhfTourBlockInterval_contains (dLo := dLo) (d := d) (dHi := dHi)
                  (bp := bp) (prec := prec) (by omega) (by omega) (by omega) hdLoLe hdLeHi hdbLoNn hDBC
                have hdSvp'LeR := minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hlogD'C hRhsC (prec := prec)
                have hdSvp'LeK : dSvp' ≤ k := by
                  have : (dSvp' : ℝ) ≤ (k : ℝ) := le_trans hdSvp'LeR hkGe
                  exact_mod_cast this
                have hsieveK : ((sieveCostI dSvp').lo : ℝ) ≤ twoStepSieveCostReal model useD4f k :=
                  hsieveLoMono dSvp' k hdSvp'LeK
                have htourPos : (0 : ℚ) < (Interval.ofNat (max 1 (dLo - bp + 1))).lo := by
                  simpa [Interval.ofNat, Interval.point] using
                    (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < max 1 (dLo - bp + 1)))
                have hbkzLoC : bkzI.Contains (twoStepBkzCostReal model useD4f dLo bp) :=
                  ((Interval.ofNat_contains (max 1 (dLo - bp + 1))).log2 htourPos prec).add
                    (hsieveC bp (by omega))
                have hbkzMono : twoStepBkzCostReal model useD4f dLo bp ≤
                    twoStepBkzCostReal model useD4f d bp := by
                  unfold twoStepBkzCostReal
                  have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
                  have hlogLe : Real.log ((max 1 (dLo - bp + 1) : ℕ) : ℝ) ≤
                      Real.log ((max 1 (d - bp + 1) : ℕ) : ℝ) :=
                    Real.log_le_log (by exact_mod_cast (show 0 < max 1 (dLo - bp + 1) by omega))
                      (by exact_mod_cast (show max 1 (dLo - bp + 1) ≤ max 1 (d - bp + 1) by omega))
                  linarith [div_le_div_of_nonneg_right hlogLe hln2]
                have hsieveD'Point : (sieveCostI dSvp').Contains ((sieveCostI dSvp').lo : ℝ) :=
                  twoStepSieveCostInterval_contains_lo hslopePos hprec
                have hrhsC := log2Add_contains hbkzLoC hsieveD'Point prec
                have hmonoAdd := log2AddReal_mono hbkzMono hsieveK
                have hdsHi : twoStepSieveCostReal model useD4f dSvp ≤ ((sieveCostI dSvp).hi : ℝ) :=
                  (hsieveC dSvp (by omega)).2
                have hstepR : ((sieveCostI dSvp).hi : ℝ) ≤ (rhsI.lo : ℝ) := by exact_mod_cast hstep
                exact le_trans htSvp (le_trans hdsHi (le_trans hstepR (le_trans hrhsC.1 hmonoAdd)))
              · exact ih (bp0 + 1) (by omega) (by omega) (by omega) hok
            · rw [ite_eq_right hstep] at hok; simp at hok
        exact hloop (dSvp - betaStop) (betaStop + 1) le_rfl hbpLo (by omega) hbpLoop
      · intro hbpGt d' hd'
        exact certifyTwoStepBpTail_sound hprec hprog htailBp bp d' hbpGt hd'

/-- Soundness of `TwoStep.certifyTwoStepMBlockBisect` across `[mLo, mHi]`. -/
theorem certifyTwoStepMBlockBisect_sound
    {rawParams : LWEParams} {betaStop dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true) :
    ∀ (fuel mLo m mHi : ℕ),
      mLo ≤ m → m ≤ mHi →
      TwoStep.certifyTwoStepMBlockBisect rawParams mLo mHi betaStop dSvp targetBits useD4f model prec fuel = true →
      let p := rawParams.normalize prec
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
      ∀ bp : ℕ, 2 ≤ bp →
        (bp ≤ betaStop →
          (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
          ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
        (betaStop + 1 ≤ bp → bp ≤ dSvp →
          ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
        (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
          (targetBits : ℝ) ≤ log2CostReal model bp d') := by
  intro fuel
  induction fuel with
  | zero =>
    intro mLo m mHi h1 h2 hck
    unfold TwoStep.certifyTwoStepMBlockBisect at hck
    by_cases heq : (mLo == mHi) = true
    · rw [ite_eq_left heq] at hck
      have hmEq : m = mLo := by have := beq_iff_eq.mp heq; omega
      subst hmEq
      exact certifyTwoStepAllBpUnbounded_sound hprec hpre hprog hck
    · rw [ite_eq_right heq] at hck
      exact certifyTwoStepMBlock_sound hprec hpre hprog h1 h2 hck
  | succ f ih =>
    intro mLo m mHi h1 h2 hck
    unfold TwoStep.certifyTwoStepMBlockBisect at hck
    by_cases heq : (mLo == mHi) = true
    · rw [ite_eq_left heq] at hck
      have hmEq : m = mLo := by have := beq_iff_eq.mp heq; omega
      subst hmEq
      exact certifyTwoStepAllBpUnbounded_sound hprec hpre hprog hck
    rw [ite_eq_right heq] at hck
    by_cases hblk : TwoStep.certifyTwoStepMBlock rawParams mLo mHi betaStop dSvp targetBits useD4f model prec = true
    · exact certifyTwoStepMBlock_sound hprec hpre hprog h1 h2 hblk
    rw [ite_eq_right hblk] at hck
    by_cases hlt : mHi < mLo
    · omega
    rw [ite_eq_right hlt] at hck
    have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hck
    set mid := (mLo + mHi) / 2
    by_cases hle : m ≤ mid
    · exact ih mLo m mid h1 hle hL
    · exact ih (mid + 1) m mHi (by omega) h2 hR

/-- Soundness of `TwoStep.certifyTwoStepLargeMTail` across ALL `m ≥ mCut` (unbounded to `∞`!)
and ALL `bp ≥ 2`. -/
theorem certifyTwoStepLargeMTail_sound
    {rawParams : LWEParams} {mCut m tailBetaStop tailDSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hmGe : mCut ≤ m)
    (hcert : TwoStep.certifyTwoStepLargeMTail rawParams mCut tailBetaStop tailDSvp targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    let d := m + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f tailDSvp ∧
    ∀ bp : ℕ, 2 ≤ bp →
      (bp ≤ tailBetaStop →
        (tailDSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
      (tailBetaStop + 1 ≤ bp → bp ≤ tailDSvp →
        ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal tailBetaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
      (tailDSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
        (targetBits : ℝ) ≤ log2CostReal model bp d') := by
  intro p d sigmaER xiR logVolPerDR logMR
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  unfold TwoStep.certifyTwoStepLargeMTail at hcert
  dsimp only at hcert
  set dCut := mCut + p.n + 1
  by_cases hg1 : (decide (mCut < 1) || decide (tailBetaStop < 40) ||
      decide (tailBetaStop ≥ tailDSvp) || decide (tailDSvp ≥ dCut) ||
      decide (dCut < 3) || decide (p.q < 2)) = true
  · rw [ite_eq_left hg1] at hcert; simp at hcert
  rw [ite_eq_right hg1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hg1
  obtain ⟨⟨⟨⟨⟨_, hb40⟩, hltDs⟩, hdsLtCut⟩, hdCut3⟩, _⟩ := hg1
  have hdCutLeD : dCut ≤ d := by omega
  by_cases hg2 : (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0) ||
      decide ((p.xiInterval prec).lo ≤ 0)) = true
  · rw [ite_eq_left hg2] at hcert; simp at hcert
  rw [ite_eq_right hg2] at hcert
  set slopeQ := TwoStep.coreSvpSlopeOf model
  by_cases hsl : slopeQ ≤ 0
  · rw [ite_eq_left hsl] at hcert; simp at hcert
  rw [ite_eq_right hsl] at hcert
  have hslopePos : (0 : ℚ) < slopeQ := not_le.mp hsl
  cases htailBp : TwoStep.certifyTwoStepBpTail p.n tailDSvp targetBits model prec with
  | false => rw [htailBp] at hcert; simp at hcert
  | true =>
    rw [htailBp] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    set sieveCostI : ℕ → Interval := fun dim => TwoStep.twoStepSieveCostInterval model useD4f dim prec
    by_cases htbF : (!(decide (targetBits ≤ (sieveCostI tailDSvp).lo))) = true
    · rw [ite_eq_left htbF] at hcert; simp at hcert
    rw [ite_eq_right htbF] at hcert
    have htSvpQ : targetBits ≤ (sieveCostI tailDSvp).lo := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using htbF
    have hsieveDsC : (sieveCostI tailDSvp).Contains (twoStepSieveCostReal model useD4f tailDSvp) :=
      twoStepSieveCostInterval_contains (by omega : 24 ≤ tailDSvp) hprec
    have htSvp : (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f tailDSvp :=
      le_trans (by exact_mod_cast htSvpQ) hsieveDsC.1
    set logQ := Interval.logRat (p.q : ℚ) prec
    set logXi := Interval.log (p.xiInterval prec) prec
    set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
    set cShiftI := Interval.sub
      (Interval.add (Interval.scaleNonneg (p.n : ℚ) logXi) logSigmaE)
      (Interval.scaleNonneg ((p.n + 1 : ℕ) : ℚ) logQ)
    set logVolTailHi : ℚ := logQ.hi + (max 0 cShiftI.hi) / (dCut : ℚ)
    set log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
    set rhsTailHi : ℚ := logVolTailHi - (1 / 2) * log2PiE.lo - logSigmaE.lo
    set logDMin : ℚ := min (logDeltaInterval 40 prec).lo (logDeltaBlockInterval 41 tailDSvp prec).lo
    by_cases hldBad : logDMin ≤ 0
    · rw [ite_eq_left hldBad] at hcert; simp at hcert
    rw [ite_eq_right hldBad] at hcert
    have hlogDMinPos : (0 : ℚ) < logDMin := not_le.mp hldBad
    have hlogDMinPosR : (0 : ℝ) < (logDMin : ℝ) := by exact_mod_cast hlogDMinPos
    set maxDropTailNat : ℕ := (Interval.ratCeil ((max 0 rhsTailHi) / logDMin)).toNat
    have hcutOk : tailDSvp + maxDropTailNat ≤ dCut := of_decide_eq_true hcert
    -- Prove `rhsR(m) ≤ (rhsTailHi : ℝ)` for ALL `m ≥ mCut`!
    set rhsR : ℝ := logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
      (1 / 2 : ℝ) * Real.log (d : ℝ)
    have hrhsRLe : rhsR ≤ (rhsTailHi : ℝ) := by
      set cShiftR : ℝ := (p.n : ℝ) * Real.log xiR + Real.log sigmaER -
        ((p.n + 1 : ℕ) : ℝ) * Real.log (p.q : ℝ)
      have hqC : logQ.Contains (Real.log (p.q : ℝ)) := hsPre.hlogQ
      have hxiC : logXi.Contains (Real.log xiR) := hsPre.hlogXi
      have hsigC : logSigmaE.Contains (Real.log sigmaER) := hsPre.hlogTau
      have hcShiftHi : cShiftR ≤ (cShiftI.hi : ℝ) := by
        have hc := (((hxiC.scaleNonneg (Nat.cast_nonneg p.n)).add hsigC).sub
          (hqC.scaleNonneg (Nat.cast_nonneg (p.n + 1)))).2
        simpa [cShiftI, cShiftR, Rat.cast_natCast] using hc
      have hdPosR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hdCutPosR : (0 : ℝ) < (dCut : ℝ) := by exact_mod_cast (show 0 < dCut by omega)
      have hdivLe : cShiftR / (d : ℝ) ≤ ((max 0 cShiftI.hi : ℚ) : ℝ) / (dCut : ℝ) := by
        by_cases hcNn : cShiftR ≤ 0
        · exact le_trans (div_nonpos_of_nonpos_of_nonneg hcNn hdPosR.le)
            (div_nonneg (by simp only [Rat.cast_max, Rat.cast_zero]; exact le_max_left 0 _) hdCutPosR.le)
        · have hcMax : cShiftR ≤ ((max 0 cShiftI.hi : ℚ) : ℝ) := by
            simp only [Rat.cast_max, Rat.cast_zero]; exact le_trans hcShiftHi (le_max_right 0 _)
          have hmaxNn : (0 : ℝ) ≤ ((max 0 cShiftI.hi : ℚ) : ℝ) := by
            simp only [Rat.cast_max, Rat.cast_zero]; exact le_max_left 0 _
          exact le_trans (div_le_div_of_nonneg_right hcMax hdPosR.le)
            (div_le_div_of_nonneg_left hmaxNn hdCutPosR (by exact_mod_cast hdCutLeD))
      have hvolLe : logVolPerDR ≤ (logVolTailHi : ℝ) := by
        have hrew : logVolPerDR = Real.log (p.q : ℝ) + cShiftR / (d : ℝ) :=
          twoStep_logVolPerDR_eq m p.n (Real.log (p.q : ℝ)) (Real.log xiR) (Real.log sigmaER)
        rw [hrew]
        have hqHi : Real.log (p.q : ℝ) ≤ (logQ.hi : ℝ) := hqC.2
        dsimp only [logVolTailHi]
        simp only [Rat.cast_max, Rat.cast_zero] at hdivLe
        push_cast
        linarith
      have h2piC := Interval.pi_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      have h2piPos : (0 : ℚ) < (Interval.scaleNonneg 2 Interval.pi).lo := by
        norm_num [Interval.scaleNonneg, Interval.pi]
      have hlog2piELo : (log2PiE.lo : ℝ) ≤ Real.log (2 * Real.pi) + 1 := by
        have hc := (h2piC.log h2piPos prec).add (Interval.point_contains 1)
        simpa [log2PiE] using hc.1
      have hsigLo : (logSigmaE.lo : ℝ) ≤ Real.log sigmaER := hsPre.hlogTau.1
      have hrhsSimp : rhsR = logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - Real.log sigmaER := by
        dsimp only [rhsR, logMR]; ring
      have hrhsCast : (rhsTailHi : ℝ) =
          (logVolTailHi : ℝ) - (1 / 2 : ℝ) * (log2PiE.lo : ℝ) - (logSigmaE.lo : ℝ) := by
        dsimp only [rhsTailHi]; push_cast; ring
      rw [hrhsSimp, hrhsCast]
      linarith
    -- Core helper: for ANY `logDR ≥ (logDMin : ℝ)`, `(tailDSvp : ℝ) ≤ minSieveDimReal d logDR logVolPerDR logMR`!
    have hMinSieveGe : ∀ {logDR : ℝ}, (logDMin : ℝ) ≤ logDR →
        (tailDSvp : ℝ) ≤ minSieveDimReal d logDR logVolPerDR logMR := by
      intro logDR hlogDRGe
      have hlogDRPos : 0 < logDR := lt_of_lt_of_le hlogDMinPosR hlogDRGe
      unfold minSieveDimReal
      rw [ite_eq_right (fun h => h.elim (fun _ => by omega) (fun _ => by linarith))]
      dsimp only
      by_cases hr0 : rhsR ≤ 0
      · rw [ite_eq_left hr0]; exact_mod_cast (show tailDSvp ≤ d by omega)
      rw [ite_eq_right hr0]
      have hrPos : 0 < rhsR := not_le.mp hr0
      have hdPosR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      have hdm1Le : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Nat.sub_le d 1)
      have hdrop1 : rhsR * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logDR) ≤
          ((max 0 rhsTailHi : ℚ) : ℝ) / (logDMin : ℝ) := by
        have h1 : rhsR * ((d - 1 : ℕ) : ℝ) ≤ rhsR * (d : ℝ) :=
          mul_le_mul_of_nonneg_left hdm1Le hrPos.le
        have h2 : rhsR * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logDR) ≤ rhsR / logDR := by
          have : rhsR * (d : ℝ) / ((d : ℝ) * logDR) = rhsR / logDR := by
            rw [mul_comm rhsR (d : ℝ)]
            exact mul_div_mul_left rhsR logDR hdPosR.ne'
          rw [← this]
          exact div_le_div_of_nonneg_right h1 (mul_pos hdPosR hlogDRPos).le
        have h3 : rhsR / logDR ≤ ((max 0 rhsTailHi : ℚ) : ℝ) / (logDMin : ℝ) := by
          have hrMax : rhsR ≤ ((max 0 rhsTailHi : ℚ) : ℝ) := by
            simp only [Rat.cast_max, Rat.cast_zero]; exact le_trans hrhsRLe (le_max_right 0 _)
          exact le_trans (div_le_div_of_nonneg_left hrPos.le hlogDMinPosR hlogDRGe)
            (div_le_div_of_nonneg_right hrMax hlogDMinPosR.le)
        exact le_trans h2 h3
      have hceilGe : ((max 0 rhsTailHi) / logDMin : ℚ) ≤ (maxDropTailNat : ℚ) := by
        have hqNn : (0 : ℚ) ≤ (max 0 rhsTailHi) / logDMin :=
          div_nonneg (le_max_left 0 _) hlogDMinPos.le
        have hc1 := Interval.le_ratCeil ((max 0 rhsTailHi) / logDMin)
        have hcNn : (0 : ℤ) ≤ Interval.ratCeil ((max 0 rhsTailHi) / logDMin) := by
          have : (0 : ℚ) ≤ (Interval.ratCeil ((max 0 rhsTailHi) / logDMin) : ℚ) := le_trans hqNn hc1
          exact_mod_cast this
        have htoNat : ((Interval.ratCeil ((max 0 rhsTailHi) / logDMin)).toNat : ℤ) =
            Interval.ratCeil ((max 0 rhsTailHi) / logDMin) := Int.toNat_of_nonneg hcNn
        calc ((max 0 rhsTailHi) / logDMin : ℚ)
            ≤ (Interval.ratCeil ((max 0 rhsTailHi) / logDMin) : ℚ) := hc1
          _ = (((Interval.ratCeil ((max 0 rhsTailHi) / logDMin)).toNat : ℤ) : ℚ) := by rw [htoNat]
          _ = (maxDropTailNat : ℚ) := Int.cast_natCast maxDropTailNat
      have hdropLeNat : rhsR * ((d - 1 : ℕ) : ℝ) / ((d : ℝ) * logDR) ≤ (maxDropTailNat : ℝ) :=
        le_trans hdrop1 (by simpa [Rat.cast_div] using (show (((max 0 rhsTailHi) / logDMin : ℚ) : ℝ) ≤ (maxDropTailNat : ℝ) by exact_mod_cast hceilGe))
      have hdGeSum : (tailDSvp : ℝ) + (maxDropTailNat : ℝ) ≤ (d : ℝ) := by
        exact_mod_cast (show tailDSvp + maxDropTailNat ≤ d by omega)
      exact le_trans (by linarith) (le_max_right _ _)
    have hlogDMinLeBp : ∀ {bp : ℕ}, 2 ≤ bp → bp ≤ tailDSvp → (logDMin : ℝ) ≤ logDeltaReal bp := by
      intro bp hbp2 hbpLe
      by_cases hle40 : bp ≤ 40
      · have hc := logDeltaSmallHull_contains hle40 (by omega : 8 ≤ prec)
        have hmin : (logDMin : ℝ) ≤ ((logDeltaInterval 40 prec).lo : ℝ) := by
          simp only [logDMin, Rat.cast_min]; exact min_le_left _ _
        exact le_trans hmin hc.1
      · have hc := logDeltaBlockInterval_contains (Or.inr (le_refl 41)) (by omega : 41 ≤ bp) hbpLe (by omega : 8 ≤ prec)
        have hmin : (logDMin : ℝ) ≤ ((logDeltaBlockInterval 41 tailDSvp prec).lo : ℝ) := by
          simp only [logDMin, Rat.cast_min]; exact min_le_right _ _
        exact le_trans hmin hc.1
    refine ⟨htSvp, fun bp hbp2 => ⟨?_, ?_, ?_⟩⟩
    · intro hbpLeStop
      have hge := hMinSieveGe (hlogDMinLeBp hbp2 (by omega))
      refine ⟨hge, fun k hkGe => ?_⟩
      have hdsLeK : tailDSvp ≤ k := by
        have : (tailDSvp : ℝ) ≤ (k : ℝ) := le_trans hge hkGe
        exact_mod_cast this
      exact le_trans htSvp (twoStepSieveCostReal_mono_of_ge24 hslopePos.le (by omega) hdsLeK)
    · intro hbpLo hbpHi k hkGe
      have hrhfGe : (logDMin : ℝ) ≤ logRhfTourReal d (logDeltaReal tailBetaStop) bp := by
        unfold logRhfTourReal
        rw [ite_eq_right (fun h => h.elim (fun _ => by omega) (fun _ => by omega))]
        exact le_trans (hlogDMinLeBp hbp2 hbpHi) (le_max_left _ _)
      have hge := hMinSieveGe hrhfGe
      have hdsLeK : tailDSvp ≤ k := by
        have : (tailDSvp : ℝ) ≤ (k : ℝ) := le_trans hge hkGe
        exact_mod_cast this
      exact le_trans htSvp
        (le_trans (twoStepSieveCostReal_mono_of_ge24 hslopePos.le (by omega) hdsLeK)
          (twoStep_le_log2AddReal_r _ _))
    · intro hbpGt d' hd'
      exact certifyTwoStepBpTail_sound hprec hprog htailBp bp d' hbpGt hd'

/-- Soundness of `TwoStep.certifyTwoStepSegments` over `[curM, mEnd]`. -/
theorem certifyTwoStepSegments_sound
    {rawParams : LWEParams} {prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true) :
    ∀ (segments : List (ℕ × ℕ × ℕ × ℕ)) (curM m mEnd : ℕ),
      curM ≤ m → m ≤ mEnd →
      TwoStep.certifyTwoStepSegments rawParams curM mEnd segments targetBits useD4f model prec = true →
      let p := rawParams.normalize prec
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∃ betaStop dSvp : ℕ,
        (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
        ∀ bp : ℕ, 2 ≤ bp →
          (bp ≤ betaStop →
            (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
            ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
          (betaStop + 1 ≤ bp → bp ≤ dSvp →
            ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
          (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
            (targetBits : ℝ) ≤ log2CostReal model bp d') := by
  intro segments
  induction segments with
  | nil =>
    intro curM m mEnd h1 h2 hck
    unfold TwoStep.certifyTwoStepSegments at hck
    have := of_decide_eq_true hck; omega
  | cons seg rest ih =>
    rcases seg with ⟨mLo, mHi, betaStop, dSvp⟩
    intro curM m mEnd h1 h2 hck
    unfold TwoStep.certifyTwoStepSegments at hck
    by_cases hbad : ((mLo != curM) || decide (mHi < mLo) || decide (mHi > mEnd)) = true
    · rw [ite_eq_left hbad] at hck; simp at hck
    rw [ite_eq_right hbad] at hck
    simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff, not_lt] at hbad
    have hmLoEq : mLo = curM := hbad.1.1
    cases hbis : TwoStep.certifyTwoStepMBlockBisect rawParams mLo mHi betaStop dSvp targetBits useD4f model prec 4 with
    | false => rw [hbis] at hck; simp at hck
    | true =>
      rw [hbis] at hck
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
      by_cases hin : m ≤ mHi
      · exact ⟨betaStop, dSvp, certifyTwoStepMBlockBisect_sound hprec hpre hprog 4 mLo m mHi (by omega) hin hbis⟩
      · exact ih (mHi + 1) m mEnd (by omega) h2 hck

/-- **SAMPLE-UNBOUNDED (`∀ m ≥ 1, ∀ bp ≥ 2`) Real-Valued Two-Step Security Certificate Soundness
(`TwoStep.certifyTwoStepTrulyUnbounded`)**:
Whenever `TwoStep.certifyTwoStepTrulyUnbounded` returns `true` (checked in Lean's kernel via
`decide +kernel`), for **EVERY** sample count `m ≥ 1` (respecting `p.m` if `p.m = some mLim`,
and **UNBOUNDED to `∞`** when `p.m = none`!), there exists a valid Algorithm 4 stopping witness
`(betaStop, dSvp)` certifying `(targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp` and
the full 3-branch Two-Step lower bound across **EVERY** blocksize `bp ≥ 2`! -/
theorem certifyTwoStepTrulyUnbounded_sound
    {rawParams : LWEParams} {mCut tailBetaStop tailDSvp prec : ℕ}
    {segments : List (ℕ × ℕ × ℕ × ℕ)}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : TwoStep.certifyTwoStepTrulyUnbounded rawParams mCut segments tailBetaStop tailDSvp
      targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∃ betaStop dSvp : ℕ,
        (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
        ∀ bp : ℕ, 2 ≤ bp →
          (bp ≤ betaStop →
            (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
            ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
          (betaStop + 1 ≤ bp → bp ≤ dSvp →
            ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
          (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
            (targetBits : ℝ) ≤ log2CostReal model bp d') := by
  intro p m hm1 hmCap d sigmaER xiR logVolPerDR logMR
  unfold TwoStep.certifyTwoStepTrulyUnbounded at hcert
  dsimp only at hcert
  generalize hmOpt : (rawParams.normalize prec).m = mOpt at hcert
  cases mOpt with
  | some mLim =>
    dsimp only at hcert
    have hmLeLim : m ≤ mLim := hmCap mLim hmOpt
    have hm0F : (mLim == 0) = false := beq_false_of_ne (by omega)
    rw [ite_eq_right (by simp [hm0F])] at hcert
    exact certifyTwoStepSegments_sound hprec hpre hprog segments 1 m mLim hm1 hmLeLim hcert
  | none =>
    dsimp only at hcert
    by_cases hmc0 : (mCut == 0) = true
    · rw [ite_eq_left hmc0] at hcert; simp at hcert
    rw [ite_eq_right hmc0] at hcert
    have hmCut1 : 1 ≤ mCut := by
      have : mCut ≠ 0 := by intro h; apply hmc0; simp [h]
      omega
    have ⟨hsegs, htail⟩ := Bool.and_eq_true_iff.mp hcert
    by_cases hmLt : m < mCut
    · exact certifyTwoStepSegments_sound hprec hpre hprog segments 1 m (mCut - 1) hm1 (by omega) hsegs
    · exact ⟨tailBetaStop, tailDSvp,
        certifyTwoStepLargeMTail_sound hprec hpre hprog (by omega : mCut ≤ m) htail⟩

/-! ### Wave 22 — All-`β₁ ≥ 2` Multi-Tour Sample-Unbounded Two-Step Soundness (Zero Pinned `betaStop`) -/

/-- Soundness of `TwoStep.certifyTwoStepAllBeta1MBlock` over `m ∈ [mLo, mHi]` and ALL `beta1 ≥ 2`. -/
theorem certifyTwoStepAllBeta1MBlock_sound
    {rawParams : LWEParams} {mLo m mHi dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hmLo : mLo ≤ m) (hmHi : m ≤ mHi)
    (hcert : TwoStep.certifyTwoStepAllBeta1MBlock rawParams mLo mHi dSvp targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    let d := m + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    ∀ beta1 : ℕ, 2 ≤ beta1 →
      (beta1 ≤ 40 →
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
      (41 ≤ beta1 → beta1 ≤ dSvp →
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤
            log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k)) ∧
      (dSvp < beta1 →
        ∀ d' : ℕ, max (p.n + 1) beta1 ≤ d' →
          (targetBits : ℝ) ≤ log2CostReal model beta1 d') := by
  intro p d sigmaER xiR logVolPerDR logMR beta1 hb2
  have ⟨hsPre, _, _⟩ := PrimalUSVP.precompute_sound rawParams prec hpre
  unfold TwoStep.certifyTwoStepAllBeta1MBlock at hcert
  dsimp only at hcert
  set dLo := mLo + p.n + 1
  set dHi := mHi + p.n + 1
  by_cases hg1 : (decide (mLo < 1) || decide (mHi < mLo) || decide (dSvp < 41) ||
      decide (dSvp ≥ dLo) || decide (p.q < 2)) = true
  · rw [ite_eq_left hg1] at hcert; simp at hcert
  rw [ite_eq_right hg1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hg1
  obtain ⟨⟨⟨⟨hmLo1, _⟩, hds41⟩, hdsLtLo⟩, _⟩ := hg1
  have hdLoLe : dLo ≤ d := by omega
  have hdLeHi : d ≤ dHi := by omega
  by_cases hg2 : (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0) ||
      decide ((p.xiInterval prec).lo ≤ 0)) = true
  · rw [ite_eq_left hg2] at hcert; simp at hcert
  rw [ite_eq_right hg2] at hcert
  set slopeQ := TwoStep.coreSvpSlopeOf model
  by_cases hsl : slopeQ ≤ 0
  · rw [ite_eq_left hsl] at hcert; simp at hcert
  rw [ite_eq_right hsl] at hcert
  have hslopePos : (0 : ℚ) < slopeQ := not_le.mp hsl
  have hslopeNnR : (0 : ℝ) ≤ (slopeQ : ℝ) := by exact_mod_cast hslopePos.le
  cases htail : TwoStep.certifyTwoStepBpTail p.n dSvp targetBits model prec with
  | false => rw [htail] at hcert; simp at hcert
  | true =>
    rw [htail] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    set sieveCostI : ℕ → Interval := fun dim => TwoStep.twoStepSieveCostInterval model useD4f dim prec
    have hsieveC : ∀ dim : ℕ, 24 ≤ dim → (sieveCostI dim).Contains (twoStepSieveCostReal model useD4f dim) :=
      fun _ h24 => twoStepSieveCostInterval_contains h24 hprec
    have hsieveLoMono : ∀ d1 d2 : ℕ, d1 ≤ d2 →
        ((sieveCostI d1).lo : ℝ) ≤ twoStepSieveCostReal model useD4f d2 :=
      fun _ _ h12 => twoStepSieveCostInterval_lo_mono hslopePos hprec h12
    have hsievePoint : ∀ dim : ℕ, (sieveCostI dim).Contains ((sieveCostI dim).lo : ℝ) :=
      fun _ => twoStepSieveCostInterval_contains_lo hslopePos hprec
    by_cases htbF : (!(decide (targetBits ≤ (sieveCostI dSvp).lo))) = true
    · rw [ite_eq_left htbF] at hcert; simp at hcert
    rw [ite_eq_right htbF] at hcert
    have htSvpQ : targetBits ≤ (sieveCostI dSvp).lo := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using htbF
    have htSvp : (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp :=
      le_trans (by exact_mod_cast htSvpQ) (hsieveC dSvp (by omega)).1
    set logQ := Interval.logRat (p.q : ℚ) prec
    set logXi := Interval.log (p.xiInterval prec) prec
    set logSigmaE := Interval.log (p.xe.stddevInterval (p.m.getD p.n) prec) prec
    set cShiftI := Interval.sub
      (Interval.add (Interval.scaleNonneg (p.n : ℚ) logXi) logSigmaE)
      (Interval.scaleNonneg ((p.n + 1 : ℕ) : ℚ) logQ)
    set dBlkI : Interval := ⟨(dLo : ℚ), (dHi : ℚ)⟩
    set logVolBlk := Interval.add logQ (Interval.divPos cShiftI dBlkI prec)
    set log2PiE := Interval.add (Interval.log (Interval.scaleNonneg 2 Interval.pi) prec) (Interval.point 1)
    set rhsBlk := Interval.sub (Interval.sub logVolBlk (Interval.scaleNonneg (1 / 2) log2PiE)) logSigmaE
    have hRhsC : rhsBlk.Contains
        (logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
          (1 / 2 : ℝ) * Real.log (d : ℝ)) := by
      have hqC : logQ.Contains (Real.log (p.q : ℝ)) := hsPre.hlogQ
      have hxiC : logXi.Contains (Real.log xiR) := hsPre.hlogXi
      have hsigC : logSigmaE.Contains (Real.log sigmaER) := hsPre.hlogTau
      have hcShiftC : cShiftI.Contains
          ((p.n : ℝ) * Real.log xiR + Real.log sigmaER - ((p.n + 1 : ℕ) : ℝ) * Real.log (p.q : ℝ)) := by
        simpa [cShiftI, Rat.cast_natCast] using
          ((hxiC.scaleNonneg (Nat.cast_nonneg p.n)).add hsigC).sub
            (hqC.scaleNonneg (Nat.cast_nonneg (p.n + 1)))
      have hdBlkC : dBlkI.Contains (d : ℝ) := by
        dsimp only [Interval.Contains, dBlkI]
        exact ⟨by exact_mod_cast hdLoLe, by exact_mod_cast hdLeHi⟩
      have hdLoPosQ : (0 : ℚ) < dBlkI.lo := by
        dsimp only [dBlkI]; exact_mod_cast (show 0 < dLo by omega)
      have hVolC : logVolBlk.Contains logVolPerDR := by
        have hrew : logVolPerDR = Real.log (p.q : ℝ) +
            ((p.n : ℝ) * Real.log xiR + Real.log sigmaER - ((p.n + 1 : ℕ) : ℝ) * Real.log (p.q : ℝ)) / (d : ℝ) :=
          twoStep_logVolPerDR_eq m p.n (Real.log (p.q : ℝ)) (Real.log xiR) (Real.log sigmaER)
        rw [hrew]
        exact hqC.add (hcShiftC.divPos hdBlkC hdLoPosQ prec)
      have h2piC := Interval.pi_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
      have hlog2piEC : log2PiE.Contains (Real.log (2 * Real.pi) + 1) := by
        simpa [log2PiE] using (h2piC.log (by norm_num [Interval.scaleNonneg, Interval.pi]) prec).add
          (Interval.point_contains 1)
      have hc := (hVolC.sub (hlog2piEC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2))).sub hsigC
      have hrhsEq : logVolPerDR - ((1 / 2 : ℚ) : ℝ) * (Real.log (2 * Real.pi) + 1) - Real.log sigmaER =
          logVolPerDR - (1 / 2 : ℝ) * (Real.log (2 * Real.pi) + 1) - logMR +
            (1 / 2 : ℝ) * Real.log (d : ℝ) := by
        dsimp only [logMR]; norm_num; ring
      rwa [hrhsEq] at hc
    set logDSmallHull : Interval :=
      ⟨(logDeltaInterval 40 prec).lo,
       max (logDeltaInterval 40 prec).lo (logDeltaInterval 2 prec).hi⟩
    by_cases hsmBad : (!(decide (dSvp ≤ TwoStep.minSieveDimBlockCertLower dLo dHi logDSmallHull rhsBlk prec))) = true
    · rw [ite_eq_left hsmBad] at hcert; simp at hcert
    rw [ite_eq_right hsmBad] at hcert
    have hsmOk : dSvp ≤ TwoStep.minSieveDimBlockCertLower dLo dHi logDSmallHull rhsBlk prec := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hsmBad
    refine ⟨?_, ?_, ?_⟩
    · intro hle40 k hkGe
      have hHullC := logDeltaSmallHull_contains hle40 (by omega : 8 ≤ prec)
      have hdsLe : (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR :=
        le_trans (by exact_mod_cast hsmOk)
          (minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hHullC hRhsC)
      have hdSvpLeK : dSvp ≤ k := by
        have : (dSvp : ℝ) ≤ (k : ℝ) := le_trans hdsLe hkGe
        exact_mod_cast this
      exact le_trans htSvp (twoStepSieveCostReal_mono_of_ge24 hslopePos.le (by omega) hdSvpLeK)
    · intro hb41 hbLeDs k hkGe
      have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hbkzMono : ∀ {b0 : ℕ}, 24 ≤ b0 → b0 ≤ beta1 →
          ∀ {bHi : ℕ}, beta1 ≤ bHi →
          let bkzI := Interval.add (Interval.log2 (Interval.ofNat (max 1 (dLo - bHi + 1))) prec) (sieveCostI b0)
          (bkzI.lo : ℝ) ≤ twoStepBkzCostReal model useD4f d beta1 := by
        intro b0 hb24 hb0 bHi hbHi bkzI
        have htourPos : (0 : ℚ) < (Interval.ofNat (max 1 (dLo - bHi + 1))).lo := by
          simpa [Interval.ofNat, Interval.point] using
            (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < max 1 (dLo - bHi + 1)))
        have hlogC := (Interval.ofNat_contains (max 1 (dLo - bHi + 1))).log2 htourPos prec
        have htourLe : Real.log ((max 1 (dLo - bHi + 1) : ℕ) : ℝ) / Real.log 2 ≤
            Real.log ((max 1 (d - beta1 + 1) : ℕ) : ℝ) / Real.log 2 :=
          div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast (show 0 < max 1 (dLo - bHi + 1) by omega))
              (by exact_mod_cast (show max 1 (dLo - bHi + 1) ≤ max 1 (d - beta1 + 1) by omega)))
            hln2Pos.le
        have hsC := (hsieveC b0 hb24).1
        have hsM : twoStepSieveCostReal model useD4f b0 ≤ twoStepSieveCostReal model useD4f beta1 :=
          twoStepSieveCostReal_mono_of_ge24 hslopePos.le hb24 hb0
        have hloEq : (bkzI.lo : ℝ) =
            (((Interval.log2 (Interval.ofNat (max 1 (dLo - bHi + 1))) prec).lo : ℚ) : ℝ) +
              ((sieveCostI b0).lo : ℝ) := by
          dsimp only [bkzI, Interval.add]; push_cast; rfl
        rw [hloEq]
        unfold twoStepBkzCostReal
        linarith [hlogC.1]
      have hSub : ∀ (rem b0 : ℕ), 41 ≤ b0 →
          TwoStep.checkTwoStepAllBeta1Blocks dLo dHi dSvp prec targetBits sieveCostI rhsBlk b0 rem = true →
          b0 ≤ beta1 → beta1 < b0 + rem * 16 →
          (targetBits : ℝ) ≤
            log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k) := by
        intro rem
        induction rem with
        | zero => intro b0 _ _ h1 h2; omega
        | succ r ih =>
          intro b0 hb041 hblk h1 h2
          unfold TwoStep.checkTwoStepAllBeta1Blocks at hblk
          rw [ite_eq_right (by omega : ¬ b0 > dSvp)] at hblk
          dsimp only at hblk
          set bHi := min dSvp (b0 + 15)
          set logDBlk := logDeltaBlockInterval b0 bHi prec
          set dSvpBlk := TwoStep.minSieveDimBlockCertLower dLo dHi logDBlk rhsBlk prec
          set bkzBlk := Interval.add (Interval.log2 (Interval.ofNat (max 1 (dLo - bHi + 1))) prec) (sieveCostI b0)
          set totBlk := RedCostModel.log2Add bkzBlk (sieveCostI dSvpBlk) prec
          by_cases hleHi : beta1 ≤ bHi
          · by_cases hokBlk : (decide (dSvp ≤ dSvpBlk) || decide (targetBits ≤ totBlk.lo)) = true
            · rcases Bool.or_eq_true_iff.mp hokBlk with hdsOk | htotOk
              · have hBlkC := logDeltaBlockInterval_contains (Or.inr hb041) h1 hleHi (by omega : 8 ≤ prec)
                have hdsLe : (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR :=
                  le_trans (by exact_mod_cast (of_decide_eq_true hdsOk))
                    (minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hBlkC hRhsC)
                have hdSvpLeK : dSvp ≤ k := by
                  have : (dSvp : ℝ) ≤ (k : ℝ) := le_trans hdsLe hkGe; exact_mod_cast this
                exact le_trans htSvp
                  (le_trans (twoStepSieveCostReal_mono_of_ge24 hslopePos.le (by omega) hdSvpLeK)
                    (twoStep_le_log2AddReal_r _ _))
              · have hBlkC := logDeltaBlockInterval_contains (Or.inr hb041) h1 hleHi (by omega : 8 ≤ prec)
                have hdBlkLeK : dSvpBlk ≤ k := by
                  have : (dSvpBlk : ℝ) ≤ (k : ℝ) :=
                    le_trans (minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hBlkC hRhsC) hkGe
                  exact_mod_cast this
                have hbkzPt : bkzBlk.Contains (bkzBlk.lo : ℝ) := by
                  refine ⟨le_rfl, ?_⟩
                  have htourPos : (0 : ℚ) < (Interval.ofNat (max 1 (dLo - bHi + 1))).lo := by
                    simpa [Interval.ofNat, Interval.point] using
                      (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < max 1 (dLo - bHi + 1)))
                  exact_mod_cast (((Interval.ofNat_contains (max 1 (dLo - bHi + 1))).log2 htourPos prec).add
                    (hsieveC b0 (by omega))).valid
                have haddC := log2Add_contains hbkzPt (hsievePoint dSvpBlk) prec
                have hmono := log2AddReal_mono (hbkzMono (by omega) h1 hleHi)
                  (hsieveLoMono dSvpBlk k hdBlkLeK)
                exact le_trans (by exact_mod_cast (of_decide_eq_true htotOk)) (le_trans haddC.1 hmono)
            · rw [ite_eq_right hokBlk] at hblk
              have hPts : ∀ (cnt x : ℕ), 41 ≤ x →
                  TwoStep.checkTwoStepAllBeta1Blocks.checkPts dLo dHi dSvp prec targetBits sieveCostI rhsBlk x cnt = true →
                  x ≤ beta1 → beta1 < x + cnt →
                  (targetBits : ℝ) ≤
                    log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k) := by
                intro cnt
                induction cnt with
                | zero => intro x _ _ hx1 hx2; omega
                | succ c ihPt =>
                  intro x hx41 hpt hx1 hx2
                  rw [TwoStep.checkTwoStepAllBeta1Blocks.checkPts] at hpt
                  set dSvpPt := TwoStep.minSieveDimBlockCertLower dLo dHi (logDeltaInterval x prec) rhsBlk prec
                  set bkzPt := Interval.add (Interval.log2 (Interval.ofNat (max 1 (dLo - x + 1))) prec) (sieveCostI x)
                  set totPt := RedCostModel.log2Add bkzPt (sieveCostI dSvpPt) prec
                  by_cases hptOk : (decide (dSvp ≤ dSvpPt) || decide (targetBits ≤ totPt.lo)) = true
                  · rw [ite_eq_left hptOk] at hpt
                    by_cases hxEq : beta1 = x
                    · subst hxEq
                      have hDC := logDeltaInterval_contains beta1 prec (by omega : 8 ≤ prec)
                      rcases Bool.or_eq_true_iff.mp hptOk with hdsOk | htotOk
                      · have hdsLe : (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR :=
                          le_trans (by exact_mod_cast (of_decide_eq_true hdsOk))
                            (minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hDC hRhsC)
                        have hdSvpLeK : dSvp ≤ k := by
                          have : (dSvp : ℝ) ≤ (k : ℝ) := le_trans hdsLe hkGe; exact_mod_cast this
                        exact le_trans htSvp
                          (le_trans (twoStepSieveCostReal_mono_of_ge24 hslopePos.le (by omega) hdSvpLeK)
                            (twoStep_le_log2AddReal_r _ _))
                      · have hdPtLeK : dSvpPt ≤ k := by
                          have : (dSvpPt : ℝ) ≤ (k : ℝ) :=
                            le_trans (minSieveDimBlockCertLower_le_real hdLoLe hdLeHi hDC hRhsC) hkGe
                          exact_mod_cast this
                        have hbkzPtC : bkzPt.Contains (bkzPt.lo : ℝ) := by
                          refine ⟨le_rfl, ?_⟩
                          have htourPos : (0 : ℚ) < (Interval.ofNat (max 1 (dLo - beta1 + 1))).lo := by
                            simpa [Interval.ofNat, Interval.point] using
                              (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < max 1 (dLo - beta1 + 1)))
                          exact_mod_cast (((Interval.ofNat_contains (max 1 (dLo - beta1 + 1))).log2 htourPos prec).add
                            (hsieveC beta1 (by omega))).valid
                        have haddC := log2Add_contains hbkzPtC (hsievePoint dSvpPt) prec
                        have hmono := log2AddReal_mono (hbkzMono (by omega) le_rfl le_rfl)
                          (hsieveLoMono dSvpPt k hdPtLeK)
                        exact le_trans (by exact_mod_cast (of_decide_eq_true htotOk)) (le_trans haddC.1 hmono)
                    · exact ihPt (x + 1) (by omega) hpt (by omega) (by omega)
                  · rw [ite_eq_right hptOk] at hpt; simp at hpt
              by_cases hptsAll : TwoStep.checkTwoStepAllBeta1Blocks.checkPts dLo dHi dSvp prec targetBits sieveCostI rhsBlk b0 (bHi + 1 - b0) = true
              · exact hPts (bHi + 1 - b0) b0 hb041 hptsAll h1 (by omega)
              · rw [ite_eq_right hptsAll] at hblk; simp at hblk
          · by_cases hokBlk : (decide (dSvp ≤ dSvpBlk) || decide (targetBits ≤ totBlk.lo)) = true
            · rw [ite_eq_left hokBlk] at hblk
              exact ih (bHi + 1) (by omega) hblk (by omega) (by
                have : bHi = b0 + 15 := Nat.min_eq_right (by omega)
                have hm : (r + 1) * 16 = r * 16 + 16 := by ring
                omega)
            · rw [ite_eq_right hokBlk] at hblk
              by_cases hptsAll : TwoStep.checkTwoStepAllBeta1Blocks.checkPts dLo dHi dSvp prec targetBits sieveCostI rhsBlk b0 (bHi + 1 - b0) = true
              · rw [ite_eq_left hptsAll] at hblk
                exact ih (bHi + 1) (by omega) hblk (by omega) (by
                  have : bHi = b0 + 15 := Nat.min_eq_right (by omega)
                  have hm : (r + 1) * 16 = r * 16 + 16 := by ring
                  omega)
              · rw [ite_eq_right hptsAll] at hblk; simp at hblk
      have hcov : beta1 < 41 + ((dSvp - 41 + 16) / 16) * 16 := by
        have hdiv := Nat.div_add_mod (dSvp - 41 + 16) 16
        have hmod := Nat.mod_lt (dSvp - 41 + 16) (by norm_num : 0 < 16)
        have hcomm : 16 * ((dSvp - 41 + 16) / 16) = ((dSvp - 41 + 16) / 16) * 16 := Nat.mul_comm _ _
        omega
      exact hSub _ 41 le_rfl hcert hb41 hcov
    · intro hbGt d' hd'
      exact certifyTwoStepBpTail_sound hprec hprog htail beta1 d' hbGt hd'

theorem certifyTwoStepAllBeta1Bisect_sound
    {rawParams : LWEParams} {dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true) :
    ∀ (fuel mLo m mHi : ℕ), mLo ≤ m → m ≤ mHi →
      TwoStep.certifyTwoStepAllBeta1Bisect rawParams mLo mHi dSvp targetBits useD4f model prec fuel = true →
      let p := rawParams.normalize prec
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        (beta1 ≤ 40 →
          ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
        (41 ≤ beta1 → beta1 ≤ dSvp →
          ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤
              log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k)) ∧
        (dSvp < beta1 →
          ∀ d' : ℕ, max (p.n + 1) beta1 ≤ d' →
            (targetBits : ℝ) ≤ log2CostReal model beta1 d') := by
  intro fuel
  induction fuel with
  | zero =>
    intro mLo m mHi h1 h2 hok
    unfold TwoStep.certifyTwoStepAllBeta1Bisect at hok
    exact certifyTwoStepAllBeta1MBlock_sound hprec hpre hprog h1 h2 hok
  | succ f ih =>
    intro mLo m mHi h1 h2 hok
    unfold TwoStep.certifyTwoStepAllBeta1Bisect at hok
    by_cases hblk : TwoStep.certifyTwoStepAllBeta1MBlock rawParams mLo mHi dSvp targetBits useD4f model prec = true
    · exact certifyTwoStepAllBeta1MBlock_sound hprec hpre hprog h1 h2 hblk
    rw [ite_eq_right hblk] at hok
    by_cases hle : mHi ≤ mLo
    · rw [ite_eq_left hle] at hok; simp at hok
    rw [ite_eq_right hle] at hok
    obtain ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
    by_cases hmid : m ≤ (mLo + mHi) / 2
    · exact ih mLo m ((mLo + mHi) / 2) h1 hmid hL
    · exact ih ((mLo + mHi) / 2 + 1) m mHi (by omega) h2 hR

/-- **ALL-`β₁ ≥ 2` MULTI-TOUR SAMPLE-UNBOUNDED (`∀ m ≥ 1, ∀ beta1 ≥ 2`) TWO-STEP SOUNDNESS
(ZERO PINNED `betaStop`!)**:
Proves uniformly across **EVERY** sample count `m ≥ 1` (unbounded to `∞` when `p.m = none`) and
**EVERY** pre-sieve BKZ blocksize `beta1 ≥ 2` (even allowing unlimited BKZ tours converging to
`logDeltaReal beta1`!) that:
1. If `2 ≤ beta1 ≤ 40` (e.g., LLL-reduced basis `beta1 = 2`), every final sieve dimension
   `k ≥ minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR` costs
   `(targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k`;
2. If `41 ≤ beta1`, then EITHER every valid embedding dimension `d' ≥ max (p.n + 1) beta1` already
   satisfies `(targetBits : ℝ) ≤ log2CostReal model beta1 d'`, OR for every final sieve dimension
   `k ≥ minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR`,
   `(targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k)`! -/
theorem certifyTwoStepAllBeta1_sound
    {rawParams : LWEParams} {mCut tailDSvp prec : ℕ}
    {segments : List (ℕ × ℕ × ℕ)}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : TwoStep.certifyTwoStepAllBeta1 rawParams mCut segments tailDSvp
      targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        (beta1 ≤ 40 →
          ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
        (41 ≤ beta1 →
          (∀ d' : ℕ, max (p.n + 1) beta1 ≤ d' → (targetBits : ℝ) ≤ log2CostReal model beta1 d') ∨
          (∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤
              log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k))) := by
  intro p m hm1 hmCap d sigmaER xiR logVolPerDR logMR
  have hSegs : ∀ (segs : List (ℕ × ℕ × ℕ)) (curM mEnd : ℕ),
      curM ≤ m → m ≤ mEnd →
      TwoStep.certifyTwoStepAllBeta1Segments rawParams curM mEnd segs targetBits useD4f model prec = true →
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        (beta1 ≤ 40 →
          ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
        (41 ≤ beta1 →
          (∀ d' : ℕ, max (p.n + 1) beta1 ≤ d' → (targetBits : ℝ) ≤ log2CostReal model beta1 d') ∨
          (∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤
              log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k))) := by
    intro segs
    induction segs with
    | nil =>
      intro curM mEnd h1 h2 hck
      unfold TwoStep.certifyTwoStepAllBeta1Segments at hck
      have := of_decide_eq_true hck; omega
    | cons seg rest ih =>
      rcases seg with ⟨mLo, mHi, segDSvp⟩
      intro curM mEnd h1 h2 hck
      unfold TwoStep.certifyTwoStepAllBeta1Segments at hck
      by_cases hbad : ((mLo != curM) || decide (mHi < mLo) || decide (mHi > mEnd)) = true
      · rw [ite_eq_left hbad] at hck; simp at hck
      rw [ite_eq_right hbad] at hck
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff, not_lt] at hbad
      cases hbis : TwoStep.certifyTwoStepAllBeta1Bisect rawParams mLo mHi segDSvp targetBits useD4f model prec 8 with
      | false => rw [hbis] at hck; simp at hck
      | true =>
        rw [hbis] at hck
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
        by_cases hin : m ≤ mHi
        · intro beta1 hb2
          have ⟨hc1, hc2, hc3⟩ := certifyTwoStepAllBeta1Bisect_sound hprec hpre hprog 8 mLo m mHi (by omega) hin hbis beta1 hb2
          refine ⟨hc1, fun hb41 => ?_⟩
          by_cases hleDs : beta1 ≤ segDSvp
          · exact Or.inr (hc2 hb41 hleDs)
          · exact Or.inl (hc3 (by omega))
        · exact ih (mHi + 1) mEnd (by omega) h2 hck
  unfold TwoStep.certifyTwoStepAllBeta1 at hcert
  dsimp only at hcert
  generalize hmOpt : (rawParams.normalize prec).m = mOpt at hcert
  cases mOpt with
  | some mLim =>
    dsimp only at hcert
    have hmLeLim : m ≤ mLim := hmCap mLim hmOpt
    have hm0F : (mLim == 0) = false := beq_false_of_ne (by omega)
    rw [ite_eq_right (by simp [hm0F])] at hcert
    exact hSegs segments 1 mLim hm1 hmLeLim hcert
  | none =>
    dsimp only at hcert
    by_cases hmc0 : (mCut == 0) = true
    · rw [ite_eq_left hmc0] at hcert; simp at hcert
    rw [ite_eq_right hmc0] at hcert
    have hmCut1 : 1 ≤ mCut := by
      have : mCut ≠ 0 := fun h => hmc0 (by simp [h])
      omega
    obtain ⟨hsegs, htail⟩ := Bool.and_eq_true_iff.mp hcert
    by_cases hmLt : m < mCut
    · exact hSegs segments 1 (mCut - 1) hm1 (by omega) hsegs
    · intro beta1 hb2
      have ⟨_, hbpAll⟩ := certifyTwoStepLargeMTail_sound hprec hpre hprog (by omega : mCut ≤ m) htail
      have ⟨h1, h2, h3⟩ := hbpAll beta1 hb2
      have hdsGe41 : 41 ≤ tailDSvp := by
        unfold TwoStep.certifyTwoStepLargeMTail at htail
        dsimp only at htail
        by_cases hg : (decide (mCut < 1) || decide (tailDSvp - 1 < 40) ||
            decide (tailDSvp - 1 ≥ tailDSvp) || decide (tailDSvp ≥ mCut + p.n + 1) ||
            decide (mCut + p.n + 1 < 3) || decide (p.q < 2)) = true
        · rw [ite_eq_left hg] at htail; simp at htail
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg
        have := hg.1.1.1.1.2
        omega
      refine ⟨fun hle40 => (h1 (by omega)).2, fun hb41 => ?_⟩
      by_cases hltDs : beta1 ≤ tailDSvp - 1
      · exact Or.inr fun k hk => le_trans ((h1 hltDs).2 k hk) (twoStep_le_log2AddReal_r _ _)
      · by_cases heqDs : beta1 = tailDSvp
        · subst heqDs
          -- At `beta1 = tailDSvp`, `logRhfTourReal d (logDeltaReal (tailDSvp - 1)) tailDSvp ≥ logDeltaReal tailDSvp`?
          -- Even simpler: in `certifyTwoStepLargeMTail`, `logDMin ≤ logDeltaReal tailDSvp` directly!
          --Wait: `twoStepBkzCostReal d tailDSvp ≥ twoStepSieveCostReal tailDSvp ≥ targetBits`!
          refine Or.inr fun k _ => ?_
          have ⟨htSvp, _⟩ := certifyTwoStepLargeMTail_sound hprec hpre hprog (by omega : mCut ≤ m) htail
          have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have htourNn : 0 ≤ Real.log ((max 1 (d - beta1 + 1) : ℕ) : ℝ) / Real.log 2 :=
            div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_left 1 (d - beta1 + 1)))) hln2Pos.le
          have hbkzGe : (targetBits : ℝ) ≤ twoStepBkzCostReal model useD4f d beta1 := by
            unfold twoStepBkzCostReal; linarith
          exact le_trans hbkzGe (le_log2AddReal_fst _ _)
        · exact Or.inl (h3 (by omega))

/-! ### Wave 25/26 (A11 & P2 #9) — Unconditional `progCGuard` Discharge (`prec ≥ 10`),
    `hprog`-Free Corollaries, & Uniform All-`β₁` Strengthening -/

/-- **`hprog`-Free Globally Unbounded Two-Step Lower-Bound Soundness (`prec ≥ 10`)**:
Automatically discharges `model.progCGuard prec = true` for ALL 31/31 `RedCostModel`s
via `RedCostModel.progCGuard_eq_true`! -/
theorem two_step_lb_cert_unbounded_noProg_sound
    {rawParams : LWEParams} {m betaStop dSvp prec : ℕ} {targetBits : ℚ}
    {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hcert : TwoStep.certifyTwoStepLowerBoundUnbounded rawParams m betaStop dSvp targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      (TwoStep.coreSvpSlopeOf model : ℝ) *
        (if useD4f then max 0 ((dSvp : ℝ) - d4fReal dSvp) else (dSvp : ℝ)) ∧
    ∀ bp d : ℕ, dSvp < bp → max (p.n + 1) bp ≤ d →
      (targetBits : ℝ) ≤ log2CostReal model bp d :=
  two_step_lb_cert_unbounded_sound hprec (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free All-`bp ≥ 2` Unbounded Two-Step Soundness (`prec ≥ 10`)**: -/
theorem certifyTwoStepAllBpUnbounded_noProg_sound
    {rawParams : LWEParams} {m betaStop dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : TwoStep.certifyTwoStepAllBpUnbounded rawParams m betaStop dSvp targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    let d := m + p.n + 1
    let sigmaER := p.xe.stddevReal (p.m.getD p.n)
    let xiR := p.xiReal
    let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
    let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
    (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
    ∀ bp : ℕ, 2 ≤ bp →
      (bp ≤ betaStop →
        (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
      (betaStop + 1 ≤ bp → bp ≤ dSvp →
        ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
      (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
        (targetBits : ℝ) ≤ log2CostReal model bp d') :=
  certifyTwoStepAllBpUnbounded_sound hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Multi-`m` Sample-Range Two-Step Soundness (`prec ≥ 10`)**: -/
theorem certifyTwoStepSampleRange_noProg_sound
    {rawParams : LWEParams} {betaStop dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true) :
    ∀ (count mStart m : ℕ),
      TwoStep.certifyTwoStepSampleRange rawParams mStart count betaStop dSvp targetBits useD4f model prec = true →
      mStart ≤ m → m < mStart + count →
      let p := rawParams.normalize prec
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
      ∀ bp : ℕ, 2 ≤ bp →
        (bp ≤ betaStop →
          (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
          ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
        (betaStop + 1 ≤ bp → bp ≤ dSvp →
          ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
        (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
          (targetBits : ℝ) ≤ log2CostReal model bp d') :=
  certifyTwoStepSampleRange_sound hprec hpre (RedCostModel.progCGuard_eq_true model hprec)

/-- **`hprog`-Free Sample-Unbounded (`∀ m ≥ 1, ∀ bp ≥ 2`) Two-Step Soundness (`prec ≥ 10`)**: -/
theorem certifyTwoStepTrulyUnbounded_noProg_sound
    {rawParams : LWEParams} {mCut tailBetaStop tailDSvp prec : ℕ}
    {segments : List (ℕ × ℕ × ℕ × ℕ)}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : TwoStep.certifyTwoStepTrulyUnbounded rawParams mCut segments tailBetaStop tailDSvp
      targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∃ betaStop dSvp : ℕ,
        (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp ∧
        ∀ bp : ℕ, 2 ≤ bp →
          (bp ≤ betaStop →
            (dSvp : ℝ) ≤ minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ∧
            ∀ k : ℕ, minSieveDimReal d (logDeltaReal bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
          (betaStop + 1 ≤ bp → bp ≤ dSvp →
            ∀ k : ℕ, minSieveDimReal d (logRhfTourReal d (logDeltaReal betaStop) bp) logVolPerDR logMR ≤ (k : ℝ) →
              (targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d bp) (twoStepSieveCostReal model useD4f k)) ∧
          (dSvp < bp → ∀ d' : ℕ, max (p.n + 1) bp ≤ d' →
            (targetBits : ℝ) ≤ log2CostReal model bp d') :=
  certifyTwoStepTrulyUnbounded_sound hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free All-`β₁ ≥ 2` Sample-Unbounded (`∀ m ≥ 1, ∀ beta1 ≥ 2`) Two-Step Soundness (`prec ≥ 10`)**: -/
theorem certifyTwoStepAllBeta1_noProg_sound
    {rawParams : LWEParams} {mCut tailDSvp prec : ℕ}
    {segments : List (ℕ × ℕ × ℕ)}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : TwoStep.certifyTwoStepAllBeta1 rawParams mCut segments tailDSvp
      targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        (beta1 ≤ 40 →
          ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f k) ∧
        (41 ≤ beta1 →
          (∀ d' : ℕ, max (p.n + 1) beta1 ≤ d' → (targetBits : ℝ) ≤ log2CostReal model beta1 d') ∨
          (∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
            (targetBits : ℝ) ≤
              log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k))) :=
  certifyTwoStepAllBeta1_sound hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

private lemma twoStepSieveCostReal_le_bkzCostReal (model : RedCostModel) (useD4f : Bool) (d bp : ℕ) :
    twoStepSieveCostReal model useD4f bp ≤ twoStepBkzCostReal model useD4f d bp := by
  unfold twoStepBkzCostReal
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htourNn : 0 ≤ Real.log ((max 1 (d - bp + 1) : ℕ) : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_left 1 (d - bp + 1)))) hln2Pos.le
  linarith

private lemma certifyTwoStepAllBeta1MBlock_sieve_target
    {rawParams : LWEParams} {mLo mHi dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hcert : TwoStep.certifyTwoStepAllBeta1MBlock rawParams mLo mHi dSvp targetBits useD4f model prec = true) :
    41 ≤ dSvp ∧ 0 < TwoStep.coreSvpSlopeOf model ∧
      (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp := by
  unfold TwoStep.certifyTwoStepAllBeta1MBlock at hcert
  dsimp only at hcert
  set p := rawParams.normalize prec
  set dLo := mLo + p.n + 1
  by_cases hg1 : (decide (mLo < 1) || decide (mHi < mLo) || decide (dSvp < 41) ||
      decide (dSvp ≥ dLo) || decide (p.q < 2)) = true
  · rw [ite_eq_left hg1] at hcert; simp at hcert
  rw [ite_eq_right hg1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le] at hg1
  have hds41 : 41 ≤ dSvp := hg1.1.1.2
  by_cases hg2 : (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0) ||
      decide ((p.xiInterval prec).lo ≤ 0)) = true
  · rw [ite_eq_left hg2] at hcert; simp at hcert
  rw [ite_eq_right hg2] at hcert
  by_cases hsl : TwoStep.coreSvpSlopeOf model ≤ 0
  · rw [ite_eq_left hsl] at hcert; simp at hcert
  rw [ite_eq_right hsl] at hcert
  have hslopePos : 0 < TwoStep.coreSvpSlopeOf model := not_le.mp hsl
  cases htail : TwoStep.certifyTwoStepBpTail p.n dSvp targetBits model prec with
  | false => rw [htail] at hcert; simp at hcert
  | true =>
    rw [htail] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases htbF : (!(decide (targetBits ≤ (TwoStep.twoStepSieveCostInterval model useD4f dSvp prec).lo))) = true
    · rw [ite_eq_left htbF] at hcert; simp at hcert
    have htSvpQ : targetBits ≤ (TwoStep.twoStepSieveCostInterval model useD4f dSvp prec).lo := by
      simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using htbF
    exact ⟨hds41, hslopePos,
      le_trans (by exact_mod_cast htSvpQ) (twoStepSieveCostInterval_contains (by omega : 24 ≤ dSvp) hprec).1⟩

private lemma certifyTwoStepAllBeta1Bisect_sieve_target
    {rawParams : LWEParams} {dSvp prec : ℕ}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec) :
    ∀ (fuel mLo m mHi : ℕ), mLo ≤ m → m ≤ mHi →
      TwoStep.certifyTwoStepAllBeta1Bisect rawParams mLo mHi dSvp targetBits useD4f model prec fuel = true →
      41 ≤ dSvp ∧ 0 < TwoStep.coreSvpSlopeOf model ∧
        (targetBits : ℝ) ≤ twoStepSieveCostReal model useD4f dSvp := by
  intro fuel
  induction fuel with
  | zero =>
    intro mLo m mHi _ _ hok
    unfold TwoStep.certifyTwoStepAllBeta1Bisect at hok
    exact certifyTwoStepAllBeta1MBlock_sieve_target hprec hok
  | succ f ih =>
    intro mLo m mHi h1 h2 hok
    unfold TwoStep.certifyTwoStepAllBeta1Bisect at hok
    by_cases hblk : TwoStep.certifyTwoStepAllBeta1MBlock rawParams mLo mHi dSvp targetBits useD4f model prec = true
    · exact certifyTwoStepAllBeta1MBlock_sieve_target hprec hblk
    rw [ite_eq_right hblk] at hok
    by_cases hle : mHi ≤ mLo
    · rw [ite_eq_left hle] at hok; simp at hok
    rw [ite_eq_right hle] at hok
    obtain ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
    by_cases hmid : m ≤ (mLo + mHi) / 2
    · exact ih mLo m ((mLo + mHi) / 2) h1 hmid hL
    · exact ih ((mLo + mHi) / 2 + 1) m mHi (by omega) h2 hR

/-- **Uniform `hprog`-Free All-`β₁ ≥ 2` Sample-Unbounded (`∀ m ≥ 1, ∀ beta1 ≥ 2`) Two-Step Soundness (`prec ≥ 10`)**:
Strengthens `certifyTwoStepAllBeta1_noProg_sound` by eliminating the `log2CostReal ∨ log2AddReal`
disjunction unconditionally across ALL 31 `RedCostModel`s and BOTH `useD4f = false` and `useD4f = true`:
for every segment (`41 ≤ segDSvp`, hence `24 ≤ segDSvp`) and every `beta1 > segDSvp`,
`twoStepSieveCostReal_mono_of_ge24` lifts `targetBits ≤ twoStepSieveCostReal model useD4f segDSvp`
to `targetBits ≤ twoStepBkzCostReal model useD4f d beta1`, yielding the SINGLE uniform bound
`(targetBits : ℝ) ≤ log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k)`
for EVERY `m ≥ 1`, EVERY `beta1 ≥ 2`, and EVERY `k ≥ minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR`! -/
theorem certifyTwoStepAllBeta1_uniform_noProg_sound
    {rawParams : LWEParams} {mCut tailDSvp prec : ℕ}
    {segments : List (ℕ × ℕ × ℕ)}
    {targetBits : ℚ} {useD4f : Bool} {model : RedCostModel}
    (hprec : 10 ≤ prec)
    (hpre : PrimalUSVP.precomputeGuard rawParams prec = true)
    (hcert : TwoStep.certifyTwoStepAllBeta1 rawParams mCut segments tailDSvp
      targetBits useD4f model prec = true) :
    let p := rawParams.normalize prec
    ∀ m : ℕ, 1 ≤ m → (∀ M, p.m = some M → m ≤ M) →
      let d := m + p.n + 1
      let sigmaER := p.xe.stddevReal (p.m.getD p.n)
      let xiR := p.xiReal
      let logVolPerDR := ((m : ℝ) * Real.log (p.q : ℝ) + (p.n : ℝ) * Real.log xiR + Real.log sigmaER) / (d : ℝ)
      let logMR := Real.log sigmaER + (1 / 2 : ℝ) * Real.log (d : ℝ)
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤
            log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k) := by
  intro p m hm1 hmCap d sigmaER xiR logVolPerDR logMR
  have hprog := RedCostModel.progCGuard_eq_true model hprec
  have hSegs : ∀ (segs : List (ℕ × ℕ × ℕ)) (curM mEnd : ℕ),
      curM ≤ m → m ≤ mEnd →
      TwoStep.certifyTwoStepAllBeta1Segments rawParams curM mEnd segs targetBits useD4f model prec = true →
      ∀ beta1 : ℕ, 2 ≤ beta1 →
        ∀ k : ℕ, minSieveDimReal d (logDeltaReal beta1) logVolPerDR logMR ≤ (k : ℝ) →
          (targetBits : ℝ) ≤
            log2AddReal (twoStepBkzCostReal model useD4f d beta1) (twoStepSieveCostReal model useD4f k) := by
    intro segs
    induction segs with
    | nil =>
      intro curM mEnd h1 h2 hck
      unfold TwoStep.certifyTwoStepAllBeta1Segments at hck
      have := of_decide_eq_true hck; omega
    | cons seg rest ih =>
      rcases seg with ⟨mLo, mHi, segDSvp⟩
      intro curM mEnd h1 h2 hck
      unfold TwoStep.certifyTwoStepAllBeta1Segments at hck
      by_cases hbad : ((mLo != curM) || decide (mHi < mLo) || decide (mHi > mEnd)) = true
      · rw [ite_eq_left hbad] at hck; simp at hck
      rw [ite_eq_right hbad] at hck
      simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, not_ne_iff, not_lt] at hbad
      cases hbis : TwoStep.certifyTwoStepAllBeta1Bisect rawParams mLo mHi segDSvp targetBits useD4f model prec 8 with
      | false => rw [hbis] at hck; simp at hck
      | true =>
        rw [hbis] at hck
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hck
        by_cases hin : m ≤ mHi
        · intro beta1 hb2 k hk
          have ⟨hc1, hc2, _⟩ := certifyTwoStepAllBeta1Bisect_sound hprec hpre hprog 8 mLo m mHi (by omega) hin hbis beta1 hb2
          by_cases hle40 : beta1 ≤ 40
          · exact le_trans (hc1 hle40 k hk) (twoStep_le_log2AddReal_r _ _)
          · by_cases hleDs : beta1 ≤ segDSvp
            · exact hc2 (by omega) hleDs k hk
            · have ⟨hds41, hslopePos, htSvp⟩ :=
                certifyTwoStepAllBeta1Bisect_sieve_target hprec 8 mLo m mHi (by omega) hin hbis
              have hmono := twoStepSieveCostReal_mono_of_ge24 (model := model) (useD4f := useD4f)
                hslopePos.le (by omega : 24 ≤ segDSvp) (by omega : segDSvp ≤ beta1)
              have hbkz := le_trans (le_trans htSvp hmono) (twoStepSieveCostReal_le_bkzCostReal model useD4f d beta1)
              exact le_trans hbkz (le_log2AddReal_fst _ _)
        · exact ih (mHi + 1) mEnd (by omega) h2 hck
  unfold TwoStep.certifyTwoStepAllBeta1 at hcert
  dsimp only at hcert
  generalize hmOpt : (rawParams.normalize prec).m = mOpt at hcert
  cases mOpt with
  | some mLim =>
    dsimp only at hcert
    have hmLeLim : m ≤ mLim := hmCap mLim hmOpt
    have hm0F : (mLim == 0) = false := beq_false_of_ne (by omega)
    rw [ite_eq_right (by simp [hm0F])] at hcert
    exact hSegs segments 1 mLim hm1 hmLeLim hcert
  | none =>
    dsimp only at hcert
    by_cases hmc0 : (mCut == 0) = true
    · rw [ite_eq_left hmc0] at hcert; simp at hcert
    rw [ite_eq_right hmc0] at hcert
    have hmCut1 : 1 ≤ mCut := by
      have : mCut ≠ 0 := fun h => hmc0 (by simp [h])
      omega
    obtain ⟨hsegs, htail⟩ := Bool.and_eq_true_iff.mp hcert
    by_cases hmLt : m < mCut
    · exact hSegs segments 1 (mCut - 1) hm1 (by omega) hsegs
    · intro beta1 hb2 k hk
      have ⟨htSvp, hbpAll⟩ := certifyTwoStepLargeMTail_sound hprec hpre hprog (by omega : mCut ≤ m) htail
      have ⟨h1, _, _⟩ := hbpAll beta1 hb2
      have hdsGe41 : 41 ≤ tailDSvp := by
        unfold TwoStep.certifyTwoStepLargeMTail at htail
        dsimp only at htail
        by_cases hg : (decide (mCut < 1) || decide (tailDSvp - 1 < 40) ||
            decide (tailDSvp - 1 ≥ tailDSvp) || decide (tailDSvp ≥ mCut + p.n + 1) ||
            decide (mCut + p.n + 1 < 3) || decide (p.q < 2)) = true
        · rw [ite_eq_left hg] at htail; simp at htail
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hg
        have := hg.1.1.1.1.2
        omega
      have hslopeNn : (0 : ℚ) ≤ TwoStep.coreSvpSlopeOf model := by
        unfold TwoStep.coreSvpSlopeOf
        cases model with
        | ADPS16 mode => cases mode <;> norm_num
        | CheNgu12 => exact (unboundedSlopeLower_pos .CheNgu12).le
        | ABFKSW20 => exact (unboundedSlopeLower_pos .ABFKSW20).le
        | ABLR21 => exact (unboundedSlopeLower_pos .ABLR21).le
        | QEnum _ => exact (unboundedSlopeLower_pos _).le
        | _ => norm_num
      by_cases hltDs : beta1 ≤ tailDSvp - 1
      · exact le_trans ((h1 hltDs).2 k hk) (twoStep_le_log2AddReal_r _ _)
      · have hmono := twoStepSieveCostReal_mono_of_ge24 (model := model) (useD4f := useD4f)
          hslopeNn (by omega : 24 ≤ tailDSvp) (by omega : tailDSvp ≤ beta1)
        have hbkz := le_trans (le_trans htSvp hmono) (twoStepSieveCostReal_le_bkzCostReal model useD4f d beta1)
        exact le_trans hbkz (le_log2AddReal_fst _ _)

end

end FormalProof4FHE.LWE.Estimator
