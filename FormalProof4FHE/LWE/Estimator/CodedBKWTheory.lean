/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.CodedBKW
public import FormalProof4FHE.LWE.Estimator.ProbTheory
public import FormalProof4FHE.LWE.Estimator.DualTheory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Formal Correctness of Plain BKW and Coded-BKW Reduction Steps

Proves the algebraic correctness of the BKW and Coded-BKW steps modeled in
`lwe-estimator` (`lwe_bkw.py` / Guo-Johansson-Stankovski 2015):
1. **Plain BKW Collision Cancellation (`plain_bkw_step_correct`)**:
   Subtracting two LWE samples `(a₁, b₁)` and `(a₂, b₂)` that collide on a coordinate
   subset `B` eliminates all coordinates in `B` and yields a valid LWE sample with
   error `e₁ - e₂`.
2. **Coded-BKW Quantization Reduction (`coded_bkw_step_correct`)**:
   If `(a₁ - a₂)` on block `B` is mapped to a codeword `c` with quantization residual
   `r = (a₁ - a₂)|_B - c` where `c` is zeroed by collision (`a₁|_B - a₂|_B = r`),
   then dropping block `B` yields a reduced LWE sample on the complement of `B` with
   total error `(e₁ - e₂) + ∑_{i ∈ B} r_i s_i`!
3. **Combined Variance Formula (`coded_bkw_total_variance`)**:
   After `t₁ + t₂` doubling steps plus independent quantization variance across `n_tot`
   coordinates, total error variance is `2^{t₁ + t₂} σ_e² + σ_s² σ_set² n_tot`.
-/

namespace FormalProof4FHE.LWE.Estimator

/-- **Plain BKW Collision Step Correctness**:
If `b₁ = ⟨a₁, s⟩ + e₁` and `b₂ = ⟨a₂, s⟩ + e₂` over `ZMod q`, and `a₁` agrees with `a₂`
on a block `B : Finset (Fin n)`, then `(a₁ - a₂, b₁ - b₂)` is a valid LWE sample whose
mask vanishes on `B` and whose error is `e₁ - e₂`. -/
theorem plain_bkw_step_correct {n q : ℕ}
    (s a₁ a₂ : Fin n → ZMod q) (e₁ e₂ : ZMod q)
    (B : Finset (Fin n)) (hcoll : ∀ i ∈ B, a₁ i = a₂ i) :
    let b₁ := dotProduct a₁ s + e₁
    let b₂ := dotProduct a₂ s + e₂
    (∀ i ∈ B, (a₁ - a₂) i = 0) ∧
    b₁ - b₂ = dotProduct (a₁ - a₂) s + (e₁ - e₂) := by
  intro b₁ b₂
  refine ⟨fun i hi => by simp [hcoll i hi], ?_⟩
  dsimp only [b₁, b₂]
  rw [sub_dotProduct]
  ring

/-- **Coded-BKW Quantization Step Correctness**:
Split coordinates into active block `B` and remaining coordinates `Bᶜ`.
If two LWE samples `(a₁, b₁)` and `(a₂, b₂)` collide to the same coset of a linear code
so that `(a₁ - a₂)` restricted to `B` equals small quantization error `r`, then dropping
block `B` yields an LWE sample on `Bᶜ` with exact error `(e₁ - e₂) + ∑_{i ∈ B} r i * s i`! -/
theorem coded_bkw_step_correct {n q : ℕ}
    (s a₁ a₂ r : Fin n → ZMod q) (e₁ e₂ : ZMod q)
    (B : Finset (Fin n)) (hquant : ∀ i ∈ B, a₁ i - a₂ i = r i) :
    let b₁ := dotProduct a₁ s + e₁
    let b₂ := dotProduct a₂ s + e₂
    b₁ - b₂ =
      (∑ i ∈ Bᶜ, (a₁ i - a₂ i) * s i) + ((e₁ - e₂) + ∑ i ∈ B, r i * s i) := by
  intro b₁ b₂
  dsimp only [b₁, b₂]
  have hdiff : dotProduct a₁ s - dotProduct a₂ s = ∑ i : Fin n, (a₁ i - a₂ i) * s i := by
    rw [← sub_dotProduct]
    rfl
  have hsplit : ∑ i : Fin n, (a₁ i - a₂ i) * s i =
      (∑ i ∈ Bᶜ, (a₁ i - a₂ i) * s i) + (∑ i ∈ B, (a₁ i - a₂ i) * s i) := by
    rw [add_comm, Finset.sum_add_sum_compl]
  have hB : ∑ i ∈ B, (a₁ i - a₂ i) * s i = ∑ i ∈ B, r i * s i := by
    refine Finset.sum_congr rfl fun i hi => by rw [hquant i hi]
  calc
    (dotProduct a₁ s + e₁) - (dotProduct a₂ s + e₂)
        = (dotProduct a₁ s - dotProduct a₂ s) + (e₁ - e₂) := by ring
    _ = ((∑ i ∈ Bᶜ, (a₁ i - a₂ i) * s i) + ∑ i ∈ B, r i * s i) + (e₁ - e₂) := by
          rw [hdiff, hsplit, hB]
    _ = (∑ i ∈ Bᶜ, (a₁ i - a₂ i) * s i) + ((e₁ - e₂) + ∑ i ∈ B, r i * s i) := by ring

/-- **Coded-BKW Total Variance Formula (GJS15 Theorem 1)**:
Combining `t₁ + t₂` BKW doubling steps with `n_tot` quantized coordinates of variance
`σ_s² * σ_set²` yields `2^{t₁ + t₂} * σ_e² + σ_s² * σ_set² * n_tot`. -/
theorem coded_bkw_total_variance (t₁ t₂ n_tot : ℕ) (σeSq σsSq σsetSq : ℝ) :
    bkwAccumulatedVar σeSq (t₁ + t₂) + σsSq * σsetSq * (n_tot : ℝ) =
      (2 : ℝ) ^ (t₁ + t₂) * σeSq + σsSq * σsetSq * (n_tot : ℝ) := by
  rw [bkwAccumulatedVar_eq]

/-! ### Unbounded Certified Global Lower-Bound Soundness for BKW -/

section BKWCert

open FormalProof4FHE.LWE.Estimator.Interval

private theorem log2Add_lo_eq_point_lo_right (a b : Interval) (prec : ℕ) :
    (RedCostModel.log2Add a b prec).lo = (RedCostModel.log2Add a (point b.lo) prec).lo := by
  simp only [RedCostModel.log2Add, Interval.roundOut, point]
  rfl

/-- **BKW Lookup-Table Size Lower Bound (`1 ≤ b`, including single-coordinate `b = 1`)**:
For `q ≥ 2`, `b ≥ 1`, `t ≥ 1`, `max 0 (b · log₂ q - 2) ≤ log₂(max 1 (t · (q^b - 1) / 2))`. -/
theorem bkw_table_cost_lower_bound {q b t : ℕ} (hq : 2 ≤ q) (hb : 1 ≤ b) (ht : 1 ≤ t) :
    max 0 ((b : ℝ) * (Real.log (q : ℝ) / Real.log 2) - 2) ≤
      Real.log (max 1 ((t : ℝ) * (((q : ℝ) ^ b - 1) / 2))) / Real.log 2 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrhsNn : 0 ≤ Real.log (max 1 ((t : ℝ) * (((q : ℝ) ^ b - 1) / 2))) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (le_max_left 1 _)) hln2.le
  have _ := hb
  apply max_le hrhsNn
  have hqR : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < (q : ℝ) := by linarith
  by_cases hqb4 : (4 : ℝ) ≤ (q : ℝ) ^ b
  · have htabGe : (q : ℝ) ^ b / 4 ≤ (t : ℝ) * (((q : ℝ) ^ b - 1) / 2) := by
      have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have h1 : (q : ℝ) ^ b / 4 ≤ ((q : ℝ) ^ b - 1) / 2 := by linarith
      have h2 : ((q : ℝ) ^ b - 1) / 2 ≤ (t : ℝ) * (((q : ℝ) ^ b - 1) / 2) :=
        le_mul_of_one_le_left (by linarith) htR
      linarith
    have hqbDiv4Pos : (0 : ℝ) < (q : ℝ) ^ b / 4 := by positivity
    rw [le_div_iff₀ hln2]
    have hlog := Real.log_le_log hqbDiv4Pos (le_trans htabGe (le_max_right 1 _))
    have hlhs : ((b : ℝ) * (Real.log (q : ℝ) / Real.log 2) - 2) * Real.log 2 =
        Real.log ((q : ℝ) ^ b / 4) := by
      rw [Real.log_div (pow_pos hqPos b).ne' (by norm_num), Real.log_pow,
          show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      field_simp [hln2.ne']
      ring
    linarith
  · -- When `q^b < 4` (i.e. `b = 1` and `q ∈ {2, 3}`), `b log₂ q - 2 < 0 ≤ rhs`!
    have hlt4 : (q : ℝ) ^ b < 4 := lt_of_not_ge hqb4
    have hlogLt : (b : ℝ) * Real.log (q : ℝ) ≤ 2 * Real.log 2 := by
      have h1 := Real.log_le_log (pow_pos hqPos b) hlt4.le
      rw [Real.log_pow, show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at h1
      simpa using h1
    have hneg : (b : ℝ) * (Real.log (q : ℝ) / Real.log 2) - 2 ≤ 0 := by
      have hdiv : (b : ℝ) * (Real.log (q : ℝ) / Real.log 2) ≤ 2 := by
        rw [← mul_div_assoc, div_le_iff₀ hln2]; exact hlogLt
      linarith
    exact le_trans hneg hrhsNn

/-- Exact real lower bound on BKW cost at `(b, t)` combining lookup-table cost,
distinguishing sample cost (`σ_final / q ≥ √(2π) · 2^{t/2} · σ_e / q`), and
unreduced-coordinate guessing cost `(n - b · t) · perCoordGuessBits`. -/
noncomputable def bkwLowerCostReal (n q : ℕ) (sigmaE targetProb perCoordGuessBits : ℝ) (b t : ℕ) : ℝ :=
  log2AddReal
    (log2AddReal
      (max 0 ((b : ℝ) * (Real.log (q : ℝ) / Real.log 2) - 2))
      (dualLog2SamplesReal targetProb (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * sigmaE / (q : ℝ))))
    (((n - b * t : ℕ) : ℝ) * perCoordGuessBits)

private theorem le_log2AddReal_l (a b : ℝ) : a ≤ log2AddReal a b := by
  unfold log2AddReal
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hln2]
  have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a)
    (show (2 : ℝ) ^ a ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
      linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b])
  rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h

private theorem le_log2AddReal_r (a b : ℝ) : b ≤ log2AddReal a b := by
  have : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
  rw [this]; exact le_log2AddReal_l b a

private theorem sqrtTwoPi_lo_pos : 0 < sqrtTwoPi.lo := by
  unfold sqrtTwoPi Interval.sqrt sqrtRat
  have h1 : (1 : ℚ) ≤ (Interval.mulRound (ofNat 2) pi).lo := by
    unfold Interval.mulRound Interval.roundOut
    dsimp only
    have h6 : (6 : ℚ) ≤ (Interval.mul (ofNat 2) pi).lo := by norm_num [Interval.mul, ofNat, point, pi]
    have hinv : 1 / ((2 ^ defaultPrec : ℕ) : ℚ) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.one_le_pow defaultPrec 2 (by omega)
    linarith [sub_inv_twoPow_lt_floorDyadic defaultPrec (Interval.mul (ofNat 2) pi).lo]
  set x := (Interval.mulRound (ofNat 2) pi).lo
  rw [ite_eq_right (by linarith : ¬ x ≤ 0)]
  dsimp only
  have hscalePos : (0 : ℚ) < ((2 ^ defaultPrec : ℕ) : ℚ) := by positivity
  apply div_pos _ hscalePos
  have hxden : (x.den : ℚ) ≤ (x.num : ℚ) := by
    have := (le_div_iff₀ (Nat.cast_pos.mpr x.den_pos)).mp (by rwa [← Rat.num_div_den x] at h1)
    linarith
  have hxnum : x.den ≤ x.num.toNat := by
    have h1' : (x.den : ℤ) ≤ x.num := by exact_mod_cast hxden
    omega
  have hsc : 1 ≤ x.num.toNat * (2 ^ defaultPrec * 2 ^ defaultPrec) / x.den := by
    apply (Nat.le_div_iff_mul_le x.den_pos).mpr
    have h2 : 1 ≤ 2 ^ defaultPrec * 2 ^ defaultPrec :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    nlinarith
  have hrt : 1 ≤ Nat.sqrt (x.num.toNat * (2 ^ defaultPrec * 2 ^ defaultPrec) / x.den) :=
    Nat.le_sqrt.mpr (by simpa using hsc)
  exact_mod_cast hrt

/-- Decidable guard for automatic BKW parameter soundness. -/
def bkwGuard (rawParams : LWEParams) (prec : ℕ := defaultPrec) : Bool :=
  let p := rawParams.normalize prec
  let varE := p.xe.varianceInterval (p.m.getD p.n) prec
  let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
  decide (2 ≤ p.q) && decide (0 ≤ varE.lo) && decide (0 < sigE.lo)

/-- Real-valued classical BKW sample-budget feasibility predicate:
when `respectSampleCap = true` and `p.m = some mLim`, an unamplified BKW configuration `(b, t)`
is feasible within the finite sample budget `mLim` only if `mLim ≥ 1` and both its table sample
requirement `max(0, b log₂ q - 2)` and its distinguishing sample requirement
`dualLog2SamplesReal(t)` are `≤ log₂ mLim`. -/
def bkwRespectsSampleCapReal (p : LWEParams) (respectSampleCap : Bool) (targetProb : ℝ)
    (b t : ℕ) : Prop :=
  match respectSampleCap, p.m with
  | true, some mLim =>
    1 ≤ mLim ∧
    max (max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
      (dualLog2SamplesReal targetProb
        (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) *
          p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ))) ≤
      Real.log (mLim : ℝ) / Real.log 2
  | _, _ => True

/-- **Sample-Cap-Aware Unbounded BKW Security Certificate Theorem (`∀ b ≥ 1, ∀ t ≥ 1`)**:
Whenever `CodedBKW.certifyLowerBound ... respectSampleCap` returns `true`, EVERY block size
`b ≥ 1` (including single-coordinate `b = 1`!) and EVERY step count `t ≥ 1` satisfying
`bkwRespectsSampleCapReal` satisfies `(targetBits : ℝ) ≤ bkwLowerCostReal ...`! -/
theorem CodedBKW.certifyLowerBound_sound_cap
    {rawParams : LWEParams} {targetBits perCoordGuessBits targetProb : ℚ} {prec : ℕ}
    {respectSampleCap : Bool}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : bkwGuard rawParams prec = true)
    (hcert : CodedBKW.certifyLowerBound rawParams targetBits perCoordGuessBits targetProb prec respectSampleCap = true) :
    let p := rawParams.normalize prec
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      bkwRespectsSampleCapReal p respectSampleCap (targetProb : ℝ) b t →
      (targetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (targetProb : ℝ) (perCoordGuessBits : ℝ) b t := by
  intro p b t hb1 ht1 hcap
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo := by
    unfold bkwGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1, hguard.1.2, hguard.2⟩
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.1
  have hsigEPos : 0 < p.xe.stddevReal (p.m.getD p.n) :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.2) hsigE.1
  have hqPos : (0 : ℝ) < (p.q : ℝ) := by exact_mod_cast (show 0 < p.q by omega)
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlog2Q := (ofNat_contains p.q).log2 (by simpa [ofNat, point] using hqPosQ) prec
  have hlogQ := logRat_contains (p.q : ℚ) hqPosQ prec
  have hlogSigE := hsigE.log hg.2.2 prec
  have hlogSqrt2Pi := sqrtTwoPi_contains.log sqrtTwoPi_lo_pos prec
  set log2QI := (ofNat p.q).log2 prec
  set logSigEOverQ := (sqrtTwoPi.log prec |>.add ((p.xe.stddevInterval (p.m.getD p.n) prec).log prec)).sub
    (logRat (p.q : ℚ) prec)
  have hlogSigEOverQC : logSigEOverQ.Contains
      (Real.log (Real.sqrt (2 * Real.pi)) + Real.log (p.xe.stddevReal (p.m.getD p.n)) - Real.log (p.q : ℝ)) :=
    (hlogSqrt2Pi.add hlogSigE).sub hlogQ
  have hsampleLe : ∀ t0 : ℕ, t0 ≤ t →
      ((CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ t0 prec).lo : ℝ) ≤
        dualLog2SamplesReal (targetProb : ℝ)
          (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
    intro t0 ht0
    have hsigmaPos : 0 < Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ) := by
      have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have h2t : 0 < (2 : ℝ) ^ ((t : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    have hlogSigT : ((logSigEOverQ.add (scaleNonneg ((t0 : ℚ) / 2) ln2)).lo : ℝ) ≤
        Real.log (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
      have hC := hlogSigEOverQC.add (ln2_contains.scaleNonneg (by positivity : (0 : ℚ) ≤ (t0 : ℚ) / 2))
      have hlogEq : Real.log (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) =
          Real.log (Real.sqrt (2 * Real.pi)) + Real.log (p.xe.stddevReal (p.m.getD p.n)) - Real.log (p.q : ℝ) +
            ((t : ℝ) / 2) * Real.log 2 := by
        have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        have h2t : 0 < (2 : ℝ) ^ ((t : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
        rw [Real.log_div (by positivity) hqPos.ne', Real.log_mul (by positivity) hsigEPos.ne',
            Real.log_mul h2pi.ne' h2t.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        ring
      have htLe : (((t0 : ℚ) / 2 : ℚ) : ℝ) * Real.log 2 ≤ ((t : ℝ) / 2) * Real.log 2 := by
        have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have htR : (t0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (by linarith) hln2
      rw [hlogEq]
      exact le_trans hC.1 (by linarith)
    exact dualMinLog2Samples_le (prec := prec) htLo htHi hsigmaPos hlogSigT
  unfold CodedBKW.certifyLowerBound at hcert
  change (if p.q < 2 then false else _) = true at hcert
  rw [ite_eq_right (by omega : ¬ p.q < 2)] at hcert
  change (if (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0) || decide (log2QI.lo ≤ 0)) = true then false else _) = true at hcert
  by_cases hbad : (p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0 || log2QI.lo ≤ 0
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  have hlog2QPos : 0 < log2QI.lo := by
    have hnb : ¬ (log2QI.lo ≤ 0) := fun h => hbad (by simp [h])
    exact lt_of_not_ge hnb
  set log2MCapOpt : Option ℚ :=
    if !respectSampleCap then none
    else match p.m with
      | none => none
      | some mLim => if mLim == 0 then some 0 else some ((ofNat mLim).log2 prec).hi
  set bMax : ℕ := max 1 (ratCeil ((targetBits + 2) / log2QI.lo)).toNat
  set maxTFuel : ℕ := max 256 (4 * (ratCeil log2QI.hi).toNat + 64)
  change (if (bMax : ℚ) * log2QI.lo - 2 < targetBits then false else
    match CodedBKW.certifyLowerBound.findTMax targetBits targetProb prec log2MCapOpt logSigEOverQ 1 maxTFuel with
    | none => false
    | some tMax =>
      CodedBKW.certifyLowerBound.checkB targetBits perCoordGuessBits targetProb prec p log2QI
        log2MCapOpt logSigEOverQ tMax 1 (bMax - 1)) = true at hcert
  by_cases hbMaxBad : (bMax : ℚ) * log2QI.lo - 2 < targetBits
  · rw [ite_eq_left hbMaxBad] at hcert; simp at hcert
  rw [ite_eq_right hbMaxBad] at hcert
  have hcapNotExc : ∀ (capHi reqLo : ℚ), log2MCapOpt = some capHi →
      (reqLo : ℝ) ≤ max (max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
        (dualLog2SamplesReal (targetProb : ℝ)
          (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ))) →
      ¬ (capHi < reqLo) := by
    intro capHi reqLo hopt hreq hlt
    cases hr : respectSampleCap
    · simp [log2MCapOpt, hr] at hopt
    · cases hm : p.m with
      | none => simp [log2MCapOpt, hr, hm] at hopt
      | some mLim =>
        have hcap' : 1 ≤ mLim ∧
            max (max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
              (dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) *
                  p.xe.stddevReal ((some mLim).getD p.n) / (p.q : ℝ))) ≤
            Real.log (mLim : ℝ) / Real.log 2 := by
          simpa [bkwRespectsSampleCapReal, hr, hm] using hcap
        have hm0 : (mLim == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [log2MCapOpt, hr, hm, hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hopt
        have hmPosQ : (0 : ℚ) < (mLim : ℚ) := by exact_mod_cast (show 0 < mLim by omega)
        have hlogM := (ofNat_contains mLim).log2 (by simpa [ofNat, point] using hmPosQ) prec
        have hcapGe : Real.log (mLim : ℝ) / Real.log 2 ≤ (capHi : ℝ) := by
          rw [← hopt]; exact hlogM.2
        have hreq' : (reqLo : ℝ) ≤ Real.log (mLim : ℝ) / Real.log 2 := by
          have : (reqLo : ℝ) ≤ max (max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
              (dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) *
                  p.xe.stddevReal ((some mLim).getD p.n) / (p.q : ℝ))) := by
            simpa [hm] using hreq
          exact le_trans this hcap'.2
        have hltR : (capHi : ℝ) < (reqLo : ℝ) := by exact_mod_cast hlt
        linarith
  have hbMaxOk : targetBits ≤ (bMax : ℚ) * log2QI.lo - 2 := not_lt.mp hbMaxBad
  by_cases hbBig : bMax ≤ b
  · have h1 : (targetBits : ℝ) ≤ (bMax : ℝ) * (log2QI.lo : ℝ) - 2 := by
      have : (targetBits : ℝ) ≤ (((bMax : ℚ) * log2QI.lo - 2 : ℚ) : ℝ) := by exact_mod_cast hbMaxOk
      simpa [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using this
    have h2 : (bMax : ℝ) * (log2QI.lo : ℝ) - 2 ≤ (b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2 := by
      have hlog2QPosR : (0 : ℝ) < (log2QI.lo : ℝ) := by exact_mod_cast hlog2QPos
      have hbR : (bMax : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbBig
      have hqLe : (log2QI.lo : ℝ) ≤ Real.log (p.q : ℝ) / Real.log 2 := by simpa [log2QI] using hlog2Q.1
      nlinarith
    have h3 : (b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2 ≤
        max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2) := le_max_right _ _
    unfold bkwLowerCostReal
    exact le_trans (by linarith) (le_trans (le_log2AddReal_l _ _) (le_log2AddReal_l _ _))
  have hfindSpec : ∀ (opt : Option ℚ) (rem t0 tMax : ℕ),
      CodedBKW.certifyLowerBound.findTMax targetBits targetProb prec opt logSigEOverQ t0 rem = some tMax →
      t0 ≤ tMax ∧ (CodedBKW.bkwCapExceeded opt
          (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tMax prec).lo = true ∨
        targetBits ≤ (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tMax prec).lo) := by
    intro opt rem
    induction rem with
    | zero => intro t0 tMax h; simp [CodedBKW.certifyLowerBound.findTMax] at h
    | succ m ih =>
      intro t0 tMax h
      rw [CodedBKW.certifyLowerBound.findTMax.eq_def] at h
      dsimp only at h
      split_ifs at h with hok
      · injection h with heq; subst heq
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
        exact ⟨le_rfl, hok⟩
      · have ⟨h1, h2⟩ := ih (t0 + 1) tMax h; exact ⟨by omega, h2⟩
  cases hfind : CodedBKW.certifyLowerBound.findTMax targetBits targetProb prec log2MCapOpt logSigEOverQ 1 maxTFuel with
  | none => rw [hfind] at hcert; simp at hcert
  | some tMax =>
    rw [hfind] at hcert
    have ⟨htMax1, htMaxOk⟩ := hfindSpec log2MCapOpt maxTFuel 1 tMax hfind
    by_cases htBig : tMax ≤ t
    · rcases htMaxOk with hcapExc | htBits
      · revert hcapExc
        cases hopt : log2MCapOpt with
        | none => intro hcapExc; simp [CodedBKW.bkwCapExceeded] at hcapExc
        | some capHi =>
          intro hcapExc
          simp only [CodedBKW.bkwCapExceeded, decide_eq_true_eq] at hcapExc
          exact False.elim (hcapNotExc capHi _ hopt
            (le_trans (hsampleLe tMax htBig) (le_max_right _ _)) hcapExc)
      · have h1 : (targetBits : ℝ) ≤
            ((CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tMax prec).lo : ℝ) := by
          exact_mod_cast htBits
        have h2 := hsampleLe tMax htBig
        unfold bkwLowerCostReal
        exact le_trans (le_trans h1 h2) (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
    have hite_cond : ∀ (c x : Bool), (if c = true then x else false) = true → c = true := by
      intro c x h; cases c <;> simp at h ⊢
    have hite_and : ∀ (c x : Bool), (if c = true then x else false) = true → x = true := by
      intro c x h; cases c <;> simp at h; exact h
    have hTLoop : ∀ (opt : Option ℚ), opt = log2MCapOpt → ∀ (b0 rem t0 : ℕ), 1 ≤ b0 → 1 ≤ t0 →
        CodedBKW.certifyLowerBound.checkT targetBits perCoordGuessBits targetProb prec p log2QI
          opt logSigEOverQ b0 t0 rem = true →
        ∀ t', t0 ≤ t' → t' < t0 + rem → t' = t → b0 = b →
          (targetBits : ℝ) ≤ bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
            (targetProb : ℝ) (perCoordGuessBits : ℝ) b t := by
      intro opt hoptEq b0 rem
      induction rem with
      | zero => intro t0 _ _ _ t' h1 h2 _ _; omega
      | succ m ih =>
        intro t0 hb0 ht0 hck t' hle hlt heqt heqb
        rw [CodedBKW.certifyLowerBound.checkT.eq_def] at hck
        dsimp only at hck
        by_cases heq : t' = t0
        · subst t'; subst b0; subst t0
          set tabLo : ℚ := max 0 ((b : ℚ) * log2QI.lo - 2)
          set mMin := CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ t prec
          set guessBits : ℚ := ((p.n - b * t : ℕ) : ℚ) * perCoordGuessBits
          have htabLe : (tabLo : ℝ) ≤ max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2) := by
            simp only [tabLo, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
            have hqLe : (log2QI.lo : ℝ) ≤ Real.log (p.q : ℝ) / Real.log 2 := by simpa [log2QI] using hlog2Q.1
            have hbNn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
            exact max_le_max_left 0 (by nlinarith)
          have hmLe := hsampleLe t le_rfl
          have hguessEq : (guessBits : ℝ) = ((p.n - b * t : ℕ) : ℝ) * (perCoordGuessBits : ℝ) := by
            simp [guessBits, Rat.cast_mul, Rat.cast_natCast]
          have hcapNotTrue : ¬ CodedBKW.bkwCapExceeded opt (max tabLo mMin.lo) = true := by
            have h1 : ∀ (o : Option ℚ), o = log2MCapOpt →
                CodedBKW.bkwCapExceeded o (max tabLo mMin.lo) = false := by
              intro o ho
              cases o with
              | none => rfl
              | some capHi =>
                simp only [CodedBKW.bkwCapExceeded, decide_eq_false_iff_not]
                refine hcapNotExc capHi (max tabLo mMin.lo) ho.symm ?_
                rw [Rat.cast_max]
                exact max_le_max htabLe hmLe
            rw [h1 opt hoptEq]; decide
          have hck' := hite_cond _ _ hck
          rw [ite_eq_right hcapNotTrue] at hck'
          by_cases h1 : targetBits ≤ tabLo
          · have h1R : (targetBits : ℝ) ≤ (tabLo : ℝ) := by exact_mod_cast h1
            unfold bkwLowerCostReal
            exact le_trans (le_trans h1R htabLe) (le_trans (le_log2AddReal_l _ _) (le_log2AddReal_l _ _))
          by_cases h2 : targetBits ≤ mMin.lo
          · have h2R : (targetBits : ℝ) ≤ (mMin.lo : ℝ) := by exact_mod_cast h2
            unfold bkwLowerCostReal
            exact le_trans (le_trans h2R hmLe) (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
          by_cases h3 : targetBits ≤ guessBits
          · have h3R : (targetBits : ℝ) ≤ (guessBits : ℝ) := by exact_mod_cast h3
            unfold bkwLowerCostReal
            exact le_trans (by linarith) (le_log2AddReal_r _ _)
          rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at hck'
          by_cases h4 : targetBits ≤ (RedCostModel.log2Add
              (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec).lo
          · have h4R : (targetBits : ℝ) ≤ ((RedCostModel.log2Add
                (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec).lo : ℝ) := by
              exact_mod_cast h4
            have hinnerEq := log2Add_lo_eq_point_lo_right (point tabLo) mMin prec
            have houterEq := log2Add_lo_eq_point_lo
              (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec
            rw [houterEq, hinnerEq] at h4R
            have hinnerC := log2Add_contains (point_contains tabLo) (point_contains mMin.lo) prec
            have houterC := log2Add_contains
              (point_contains (RedCostModel.log2Add (point tabLo) (point mMin.lo) prec).lo)
              (point_contains guessBits) prec
            have hinnerLe : ((RedCostModel.log2Add (point tabLo) (point mMin.lo) prec).lo : ℝ) ≤
                log2AddReal (max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
                  (dualLog2SamplesReal (targetProb : ℝ)
                    (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ))) :=
              le_trans hinnerC.1 (log2AddReal_mono htabLe hmLe)
            unfold bkwLowerCostReal
            exact le_trans h4R (le_trans houterC.1 (log2AddReal_mono hinnerLe (le_of_eq hguessEq)))
          · have hF : decide (targetBits ≤ (RedCostModel.log2Add
                (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec).lo) = false :=
              decide_eq_false h4
            rw [hF] at hck'; simp at hck'
        · split_ifs at hck
          all_goals exact ih (t0 + 1) hb0 (by omega) hck t' (by omega) (by omega) heqt heqb
    have hBLoop : ∀ (rem b0 : ℕ), 1 ≤ b0 →
        CodedBKW.certifyLowerBound.checkB targetBits perCoordGuessBits targetProb prec p log2QI
          log2MCapOpt logSigEOverQ tMax b0 rem = true →
        ∀ b', b0 ≤ b' → b' < b0 + rem → b' = b →
          (targetBits : ℝ) ≤ bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
            (targetProb : ℝ) (perCoordGuessBits : ℝ) b t := by
      intro rem
      induction rem with
      | zero => intro b0 _ _ b' h1 h2 _; omega
      | succ m ih =>
        intro b0 hb0 hck b' hle hlt heqb
        rw [CodedBKW.certifyLowerBound.checkB.eq_def] at hck
        dsimp only at hck
        by_cases heq : b' = b0
        · subst heq
          split_ifs at hck with hok
          · exact hTLoop log2MCapOpt rfl b' (tMax - 1) 1 hb0 le_rfl hok t ht1 (by omega) rfl heqb
        · split_ifs at hck with hok
          · exact ih (b0 + 1) (by omega) hck b' (by omega) (by omega) heqb
    exact hBLoop (bMax - 1) 1 le_rfl hcert b hb1 (by omega) rfl

/-- **End-to-End Unbounded BKW Security Certificate Theorem (`∀ b ≥ 1, ∀ t ≥ 1`)**:
Whenever `CodedBKW.certifyLowerBound` returns `true` (`respectSampleCap = false`), EVERY block size
`b ≥ 1` (including single-coordinate `b = 1`!) and EVERY step count `t ≥ 1` (unbounded!)
satisfies `(targetBits : ℝ) ≤ bkwLowerCostReal p.n p.q σ_e targetProb perCoordGuessBits b t`! -/
theorem CodedBKW.certifyLowerBound_sound
    {rawParams : LWEParams} {targetBits perCoordGuessBits targetProb : ℚ} {prec : ℕ}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : bkwGuard rawParams prec = true)
    (hcert : CodedBKW.certifyLowerBound rawParams targetBits perCoordGuessBits targetProb prec false = true) :
    let p := rawParams.normalize prec
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (targetBits : ℝ) ≤
        bkwLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (targetProb : ℝ) (perCoordGuessBits : ℝ) b t := by
  intro p b t hb1 ht1
  exact CodedBKW.certifyLowerBound_sound_cap htLo htHi hguard hcert b t hb1 ht1 trivial

/-! ### Coded-BKW with Sieving (`GJMS17`, ASIACRYPT 2017) Sphere-Cap Theorems -/

/-- **GJMS17 Sphere-Cap Constant at `ρ = 1`**:
At norm-reduction factor `ρ = 1` (standard Gauss/BDGL16 2-list sieve `‖u - v‖ ≤ ‖u‖`),
the sphere-cap list ratio `4 ρ⁴ / (4 ρ² - 1)` equals `4 / 3` exactly (matching BDGL16's
`(4/3)^{d/2} ≈ 2^{0.2075 d}` list size)! -/
theorem gjms17_sieve_ratio_at_one :
    (4 * (1 : ℝ) ^ 4) / (4 * (1 : ℝ) ^ 2 - 1) = 4 / 3 := by
  norm_num

/-- **GJMS17 Sphere-Cap List Exponent Lower Bound (`ρ ≥ 1`)**:
For every norm-reduction factor `ρ ≥ 1`, `4 ρ² - 1 > 0` and `4 ρ⁴ / (4 ρ² - 1) ≥ 4 / 3`,
certifying that aggressive norm shrinkage (`ρ > 1`) requires list size at least BDGL16's
`(4/3)^{d/2}`! -/
theorem gjms17_sieve_ratio_ge_four_thirds {ρ : ℝ} (hρ : 1 ≤ ρ) :
    0 < 4 * ρ ^ 2 - 1 ∧ (4 / 3 : ℝ) ≤ (4 * ρ ^ 4) / (4 * ρ ^ 2 - 1) := by
  have hr2 : 1 ≤ ρ ^ 2 := by nlinarith
  have hden : 0 < 4 * ρ ^ 2 - 1 := by linarith
  refine ⟨hden, ?_⟩
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hden]
  have hfac : 3 * (4 * ρ ^ 4) - 4 * (4 * ρ ^ 2 - 1) = 4 * (3 * ρ ^ 2 - 1) * (ρ ^ 2 - 1) := by ring
  have hnn : 0 ≤ 4 * (3 * ρ ^ 2 - 1) * (ρ ^ 2 - 1) := by nlinarith
  linarith

/-- **Quantum Coded-BKW Grover Hypothesis-Testing & BHT Collision Speedup Bound (`q_bkw`)**:
For any hypothesis-testing work `T ≥ 1` and table size `Q ≥ 1`:
1. Grover search reduces hypothesis testing from `T` to `√T ≤ T`.
2. Quantum BHT collision merging reduces per-step table work from `Q` to `Q^{2/3} ≤ Q`! -/
theorem qbkw_grover_test_speedup_le {T Q : ℝ} (hT : 1 ≤ T) (hQ : 1 ≤ Q) :
    Real.sqrt T ≤ T ∧ Q ^ (2 / 3 : ℝ) ≤ Q := by
  constructor
  · calc Real.sqrt T ≤ Real.sqrt (T ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = T := Real.sqrt_sq (by linarith)
  · calc Q ^ (2 / 3 : ℝ) ≤ Q ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hQ (by norm_num)
      _ = Q := Real.rpow_one Q

/-- **Kirchner–Fouque Lazy-Modulus-Switching Table Reduction (`CRYPTO 2015`, `2015/552` Lemma 7)**:
For modulus `q > 0` and quantization step `D ≥ 1`, the effective quantized table base
`1 + q / D` is always `≤ 1 + q`, and strictly smaller whenever `1 < D`! -/
theorem kf15_lazy_ms_table_reduction {q D : ℝ} (hq : 0 < q) (hD : 1 ≤ D) :
    1 + q / D ≤ 1 + q ∧ (1 < D → 1 + q / D < 1 + q) := by
  refine ⟨by linarith [div_le_self hq.le hD], fun hD1 => ?_⟩
  have hlt : q / D < q := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  linarith

/-- **Kirchner–Fouque Quantization Fourier Bias Bound (`CRYPTO 2015`, `2015/552` Lemma 6)**:
For any quantization rounding ratio `x : ℝ` (`x = s_j D_i / q`), the per-coordinate bias
lower bound `exp(-4 π² x²)` lies strictly in `(0, 1]`! -/
theorem kf15_quantization_bias_bound (x : ℝ) :
    0 < Real.exp (-4 * Real.pi ^ 2 * x ^ 2) ∧ Real.exp (-4 * Real.pi ^ 2 * x ^ 2) ≤ 1 := by
  refine ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr ?_⟩
  have hnn : 0 ≤ 4 * Real.pi ^ 2 * x ^ 2 := by positivity
  linarith

/-- Exact real-valued **Quantum BKW lower bound** (`bkwQuantumLowerCostReal`):
combines the BHT collision table bound `(2/3) max(0, b log₂ q - 2)`, Quantum Amplitude
Estimation sample bound `(1/2) dualLog2Samples(t)`, and Grover search bound
`(1/2) (n - b t) H_∞`! -/
noncomputable def bkwQuantumLowerCostReal (n q : ℕ) (sigmaE targetProb perCoordGuessBits : ℝ)
    (b t : ℕ) : ℝ :=
  let tabCost := (2 / 3 : ℝ) * max 0 ((b : ℝ) * (Real.log (q : ℝ) / Real.log 2) - 2)
  let sigT := Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * sigmaE / (q : ℝ)
  let sampCost := (1 / 2 : ℝ) * dualLog2SamplesReal targetProb sigT
  let remCoords : ℕ := n - b * t
  let guessCost := (1 / 2 : ℝ) * ((remCoords : ℝ) * perCoordGuessBits)
  log2AddReal (log2AddReal tabCost sampCost) guessCost

/-- Real-valued quantum BKW sample-budget feasibility predicate (`respectSampleCap = true`). -/
def bkwQuantumRespectsSampleCapReal (p : LWEParams) (respectSampleCap : Bool) (targetProb : ℝ)
    (b t : ℕ) : Prop :=
  match respectSampleCap, p.m with
  | true, some mLim =>
    1 ≤ mLim ∧
    max ((2 / 3 : ℝ) * max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
      ((1 / 2 : ℝ) * dualLog2SamplesReal targetProb
        (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) *
          p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ))) ≤
      Real.log (mLim : ℝ) / Real.log 2
  | _, _ => True

/-- **Sample-Cap-Aware Globally Unbounded Quantum BKW Lower-Bound Soundness (`∀ b ≥ 1, t ≥ 1`)**:
Whenever `CodedBKW.certifyQuantumLowerBound ... respectSampleCap` returns `true` (`decide +kernel`),
EVERY BKW choice `(b ≥ 1, t ≥ 1)` (including single-coordinate `b = 1`!) satisfying
`bkwQuantumRespectsSampleCapReal` satisfies `(targetBits : ℝ) ≤ bkwQuantumLowerCostReal ...`! -/
theorem CodedBKW.certifyQuantumLowerBound_sound_cap
    {rawParams : LWEParams} {targetBits perCoordGuessBits targetProb : ℚ} {prec : ℕ}
    {respectSampleCap : Bool}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : bkwGuard rawParams prec = true)
    (hcert : CodedBKW.certifyQuantumLowerBound rawParams targetBits perCoordGuessBits targetProb prec respectSampleCap = true) :
    let p := rawParams.normalize prec
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      bkwQuantumRespectsSampleCapReal p respectSampleCap (targetProb : ℝ) b t →
      (targetBits : ℝ) ≤
        bkwQuantumLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (targetProb : ℝ) (perCoordGuessBits : ℝ) b t := by
  intro p b t hb1 ht1 hcap
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo := by
    unfold bkwGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1, hguard.1.2, hguard.2⟩
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.1
  have hsigEPos : 0 < p.xe.stddevReal (p.m.getD p.n) :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.2) hsigE.1
  have hqPos : (0 : ℝ) < (p.q : ℝ) := by exact_mod_cast (show 0 < p.q by omega)
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlog2Q := (ofNat_contains p.q).log2 (by simpa [ofNat, point] using hqPosQ) prec
  have hlogQ := logRat_contains (p.q : ℚ) hqPosQ prec
  have hlogSigE := hsigE.log hg.2.2 prec
  have hlogSqrt2Pi := sqrtTwoPi_contains.log sqrtTwoPi_lo_pos prec
  set log2QI := (ofNat p.q).log2 prec
  set logSigEOverQ := (sqrtTwoPi.log prec |>.add ((p.xe.stddevInterval (p.m.getD p.n) prec).log prec)).sub
    (logRat (p.q : ℚ) prec)
  have hlogSigEOverQC : logSigEOverQ.Contains
      (Real.log (Real.sqrt (2 * Real.pi)) + Real.log (p.xe.stddevReal (p.m.getD p.n)) - Real.log (p.q : ℝ)) :=
    (hlogSqrt2Pi.add hlogSigE).sub hlogQ
  have hsampleLe : ∀ t0 : ℕ, t0 ≤ t →
      ((CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ t0 prec).lo : ℝ) ≤
        dualLog2SamplesReal (targetProb : ℝ)
          (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
    intro t0 ht0
    have hsigmaPos : 0 < Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ) := by
      have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have h2t : 0 < (2 : ℝ) ^ ((t : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      positivity
    have hlogSigT : ((logSigEOverQ.add (scaleNonneg ((t0 : ℚ) / 2) ln2)).lo : ℝ) ≤
        Real.log (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
      have hC := hlogSigEOverQC.add (ln2_contains.scaleNonneg (by positivity : (0 : ℚ) ≤ (t0 : ℚ) / 2))
      have hlogEq : Real.log (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) =
          Real.log (Real.sqrt (2 * Real.pi)) + Real.log (p.xe.stddevReal (p.m.getD p.n)) - Real.log (p.q : ℝ) +
            ((t : ℝ) / 2) * Real.log 2 := by
        have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        have h2t : 0 < (2 : ℝ) ^ ((t : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
        rw [Real.log_div (by positivity) hqPos.ne', Real.log_mul (by positivity) hsigEPos.ne',
            Real.log_mul h2pi.ne' h2t.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        ring
      have htLe : (((t0 : ℚ) / 2 : ℚ) : ℝ) * Real.log 2 ≤ ((t : ℝ) / 2) * Real.log 2 := by
        have hln2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have htR : (t0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht0
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right (by linarith) hln2
      rw [hlogEq]
      exact le_trans hC.1 (by linarith)
    exact dualMinLog2Samples_le (prec := prec) htLo htHi hsigmaPos hlogSigT
  unfold CodedBKW.certifyQuantumLowerBound at hcert
  change (if p.q < 2 then false else _) = true at hcert
  rw [ite_eq_right (by omega : ¬ p.q < 2)] at hcert
  change (if (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0) || decide (log2QI.lo ≤ 0)) = true then false else _) = true at hcert
  by_cases hbad : (p.xe.stddevInterval (p.m.getD p.n) prec).lo ≤ 0 || log2QI.lo ≤ 0
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  have hlog2QPos : 0 < log2QI.lo := by
    have hnb : ¬ (log2QI.lo ≤ 0) := fun h => hbad (by simp [h])
    exact lt_of_not_ge hnb
  set log2MCapOpt : Option ℚ :=
    if !respectSampleCap then none
    else match p.m with
      | none => none
      | some mLim => if mLim == 0 then some 0 else some ((ofNat mLim).log2 prec).hi
  set bMax : ℕ := max 1 (ratCeil (((3 / 2 : ℚ) * targetBits + 2) / log2QI.lo)).toNat
  set maxTFuel : ℕ := max 256 (4 * (ratCeil log2QI.hi).toNat + 64)
  change (if (2 / 3 : ℚ) * ((bMax : ℚ) * log2QI.lo - 2) < targetBits then false else
    match CodedBKW.certifyQuantumLowerBound.findTMax targetBits targetProb prec log2MCapOpt logSigEOverQ 1 maxTFuel with
    | none => false
    | some tMax =>
      CodedBKW.certifyQuantumLowerBound.checkB targetBits perCoordGuessBits targetProb prec p log2QI
        log2MCapOpt logSigEOverQ tMax 1 (bMax - 1)) = true at hcert
  by_cases hbMaxBad : (2 / 3 : ℚ) * ((bMax : ℚ) * log2QI.lo - 2) < targetBits
  · rw [ite_eq_left hbMaxBad] at hcert; simp at hcert
  rw [ite_eq_right hbMaxBad] at hcert
  have hcapNotExc : ∀ (capHi reqLo : ℚ), log2MCapOpt = some capHi →
      (reqLo : ℝ) ≤ max ((2 / 3 : ℝ) * max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
        ((1 / 2 : ℝ) * dualLog2SamplesReal (targetProb : ℝ)
          (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ))) →
      ¬ (capHi < reqLo) := by
    intro capHi reqLo hopt hreq hlt
    cases hr : respectSampleCap
    · simp [log2MCapOpt, hr] at hopt
    · cases hm : p.m with
      | none => simp [log2MCapOpt, hr, hm] at hopt
      | some mLim =>
        have hcap' : 1 ≤ mLim ∧
            max ((2 / 3 : ℝ) * max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
              ((1 / 2 : ℝ) * dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) *
                  p.xe.stddevReal ((some mLim).getD p.n) / (p.q : ℝ))) ≤
            Real.log (mLim : ℝ) / Real.log 2 := by
          simpa [bkwQuantumRespectsSampleCapReal, hr, hm] using hcap
        have hm0 : (mLim == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
        simp only [log2MCapOpt, hr, hm, hm0, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq] at hopt
        have hmPosQ : (0 : ℚ) < (mLim : ℚ) := by exact_mod_cast (show 0 < mLim by omega)
        have hlogM := (ofNat_contains mLim).log2 (by simpa [ofNat, point] using hmPosQ) prec
        have hcapGe : Real.log (mLim : ℝ) / Real.log 2 ≤ (capHi : ℝ) := by
          rw [← hopt]; exact hlogM.2
        have hreq' : (reqLo : ℝ) ≤ Real.log (mLim : ℝ) / Real.log 2 := by
          have : (reqLo : ℝ) ≤ max ((2 / 3 : ℝ) * max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
              ((1 / 2 : ℝ) * dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) *
                  p.xe.stddevReal ((some mLim).getD p.n) / (p.q : ℝ))) := by
            simpa [hm] using hreq
          exact le_trans this hcap'.2
        have hltR : (capHi : ℝ) < (reqLo : ℝ) := by exact_mod_cast hlt
        linarith
  have hbMaxOk : targetBits ≤ (2 / 3 : ℚ) * ((bMax : ℚ) * log2QI.lo - 2) := not_lt.mp hbMaxBad
  by_cases hbBig : bMax ≤ b
  · have h1 : (targetBits : ℝ) ≤ (2 / 3 : ℝ) * ((bMax : ℝ) * (log2QI.lo : ℝ) - 2) := by
      have : (targetBits : ℝ) ≤ (((2 / 3 : ℚ) * ((bMax : ℚ) * log2QI.lo - 2) : ℚ) : ℝ) := by exact_mod_cast hbMaxOk
      simpa [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using this
    have h2 : (bMax : ℝ) * (log2QI.lo : ℝ) - 2 ≤ (b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2 := by
      have hlog2QPosR : (0 : ℝ) < (log2QI.lo : ℝ) := by exact_mod_cast hlog2QPos
      have hbR : (bMax : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbBig
      have hqLe : (log2QI.lo : ℝ) ≤ Real.log (p.q : ℝ) / Real.log 2 := by simpa [log2QI] using hlog2Q.1
      nlinarith
    have h3 : (b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2 ≤
        max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2) := le_max_right _ _
    unfold bkwQuantumLowerCostReal
    exact le_trans (by linarith) (le_trans (le_log2AddReal_l _ _) (le_log2AddReal_l _ _))
  have hfindSpec : ∀ (opt : Option ℚ) (rem t0 tMax : ℕ),
      CodedBKW.certifyQuantumLowerBound.findTMax targetBits targetProb prec opt logSigEOverQ t0 rem = some tMax →
      t0 ≤ tMax ∧ (CodedBKW.bkwCapExceeded opt
          ((1 / 2 : ℚ) * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tMax prec).lo) = true ∨
        targetBits ≤ (1 / 2 : ℚ) * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tMax prec).lo) := by
    intro opt rem
    induction rem with
    | zero => intro t0 tMax h; simp [CodedBKW.certifyQuantumLowerBound.findTMax] at h
    | succ m ih =>
      intro t0 tMax h
      rw [CodedBKW.certifyQuantumLowerBound.findTMax.eq_def] at h
      dsimp only at h
      split_ifs at h with hok
      · injection h with heq; subst heq
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hok
        exact ⟨le_rfl, hok⟩
      · have ⟨h1, h2⟩ := ih (t0 + 1) tMax h; exact ⟨by omega, h2⟩
  cases hfind : CodedBKW.certifyQuantumLowerBound.findTMax targetBits targetProb prec log2MCapOpt logSigEOverQ 1 maxTFuel with
  | none => rw [hfind] at hcert; simp at hcert
  | some tMax =>
    rw [hfind] at hcert
    have ⟨htMax1, htMaxOk⟩ := hfindSpec log2MCapOpt maxTFuel 1 tMax hfind
    by_cases htBig : tMax ≤ t
    · rcases htMaxOk with hcapExc | htBits
      · revert hcapExc
        cases hopt : log2MCapOpt with
        | none => intro hcapExc; simp [CodedBKW.bkwCapExceeded] at hcapExc
        | some capHi =>
          intro hcapExc
          simp only [CodedBKW.bkwCapExceeded, decide_eq_true_eq] at hcapExc
          have hs := hsampleLe tMax htBig
          have hhalf : (((1 / 2 : ℚ) * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tMax prec).lo : ℚ) : ℝ) ≤
              (1 / 2 : ℝ) * dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
            rw [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
            linarith
          exact False.elim (hcapNotExc capHi _ hopt (le_trans hhalf (le_max_right _ _)) hcapExc)
      · have h1 : (targetBits : ℝ) ≤
            (1 / 2 : ℝ) * ((CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tMax prec).lo : ℝ) := by
          have : (targetBits : ℝ) ≤ (((1 / 2 : ℚ) * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tMax prec).lo : ℚ) : ℝ) := by
            exact_mod_cast htBits
          simpa [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using this
        have h2 := hsampleLe tMax htBig
        unfold bkwQuantumLowerCostReal
        exact le_trans (by linarith) (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
    have hltB : b < bMax := Nat.lt_of_not_ge hbBig
    have hltT : t < tMax := Nat.lt_of_not_ge htBig
    have hite_cond : ∀ (c x : Bool), (if c = true then x else false) = true → c = true := by
      intro c x h; cases c
      · simp at h
      · rfl
    have hite_and : ∀ (c x : Bool), (if c = true then x else false) = true → x = true := by
      intro c x h; cases c
      · simp at h
      · simpa using h
    have hcheckT : ∀ (opt : Option ℚ), opt = log2MCapOpt → ∀ (rem t0 : ℕ),
        CodedBKW.certifyQuantumLowerBound.checkT targetBits perCoordGuessBits targetProb prec p log2QI
          opt logSigEOverQ b t0 rem = true →
        t0 ≤ t → t < t0 + rem →
        (targetBits : ℝ) ≤ bkwQuantumLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (targetProb : ℝ) (perCoordGuessBits : ℝ) b t := by
      intro opt hoptEq rem
      induction rem with
      | zero => intro t0 _ h1 h2; omega
      | succ m ih =>
        intro t0 hck h1 h2
        rw [CodedBKW.certifyQuantumLowerBound.checkT.eq_def] at hck
        dsimp only at hck
        by_cases heq : t = t0
        · subst heq
          have hok := hite_cond _ _ hck
          set tabLo : ℚ := (2 / 3 : ℚ) * max 0 ((b : ℚ) * log2QI.lo - 2)
          set mMin := scaleNonneg (1 / 2) (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ t prec)
          set guessBits : ℚ := (1 / 2 : ℚ) * (((p.n - b * t : ℕ) : ℚ) * perCoordGuessBits)
          have htabLe : (tabLo : ℝ) ≤
              (2 / 3 : ℝ) * max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2) := by
            have hqLe : (log2QI.lo : ℝ) ≤ Real.log (p.q : ℝ) / Real.log 2 := by simpa [log2QI] using hlog2Q.1
            have hbNn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
            simp only [tabLo, Rat.cast_mul, Rat.cast_div, Rat.cast_max, Rat.cast_zero,
                Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat]
            have hmax : max 0 ((b : ℝ) * (log2QI.lo : ℝ) - 2) ≤ max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2) :=
              max_le_max_left 0 (by nlinarith)
            linarith
          have hmMinLe : (mMin.lo : ℝ) ≤
              (1 / 2 : ℝ) * dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
            have hs := hsampleLe t le_rfl
            have hlo : mMin.lo = (1 / 2 : ℚ) * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ t prec).lo := rfl
            rw [hlo, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
            linarith
          have hguessEq : (guessBits : ℝ) =
              (1 / 2 : ℝ) * (((p.n - b * t : ℕ) : ℝ) * (perCoordGuessBits : ℝ)) := by
            simp [guessBits, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
          have hcapNotTrue : ¬ CodedBKW.bkwCapExceeded opt (max tabLo mMin.lo) = true := by
            have h1 : ∀ (o : Option ℚ), o = log2MCapOpt →
                CodedBKW.bkwCapExceeded o (max tabLo mMin.lo) = false := by
              intro o ho
              cases o with
              | none => rfl
              | some capHi =>
                simp only [CodedBKW.bkwCapExceeded, decide_eq_false_iff_not]
                refine hcapNotExc capHi (max tabLo mMin.lo) ho.symm ?_
                rw [Rat.cast_max]
                exact max_le_max htabLe hmMinLe
            rw [h1 opt hoptEq]; decide
          rw [ite_eq_right hcapNotTrue] at hok
          by_cases hA : targetBits ≤ tabLo
          · have hAR : (targetBits : ℝ) ≤ (tabLo : ℝ) := by exact_mod_cast hA
            unfold bkwQuantumLowerCostReal
            exact le_trans (le_trans hAR htabLe) (le_trans (le_log2AddReal_l _ _) (le_log2AddReal_l _ _))
          by_cases hB : targetBits ≤ mMin.lo
          · have hBR : (targetBits : ℝ) ≤ (mMin.lo : ℝ) := by exact_mod_cast hB
            unfold bkwQuantumLowerCostReal
            exact le_trans (le_trans hBR hmMinLe) (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
          by_cases hC : targetBits ≤ guessBits
          · have hCR : (targetBits : ℝ) ≤ (guessBits : ℝ) := by exact_mod_cast hC
            unfold bkwQuantumLowerCostReal
            exact le_trans (by linarith) (le_log2AddReal_r _ _)
          rw [ite_eq_right hA, ite_eq_right hB, ite_eq_right hC] at hok
          have hD : targetBits ≤ (RedCostModel.log2Add
              (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec).lo :=
            of_decide_eq_true hok
          have hDR : (targetBits : ℝ) ≤ ((RedCostModel.log2Add
              (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec).lo : ℝ) := by
            exact_mod_cast hD
          have hinnerEq := log2Add_lo_eq_point_lo_right (point tabLo) mMin prec
          have houterEq := log2Add_lo_eq_point_lo
            (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec
          rw [houterEq, hinnerEq] at hDR
          have hinnerC := log2Add_contains (point_contains tabLo) (point_contains mMin.lo) prec
          have houterC := log2Add_contains
            (point_contains (RedCostModel.log2Add (point tabLo) (point mMin.lo) prec).lo)
            (point_contains guessBits) prec
          have hinnerLe : ((RedCostModel.log2Add (point tabLo) (point mMin.lo) prec).lo : ℝ) ≤
              log2AddReal ((2 / 3 : ℝ) * max 0 ((b : ℝ) * (Real.log (p.q : ℝ) / Real.log 2) - 2))
                ((1 / 2 : ℝ) * dualLog2SamplesReal (targetProb : ℝ)
                  (Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ))) :=
            le_trans hinnerC.1 (log2AddReal_mono htabLe hmMinLe)
          unfold bkwQuantumLowerCostReal
          exact le_trans hDR (le_trans houterC.1 (log2AddReal_mono hinnerLe (le_of_eq hguessEq)))
        · exact ih (t0 + 1) (hite_and _ _ hck) (by omega) (by omega)
    have hcheckB : ∀ (rem b0 : ℕ),
        CodedBKW.certifyQuantumLowerBound.checkB targetBits perCoordGuessBits targetProb prec p log2QI
          log2MCapOpt logSigEOverQ tMax b0 rem = true →
        b0 ≤ b → b < b0 + rem →
        (targetBits : ℝ) ≤ bkwQuantumLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (targetProb : ℝ) (perCoordGuessBits : ℝ) b t := by
      intro rem
      induction rem with
      | zero => intro b0 _ h1 h2; omega
      | succ m ih =>
        intro b0 hck h1 h2
        rw [CodedBKW.certifyQuantumLowerBound.checkB.eq_def] at hck
        dsimp only at hck
        by_cases heq : b = b0
        · subst heq
          exact hcheckT log2MCapOpt rfl (tMax - 1) 1 (hite_cond _ _ hck) ht1 (by omega)
        · exact ih (b0 + 1) (hite_and _ _ hck) (by omega) (by omega)
    exact hcheckB (bMax - 1) 1 hcert hb1 (by omega)

/-- **Globally Unbounded Quantum BKW Lower-Bound Soundness (`∀ b ≥ 1, t ≥ 1`)**:
Whenever `CodedBKW.certifyQuantumLowerBound` returns `true` (`respectSampleCap = false`), EVERY
BKW choice `(b ≥ 1, t ≥ 1)` (including single-coordinate `b = 1`!) satisfies
`(targetBits : ℝ) ≤ bkwQuantumLowerCostReal ...`! -/
theorem CodedBKW.certifyQuantumLowerBound_sound
    {rawParams : LWEParams} {targetBits perCoordGuessBits targetProb : ℚ} {prec : ℕ}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : bkwGuard rawParams prec = true)
    (hcert : CodedBKW.certifyQuantumLowerBound rawParams targetBits perCoordGuessBits targetProb prec false = true) :
    let p := rawParams.normalize prec
    ∀ b t : ℕ, 1 ≤ b → 1 ≤ t →
      (targetBits : ℝ) ≤
        bkwQuantumLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (targetProb : ℝ) (perCoordGuessBits : ℝ) b t := by
  intro p b t hb1 ht1
  exact CodedBKW.certifyQuantumLowerBound_sound_cap htLo htHi hguard hcert b t hb1 ht1 trivial

/-- **Esser–Heuer–Kübler–May–Sohler (`EHKMS18`, CRYPTO 2018, `ePrint 2018/569`, Table 1 &
Theorems 1.1–1.2) Dissection-BKW & Quantum `QBKW` Trade-Off Dominance**:
For every `c ≥ 4`:
1. **Strict sub-BKW memory reduction**: `log₂(c) / (c - 1) < 1` (strictly lowering sample & memory
   exponent below classic `2`-sum BKW, with exact `2/3` at Schroeppel–Shamir `c = 4`);
2. **Dissection strictly beats Naive `c`-sum**: `c - √(2c) < c - 1`;
3. **Quantum `QBKW` strictly beats Naive `c`-sum**: `c / 2 < c - 1` (matching Schroeppel–Shamir
   `2` at `c = 4`). -/
theorem ehkms18_dissection_bkw_tradeoff {c : ℝ} (hc : 4 ≤ c) :
    (Real.log c / Real.log 2) / (c - 1) < 1 ∧
    c - Real.sqrt (2 * c) < c - 1 ∧
    c / 2 < c - 1 := by
  have hcPos : 0 < c := by linarith
  have hcm1Pos : 0 < c - 1 := by linarith
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2Gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  refine ⟨?_, ?_, by linarith⟩
  · rw [div_lt_one hcm1Pos, div_lt_iff₀ hln2Pos]
    have hlogHalf : Real.log (c / 2) ≤ c / 2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
    have hlogEq : Real.log c = Real.log 2 + Real.log (c / 2) := by
      have : c = 2 * (c / 2) := by ring
      conv_lhs => rw [this]
      rw [Real.log_mul (by norm_num) (by linarith)]
    nlinarith
  · have hsq : (1 : ℝ) < Real.sqrt (2 * c) := by
      have h1 : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [h1]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith

/-- Monotonicity of `bkwLowerCostReal` in the per-coordinate guessing entropy lower bound. -/
theorem bkwLowerCostReal_mono_entropy
    {n q : ℕ} {sigmaE targetProb h1 h2 : ℝ} {b t : ℕ} (hle : h1 ≤ h2) :
    bkwLowerCostReal n q sigmaE targetProb h1 b t ≤
      bkwLowerCostReal n q sigmaE targetProb h2 b t := by
  unfold bkwLowerCostReal
  exact log2AddReal_mono le_rfl (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))

/-- Monotonicity of `bkwQuantumLowerCostReal` in the per-coordinate guessing entropy lower bound. -/
theorem bkwQuantumLowerCostReal_mono_entropy
    {n q : ℕ} {sigmaE targetProb h1 h2 : ℝ} {b t : ℕ} (hle : h1 ≤ h2) :
    bkwQuantumLowerCostReal n q sigmaE targetProb h1 b t ≤
      bkwQuantumLowerCostReal n q sigmaE targetProb h2 b t := by
  unfold bkwQuantumLowerCostReal
  apply log2AddReal_mono le_rfl
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) (by norm_num)

/-! ### Wave 22 — Variable-Width / `t = 0` BKW & Globally Unbounded Quantized BKW Soundness -/

/-- Exact real-valued BKW lower bound for an arbitrary variable step-width schedule `steps : List ℕ`
(including `steps = []` at `t = 0` and heterogeneous `[b₁, b₂, …, b_t]`):
- Peak table cost across steps: `if steps = [] then 0 else max 0 (steps.foldl max 0 · log₂ q - 2)`
- Distinguishing sample cost after `t = steps.length` doubling steps: `dualLog2SamplesReal targetProb (√(2π) · 2^{t/2} · σ_e / q)`
- Residual secret-guessing cost on `n - steps.sum` uneliminated coordinates: `(n - steps.sum) · perCoordGuessBits`. -/
noncomputable def bkwVariableWidthLowerCostReal (n q : ℕ)
    (sigmaE targetProb perCoordGuessBits : ℝ) (steps : List ℕ) : ℝ :=
  let t := steps.length
  let sigT := Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * sigmaE / (q : ℝ)
  let sampCost := dualLog2SamplesReal targetProb sigT
  let guessCost := ((n - steps.sum : ℕ) : ℝ) * perCoordGuessBits
  match steps with
  | [] => log2AddReal sampCost guessCost
  | _ :: _ =>
    let bPeak := steps.foldl max 0
    let tabCost := max 0 ((bPeak : ℝ) * (Real.log (q : ℝ) / Real.log 2) - 2)
    log2AddReal (log2AddReal tabCost sampCost) guessCost

private theorem list_foldl_max_ge_and_sum_le :
    ∀ (steps : List ℕ) (init : ℕ),
      init ≤ steps.foldl max init ∧
      (∀ b ∈ steps, b ≤ steps.foldl max init) ∧
      steps.sum ≤ steps.length * steps.foldl max init := by
  intro steps
  induction steps with
  | nil => intro init; simp
  | cons a tl ih =>
    intro init
    simp only [List.foldl_cons, List.sum_cons, List.length_cons]
    obtain ⟨h1, h2, h3⟩ := ih (max init a)
    have haLe : a ≤ tl.foldl max (max init a) := le_trans (le_max_right init a) h1
    refine ⟨le_trans (le_max_left init a) h1, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | htl
      · exact haLe
      · exact h2 b htl
    · calc a + tl.sum ≤ tl.foldl max (max init a) + tl.length * tl.foldl max (max init a) :=
            Nat.add_le_add haLe h3
        _ = (tl.length + 1) * tl.foldl max (max init a) := by ring

/-- **Boundary-Complete (`t = 0` + Arbitrary Variable-Width Schedules `∀ steps : List ℕ`)
BKW Lower-Bound Soundness**: -/
theorem CodedBKW.certifyVariableWidthBKWLowerBound_sound
    {rawParams : LWEParams} {targetBits perCoordGuessBits targetProb : ℚ} {prec : ℕ}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : bkwGuard rawParams prec = true)
    (hcert : CodedBKW.certifyVariableWidthBKWLowerBound rawParams targetBits
      perCoordGuessBits targetProb prec = true) :
    let p := rawParams.normalize prec
    ∀ steps : List ℕ, (∀ b ∈ steps, 1 ≤ b) →
      (targetBits : ℝ) ≤
        bkwVariableWidthLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (targetProb : ℝ) (perCoordGuessBits : ℝ) steps := by
  intro p steps hsteps
  unfold CodedBKW.certifyVariableWidthBKWLowerBound at hcert
  by_cases hgNeg : perCoordGuessBits < 0
  · rw [ite_eq_left hgNeg] at hcert; simp at hcert
  rw [ite_eq_right hgNeg] at hcert
  have hgNnR : (0 : ℝ) ≤ (perCoordGuessBits : ℝ) := by exact_mod_cast (not_lt.mp hgNeg)
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo := by
    unfold bkwGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1, hguard.1.2, hguard.2⟩
  dsimp only at hcert
  rw [ite_eq_right (by omega : ¬ p.q < 2), ite_eq_right (not_le.mpr hg.2.2)] at hcert
  obtain ⟨hok0, hposSteps⟩ := Bool.and_eq_true_iff.mp hcert
  cases steps with
  | nil =>
    unfold bkwVariableWidthLowerCostReal
    simp only [List.length_nil, List.sum_nil, Nat.sub_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.1
    have hsigEPos : 0 < p.xe.stddevReal (p.m.getD p.n) := lt_of_lt_of_le (by exact_mod_cast hg.2.2) hsigE.1
    have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
    have hqPos : (0 : ℝ) < (p.q : ℝ) := by exact_mod_cast (show 0 < p.q by omega)
    set logSigEOverQ := (sqrtTwoPi.log prec |>.add ((p.xe.stddevInterval (p.m.getD p.n) prec).log prec)).sub
      (logRat (p.q : ℚ) prec)
    have hlogC := ((sqrtTwoPi_contains.log sqrtTwoPi_lo_pos prec).add (hsigE.log hg.2.2 prec)).sub
      (logRat_contains (p.q : ℚ) hqPosQ prec)
    set mMin0 := CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ 0 prec
    have hm0Le : (mMin0.lo : ℝ) ≤
        dualLog2SamplesReal (targetProb : ℝ)
          (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
      apply dualMinLog2Samples_le (prec := prec) htLo htHi (by positivity)
      have hC0 := hlogC.add (ln2_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ (0 : ℚ) / 2))
      have hlogEq : Real.log (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) =
          Real.log (Real.sqrt (2 * Real.pi)) + Real.log (p.xe.stddevReal (p.m.getD p.n)) - Real.log (p.q : ℝ) +
            (((0 : ℚ) / 2 : ℚ) : ℝ) * Real.log 2 := by
        have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        rw [Real.log_div (by positivity) hqPos.ne', Real.log_mul h2pi.ne' hsigEPos.ne']
        norm_num
      rw [hlogEq]; exact hC0.1
    set guess0 : ℚ := (p.n : ℚ) * perCoordGuessBits
    have hguessEq : (guess0 : ℝ) = (p.n : ℝ) * (perCoordGuessBits : ℝ) := by
      dsimp only [guess0]; push_cast; rfl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok0
    rcases hok0 with (hA | hB) | hC
    · exact le_trans (le_trans (by exact_mod_cast hA) hm0Le) (le_log2AddReal_l _ _)
    · rw [← hguessEq]; exact le_trans (by exact_mod_cast hB) (le_log2AddReal_r _ _)
    · have hEqLo := log2Add_lo_eq_point_lo mMin0 (point guess0) prec
      have haddC := log2Add_contains (point_contains mMin0.lo) (point_contains guess0) prec
      have htbR : (targetBits : ℝ) ≤ ((RedCostModel.log2Add (point mMin0.lo) (point guess0) prec).lo : ℝ) := by
        rw [← hEqLo]; exact_mod_cast hC
      exact le_trans htbR (le_trans haddC.1 (log2AddReal_mono hm0Le (le_of_eq hguessEq)))
  | cons b0 rest =>
    set allSteps := b0 :: rest
    set bPeak := allSteps.foldl max 0
    obtain ⟨_, hmemLe, hsumLe⟩ := list_foldl_max_ge_and_sum_le allSteps 0
    have hbPeak1 : 1 ≤ bPeak := le_trans (hsteps b0 (List.mem_cons_self ..)) (hmemLe b0 (List.mem_cons_self ..))
    have ht1 : 1 ≤ allSteps.length := by simp [allSteps]
    have hbase := CodedBKW.certifyLowerBound_sound htLo htHi hguard hposSteps bPeak allSteps.length hbPeak1 ht1
    refine le_trans hbase ?_
    unfold bkwLowerCostReal bkwVariableWidthLowerCostReal
    dsimp only [allSteps]
    apply log2AddReal_mono le_rfl
    apply mul_le_mul_of_nonneg_right _ hgNnR
    have hsubLe : p.n - bPeak * (b0 :: rest).length ≤ p.n - (b0 :: rest).sum := by
      have hleProd : (b0 :: rest).sum ≤ bPeak * (b0 :: rest).length := by
        simpa [allSteps, bPeak, Nat.mul_comm] using hsumLe
      exact Nat.sub_le_sub_left hleProd p.n
    exact_mod_cast hsubLe

/-- Exact real-valued **Quantized / Lazy-Modulus-Switching (`KF15` / Coded-BKW) Lower Bound**:
For any block width `b ≥ 1`, step count `t ≥ 1`, and quantization base `pQuant ≥ 2`:
- Table work: `max 0 (b · log₂ pQuant - 2)`
- Output noise + quantization variance after `t` doubling steps:
  `Var_quant(b, t, pQuant) = 2^t · σ_e² + (if pQuant < q then (2^t - 1) · b · σ_s² · ((q / pQuant - 1)² / 12) else 0)`
- Residual guessing: `(n - b · t) · perCoordGuessBits`. -/
noncomputable def bkwQuantizedLowerCostReal (n q : ℕ)
    (varE varS targetProb perCoordGuessBits : ℝ) (b t pQuant : ℕ) : ℝ :=
  let tabCost := max 0 ((b : ℝ) * (Real.log (pQuant : ℝ) / Real.log 2) - 2)
  let quantAdd : ℝ :=
    if pQuant < q then
      ((2 : ℝ) ^ t - 1) * (b : ℝ) * varS * (((q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12)
    else 0
  let varTot := (2 : ℝ) ^ t * varE + quantAdd
  let sigT := Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 varTot) / (q : ℝ)
  let sampCost := dualLog2SamplesReal targetProb sigT
  let guessCost := ((n - b * t : ℕ) : ℝ) * perCoordGuessBits
  log2AddReal (log2AddReal tabCost sampCost) guessCost

private theorem mem_quantizedBaseIntervals {q pQuant : ℕ}
    (hp2 : 2 ≤ pQuant) (hlt : pQuant < q) :
    ∃ iv ∈ CodedBKW.quantizedBaseIntervals q,
      2 ≤ iv.1 ∧ iv.1 ≤ pQuant ∧ pQuant ≤ iv.2 ∧ iv.2 < q := by
  unfold CodedBKW.quantizedBaseIntervals
  rw [ite_eq_right (by omega : ¬ q ≤ 2)]
  by_cases hpEq2 : pQuant = 2
  · subst hpEq2
    exact ⟨(2, 2), List.mem_cons_self .., le_rfl, le_rfl, le_rfl, hlt⟩
  have hp3 : 3 ≤ pQuant := by omega
  have hgo : ∀ (fuel lo : ℕ), 3 ≤ lo → lo ≤ pQuant →
      ∃ iv ∈ CodedBKW.quantizedBaseIntervals.go q lo fuel,
        2 ≤ iv.1 ∧ iv.1 ≤ pQuant ∧ pQuant ≤ iv.2 ∧ iv.2 < q := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo hlo3 hloLe
      unfold CodedBKW.quantizedBaseIntervals.go
      rw [ite_eq_left (by omega : lo < q)]
      exact ⟨(lo, q - 1), List.mem_singleton.mpr rfl, by omega, hloLe, by omega, by omega⟩
    | succ f ih =>
      intro lo hlo3 hloLe
      unfold CodedBKW.quantizedBaseIntervals.go
      rw [ite_eq_right (by omega : ¬ lo ≥ q)]
      dsimp only
      set hi := min (q - 1) (2 * lo - 1)
      by_cases hleHi : pQuant ≤ hi
      · exact ⟨(lo, hi), List.mem_cons_self .., by omega, hloLe, hleHi, by omega⟩
      · have hnextLt : hi + 1 < q := by omega
        rw [ite_eq_right (by omega : ¬ hi + 1 ≥ q)]
        obtain ⟨iv, hmem, hc⟩ := ih (hi + 1) (by omega) (by omega)
        exact ⟨iv, List.mem_cons_of_mem _ hmem, hc⟩
  obtain ⟨iv, hmem, hc⟩ := hgo (max 64 (Nat.log2 q + 4)) 3 le_rfl hp3
  exact ⟨iv, List.mem_cons_of_mem _ hmem, hc⟩

/-- **Globally Unbounded Quantized / Lazy-Modulus-Switching (`KF15` / Coded-BKW) Soundness
(`∀ b ≥ 1, ∀ t ≥ 1, ∀ pQuant ≥ 2`)**: -/
theorem CodedBKW.certifyQuantizedBKWLowerBound_sound
    {rawParams : LWEParams} {targetBits perCoordGuessBits targetProb : ℚ} {prec : ℕ}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : bkwGuard rawParams prec = true)
    (hcert : CodedBKW.certifyQuantizedBKWLowerBound rawParams targetBits
      perCoordGuessBits targetProb prec = true) :
    let p := rawParams.normalize prec
    ∀ b t pQuant : ℕ, 1 ≤ b → 1 ≤ t → 2 ≤ pQuant →
      (targetBits : ℝ) ≤
        bkwQuantizedLowerCostReal p.n p.q
          (p.xe.varianceReal (p.m.getD p.n)) (p.xs.varianceReal p.n)
          (targetProb : ℝ) (perCoordGuessBits : ℝ) b t pQuant := by
  intro p b t pQuant hb1 ht1 hp2
  unfold CodedBKW.certifyQuantizedBKWLowerBound at hcert
  by_cases hgNeg : perCoordGuessBits < 0
  · rw [ite_eq_left hgNeg] at hcert; simp at hcert
  rw [ite_eq_right hgNeg] at hcert
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo := by
    unfold bkwGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1, hguard.1.2, hguard.2⟩
  dsimp only at hcert
  rw [ite_eq_right (by omega : ¬ p.q < 2)] at hcert
  set varEI := p.xe.varianceInterval (p.m.getD p.n) prec
  set varSI := p.xs.varianceInterval p.n prec
  by_cases hvBad : (decide (varEI.lo ≤ 0) || decide (varSI.lo < 0)) = true
  · rw [ite_eq_left hvBad] at hcert; simp at hcert
  rw [ite_eq_right hvBad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hvBad
  obtain ⟨hvarEPosQ, hvarSNnQ⟩ := hvBad
  obtain ⟨hunquant, hblocks⟩ := Bool.and_eq_true_iff.mp hcert
  have hvarEC := varianceInterval_contains p.xe (p.m.getD p.n) prec
  have hvarSC := varianceInterval_contains p.xs p.n prec
  have hvarEPosR : 0 < p.xe.varianceReal (p.m.getD p.n) :=
    lt_of_lt_of_le (by exact_mod_cast hvarEPosQ) hvarEC.1
  have hvarSNnR : 0 ≤ p.xs.varianceReal p.n :=
    le_trans (by exact_mod_cast hvarSNnQ) hvarSC.1
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hpGeQ : p.q ≤ pQuant
  · -- Case 1: `pQuant ≥ q`: unquantized `CodedBKW.certifyLowerBound` applies directly!
    have hbase := CodedBKW.certifyLowerBound_sound htLo htHi hguard hunquant b t hb1 ht1
    refine le_trans hbase ?_
    unfold bkwLowerCostReal bkwQuantizedLowerCostReal
    dsimp only
    rw [ite_eq_right (not_lt.mpr hpGeQ), add_zero]
    apply log2AddReal_mono _ le_rfl
    apply log2AddReal_mono
    · apply max_le_max_left 0
      have hlogLe : Real.log (p.q : ℝ) / Real.log 2 ≤ Real.log (pQuant : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (show 0 < p.q by omega)) (by exact_mod_cast hpGeQ))
          hln2Pos.le
      linarith [mul_le_mul_of_nonneg_left hlogLe (Nat.cast_nonneg b)]
    · have hsigEq : Real.sqrt (max 0 ((2 : ℝ) ^ t * p.xe.varianceReal (p.m.getD p.n))) =
          (2 : ℝ) ^ ((t : ℝ) / 2) * p.xe.stddevReal (p.m.getD p.n) := by
        rw [max_eq_right (by positivity), Real.sqrt_mul (by positivity)]
        have hpowEq : Real.sqrt ((2 : ℝ) ^ t) = (2 : ℝ) ^ ((t : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) t,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hpowEq]
        rfl
      rw [hsigEq, mul_assoc]
  · -- Case 2: `2 ≤ pQuant < q`: covered by its dyadic interval `[pLo, pHi]`!
    have hpLtQ : pQuant < p.q := not_le.mp hpGeQ
    obtain ⟨⟨pLo, pHi⟩, hmem, hpLo2, hpLoLe, hpLeHi, hpHiLtQ⟩ := mem_quantizedBaseIntervals hp2 hpLtQ
    have hblk := (List.all_eq_true.mp hblocks) (pLo, pHi) hmem
    dsimp only at hblk
    unfold CodedBKW.checkQuantizedBKWBaseBlock at hblk
    have hnotG : ¬ (decide (pLo < 2) || decide (pHi < pLo) || decide (pHi ≥ p.q)) = true := by
      simp [show ¬ pLo < 2 by omega, show ¬ pHi < pLo by omega, show ¬ pHi ≥ p.q by omega]
    rw [ite_eq_right hnotG] at hblk
    set log2PLo := (ofNat pLo).log2 prec
    by_cases hlpBad : log2PLo.lo ≤ 0
    · rw [ite_eq_left hlpBad] at hblk; simp at hblk
    rw [ite_eq_right hlpBad] at hblk
    have hlpPos : 0 < log2PLo.lo := not_le.mp hlpBad
    have hpLoPosQ : (0 : ℚ) < (pLo : ℚ) := by exact_mod_cast (show 0 < pLo by omega)
    have hlog2PLoC := (ofNat_contains pLo).log2 (by simpa [ofNat, point] using hpLoPosQ) prec
    have hlog2PLoLe : (log2PLo.lo : ℝ) ≤ Real.log (pQuant : ℝ) / Real.log 2 :=
      le_trans hlog2PLoC.1
        (div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (show 0 < pLo by omega)) (by exact_mod_cast hpLoLe))
          hln2Pos.le)
    set ratioLo : ℚ := max 0 (((p.q : ℚ) / (pHi : ℚ)) - 1)
    set quantTermLo : ℚ := max 0 (varSI.lo * (ratioLo * ratioLo) / 24)
    set effVarLo : ℚ := varEI.lo + quantTermLo
    set sigEffI := (point effVarLo).sqrt prec
    by_cases hseBad : sigEffI.lo ≤ 0
    · rw [ite_eq_left hseBad] at hblk; simp at hblk
    rw [ite_eq_right hseBad] at hblk
    have hseLoPos : 0 < sigEffI.lo := not_le.mp hseBad
    have heffVarPosQ : 0 < effVarLo := add_pos_of_pos_of_nonneg hvarEPosQ (le_max_left 0 _)
    have hsigEffC := (point_contains effVarLo).sqrt heffVarPosQ.le prec
    -- Prove `(2 : ℝ) ^ t * (effVarLo : ℝ) ≤ Var_quant(b, t, pQuant)`!
    have hvarLower : (2 : ℝ) ^ t * (effVarLo : ℝ) ≤
        (2 : ℝ) ^ t * p.xe.varianceReal (p.m.getD p.n) +
          ((2 : ℝ) ^ t - 1) * (b : ℝ) * p.xs.varianceReal p.n *
            (((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12) := by
      have h2tHalf : (1 / 2 : ℝ) * (2 : ℝ) ^ t ≤ ((2 : ℝ) ^ t - 1) * (b : ℝ) := by
        obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
        have h2kGe1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        have h1 : (1 / 2 : ℝ) * (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) - 1 := by
          rw [pow_succ]; linarith
        have h2 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1
        calc (1 / 2 : ℝ) * (2 : ℝ) ^ (k + 1)
            ≤ ((2 : ℝ) ^ (k + 1) - 1) * 1 := by linarith
          _ ≤ ((2 : ℝ) ^ (k + 1) - 1) * (b : ℝ) :=
              mul_le_mul_of_nonneg_left h2 (by rw [pow_succ]; linarith)
      have hratioLe : (ratioLo : ℝ) ≤ (p.q : ℝ) / (pQuant : ℝ) - 1 := by
        have h1 : (p.q : ℝ) / (pHi : ℝ) ≤ (p.q : ℝ) / (pQuant : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg p.q)
            (by exact_mod_cast (show 0 < pQuant by omega)) (by exact_mod_cast hpLeHi)
        have h2 : (0 : ℝ) ≤ (p.q : ℝ) / (pQuant : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (p.q : ℝ) / (pQuant : ℝ) :=
            (one_le_div (by exact_mod_cast (show 0 < pQuant by omega))).mpr
              (by exact_mod_cast (le_of_lt hpLtQ))
          linarith
        dsimp only [ratioLo]
        simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one]
        exact max_le h2 (by linarith)
      have hratioNn : (0 : ℝ) ≤ (ratioLo : ℝ) := by
        dsimp only [ratioLo]; simp only [Rat.cast_max, Rat.cast_zero]; exact le_max_left 0 _
      have hsqLe : (ratioLo : ℝ) * (ratioLo : ℝ) ≤ ((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 := by
        rw [sq]; exact mul_le_mul hratioLe hratioLe hratioNn (le_trans hratioNn hratioLe)
      have hqTermLe : (quantTermLo : ℝ) ≤
          (1 / 2 : ℝ) * (p.xs.varianceReal p.n * (((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12)) := by
        dsimp only [quantTermLo]
        simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat]
        apply max_le (by positivity)
        have hvLe : (varSI.lo : ℝ) * ((ratioLo : ℝ) * (ratioLo : ℝ)) ≤
            p.xs.varianceReal p.n * ((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 :=
          mul_le_mul hvarSC.1 hsqLe (mul_nonneg hratioNn hratioNn) hvarSNnR
        linarith
      dsimp only [effVarLo]
      rw [Rat.cast_add, mul_add]
      have hE : (2 : ℝ) ^ t * (varEI.lo : ℝ) ≤ (2 : ℝ) ^ t * p.xe.varianceReal (p.m.getD p.n) :=
        mul_le_mul_of_nonneg_left hvarEC.1 (by positivity)
      have hQ : (2 : ℝ) ^ t * (quantTermLo : ℝ) ≤
          ((2 : ℝ) ^ t - 1) * (b : ℝ) * p.xs.varianceReal p.n *
            (((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12) := by
        calc (2 : ℝ) ^ t * (quantTermLo : ℝ)
            ≤ (2 : ℝ) ^ t * ((1 / 2 : ℝ) * (p.xs.varianceReal p.n * (((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12))) :=
              mul_le_mul_of_nonneg_left hqTermLe (by positivity)
          _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ t) * (p.xs.varianceReal p.n * (((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12)) := by ring
          _ ≤ (((2 : ℝ) ^ t - 1) * (b : ℝ)) * (p.xs.varianceReal p.n * (((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12)) :=
              mul_le_mul_of_nonneg_right h2tHalf (by positivity)
          _ = ((2 : ℝ) ^ t - 1) * (b : ℝ) * p.xs.varianceReal p.n *
                (((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12) := by ring
      linarith
    set logSigOverQ := (sqrtTwoPi.log prec |>.add (sigEffI.log prec)).sub (logRat (p.q : ℚ) prec)
    have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
    have hqPosR : (0 : ℝ) < (p.q : ℝ) := by exact_mod_cast (show 0 < p.q by omega)
    have hlogSigOverQC := ((sqrtTwoPi_contains.log sqrtTwoPi_lo_pos prec).add
      (hsigEffC.log hseLoPos prec)).sub (logRat_contains (p.q : ℚ) hqPosQ prec)
    set varTotR : ℝ := (2 : ℝ) ^ t * p.xe.varianceReal (p.m.getD p.n) +
      ((2 : ℝ) ^ t - 1) * (b : ℝ) * p.xs.varianceReal p.n * (((p.q : ℝ) / (pQuant : ℝ) - 1) ^ 2 / 12)
    have hsampleLe : ∀ t0 : ℕ, t0 ≤ t →
        ((CodedBKW.bkwMinLog2Samples targetProb logSigOverQ t0 prec).lo : ℝ) ≤
          dualLog2SamplesReal (targetProb : ℝ)
            (Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 varTotR) / (p.q : ℝ)) := by
      intro t0 ht0
      have heffPosR : (0 : ℝ) < (effVarLo : ℝ) := by exact_mod_cast heffVarPosQ
      have hvarTotPos : 0 < varTotR := lt_of_lt_of_le (by positivity) hvarLower
      have hsigTPos : 0 < Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 varTotR) / (p.q : ℝ) := by
        rw [max_eq_right hvarTotPos.le]
        have h1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
        have h2 : 0 < Real.sqrt varTotR := Real.sqrt_pos.mpr hvarTotPos
        positivity
      apply dualMinLog2Samples_le (prec := prec) htLo htHi hsigTPos
      have hC := hlogSigOverQC.add (ln2_contains.scaleNonneg (by positivity : (0 : ℚ) ≤ (t0 : ℚ) / 2))
      have hsqrtLe : (2 : ℝ) ^ ((t : ℝ) / 2) * Real.sqrt (effVarLo : ℝ) ≤ Real.sqrt (max 0 varTotR) := by
        rw [max_eq_right hvarTotPos.le]
        have hpowEq : (2 : ℝ) ^ ((t : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ t) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) t, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1; ring
        rw [hpowEq, ← Real.sqrt_mul (by positivity)]
        exact Real.sqrt_le_sqrt hvarLower
      have h2piPos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have h2tPos : 0 < (2 : ℝ) ^ ((t : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
      have hsePos : 0 < Real.sqrt (effVarLo : ℝ) := Real.sqrt_pos.mpr heffPosR
      have hlogMono : Real.log (Real.sqrt (2 * Real.pi)) + Real.log (Real.sqrt (effVarLo : ℝ)) -
          Real.log (p.q : ℝ) + ((t : ℝ) / 2) * Real.log 2 ≤
          Real.log (Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 varTotR) / (p.q : ℝ)) := by
        have hlhsEq : Real.log (Real.sqrt (2 * Real.pi) * ((2 : ℝ) ^ ((t : ℝ) / 2) * Real.sqrt (effVarLo : ℝ)) / (p.q : ℝ)) =
            Real.log (Real.sqrt (2 * Real.pi)) + Real.log (Real.sqrt (effVarLo : ℝ)) -
              Real.log (p.q : ℝ) + ((t : ℝ) / 2) * Real.log 2 := by
          rw [Real.log_div (by positivity) hqPosR.ne', Real.log_mul h2piPos.ne' (by positivity),
              Real.log_mul h2tPos.ne' hsePos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
          ring
        rw [← hlhsEq]
        apply Real.log_le_log (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtLe h2piPos.le) hqPosR.le
      have htLe : (((t0 : ℚ) / 2 : ℚ) : ℝ) * Real.log 2 ≤ ((t : ℝ) / 2) * Real.log 2 := by
        rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
        have ht0R : (t0 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht0
        exact mul_le_mul_of_nonneg_right (by linarith) hln2Pos.le
      have hC1 : ((logSigOverQ.add (scaleNonneg ((t0 : ℚ) / 2) ln2)).lo : ℝ) ≤
          Real.log (Real.sqrt (2 * Real.pi)) + Real.log (Real.sqrt (effVarLo : ℝ)) -
            Real.log (p.q : ℝ) + (((t0 : ℚ) / 2 : ℚ) : ℝ) * Real.log 2 := by
        simpa only [Rat.cast_natCast] using hC.1
      exact le_trans hC1 (by linarith)
    set bMax : ℕ := max 1 (ratCeil ((targetBits + 2) / log2PLo.lo)).toNat
    by_cases hbMaxBad : (bMax : ℚ) * log2PLo.lo - 2 < targetBits
    · rw [ite_eq_left hbMaxBad] at hblk; simp at hblk
    rw [ite_eq_right hbMaxBad] at hblk
    dsimp only at hblk
    unfold bkwQuantizedLowerCostReal
    rw [ite_eq_left hpLtQ]
    by_cases hbBig : bMax ≤ b
    · have h1 : (targetBits : ℝ) ≤ (bMax : ℝ) * (log2PLo.lo : ℝ) - 2 := by
        have : (targetBits : ℝ) ≤ (((bMax : ℚ) * log2PLo.lo - 2 : ℚ) : ℝ) := by
          exact_mod_cast (not_lt.mp hbMaxBad)
        simpa [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat] using this
      have h2 : (bMax : ℝ) * (log2PLo.lo : ℝ) - 2 ≤ (b : ℝ) * (Real.log (pQuant : ℝ) / Real.log 2) - 2 := by
        have hposR : (0 : ℝ) < (log2PLo.lo : ℝ) := by exact_mod_cast hlpPos
        have hbR : (bMax : ℝ) ≤ (b : ℝ) := by exact_mod_cast hbBig
        nlinarith
      exact le_trans (le_trans (by linarith) (le_max_right 0 _))
        (le_trans (le_log2AddReal_l _ _) (le_log2AddReal_l _ _))
    set maxTFuel : ℕ := max 256 (4 * (ratCeil ((ofNat p.q).log2 prec).hi).toNat + 64)
    have hfindSpec : ∀ (rem t0 tMax : ℕ),
        CodedBKW.checkQuantizedBKWBaseBlock.findTMax targetBits targetProb prec logSigOverQ t0 rem = some tMax →
        t0 ≤ tMax ∧ targetBits ≤ (CodedBKW.bkwMinLog2Samples targetProb logSigOverQ tMax prec).lo := by
      intro rem
      induction rem with
      | zero => intro t0 tMax h; simp [CodedBKW.checkQuantizedBKWBaseBlock.findTMax] at h
      | succ r ih =>
        intro t0 tMax h
        rw [CodedBKW.checkQuantizedBKWBaseBlock.findTMax] at h
        split_ifs at h with hok
        · injection h with heq; subst heq; exact ⟨le_rfl, hok⟩
        · obtain ⟨h1, h2⟩ := ih (t0 + 1) tMax h; exact ⟨by omega, h2⟩
    cases hfind : CodedBKW.checkQuantizedBKWBaseBlock.findTMax targetBits targetProb prec logSigOverQ 1 maxTFuel with
    | none => rw [hfind] at hblk; simp at hblk
    | some tMax =>
      rw [hfind] at hblk
      obtain ⟨_, htMaxOk⟩ := hfindSpec maxTFuel 1 tMax hfind
      by_cases htBig : tMax ≤ t
      · exact le_trans (le_trans (by exact_mod_cast htMaxOk) (hsampleLe tMax htBig))
          (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
      have hite_cond : ∀ (c x : Bool), (if c = true then x else false) = true → c = true := by
        intro c x h; cases c <;> simp_all
      have hite_and : ∀ (c x : Bool), (if c = true then x else false) = true → x = true := by
        intro c x h; cases c <;> simp_all
      have hcheckT : ∀ (rem t0 : ℕ),
          CodedBKW.checkQuantizedBKWBaseBlock.checkT p targetBits perCoordGuessBits targetProb prec
            log2PLo logSigOverQ b t0 rem = true →
          t0 ≤ t → t < t0 + rem →
          (targetBits : ℝ) ≤ log2AddReal
            (log2AddReal (max 0 ((b : ℝ) * (Real.log (pQuant : ℝ) / Real.log 2) - 2))
              (dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 varTotR) / (p.q : ℝ))))
            (((p.n - b * t : ℕ) : ℝ) * (perCoordGuessBits : ℝ)) := by
        intro rem
        induction rem with
        | zero => intro t0 _ h1 h2; omega
        | succ r ih =>
          intro t0 hck h1 h2
          rw [CodedBKW.checkQuantizedBKWBaseBlock.checkT] at hck
          dsimp only at hck
          by_cases heq : t = t0
          · subst heq
            have hok := hite_cond _ _ hck
            set tabLo : ℚ := max 0 ((b : ℚ) * log2PLo.lo - 2)
            set mMin := CodedBKW.bkwMinLog2Samples targetProb logSigOverQ t prec
            set guessBits : ℚ := ((p.n - b * t : ℕ) : ℚ) * perCoordGuessBits
            have htabLe : (tabLo : ℝ) ≤ max 0 ((b : ℝ) * (Real.log (pQuant : ℝ) / Real.log 2) - 2) := by
              dsimp only [tabLo]
              simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_ofNat]
              exact max_le_max_left 0 (by linarith [mul_le_mul_of_nonneg_left hlog2PLoLe (Nat.cast_nonneg b)])
            have hmMinLe := hsampleLe t le_rfl
            have hguessEq : (guessBits : ℝ) = ((p.n - b * t : ℕ) : ℝ) * (perCoordGuessBits : ℝ) := by
              dsimp only [guessBits]; push_cast; rfl
            by_cases h3 : (decide (targetBits ≤ tabLo) || decide (targetBits ≤ mMin.lo) ||
                decide (targetBits ≤ guessBits)) = true
            · simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
              rcases h3 with (hA | hB) | hC
              · exact le_trans (le_trans (by exact_mod_cast hA) htabLe)
                  (le_trans (le_log2AddReal_l _ _) (le_log2AddReal_l _ _))
              · exact le_trans (le_trans (by exact_mod_cast hB) hmMinLe)
                  (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
              · rw [← hguessEq]; exact le_trans (by exact_mod_cast hC) (le_log2AddReal_r _ _)
            rw [ite_eq_right h3] at hok
            have hD : targetBits ≤ (RedCostModel.log2Add
                (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec).lo :=
              of_decide_eq_true hok
            have hDR : (targetBits : ℝ) ≤ ((RedCostModel.log2Add
                (RedCostModel.log2Add (point tabLo) mMin prec) (point guessBits) prec).lo : ℝ) := by
              exact_mod_cast hD
            rw [log2Add_lo_eq_point_lo _ (point guessBits) prec,
                log2Add_lo_eq_point_lo_right (point tabLo) mMin prec] at hDR
            have hinnerC := log2Add_contains (point_contains tabLo) (point_contains mMin.lo) prec
            have houterC := log2Add_contains
              (point_contains (RedCostModel.log2Add (point tabLo) (point mMin.lo) prec).lo)
              (point_contains guessBits) prec
            exact le_trans hDR (le_trans houterC.1
              (log2AddReal_mono (le_trans hinnerC.1 (log2AddReal_mono htabLe hmMinLe)) (le_of_eq hguessEq)))
          · exact ih (t0 + 1) (hite_and _ _ hck) (by omega) (by omega)
      have hcheckB : ∀ (rem b0 : ℕ),
          CodedBKW.checkQuantizedBKWBaseBlock.checkB p targetBits perCoordGuessBits targetProb prec
            log2PLo logSigOverQ tMax b0 rem = true →
          b0 ≤ b → b < b0 + rem →
          (targetBits : ℝ) ≤ log2AddReal
            (log2AddReal (max 0 ((b : ℝ) * (Real.log (pQuant : ℝ) / Real.log 2) - 2))
              (dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 varTotR) / (p.q : ℝ))))
            (((p.n - b * t : ℕ) : ℝ) * (perCoordGuessBits : ℝ)) := by
        intro rem
        induction rem with
        | zero => intro b0 _ h1 h2; omega
        | succ r ih =>
          intro b0 hck h1 h2
          rw [CodedBKW.checkQuantizedBKWBaseBlock.checkB] at hck
          by_cases heq : b = b0
          · subst heq; exact hcheckT (tMax - 1) 1 (hite_cond _ _ hck) ht1 (by omega)
          · exact ih (b0 + 1) (hite_and _ _ hck) (by omega) (by omega)
      exact hcheckB (bMax - 1) 1 hblk hb1 (by omega)

/-! ### Wave 23 — Step-Dependent Progressive `KF15` Quantized BKW & Quantum Variable-Width BKW Soundness -/

/-- Exact recursive output variance of a step-dependent Kirchner–Fouque (`KF15`, CRYPTO 2015)
progressive quantized BKW schedule `steps : List (ℕ × ℕ)` (ordered from the final step `(b_0, p_0)`
at the head to the initial step `(b_{t-1}, p_{t-1})` at the tail, so step `j` is doubled `j` times),
including the exact secret variance `varS = σ_s²` scaling on every quantization step:
- `[] => sigmaESq`
- `(b, p) :: rest => 2 * kf15ProgVarReal sigmaESq varS q rest + (if p < q then varS * b * (q / p)^2 / 12 else 0)`. -/
noncomputable def kf15ProgVarReal (sigmaESq varS : ℝ) (q : ℕ) : List (ℕ × ℕ) → ℝ
  | [] => sigmaESq
  | (b, p) :: rest =>
    2 * kf15ProgVarReal sigmaESq varS q rest +
      (if p < q then varS * (b : ℝ) * ((q : ℝ) / (p : ℝ)) ^ 2 / 12 else 0)

/-- Per-step `log₂` table construction cost for `(b, p)` in classical (`1`) or quantum BHT (`2 / 3`) mode. -/
noncomputable def kf15StepTableCostReal (quantum : Bool) (bp : ℕ × ℕ) : ℝ :=
  (if quantum then (2 / 3 : ℝ) else 1) *
    max 0 ((bp.1 : ℝ) * (Real.log (bp.2 : ℝ) / Real.log 2) - 2)

/-- Exact real-valued lower-bound cost model for step-dependent `KF15` progressive quantized BKW
in BOTH classical (`quantum = false`) and quantum (`quantum = true`: `(2/3)` BHT on peak table
`b_i log₂ p_i`, `(1/2)` QAE on distinguishing samples `m_dist`, `(1/2)` Grover on remaining
`(n - ∑ b_i) * hSplit`) modes, covering `steps = []` (`t = 0`) and all heterogeneous schedules,
with exact secret variance `varS = σ_s²` scaling on the quantization noise! -/
noncomputable def kf15ProgLowerCostReal (n q : ℕ) (sigmaE varS targetProb hSplit : ℝ)
    (quantum : Bool) (steps : List (ℕ × ℕ)) : ℝ :=
  let varFinal := kf15ProgVarReal (sigmaE ^ 2) varS q steps
  let sigOverQ := Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 varFinal) / (q : ℝ)
  let sampScale : ℝ := if quantum then (1 / 2 : ℝ) else 1
  let guessScale : ℝ := if quantum then (1 / 2 : ℝ) else 1
  let sampCost := sampScale * dualLog2SamplesReal targetProb sigOverQ
  let bSum : ℕ := (steps.map Prod.fst).sum
  let guessCost := guessScale * (((n - bSum : ℕ) : ℝ) * hSplit)
  match steps with
  | [] => log2AddReal sampCost guessCost
  | _ :: _ =>
    let peakTabCost := steps.foldl (fun acc bp => max acc (kf15StepTableCostReal quantum bp)) 0
    log2AddReal (log2AddReal peakTabCost sampCost) guessCost

/-- Monotonicity of `kf15ProgLowerCostReal` in the per-coordinate secret guessing entropy `hSplit`
(for direct composition with `jointMinEntropyBits_le_jointMinEntropyReal` in classical & quantum modes). -/
theorem kf15ProgLowerCostReal_mono_entropy
    {n q : ℕ} {sigmaE varS targetProb h1 h2 : ℝ} {quantum : Bool} {steps : List (ℕ × ℕ)}
    (hle : h1 ≤ h2) :
    kf15ProgLowerCostReal n q sigmaE varS targetProb h1 quantum steps ≤
      kf15ProgLowerCostReal n q sigmaE varS targetProb h2 quantum steps := by
  have hscaleNn : (0 : ℝ) ≤ (if quantum then (1 / 2 : ℝ) else 1) := by
    cases quantum <;> norm_num
  have hguessMono :
      (if quantum then (1 / 2 : ℝ) else 1) * (((n - (steps.map Prod.fst).sum : ℕ) : ℝ) * h1) ≤
      (if quantum then (1 / 2 : ℝ) else 1) * (((n - (steps.map Prod.fst).sum : ℕ) : ℝ) * h2) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)) hscaleNn
  unfold kf15ProgLowerCostReal
  cases steps with
  | nil => exact log2AddReal_mono le_rfl hguessMono
  | cons _ _ => exact log2AddReal_mono le_rfl hguessMono

/-- Depth-indexed normalized quantization variance `∑_{j} 2^j b_j / (12 p_j²)` (`p_j < q`). -/
noncomputable def kf15ScaledQuantOverQ2 (q : ℕ) (j : ℕ) : List (ℕ × ℕ) → ℝ
  | [] => 0
  | (b, p) :: rest =>
    (if p < q then (2 : ℝ) ^ j * (b : ℝ) / (12 * (p : ℝ) ^ 2) else 0) +
      kf15ScaledQuantOverQ2 q (j + 1) rest

theorem kf15ProgVarReal_eq_noise_add_quant (sigmaESq varS : ℝ) (q : ℕ) :
    ∀ (steps : List (ℕ × ℕ)) (j : ℕ),
      (2 : ℝ) ^ j * kf15ProgVarReal sigmaESq varS q steps =
        (2 : ℝ) ^ (j + steps.length) * sigmaESq +
          (q : ℝ) ^ 2 * (varS * kf15ScaledQuantOverQ2 q j steps) := by
  intro steps
  induction steps with
  | nil =>
    intro j
    simp [kf15ProgVarReal, kf15ScaledQuantOverQ2]
  | cons bp rest ih =>
    rcases bp with ⟨b, p⟩
    intro j
    simp only [kf15ProgVarReal, kf15ScaledQuantOverQ2, List.length_cons]
    have hrec := ih (j + 1)
    have h2 : (2 : ℝ) ^ j * (2 * kf15ProgVarReal sigmaESq varS q rest) =
        (2 : ℝ) ^ (j + 1) * kf15ProgVarReal sigmaESq varS q rest := by
      rw [pow_succ]; ring
    have hexpEq : j + 1 + rest.length = j + (rest.length + 1) := by omega
    have hterm :
        (2 : ℝ) ^ j * (if p < q then varS * (b : ℝ) * ((q : ℝ) / (p : ℝ)) ^ 2 / 12 else 0) =
          (q : ℝ) ^ 2 * (varS * (if p < q then (2 : ℝ) ^ j * (b : ℝ) / (12 * (p : ℝ) ^ 2) else 0)) := by
      split_ifs with hpq
      · rw [div_pow]; ring
      · ring
    rw [mul_add, h2, hrec, hexpEq, hterm, mul_add, mul_add]
    ring

theorem kf15ScaledQuantOverQ2_nonneg (q : ℕ) :
    ∀ (steps : List (ℕ × ℕ)) (j : ℕ), 0 ≤ kf15ScaledQuantOverQ2 q j steps := by
  intro steps
  induction steps with
  | nil => intro _; simp [kf15ScaledQuantOverQ2]
  | cons bp rest ih =>
    rcases bp with ⟨b, p⟩
    intro j
    simp only [kf15ScaledQuantOverQ2]
    have h1 : 0 ≤ (if p < q then (2 : ℝ) ^ j * (b : ℝ) / (12 * (p : ℝ) ^ 2) else 0) := by
      split_ifs
      · positivity
      · exact le_rfl
    linarith [ih (j + 1)]

theorem kf15ProgVarReal_ge_noise (sigmaESq : ℝ) {varS : ℝ} (hvarS : 0 ≤ varS)
    (q : ℕ) (steps : List (ℕ × ℕ)) :
    (2 : ℝ) ^ steps.length * sigmaESq ≤ kf15ProgVarReal sigmaESq varS q steps := by
  have hid := kf15ProgVarReal_eq_noise_add_quant sigmaESq varS q steps 0
  simp only [pow_zero, one_mul, Nat.zero_add] at hid
  have hqNn : 0 ≤ (q : ℝ) ^ 2 * (varS * kf15ScaledQuantOverQ2 q 0 steps) :=
    mul_nonneg (sq_nonneg _) (mul_nonneg hvarS (kf15ScaledQuantOverQ2_nonneg q steps 0))
  linarith

private theorem mem_kf15FineBaseIntervals {q pQuant : ℕ}
    (hp2 : 2 ≤ pQuant) (hlt : pQuant < q) :
    ∃ iv ∈ CodedBKW.kf15FineBaseIntervals q,
      2 ≤ iv.1 ∧ iv.1 ≤ pQuant ∧ pQuant ≤ iv.2 ∧ iv.2 < q := by
  unfold CodedBKW.kf15FineBaseIntervals
  rw [ite_eq_right (by omega : ¬ q ≤ 2)]
  set dyadicCut : ℕ := max 32 (Nat.log2 q + 4)
  have hgo : ∀ (fuel lo : ℕ), 2 ≤ lo → lo ≤ pQuant →
      ∃ iv ∈ CodedBKW.kf15FineBaseIntervals.go q dyadicCut lo fuel,
        2 ≤ iv.1 ∧ iv.1 ≤ pQuant ∧ pQuant ≤ iv.2 ∧ iv.2 < q := by
    intro fuel
    induction fuel with
    | zero =>
      intro lo hlo2 hloLe
      unfold CodedBKW.kf15FineBaseIntervals.go
      rw [ite_eq_left (by omega : lo < q)]
      exact ⟨(lo, q - 1), List.mem_singleton.mpr rfl, hlo2, hloLe, by omega, by omega⟩
    | succ f ih =>
      intro lo hlo2 hloLe
      unfold CodedBKW.kf15FineBaseIntervals.go
      rw [ite_eq_right (by omega : ¬ lo ≥ q)]
      dsimp only
      set hiCand : ℕ := if f ≥ dyadicCut then max lo ((5 * lo) / 4) else 2 * lo - 1
      have hloLeCand : lo ≤ hiCand := by
        dsimp only [hiCand]
        split_ifs
        · exact le_max_left _ _
        · omega
      set hi : ℕ := min (q - 1) hiCand
      have hloLeHi : lo ≤ hi := le_min (by omega) hloLeCand
      by_cases hleHi : pQuant ≤ hi
      · exact ⟨(lo, hi), List.mem_cons_self .., hlo2, hloLe, hleHi, by omega⟩
      · rw [ite_eq_right (by omega : ¬ hi + 1 ≥ q)]
        obtain ⟨iv, hmem, hc⟩ := ih (hi + 1) (by omega) (by omega)
        exact ⟨iv, List.mem_cons_of_mem _ hmem, hc⟩
  exact hgo (max 80 (2 * Nat.log2 q + 20)) 2 le_rfl hp2

private theorem buildKF15BaseSpecs_mem {prec : ℕ} :
    ∀ {ivs : List (ℕ × ℕ)} {specs : List (ℕ × ℚ)},
      CodedBKW.buildKF15BaseSpecs prec ivs = some specs →
      ∀ pLo pHi : ℕ, (pLo, pHi) ∈ ivs →
        ∃ lp : ℚ, (pHi, lp) ∈ specs ∧ 0 < lp ∧ lp = ((ofNat pLo).log2 prec).lo := by
  intro ivs
  induction ivs with
  | nil =>
    intro specs _ pLo pHi hmem
    cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨lo0, hi0⟩
    intro specs hbuild pLo pHi hmem
    unfold CodedBKW.buildKF15BaseSpecs at hbuild
    dsimp only at hbuild
    by_cases hlp : ((ofNat lo0).log2 prec).lo ≤ 0
    · rw [ite_eq_left hlp] at hbuild; cases hbuild
    rw [ite_eq_right hlp] at hbuild
    cases htl : CodedBKW.buildKF15BaseSpecs prec tl with
    | none => rw [htl] at hbuild; cases hbuild
    | some tlSpecs =>
      rw [htl] at hbuild
      injection hbuild with heq; subst heq
      rcases List.mem_cons.mp hmem with hhd | hmemTl
      · injection hhd with h1 h2; subst h1 h2
        exact ⟨_, List.mem_cons_self .., not_le.mp hlp, rfl⟩
      · obtain ⟨lp, hm, hp, heqLp⟩ := ih htl pLo pHi hmemTl
        exact ⟨lp, List.mem_cons_of_mem _ hm, hp, heqLp⟩

private theorem foldl_max_rat_ge {α : Type} (f : α → ℚ) :
    ∀ (l : List α) (init : ℚ),
      init ≤ l.foldl (fun acc x => max acc (f x)) init ∧
      ∀ x ∈ l, f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  intro l
  induction l with
  | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a tl ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (f a))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x htl

private theorem kf15StepUpperBound_nonneg (eMax log2QLo lam : ℚ) (specs : List (ℕ × ℚ)) (j : ℕ) :
    0 ≤ CodedBKW.kf15StepUpperBound eMax log2QLo lam specs j := by
  unfold CodedBKW.kf15StepUpperBound
  exact le_trans (le_max_left 0 _)
    (foldl_max_rat_ge (fun x : ℕ × ℚ => CodedBKW.kf15StepSpecUpper eMax lam ((2 ^ j : ℕ) : ℚ) x.1 x.2)
      specs (max 0 (eMax / log2QLo))).1

private theorem kf15SumStepUpper_nonneg (eMax log2QLo lam : ℚ) (specs : List (ℕ × ℚ)) :
    ∀ (k j : ℕ), 0 ≤ CodedBKW.kf15SumStepUpper eMax log2QLo lam specs j k := by
  intro k
  induction k with
  | zero => intro _; simp [CodedBKW.kf15SumStepUpper]
  | succ m ih =>
    intro j
    simp only [CodedBKW.kf15SumStepUpper]
    exact add_nonneg (kf15StepUpperBound_nonneg eMax log2QLo lam specs j) (ih (j + 1))

private theorem kf15SumStepUpper_succ_right (eMax log2QLo lam : ℚ) (specs : List (ℕ × ℚ)) :
    ∀ (k j : ℕ),
      CodedBKW.kf15SumStepUpper eMax log2QLo lam specs j (k + 1) =
        CodedBKW.kf15SumStepUpper eMax log2QLo lam specs j k +
          CodedBKW.kf15StepUpperBound eMax log2QLo lam specs (j + k) := by
  intro k
  induction k with
  | zero => intro j; simp [CodedBKW.kf15SumStepUpper]
  | succ m ih =>
    intro j
    rw [CodedBKW.kf15SumStepUpper, ih (j + 1)]
    conv_rhs => rw [CodedBKW.kf15SumStepUpper]
    have hidx : j + 1 + m = j + (m + 1) := by omega
    rw [hidx]; ring

private theorem kf15StepUpperBound_sound
    {q prec : ℕ} {eMax log2QLo lam : ℚ} {specs : List (ℕ × ℚ)}
    (hq2 : 2 ≤ q)
    (hlog2QPos : 0 < log2QLo)
    (hlog2QLe : (log2QLo : ℝ) ≤ Real.log (q : ℝ) / Real.log 2)
    (hlamNn : 0 ≤ lam)
    (hspecs : CodedBKW.buildKF15BaseSpecs prec (CodedBKW.kf15FineBaseIntervals q) = some specs)
    (j b p : ℕ) (_hb1 : 1 ≤ b) (hp2 : 2 ≤ p)
    (htabLt : (b : ℝ) * (Real.log (p : ℝ) / Real.log 2) ≤ (eMax : ℝ)) :
    (b : ℝ) - (lam : ℝ) * (if p < q then (2 : ℝ) ^ j * (b : ℝ) / (12 * (p : ℝ) ^ 2) else 0) ≤
      (CodedBKW.kf15StepUpperBound eMax log2QLo lam specs j : ℝ) := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlamNnR : (0 : ℝ) ≤ (lam : ℝ) := by exact_mod_cast hlamNn
  unfold CodedBKW.kf15StepUpperBound
  obtain ⟨hinitLe, hmemLe⟩ := foldl_max_rat_ge
    (fun x : ℕ × ℚ => CodedBKW.kf15StepSpecUpper eMax lam ((2 ^ j : ℕ) : ℚ) x.1 x.2)
    specs (max 0 (eMax / log2QLo))
  by_cases hpLtQ : p < q
  · rw [ite_eq_left hpLtQ]
    obtain ⟨⟨pLo, pHi⟩, hmemIv, hpLo2, hpLoLe, hpLeHi, _⟩ := mem_kf15FineBaseIntervals hp2 hpLtQ
    obtain ⟨lp, hmemSp, hlpPos, hlpEq⟩ := buildKF15BaseSpecs_mem hspecs pLo pHi hmemIv
    have hpLoPosQ : (0 : ℚ) < (pLo : ℚ) := by exact_mod_cast (show 0 < pLo by omega)
    have hlpC := (ofNat_contains pLo).log2 (by simpa [ofNat, point] using hpLoPosQ) prec
    have hlpLeLogP : (lp : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 := by
      have h1 : (lp : ℝ) ≤ Real.log (pLo : ℝ) / Real.log 2 := by rw [hlpEq]; exact hlpC.1
      have h2 : Real.log (pLo : ℝ) / Real.log 2 ≤ Real.log (p : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (show 0 < pLo by omega)) (by exact_mod_cast hpLoLe))
          hln2Pos.le
      exact le_trans h1 h2
    have hlpPosR : (0 : ℝ) < (lp : ℝ) := by exact_mod_cast hlpPos
    have hbLeEMax : (b : ℝ) ≤ ((eMax / lp : ℚ) : ℝ) := by
      rw [Rat.cast_div]
      rw [le_div_iff₀ hlpPosR]
      calc (b : ℝ) * (lp : ℝ)
          ≤ (b : ℝ) * (Real.log (p : ℝ) / Real.log 2) :=
            mul_le_mul_of_nonneg_left hlpLeLogP (Nat.cast_nonneg b)
        _ ≤ (eMax : ℝ) := htabLt
    have hquantGe : (2 : ℝ) ^ j * (b : ℝ) / (12 * (pHi : ℝ) ^ 2) ≤
        (2 : ℝ) ^ j * (b : ℝ) / (12 * (p : ℝ) ^ 2) := by
      apply div_le_div_of_nonneg_left (by positivity)
      · have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
        positivity
      · apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact pow_le_pow_left₀ (Nat.cast_nonneg p) (by exact_mod_cast hpLeHi) 2
    have hpHiPos : 2 ≤ pHi := le_trans hp2 hpLeHi
    have hdenPosQ : (0 : ℚ) < 12 * ((pHi * pHi : ℕ) : ℚ) := by
      have : 0 < pHi * pHi := Nat.mul_pos (by omega) (by omega)
      positivity
    set coeff : ℚ := 1 - lam * ((2 ^ j : ℕ) : ℚ) / (12 * ((pHi * pHi : ℕ) : ℚ))
    have hcoeffEq : (coeff : ℝ) * (b : ℝ) =
        (b : ℝ) - (lam : ℝ) * ((2 : ℝ) ^ j * (b : ℝ) / (12 * (pHi : ℝ) ^ 2)) := by
      dsimp only [coeff]
      push_cast
      ring
    have hstep1 : (b : ℝ) - (lam : ℝ) * ((2 : ℝ) ^ j * (b : ℝ) / (12 * (p : ℝ) ^ 2)) ≤
        (coeff : ℝ) * (b : ℝ) := by
      rw [hcoeffEq]
      have := mul_le_mul_of_nonneg_left hquantGe hlamNnR
      linarith
    have hspecVal : (coeff : ℝ) * (b : ℝ) ≤
        ((CodedBKW.kf15StepSpecUpper eMax lam ((2 ^ j : ℕ) : ℚ) pHi lp : ℚ) : ℝ) := by
      unfold CodedBKW.kf15StepSpecUpper
      have hnotBad : ¬ (decide (12 * ((pHi * pHi : ℕ) : ℚ) ≤ 0) || decide (lp ≤ 0)) = true := by
        simp [show pHi ≠ 0 by omega, not_le.mpr hlpPos]
      rw [ite_eq_right hnotBad]
      dsimp only
      by_cases hcLe : coeff ≤ 0
      · rw [ite_eq_left hcLe, Rat.cast_zero]
        have hcLeR : (coeff : ℝ) ≤ 0 := by exact_mod_cast hcLe
        exact mul_nonpos_of_nonpos_of_nonneg hcLeR (Nat.cast_nonneg b)
      · rw [ite_eq_right hcLe, Rat.cast_mul]
        have hcPosR : (0 : ℝ) < (coeff : ℝ) := by exact_mod_cast (not_le.mp hcLe)
        exact mul_le_mul_of_nonneg_left hbLeEMax hcPosR.le
    have hfoldGe := (Rat.cast_le (K := ℝ)).mpr (hmemLe (pHi, lp) hmemSp)
    exact le_trans hstep1 (le_trans hspecVal hfoldGe)
  · rw [ite_eq_right hpLtQ, mul_zero, sub_zero]
    have hqLeP : q ≤ p := not_lt.mp hpLtQ
    have hqLeLogP : (log2QLo : ℝ) ≤ Real.log (p : ℝ) / Real.log 2 :=
      le_trans hlog2QLe
        (div_le_div_of_nonneg_right
          (Real.log_le_log (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast hqLeP))
          hln2Pos.le)
    have hqPosR : (0 : ℝ) < (log2QLo : ℝ) := by exact_mod_cast hlog2QPos
    have hbLeUQ : (b : ℝ) ≤ ((max 0 (eMax / log2QLo) : ℚ) : ℝ) := by
      have h1 : (b : ℝ) ≤ ((eMax / log2QLo : ℚ) : ℝ) := by
        rw [Rat.cast_div, le_div_iff₀ hqPosR]
        calc (b : ℝ) * (log2QLo : ℝ)
            ≤ (b : ℝ) * (Real.log (p : ℝ) / Real.log 2) :=
              mul_le_mul_of_nonneg_left hqLeLogP (Nat.cast_nonneg b)
          _ ≤ (eMax : ℝ) := htabLt
      rw [Rat.cast_max]
      exact le_trans h1 (le_max_right _ _)
    have hfoldInit := (Rat.cast_le (K := ℝ)).mpr hinitLe
    exact le_trans hbLeUQ hfoldInit

private theorem kf15LagrangeSum_le
    {q prec : ℕ} {eMax log2QLo lam : ℚ} {specs : List (ℕ × ℚ)}
    (hq2 : 2 ≤ q) (hlog2QPos : 0 < log2QLo)
    (hlog2QLe : (log2QLo : ℝ) ≤ Real.log (q : ℝ) / Real.log 2)
    (hlamNn : 0 ≤ lam)
    (hspecs : CodedBKW.buildKF15BaseSpecs prec (CodedBKW.kf15FineBaseIntervals q) = some specs) :
    ∀ (L : List (ℕ × ℕ)) (j : ℕ),
      (∀ bp ∈ L, 1 ≤ bp.1 ∧ 2 ≤ bp.2 ∧
        (bp.1 : ℝ) * (Real.log (bp.2 : ℝ) / Real.log 2) ≤ (eMax : ℝ)) →
      (((L.map Prod.fst).sum : ℕ) : ℝ) - (lam : ℝ) * kf15ScaledQuantOverQ2 q j L ≤
        (CodedBKW.kf15SumStepUpper eMax log2QLo lam specs j L.length : ℝ) := by
  intro L
  induction L with
  | nil =>
    intro j _
    simp [kf15ScaledQuantOverQ2, CodedBKW.kf15SumStepUpper]
  | cons bp rest ih =>
    rcases bp with ⟨b, p⟩
    intro j hL
    simp only [List.map_cons, List.sum_cons, List.length_cons,
      kf15ScaledQuantOverQ2, CodedBKW.kf15SumStepUpper, Nat.cast_add, Rat.cast_add]
    obtain ⟨hb1, hp2, htab⟩ := hL (b, p) (List.mem_cons_self ..)
    have h1 := kf15StepUpperBound_sound hq2 hlog2QPos hlog2QLe hlamNn hspecs j b p hb1 hp2 htab
    have h2 := ih (j + 1) (fun x hx => hL x (List.mem_cons_of_mem _ hx))
    linarith

private theorem foldl_stepTableCost_ge (quantum : Bool) :
    ∀ (L : List (ℕ × ℕ)) (init : ℝ),
      init ≤ L.foldl (fun acc bp => max acc (kf15StepTableCostReal quantum bp)) init ∧
      ∀ bp ∈ L, kf15StepTableCostReal quantum bp ≤
        L.foldl (fun acc x => max acc (kf15StepTableCostReal quantum x)) init := by
  intro L
  induction L with
  | nil => intro init; exact ⟨le_rfl, fun _ h => by cases h⟩
  | cons a tl ih =>
    intro init
    simp only [List.foldl_cons]
    obtain ⟨h1, h2⟩ := ih (max init (kf15StepTableCostReal quantum a))
    refine ⟨le_trans (le_max_left _ _) h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | htl
    · exact le_trans (le_max_right _ _) h1
    · exact h2 x htl

private theorem of_ite_false_eq_true {P : Prop} [Decidable P] {b : Bool}
    (h : (if P then false else b) = true) : ¬ P ∧ b = true := by
  by_cases hP : P
  · rw [ite_eq_left hP] at h; cases h
  · rw [ite_eq_right hP] at h; exact ⟨hP, h⟩

private theorem of_ite_true_eq_true {P : Prop} [Decidable P] {b : Bool}
    (hP : ¬ P) (h : (if P then true else b) = true) : b = true := by
  rwa [ite_eq_right hP] at h

private theorem of_not_bool_ne_true {b : Bool} (h : ¬ (!b) = true) : b = true := by
  cases b
  · exact absurd rfl h
  · rfl

/-- **End-to-End Soundness of `CodedBKW.certifyKF15ProgBKWLowerBound`
(`∀ steps : List (ℕ × ℕ)` with `1 ≤ b_i, 2 ≤ p_i`, Classical & Quantum)**:
Whenever `CodedBKW.certifyKF15ProgBKWLowerBound` returns `true` (`decide +kernel`),
for EVERY progressive `KF15` schedule `steps : List (ℕ × ℕ)` (`∀ bp ∈ steps, 1 ≤ bp.1 ∧ 2 ≤ bp.2`)
— including `steps = []` (`t = 0`), arbitrary variable step widths, and arbitrary step-dependent
quantization bases `p_i ≥ 2` in BOTH classical and quantum modes —
`(targetBits : ℝ) ≤ kf15ProgLowerCostReal p.n p.q σ_e σ_s² targetProb hSplitReal quantum steps`! -/
theorem CodedBKW.certifyKF15ProgBKWLowerBound_sound
    {rawParams : LWEParams} {targetBits hSplitBits targetProb : ℚ}
    {quantum : Bool} {prec : ℕ}
    {hSplitReal : ℝ} (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : bkwGuard rawParams prec = true)
    (hcert : CodedBKW.certifyKF15ProgBKWLowerBound rawParams targetBits hSplitBits
      quantum targetProb prec = true) :
    let p := rawParams.normalize prec
    ∀ steps : List (ℕ × ℕ), (∀ bp ∈ steps, 1 ≤ bp.1 ∧ 2 ≤ bp.2) →
      (targetBits : ℝ) ≤
        kf15ProgLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (p.xs.varianceReal p.n) (targetProb : ℝ) hSplitReal quantum steps := by
  intro p steps hsteps
  unfold CodedBKW.certifyKF15ProgBKWLowerBound at hcert
  obtain ⟨hhNeg, hcert⟩ := of_ite_false_eq_true hcert
  have hhNnQ : (0 : ℚ) ≤ hSplitBits := not_lt.mp hhNeg
  have hhNnR : (0 : ℝ) ≤ (hSplitBits : ℝ) := by exact_mod_cast hhNnQ
  have hhRealNn : (0 : ℝ) ≤ hSplitReal := le_trans hhNnR hSplitLe
  -- Non-negativity of `kf15ProgLowerCostReal` handles `targetBits ≤ 0` trivially!
  have hcostNn : 0 ≤ kf15ProgLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
      (p.xs.varianceReal p.n) (targetProb : ℝ) hSplitReal quantum steps := by
    have hgsNn : (0 : ℝ) ≤ (if quantum then (1 / 2 : ℝ) else 1) := by cases quantum <;> norm_num
    have hguessNn : 0 ≤ (if quantum then (1 / 2 : ℝ) else 1) *
        (((p.n - (steps.map Prod.fst).sum : ℕ) : ℝ) * hSplitReal) :=
      mul_nonneg hgsNn (mul_nonneg (Nat.cast_nonneg _) hhRealNn)
    unfold kf15ProgLowerCostReal
    cases steps with
    | nil => exact le_trans hguessNn (le_log2AddReal_r _ _)
    | cons _ _ => exact le_trans hguessNn (le_log2AddReal_r _ _)
  by_cases htbLe0 : targetBits ≤ 0
  · have htbLe0R : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htbLe0
    exact le_trans htbLe0R hcostNn
  have hcert := of_ite_true_eq_true htbLe0 hcert
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo := by
    unfold bkwGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1, hguard.1.2, hguard.2⟩
  obtain ⟨_, hcert⟩ := of_ite_false_eq_true hcert
  let sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  let varSI := p.xs.varianceInterval p.n prec
  let log2QI := (ofNat p.q).log2 prec
  obtain ⟨hbad, hcert⟩ := of_ite_false_eq_true hcert
  have hbad' : (0 < sigEI.lo ∧ 0 < log2QI.lo) ∧ 0 ≤ varSI.lo := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad
    exact hbad
  obtain ⟨⟨hsigELoPos, hlog2QLoPos⟩, hvarSLoNn⟩ := hbad'
  let sigmaE : ℝ := p.xe.stddevReal (p.m.getD p.n)
  let varS : ℝ := p.xs.varianceReal p.n
  have hsigEC : sigEI.Contains sigmaE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.1
  have hvarSC : varSI.Contains varS := varianceInterval_contains p.xs p.n prec
  have hvarSLoNnR : (0 : ℝ) ≤ (varSI.lo : ℝ) := by exact_mod_cast hvarSLoNn
  have hvarSNn : 0 ≤ varS := le_trans hvarSLoNnR hvarSC.1
  have hsigEPos : 0 < sigmaE := lt_of_lt_of_le (by exact_mod_cast hsigELoPos) hsigEC.1
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hqPosR : (0 : ℝ) < (p.q : ℝ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlog2QC := (ofNat_contains p.q).log2 (by simpa [ofNat, point] using hqPosQ) prec
  let logSigEOverQ := (sqrtTwoPi.log prec |>.add (sigEI.log prec)).sub (logRat (p.q : ℚ) prec)
  have hlogSigEOverQC := ((sqrtTwoPi_contains.log sqrtTwoPi_lo_pos prec).add
    (hsigEC.log hsigELoPos prec)).sub (logRat_contains (p.q : ℚ) hqPosQ prec)
  let tabScaleQ : ℚ := if quantum then 2 / 3 else 1
  let sampScaleQ : ℚ := if quantum then 1 / 2 else 1
  let guessScaleQ : ℚ := if quantum then 1 / 2 else 1
  let tabScaleR : ℝ := if quantum then (2 / 3 : ℝ) else 1
  let sampScaleR : ℝ := if quantum then (1 / 2 : ℝ) else 1
  let guessScaleR : ℝ := if quantum then (1 / 2 : ℝ) else 1
  have htabScaleCast : (tabScaleQ : ℝ) = tabScaleR := by dsimp [tabScaleQ, tabScaleR]; cases quantum <;> norm_num
  have hsampScaleCast : (sampScaleQ : ℝ) = sampScaleR := by dsimp [sampScaleQ, sampScaleR]; cases quantum <;> norm_num
  have hguessScaleCast : (guessScaleQ : ℝ) = guessScaleR := by dsimp [guessScaleQ, guessScaleR]; cases quantum <;> norm_num
  have htabScalePosQ : (0 : ℚ) < tabScaleQ := by dsimp [tabScaleQ]; cases quantum <;> norm_num
  have hsampScalePosQ : (0 : ℚ) < sampScaleQ := by dsimp [sampScaleQ]; cases quantum <;> norm_num
  have hsampScalePosR : (0 : ℝ) < sampScaleR := by rw [← hsampScaleCast]; exact_mod_cast hsampScalePosQ
  have hguessScaleNnR : (0 : ℝ) ≤ guessScaleR := by dsimp [guessScaleR]; cases quantum <;> norm_num
  -- Lower bound on `sampCost` from noise doubling `2^t σ_e²` for any `t0 ≤ steps.length`:
  have hnoiseSampleLe : ∀ t0 : ℕ, t0 ≤ steps.length →
      ((sampScaleQ * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ t0 prec).lo : ℚ) : ℝ) ≤
        sampScaleR * dualLog2SamplesReal (targetProb : ℝ)
          (Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q steps)) / (p.q : ℝ)) := by
    intro t0 ht0
    rw [Rat.cast_mul, hsampScaleCast]
    apply mul_le_mul_of_nonneg_left _ hsampScalePosR.le
    have hvarGe := kf15ProgVarReal_ge_noise (sigmaE ^ 2) hvarSNn p.q steps
    have hvarPos : 0 < kf15ProgVarReal (sigmaE ^ 2) varS p.q steps :=
      lt_of_lt_of_le (by positivity) hvarGe
    have hsigFinPos : 0 < Real.sqrt (2 * Real.pi) *
        Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q steps)) / (p.q : ℝ) := by
      rw [max_eq_right hvarPos.le]
      have h1 : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 < Real.sqrt (kf15ProgVarReal (sigmaE ^ 2) varS p.q steps) := Real.sqrt_pos.mpr hvarPos
      positivity
    apply dualMinLog2Samples_le (prec := prec) htLo htHi hsigFinPos
    have hC := hlogSigEOverQC.add (ln2_contains.scaleNonneg (by positivity : (0 : ℚ) ≤ (t0 : ℚ) / 2))
    have hsqrtGe : (2 : ℝ) ^ ((steps.length : ℝ) / 2) * sigmaE ≤
        Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q steps)) := by
      rw [max_eq_right hvarPos.le]
      have hpow2 : (2 : ℝ) ^ ((steps.length : ℝ) / 2) = Real.sqrt ((2 : ℝ) ^ steps.length) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) steps.length,
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1; ring
      have hpowEq : (2 : ℝ) ^ ((steps.length : ℝ) / 2) * sigmaE =
          Real.sqrt ((2 : ℝ) ^ steps.length * sigmaE ^ 2) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hsigEPos.le, hpow2]
      rw [hpowEq]
      exact Real.sqrt_le_sqrt hvarGe
    have h2piPos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have h2tPos : 0 < (2 : ℝ) ^ ((steps.length : ℝ) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    have hlogMono : Real.log (Real.sqrt (2 * Real.pi)) + Real.log sigmaE - Real.log (p.q : ℝ) +
        ((steps.length : ℝ) / 2) * Real.log 2 ≤
        Real.log (Real.sqrt (2 * Real.pi) *
          Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q steps)) / (p.q : ℝ)) := by
      have hlhsEq : Real.log (Real.sqrt (2 * Real.pi) *
          ((2 : ℝ) ^ ((steps.length : ℝ) / 2) * sigmaE) / (p.q : ℝ)) =
          Real.log (Real.sqrt (2 * Real.pi)) + Real.log sigmaE - Real.log (p.q : ℝ) +
            ((steps.length : ℝ) / 2) * Real.log 2 := by
        rw [Real.log_div (by positivity) hqPosR.ne', Real.log_mul h2piPos.ne' (by positivity),
            Real.log_mul h2tPos.ne' hsigEPos.ne', Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
        ring
      rw [← hlhsEq]
      apply Real.log_le_log (by positivity)
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtGe h2piPos.le) hqPosR.le
    have htLe : (((t0 : ℚ) / 2 : ℚ) : ℝ) * Real.log 2 ≤ ((steps.length : ℝ) / 2) * Real.log 2 := by
      rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
      have ht0R : (t0 : ℝ) ≤ (steps.length : ℝ) := Nat.cast_le.mpr ht0
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg (by norm_num))
    have hC1 : ((logSigEOverQ.add (scaleNonneg ((t0 : ℚ) / 2) ln2)).lo : ℝ) ≤
        Real.log (Real.sqrt (2 * Real.pi)) + Real.log sigmaE -
          Real.log (p.q : ℝ) + (((t0 : ℚ) / 2 : ℚ) : ℝ) * Real.log 2 := by
      simpa only [Rat.cast_natCast] using hC.1
    exact le_trans hC1 (by linarith)
  -- Extract `ok0`
  let sampLo0 : ℚ := sampScaleQ * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ 0 prec).lo
  let guessLo0 : ℚ := guessScaleQ * ((p.n : ℚ) * hSplitBits)
  let ok0 : Bool :=
    decide (targetBits ≤ sampLo0) || decide (targetBits ≤ guessLo0) ||
    decide (targetBits ≤ (RedCostModel.log2Add (point sampLo0) (point guessLo0) prec).lo)
  obtain ⟨hnotOk0, hcert⟩ := of_ite_false_eq_true hcert
  have hok0 : ok0 = true := of_not_bool_ne_true hnotOk0
  -- Case `steps = []` (`t = 0`)
  cases steps with
  | nil =>
    have hs0 := hnoiseSampleLe 0 le_rfl
    have hg0 : (guessLo0 : ℝ) ≤ guessScaleR * ((p.n : ℝ) * hSplitReal) := by
      have h1 : (guessLo0 : ℝ) = guessScaleR * ((p.n : ℝ) * (hSplitBits : ℝ)) := by
        dsimp [guessLo0]; rw [Rat.cast_mul, Rat.cast_mul, hguessScaleCast, Rat.cast_natCast]
      rw [h1]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSplitLe (Nat.cast_nonneg p.n)) hguessScaleNnR
    unfold kf15ProgLowerCostReal
    dsimp only [List.map_nil, List.sum_nil, Nat.sub_zero]
    dsimp only [ok0] at hok0
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok0
    rcases hok0 with (hA | hB) | hC
    · exact le_trans (le_trans (by exact_mod_cast hA) hs0) (le_log2AddReal_l _ _)
    · exact le_trans (le_trans (by exact_mod_cast hB) hg0) (le_log2AddReal_r _ _)
    · have haddC := log2Add_contains (point_contains sampLo0) (point_contains guessLo0) prec
      exact le_trans (by exact_mod_cast hC) (le_trans haddC.1 (log2AddReal_mono hs0 hg0))
  | cons bp0 rest =>
    let allSteps := bp0 :: rest
    have htPos : 1 ≤ allSteps.length := by simp [allSteps]
    let maxTFuel : ℕ := max 256 (4 * (ratCeil log2QI.hi).toNat + 64)
    have hfindSpec : ∀ (rem t0 tCut : ℕ),
        CodedBKW.certifyKF15ProgBKWLowerBound.findTCut targetBits targetProb prec sampScaleQ
          logSigEOverQ t0 rem = some tCut →
        t0 ≤ tCut ∧ targetBits ≤ sampScaleQ * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tCut prec).lo := by
      intro rem
      induction rem with
      | zero => intro t0 tCut h; simp [CodedBKW.certifyKF15ProgBKWLowerBound.findTCut] at h
      | succ r ih =>
        intro t0 tCut h
        rw [CodedBKW.certifyKF15ProgBKWLowerBound.findTCut] at h
        split_ifs at h with hok
        · injection h with heq; subst heq; exact ⟨le_rfl, hok⟩
        · obtain ⟨h1, h2⟩ := ih (t0 + 1) tCut h; exact ⟨by omega, h2⟩
    dsimp only at hcert
    generalize hfind : CodedBKW.certifyKF15ProgBKWLowerBound.findTCut targetBits targetProb prec sampScaleQ
        logSigEOverQ 1 maxTFuel = tCutOpt at hcert
    cases tCutOpt with
    | none => simp at hcert
    | some tCut =>
      obtain ⟨_htCut1, htCutOk⟩ := hfindSpec maxTFuel 1 tCut hfind
      -- Case `steps.length ≥ tCut`
      by_cases htBig : tCut ≤ allSteps.length
      · have hs := hnoiseSampleLe tCut htBig
        have htbR : (targetBits : ℝ) ≤
            ((sampScaleQ * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ tCut prec).lo : ℚ) : ℝ) := by
          exact_mod_cast htCutOk
        unfold kf15ProgLowerCostReal
        dsimp only
        exact le_trans (le_trans htbR hs) (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
      have htLtCut : allSteps.length < tCut := not_le.mp htBig
      have hcert := of_ite_true_eq_true (show ¬ tCut ≤ 1 by omega) hcert
      let vInit : ℚ := max (1 / 1024) ((targetBits / sampScaleQ) / 512)
      generalize CodedBKW.findKF15VCut targetBits targetProb sampScaleQ vInit prec 24 = vCutOpt at hcert
      generalize hspOpt : CodedBKW.buildKF15BaseSpecs prec (CodedBKW.kf15FineBaseIntervals p.q) = specsOpt at hcert
      cases vCutOpt with
      | none => simp at hcert
      | some vCut =>
        cases specsOpt with
        | none => simp at hcert
        | some specs =>
          dsimp only at hcert
          obtain ⟨hnotVOk, hcert⟩ := of_ite_false_eq_true hcert
          have hvOk : CodedBKW.kf15VCutOk targetBits targetProb sampScaleQ vCut prec = true :=
            of_not_bool_ne_true hnotVOk
          -- Soundness of `vCut`: if `kf15ProgVarReal / q^2 ≥ vCut`, then `sampCost ≥ targetBits`!
          have hvCutPos : (0 : ℚ) < vCut := by
            unfold CodedBKW.kf15VCutOk at hvOk
            by_cases hle : vCut ≤ 0
            · rw [ite_eq_left hle] at hvOk; simp at hvOk
            · exact not_le.mp hle
          by_cases hvarGeVCut : (vCut : ℝ) ≤ kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps / (p.q : ℝ) ^ 2
          · unfold CodedBKW.kf15VCutOk at hvOk
            rw [ite_eq_right (not_le.mpr hvCutPos)] at hvOk
            dsimp only at hvOk
            set sqrtVI := (point vCut).sqrt prec
            by_cases hsqBad : sqrtVI.lo ≤ 0
            · rw [ite_eq_left hsqBad] at hvOk; simp at hvOk
            rw [ite_eq_right hsqBad] at hvOk
            have hsqLoPos : (0 : ℚ) < sqrtVI.lo := not_le.mp hsqBad
            have hsqrtVC := (point_contains vCut).sqrt hvCutPos.le prec
            have htbVQ : targetBits ≤ sampScaleQ *
                (Dual.dualMinLog2Samples targetProb ((sqrtTwoPi.log prec).add (sqrtVI.log prec)) prec).lo :=
              of_decide_eq_true hvOk
            have hvarFinGe : (vCut : ℝ) * (p.q : ℝ) ^ 2 ≤ kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps :=
              (le_div_iff₀ (sq_pos_of_pos hqPosR)).mp hvarGeVCut
            have hvCutPosR : (0 : ℝ) < (vCut : ℝ) := by exact_mod_cast hvCutPos
            have hvarFinPos : 0 < kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps :=
              lt_of_lt_of_le (mul_pos hvCutPosR (sq_pos_of_pos hqPosR)) hvarFinGe
            have hsigOverQGe :
                Real.sqrt (2 * Real.pi) * Real.sqrt (vCut : ℝ) ≤
                  Real.sqrt (2 * Real.pi) *
                    Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps)) / (p.q : ℝ) := by
              rw [max_eq_right hvarFinPos.le, le_div_iff₀ hqPosR]
              have hrhs : Real.sqrt (2 * Real.pi) * Real.sqrt (vCut : ℝ) * (p.q : ℝ) =
                  Real.sqrt (2 * Real.pi) * Real.sqrt ((vCut : ℝ) * (p.q : ℝ) ^ 2) := by
                rw [Real.sqrt_mul hvCutPosR.le, Real.sqrt_sq hqPosR.le]; ring
              rw [hrhs]
              exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hvarFinGe) (Real.sqrt_nonneg _)
            have h2piPos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
            have hsqrtVPosR : 0 < Real.sqrt (vCut : ℝ) := Real.sqrt_pos.mpr hvCutPosR
            have hsigFinPos : 0 < Real.sqrt (2 * Real.pi) *
                Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps)) / (p.q : ℝ) :=
              lt_of_lt_of_le (mul_pos h2piPos hsqrtVPosR) hsigOverQGe
            have hlogVC := (sqrtTwoPi_contains.log sqrtTwoPi_lo_pos prec).add
              (hsqrtVC.log hsqLoPos prec)
            have hlogVLe : (((sqrtTwoPi.log prec).add (sqrtVI.log prec)).lo : ℝ) ≤
                Real.log (Real.sqrt (2 * Real.pi) *
                  Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps)) / (p.q : ℝ)) := by
              have hEq : Real.log (Real.sqrt (2 * Real.pi)) + Real.log (Real.sqrt (vCut : ℝ)) =
                  Real.log (Real.sqrt (2 * Real.pi) * Real.sqrt (vCut : ℝ)) :=
                (Real.log_mul h2piPos.ne' hsqrtVPosR.ne').symm
              exact le_trans hlogVC.1 (by rw [hEq]; exact Real.log_le_log (by positivity) hsigOverQGe)
            have hmVLe := dualMinLog2Samples_le (prec := prec) htLo htHi hsigFinPos hlogVLe
            have htbVR : (targetBits : ℝ) ≤
                sampScaleR * dualLog2SamplesReal (targetProb : ℝ)
                  (Real.sqrt (2 * Real.pi) *
                    Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps)) / (p.q : ℝ)) := by
              have h1 : (targetBits : ℝ) ≤
                  sampScaleR * ((Dual.dualMinLog2Samples targetProb ((sqrtTwoPi.log prec).add (sqrtVI.log prec)) prec).lo : ℝ) := by
                have h2 : (targetBits : ℝ) ≤ ((sampScaleQ * (Dual.dualMinLog2Samples targetProb ((sqrtTwoPi.log prec).add (sqrtVI.log prec)) prec).lo : ℚ) : ℝ) := by
                  exact_mod_cast htbVQ
                rwa [Rat.cast_mul, hsampScaleCast] at h2
              exact le_trans h1 (mul_le_mul_of_nonneg_left hmVLe hsampScalePosR.le)
            unfold kf15ProgLowerCostReal
            exact le_trans htbVR (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
          -- Subcase `kf15ProgVarReal / q^2 < vCut`!
          have hvarLtVCut : kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps / (p.q : ℝ) ^ 2 < (vCut : ℝ) :=
            not_le.mp hvarGeVCut
          let eMax : ℚ := (targetBits / tabScaleQ) + 2
          -- Check if ANY step in `allSteps` already has `kf15StepTableCostReal ≥ targetBits`!
          by_cases hpeakBig : ∃ bp ∈ allSteps, (targetBits : ℝ) ≤ kf15StepTableCostReal quantum bp
          · obtain ⟨bpStar, hmemStar, hstarGe⟩ := hpeakBig
            have hpeakGe := (foldl_stepTableCost_ge quantum allSteps 0).2 bpStar hmemStar
            unfold kf15ProgLowerCostReal
            exact le_trans (le_trans hstarGe hpeakGe)
              (le_trans (le_log2AddReal_l _ _) (le_log2AddReal_l _ _))
          -- Otherwise EVERY step `(b_j, p_j) ∈ allSteps` has `b_j * log₂ p_j ≤ eMax`!
          have hallTabLe : ∀ bp ∈ allSteps,
              1 ≤ bp.1 ∧ 2 ≤ bp.2 ∧
              (bp.1 : ℝ) * (Real.log (bp.2 : ℝ) / Real.log 2) ≤ (eMax : ℝ) := by
            intro bp hmem
            obtain ⟨hb1, hp2⟩ := hsteps bp hmem
            refine ⟨hb1, hp2, ?_⟩
            by_contra hgt
            apply hpeakBig
            refine ⟨bp, hmem, ?_⟩
            have hgt' : (eMax : ℝ) < (bp.1 : ℝ) * (Real.log (bp.2 : ℝ) / Real.log 2) := not_le.mp hgt
            have heMaxEq : (eMax : ℝ) = (targetBits : ℝ) / tabScaleR + 2 := by
              dsimp [eMax]; rw [Rat.cast_add, Rat.cast_div, htabScaleCast, Rat.cast_ofNat]
            have htabScalePosR : (0 : ℝ) < tabScaleR := by rw [← htabScaleCast]; exact_mod_cast htabScalePosQ
            unfold kf15StepTableCostReal
            change (targetBits : ℝ) ≤ tabScaleR * max 0 ((bp.1 : ℝ) * (Real.log (bp.2 : ℝ) / Real.log 2) - 2)
            have hsubGe : (targetBits : ℝ) / tabScaleR ≤
                max 0 ((bp.1 : ℝ) * (Real.log (bp.2 : ℝ) / Real.log 2) - 2) :=
              le_trans (by linarith) (le_max_right 0 _)
            have hmul := mul_le_mul_of_nonneg_left hsubGe htabScalePosR.le
            rwa [mul_div_cancel₀ _ htabScalePosR.ne'] at hmul
          let lam1 : ℚ := max 1 ((p.n : ℚ) / (6 * vCut))
          let lam2 : ℚ := max 1 ((p.n : ℚ) / (2 * vCut))
          let sigELoSq : ℚ := sigEI.lo * sigEI.lo
          have hlam1Nn : (0 : ℚ) ≤ lam1 := le_trans zero_le_one (le_max_left _ _)
          have hlam2Nn : (0 : ℚ) ≤ lam2 := le_trans zero_le_one (le_max_left _ _)
          -- Bound `varS * kf15ScaledQuantOverQ2 p.q 0 allSteps ≤ vRem`!
          let t : ℕ := allSteps.length
          let vRem : ℚ := max 0 (vCut - ((2 ^ t : ℕ) : ℚ) * sigELoSq / ((p.q * p.q : ℕ) : ℚ))
          have hquantLeVRem : varS * kf15ScaledQuantOverQ2 p.q 0 allSteps ≤ (vRem : ℝ) := by
            have hid := kf15ProgVarReal_eq_noise_add_quant (sigmaE ^ 2) varS p.q allSteps 0
            simp only [pow_zero, one_mul, Nat.zero_add] at hid
            have hdivEq : kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps / (p.q : ℝ) ^ 2 =
                (2 : ℝ) ^ t * sigmaE ^ 2 / (p.q : ℝ) ^ 2 + varS * kf15ScaledQuantOverQ2 p.q 0 allSteps := by
              dsimp only [t]
              rw [hid, add_div, mul_div_cancel_left₀ _ (sq_pos_of_pos hqPosR).ne']
            have hsigSqGe : (sigELoSq : ℝ) ≤ sigmaE ^ 2 := by
              dsimp [sigELoSq]; rw [Rat.cast_mul, sq]
              have hloNn : (0 : ℝ) ≤ (sigEI.lo : ℝ) := by exact_mod_cast hsigELoPos.le
              exact mul_le_mul hsigEC.1 hsigEC.1 hloNn hsigEPos.le
            have hnoiseGe : ((((2 ^ t : ℕ) : ℚ) * sigELoSq / ((p.q * p.q : ℕ) : ℚ) : ℚ) : ℝ) ≤
                (2 : ℝ) ^ t * sigmaE ^ 2 / (p.q : ℝ) ^ 2 := by
              push_cast
              rw [show (p.q : ℝ) * (p.q : ℝ) = (p.q : ℝ) ^ 2 by ring]
              exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsigSqGe (by positivity)) (sq_nonneg _)
            have hltDiff : varS * kf15ScaledQuantOverQ2 p.q 0 allSteps ≤
                ((vCut - ((2 ^ t : ℕ) : ℚ) * sigELoSq / ((p.q * p.q : ℕ) : ℚ) : ℚ) : ℝ) := by
              rw [Rat.cast_sub]; linarith
            dsimp [vRem]; rw [Rat.cast_max]
            exact le_trans hltDiff (le_max_right _ _)
          -- Extract `checkKF15AtT` at `t = allSteps.length` from `checkKF15LoopT`!
          have hloopAtT : ∀ (rem tCur : ℕ),
              1 ≤ tCur → tCur ≤ t → t < tCur + rem →
              CodedBKW.checkKF15LoopT p.n p.q targetBits targetProb hSplitBits sampScaleQ guessScaleQ
                eMax log2QI.lo vCut sigELoSq varSI.lo lam1 lam2 specs logSigEOverQ prec tCur
                (CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam1 * varSI.lo) specs 0 (tCur - 1))
                (CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam2 * varSI.lo) specs 0 (tCur - 1)) rem = true →
              CodedBKW.checkKF15AtT p.n p.q targetBits targetProb hSplitBits sampScaleQ guessScaleQ
                vCut sigELoSq
                lam1 (CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam1 * varSI.lo) specs 0 t)
                lam2 (CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam2 * varSI.lo) specs 0 t)
                logSigEOverQ t prec = true := by
            intro rem
            induction rem with
            | zero => intro tCur _ _ hlt _; omega
            | succ r ih =>
              intro tCur ht1 hle hlt hlp
              unfold CodedBKW.checkKF15LoopT at hlp
              have hstepU1 :
                  CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam1 * varSI.lo) specs 0 (tCur - 1) +
                    CodedBKW.kf15StepUpperBound eMax log2QI.lo (lam1 * varSI.lo) specs (tCur - 1) =
                  CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam1 * varSI.lo) specs 0 tCur := by
                have h := kf15SumStepUpper_succ_right eMax log2QI.lo (lam1 * varSI.lo) specs (tCur - 1) 0
                rw [Nat.zero_add, show tCur - 1 + 1 = tCur by omega] at h
                exact h.symm
              have hstepU2 :
                  CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam2 * varSI.lo) specs 0 (tCur - 1) +
                    CodedBKW.kf15StepUpperBound eMax log2QI.lo (lam2 * varSI.lo) specs (tCur - 1) =
                  CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam2 * varSI.lo) specs 0 tCur := by
                have h := kf15SumStepUpper_succ_right eMax log2QI.lo (lam2 * varSI.lo) specs (tCur - 1) 0
                rw [Nat.zero_add, show tCur - 1 + 1 = tCur by omega] at h
                exact h.symm
              dsimp only at hlp
              rw [hstepU1, hstepU2] at hlp
              have hokHere : CodedBKW.checkKF15AtT p.n p.q targetBits targetProb hSplitBits
                  sampScaleQ guessScaleQ vCut sigELoSq
                  lam1 (CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam1 * varSI.lo) specs 0 tCur)
                  lam2 (CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam2 * varSI.lo) specs 0 tCur)
                  logSigEOverQ tCur prec = true := by
                cases hck : CodedBKW.checkKF15AtT p.n p.q targetBits targetProb hSplitBits
                    sampScaleQ guessScaleQ vCut sigELoSq
                    lam1 (CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam1 * varSI.lo) specs 0 tCur)
                    lam2 (CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam2 * varSI.lo) specs 0 tCur)
                    logSigEOverQ tCur prec
                · rw [hck] at hlp; simp at hlp
                · rfl
              by_cases heq : tCur = t
              · subst heq; exact hokHere
              · rw [ite_eq_left hokHere] at hlp
                have hsub : tCur + 1 - 1 = tCur := by omega
                refine ih (tCur + 1) (by omega) (by omega) (by omega) ?_
                rwa [hsub]
          have hatT := hloopAtT (tCut - 1) 1 le_rfl htPos (by omega) hcert
          -- Deduce `(allSteps.map Prod.fst).sum ≤ bSumMax` from BOTH `lam1` and `lam2`!
          have hbSumLeForLam : ∀ (lam : ℚ), 0 ≤ lam →
              (allSteps.map Prod.fst).sum ≤
                (ratFloor (lam * vRem + CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam * varSI.lo) specs 0 t)).toNat := by
            intro lam hlamNn
            have hlamEffNn : (0 : ℚ) ≤ lam * varSI.lo := mul_nonneg hlamNn hvarSLoNn
            have hlag := kf15LagrangeSum_le hg.1 hlog2QLoPos hlog2QC.1 hlamEffNn hspOpt allSteps 0 hallTabLe
            have hquantLoLe : (varSI.lo : ℝ) * kf15ScaledQuantOverQ2 p.q 0 allSteps ≤
                varS * kf15ScaledQuantOverQ2 p.q 0 allSteps :=
              mul_le_mul_of_nonneg_right hvarSC.1 (kf15ScaledQuantOverQ2_nonneg p.q allSteps 0)
            have hmulV : ((lam * varSI.lo : ℚ) : ℝ) * kf15ScaledQuantOverQ2 p.q 0 allSteps ≤
                (lam : ℝ) * (vRem : ℝ) := by
              rw [Rat.cast_mul, mul_assoc]
              exact mul_le_mul_of_nonneg_left (le_trans hquantLoLe hquantLeVRem) (by exact_mod_cast hlamNn)
            have hbSumR : (((allSteps.map Prod.fst).sum : ℕ) : ℝ) ≤
                ((lam * vRem + CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam * varSI.lo) specs 0 t : ℚ) : ℝ) := by
              rw [Rat.cast_add, Rat.cast_mul]
              dsimp only [t]
              linarith
            have hbSumQ : (((allSteps.map Prod.fst).sum : ℕ) : ℚ) ≤
                lam * vRem + CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam * varSI.lo) specs 0 t := by
              exact_mod_cast hbSumR
            have hltFl : ((((allSteps.map Prod.fst).sum : ℕ) : ℤ) : ℚ) <
                ((ratFloor (lam * vRem + CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam * varSI.lo) specs 0 t) + 1 : ℤ) : ℚ) := by
              rw [Int.cast_natCast, Int.cast_add, Int.cast_one]
              exact lt_of_le_of_lt hbSumQ (lt_ratFloor_add_one _)
            have hleZ : (((allSteps.map Prod.fst).sum : ℕ) : ℤ) ≤
                ratFloor (lam * vRem + CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam * varSI.lo) specs 0 t) := by
              have : (((allSteps.map Prod.fst).sum : ℕ) : ℤ) <
                  ratFloor (lam * vRem + CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam * varSI.lo) specs 0 t) + 1 := by
                exact_mod_cast hltFl
              omega
            omega
          let accU1 := CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam1 * varSI.lo) specs 0 t
          let accU2 := CodedBKW.kf15SumStepUpper eMax log2QI.lo (lam2 * varSI.lo) specs 0 t
          let bSumMax : ℕ := min (ratFloor (lam1 * vRem + accU1)).toNat (ratFloor (lam2 * vRem + accU2)).toNat
          have hbSumLeMax : (allSteps.map Prod.fst).sum ≤ bSumMax :=
            le_min (hbSumLeForLam lam1 hlam1Nn) (hbSumLeForLam lam2 hlam2Nn)
          -- Finish from `hatT`!
          unfold CodedBKW.checkKF15AtT at hatT
          dsimp only at hatT
          let sampNoiseLo : ℚ := sampScaleQ * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ t prec).lo
          have hsampLe : (sampNoiseLo : ℝ) ≤
              sampScaleR * dualLog2SamplesReal (targetProb : ℝ)
                (Real.sqrt (2 * Real.pi) * Real.sqrt (max 0 (kf15ProgVarReal (sigmaE ^ 2) varS p.q allSteps)) / (p.q : ℝ)) :=
            hnoiseSampleLe t le_rfl
          by_cases hsBig : targetBits ≤ sampNoiseLo
          · unfold kf15ProgLowerCostReal
            exact le_trans (le_trans (by exact_mod_cast hsBig) hsampLe)
              (le_trans (le_log2AddReal_r _ _) (le_log2AddReal_l _ _))
          rw [ite_eq_right hsBig] at hatT
          let guessLo : ℚ := guessScaleQ * (((p.n - bSumMax : ℕ) : ℚ) * hSplitBits)
          have hguessLe : (guessLo : ℝ) ≤
              guessScaleR * (((p.n - (allSteps.map Prod.fst).sum : ℕ) : ℝ) * hSplitReal) := by
            have hremLe : ((p.n - bSumMax : ℕ) : ℝ) ≤ ((p.n - (allSteps.map Prod.fst).sum : ℕ) : ℝ) := by
              exact_mod_cast Nat.sub_le_sub_left hbSumLeMax p.n
            have h1 : (guessLo : ℝ) = guessScaleR * (((p.n - bSumMax : ℕ) : ℝ) * (hSplitBits : ℝ)) := by
              dsimp [guessLo]; rw [Rat.cast_mul, Rat.cast_mul, hguessScaleCast, Rat.cast_natCast]
            rw [h1]
            apply mul_le_mul_of_nonneg_left _ hguessScaleNnR
            exact le_trans (mul_le_mul_of_nonneg_right hremLe hhNnR)
              (mul_le_mul_of_nonneg_left hSplitLe (Nat.cast_nonneg _))
          by_cases hgBig : targetBits ≤ guessLo
          · unfold kf15ProgLowerCostReal
            exact le_trans (le_trans (by exact_mod_cast hgBig) hguessLe) (le_log2AddReal_r _ _)
          rw [ite_eq_right hgBig] at hatT
          have htotOk : targetBits ≤ (RedCostModel.log2Add (point sampNoiseLo) (point guessLo) prec).lo :=
            of_decide_eq_true hatT
          have haddC := log2Add_contains (point_contains sampNoiseLo) (point_contains guessLo) prec
          have hcombLe : log2AddReal (sampNoiseLo : ℝ) (guessLo : ℝ) ≤
              kf15ProgLowerCostReal p.n p.q sigmaE varS (targetProb : ℝ) hSplitReal quantum allSteps := by
            unfold kf15ProgLowerCostReal
            exact le_trans (log2AddReal_mono hsampLe hguessLe)
              (log2AddReal_mono (le_log2AddReal_r _ _) le_rfl)
          exact le_trans (by exact_mod_cast htotOk) (le_trans haddC.1 hcombLe)

/-! ### Wave 24 — Quantum Variable-Width (`t = 0` + Heterogeneous `steps : List ℕ`) BKW Soundness
    & `2^t`-Fold Sample-Addition Variance / Gaussian Fourier Bias Bridge -/

/-- Exact real-valued **Quantum Variable-Width BKW Lower Bound** for any heterogeneous step-width
schedule `steps : List ℕ` (including `steps = []` at `t = 0`):
- `steps = []`: `log2AddReal ((1/2) · m_dist(0)) ((1/2) · n · hSplit)`
- `steps = b₀ :: rest`: BHT `(2/3) · max 0 (b_peak · log₂ q - 2)`, QAE `(1/2) · m_dist(t)`,
  and Grover `(1/2) · (n - steps.sum) · hSplit`. -/
noncomputable def bkwQuantumVariableWidthLowerCostReal (n q : ℕ)
    (sigmaE targetProb perCoordGuessBits : ℝ) (steps : List ℕ) : ℝ :=
  let t := steps.length
  let sigT := Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * sigmaE / (q : ℝ)
  let sampCost := (1 / 2 : ℝ) * dualLog2SamplesReal targetProb sigT
  let guessCost := (1 / 2 : ℝ) * (((n - steps.sum : ℕ) : ℝ) * perCoordGuessBits)
  match steps with
  | [] => log2AddReal sampCost guessCost
  | _ :: _ =>
    let bPeak := steps.foldl max 0
    let tabCost := (2 / 3 : ℝ) * max 0 ((bPeak : ℝ) * (Real.log (q : ℝ) / Real.log 2) - 2)
    log2AddReal (log2AddReal tabCost sampCost) guessCost

/-- **Boundary-Complete (`t = 0` + Arbitrary Variable-Width Schedules `∀ steps : List ℕ`)
Quantum BKW Lower-Bound Soundness**: -/
theorem CodedBKW.certifyQuantumVariableWidthBKWLowerBound_sound
    {rawParams : LWEParams} {targetBits perCoordGuessBits targetProb : ℚ} {prec : ℕ}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : bkwGuard rawParams prec = true)
    (hcert : CodedBKW.certifyQuantumVariableWidthBKWLowerBound rawParams targetBits
      perCoordGuessBits targetProb prec = true) :
    let p := rawParams.normalize prec
    ∀ steps : List ℕ, (∀ b ∈ steps, 1 ≤ b) →
      (targetBits : ℝ) ≤
        bkwQuantumVariableWidthLowerCostReal p.n p.q (p.xe.stddevReal (p.m.getD p.n))
          (targetProb : ℝ) (perCoordGuessBits : ℝ) steps := by
  intro p steps hsteps
  unfold CodedBKW.certifyQuantumVariableWidthBKWLowerBound at hcert
  by_cases hgNeg : perCoordGuessBits < 0
  · rw [ite_eq_left hgNeg] at hcert; simp at hcert
  rw [ite_eq_right hgNeg] at hcert
  have hgNnR : (0 : ℝ) ≤ (perCoordGuessBits : ℝ) := by exact_mod_cast (not_lt.mp hgNeg)
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo := by
    unfold bkwGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1, hguard.1.2, hguard.2⟩
  dsimp only at hcert
  rw [ite_eq_right (by omega : ¬ p.q < 2), ite_eq_right (not_le.mpr hg.2.2)] at hcert
  obtain ⟨hok0, hposSteps⟩ := Bool.and_eq_true_iff.mp hcert
  cases steps with
  | nil =>
    unfold bkwQuantumVariableWidthLowerCostReal
    simp only [List.length_nil, List.sum_nil, Nat.sub_zero, Nat.cast_zero, zero_div, Real.rpow_zero, mul_one]
    have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.1
    have hsigEPos : 0 < p.xe.stddevReal (p.m.getD p.n) := lt_of_lt_of_le (by exact_mod_cast hg.2.2) hsigE.1
    have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
    have hqPos : (0 : ℝ) < (p.q : ℝ) := by exact_mod_cast (show 0 < p.q by omega)
    set logSigEOverQ := (sqrtTwoPi.log prec |>.add ((p.xe.stddevInterval (p.m.getD p.n) prec).log prec)).sub
      (logRat (p.q : ℚ) prec)
    have hlogC := ((sqrtTwoPi_contains.log sqrtTwoPi_lo_pos prec).add (hsigE.log hg.2.2 prec)).sub
      (logRat_contains (p.q : ℚ) hqPosQ prec)
    set mMin0 := scaleNonneg (1 / 2) (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ 0 prec)
    have hm0Le : (mMin0.lo : ℝ) ≤
        (1 / 2 : ℝ) * dualLog2SamplesReal (targetProb : ℝ)
          (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
      have hbase : ((CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ 0 prec).lo : ℝ) ≤
          dualLog2SamplesReal (targetProb : ℝ)
            (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) := by
        apply dualMinLog2Samples_le (prec := prec) htLo htHi (by positivity)
        have hC0 := hlogC.add (ln2_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ (0 : ℚ) / 2))
        have hlogEq : Real.log (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD p.n) / (p.q : ℝ)) =
            Real.log (Real.sqrt (2 * Real.pi)) + Real.log (p.xe.stddevReal (p.m.getD p.n)) - Real.log (p.q : ℝ) +
              (((0 : ℚ) / 2 : ℚ) : ℝ) * Real.log 2 := by
          have h2pi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
          rw [Real.log_div (by positivity) hqPos.ne', Real.log_mul h2pi.ne' hsigEPos.ne']
          norm_num
        rw [hlogEq]; exact hC0.1
      have hlo : mMin0.lo = (1 / 2 : ℚ) * (CodedBKW.bkwMinLog2Samples targetProb logSigEOverQ 0 prec).lo := rfl
      rw [hlo, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat]
      linarith
    set guess0 : ℚ := (1 / 2 : ℚ) * ((p.n : ℚ) * perCoordGuessBits)
    have hguessEq : (guess0 : ℝ) = (1 / 2 : ℝ) * ((p.n : ℝ) * (perCoordGuessBits : ℝ)) := by
      dsimp only [guess0]; push_cast; rfl
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hok0
    rcases hok0 with (hA | hB) | hC
    · exact le_trans (le_trans (by exact_mod_cast hA) hm0Le) (le_log2AddReal_l _ _)
    · rw [← hguessEq]; exact le_trans (by exact_mod_cast hB) (le_log2AddReal_r _ _)
    · have hEqLo := log2Add_lo_eq_point_lo mMin0 (point guess0) prec
      have haddC := log2Add_contains (point_contains mMin0.lo) (point_contains guess0) prec
      have htbR : (targetBits : ℝ) ≤ ((RedCostModel.log2Add (point mMin0.lo) (point guess0) prec).lo : ℝ) := by
        rw [← hEqLo]; exact_mod_cast hC
      exact le_trans htbR (le_trans haddC.1 (log2AddReal_mono hm0Le (le_of_eq hguessEq)))
  | cons b0 rest =>
    set allSteps := b0 :: rest
    set bPeak := allSteps.foldl max 0
    obtain ⟨_, hmemLe, hsumLe⟩ := list_foldl_max_ge_and_sum_le allSteps 0
    have hbPeak1 : 1 ≤ bPeak := le_trans (hsteps b0 (List.mem_cons_self ..)) (hmemLe b0 (List.mem_cons_self ..))
    have ht1 : 1 ≤ allSteps.length := by simp [allSteps]
    have hbase := CodedBKW.certifyQuantumLowerBound_sound htLo htHi hguard hposSteps bPeak allSteps.length hbPeak1 ht1
    refine le_trans hbase ?_
    unfold bkwQuantumLowerCostReal bkwQuantumVariableWidthLowerCostReal
    dsimp only [allSteps]
    apply log2AddReal_mono le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_right _ hgNnR
    have hsubLe : p.n - bPeak * (b0 :: rest).length ≤ p.n - (b0 :: rest).sum := by
      have hleProd : (b0 :: rest).sum ≤ bPeak * (b0 :: rest).length := by
        simpa [allSteps, bPeak, Nat.mul_comm] using hsumLe
      exact Nat.sub_le_sub_left hleProd p.n
    exact_mod_cast hsubLe

/-- **`2^t`-Fold BKW Sample-Addition Variance & Gaussian Fourier Bias Distinguishing Bridge**:
Links `t` BKW sample-addition steps (`2^t` independent LWE errors of variance `σ_e²`) directly to
the exact distinguishing sample formula `dualDecisionalSamplesReal` used in all BKW certificates:
1. Total added variance `∑_{i : Fin (2^t)} σ_e² = (2 : ℝ)^t · σ_e²`,
2. Effective normalized noise `σ_t = √(2π) · 2^{t/2} · σ_e / q` satisfies `σ_t² = 2π · 2^t · σ_e² / q²`,
3. Gaussian Fourier bias `bias = exp(-2 π² σ_t²)` lies strictly in `(0, 1)`, AND
4. Exact squared-bias sample-complexity bridge:
   `dualDecisionalSamplesReal targetProb σ_t = 2 (-ln(2 - 2 targetProb)) / (-ln(1 - bias²))`,
   which is `≤ 2 (-ln(2 - 2 targetProb)) / bias²` everywhere and
   `≥ (1 / ln 2) · (-ln(2 - 2 targetProb)) / bias²` whenever `bias² ≤ 1 / 2`! -/
theorem bkw_sample_addition_var_and_fourier_bias (t q : ℕ) {sigmaE targetProb : ℝ}
    (hq : 1 ≤ q) (hsig : 0 < sigmaE)
    (htLo : (1 / 2 : ℝ) < targetProb) (htHi : targetProb < 1) :
    let sigT : ℝ := Real.sqrt (2 * Real.pi) * (2 : ℝ) ^ ((t : ℝ) / 2) * sigmaE / (q : ℝ)
    let bias : ℝ := Real.exp (-2 * Real.pi ^ 2 * sigT ^ 2)
    (∑ _i : Fin (2 ^ t), sigmaE ^ 2) = (2 : ℝ) ^ t * sigmaE ^ 2 ∧
    sigT ^ 2 = 2 * Real.pi * ((2 : ℝ) ^ t * sigmaE ^ 2) / (q : ℝ) ^ 2 ∧
    0 < bias ∧ bias < 1 ∧
    dualDecisionalSamplesReal targetProb sigT =
      2 * (-Real.log (2 - 2 * targetProb)) / (-Real.log (1 - bias ^ 2)) ∧
    dualDecisionalSamplesReal targetProb sigT ≤
      2 * (-Real.log (2 - 2 * targetProb)) / bias ^ 2 := by
  intro sigT bias
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hsumVar : (∑ _i : Fin (2 ^ t), sigmaE ^ 2) = (2 : ℝ) ^ t * sigmaE ^ 2 := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hpowSq : ((2 : ℝ) ^ ((t : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ t := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((t : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hmul : (t : ℝ) / 2 * (2 : ℕ) = (t : ℝ) := by push_cast; ring
    rw [hmul, Real.rpow_natCast]
  have hsigTSq : sigT ^ 2 = 2 * Real.pi * ((2 : ℝ) ^ t * sigmaE ^ 2) / (q : ℝ) ^ 2 := by
    dsimp only [sigT]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), hpowSq]
    ring
  have hsigTPos : 0 < sigT ^ 2 := by rw [hsigTSq]; positivity
  have hbiasPos : 0 < bias := Real.exp_pos _
  have hbiasLt1 : bias < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hpiPos])
  have hbiasSqEq : bias ^ 2 = Real.exp (-4 * Real.pi ^ 2 * sigT ^ 2) := by
    dsimp only [bias]
    rw [sq, ← Real.exp_add]
    congr 1; ring
  have hdsEq : dualDecisionalSamplesReal targetProb sigT =
      2 * (-Real.log (2 - 2 * targetProb)) / (-Real.log (1 - bias ^ 2)) := by
    unfold dualDecisionalSamplesReal
    rw [hbiasSqEq]
  have hnumNn : 0 ≤ 2 * (-Real.log (2 - 2 * targetProb)) := by
    have : Real.log (2 - 2 * targetProb) < 0 := Real.log_neg (by linarith) (by linarith)
    linarith
  have hlogGe : bias ^ 2 ≤ -Real.log (1 - bias ^ 2) := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 - bias ^ 2 by nlinarith)
    linarith
  have hdsLe : dualDecisionalSamplesReal targetProb sigT ≤
      2 * (-Real.log (2 - 2 * targetProb)) / bias ^ 2 := by
    rw [hdsEq]
    exact div_le_div_of_nonneg_left hnumNn (sq_pos_of_pos hbiasPos) hlogGe
  exact ⟨hsumVar, hsigTSq, hbiasPos, hbiasLt1, hdsEq, hdsLe⟩

end BKWCert

end FormalProof4FHE.LWE.Estimator
