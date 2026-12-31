/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Guess
public import FormalProof4FHE.LWE.Estimator.ParametersTheory
public import FormalProof4FHE.LWE.Estimator.DualTheory
public import FormalProof4FHE.LWE.Estimator.ProbTheory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Formal Correctness of Exhaustive Search and Meet-in-the-Middle LWE Attacks

Proves the algebraic correctness of `lwe_guess.py`'s guessing/MITM attacks:
1. **Exhaustive Search Residual Identity (`exhaustive_search_correct`)**:
   For the true secret `s`, `b - vecMul s A = e`, so every coordinate lies in the error support.
2. **Meet-in-the-Middle Collision Identity (`mitm_split_collision`)**:
   Splitting `s = (s_L, s_R)` across `(k, n - k)` coordinates, the true pair `(s_L, s_R)`
   satisfies `(b - vecMul s_R A_R) - vecMul s_L A_L = e`, so the table entry for `s_L`
   and search entry for `s_R` differ by the small error vector `e`!
-/

namespace FormalProof4FHE.LWE.Estimator

open Matrix

/-- **Exhaustive Search Exact Residual Identity**. -/
theorem exhaustive_search_correct {n m q : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod q)) (s : Fin n → ZMod q) (e : Fin m → ZMod q) :
    let b := vecMul s A + e
    b - vecMul s A = e := by
  intro b
  dsimp only [b]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- **Meet-in-the-Middle Split Collision Identity**:
Splitting the secret into `(s_L, s_R)` and public matrix into `(A_L, A_R)` with
`b = vecMul s_L A_L + vecMul s_R A_R + e`, the table value `T(s_L) = vecMul s_L A_L`
and query value `Q(s_R) = b - vecMul s_R A_R` differ by the exact error vector `e`. -/
theorem mitm_split_collision {k r m q : ℕ}
    (A_L : Matrix (Fin k) (Fin m) (ZMod q))
    (A_R : Matrix (Fin r) (Fin m) (ZMod q))
    (s_L : Fin k → ZMod q) (s_R : Fin r → ZMod q) (e : Fin m → ZMod q) :
    let b := vecMul s_L A_L + vecMul s_R A_R + e
    (b - vecMul s_R A_R) - vecMul s_L A_L = e := by
  intro b
  dsimp only [b]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-! ### Certified Support-Size and Distinguisher Lower-Bound Soundness -/

section GuessCert

open FormalProof4FHE.LWE.Estimator.Interval

/-- Exact combinatorial cardinality `|supp(d^n)|` over `ℝ` for discrete bounded/sparse
secret distributions (returns `1` for unbounded Gaussian distributions). -/
noncomputable def exactSupportCardReal (d : NoiseDist) (n : ℕ) : ℝ :=
  match d with
  | .uniform a b => (((b - a + 1).toNat : ℕ) : ℝ) ^ n
  | .centeredBinomial η => ((2 * η + 1 : ℕ) : ℝ) ^ n
  | .tUniform b => ((2 ^ (b + 1) + 1 : ℕ) : ℝ) ^ n
  | .sparseTernary p m => ((Nat.choose n p : ℕ) : ℝ) * ((Nat.choose (n - p) m : ℕ) : ℝ)
  | .sparseBinomial η hw => ((Nat.choose n hw : ℕ) : ℝ) * ((2 * η : ℕ) : ℝ) ^ hw
  | .blockBinary numBlocks blockLen => ((blockLen : ℕ) : ℝ) ^ numBlocks
  | .blockTernary numBlocks blockLen => ((2 * blockLen : ℕ) : ℝ) ^ numBlocks
  | _ => 1

/-- Interval soundness of `Guess.exactSupportLog2`. -/
theorem exactSupportLog2_contains {d : NoiseDist} {n prec : ℕ} {I : Interval}
    (h : Guess.exactSupportLog2 d n prec = some I) :
    I.Contains (Real.log (exactSupportCardReal d n) / Real.log 2) := by
  cases d with
  | discreteGaussian _ _ | discreteGaussianAlpha _ _ _ =>
    simp [Guess.exactSupportLog2] at h
  | uniform a b =>
    unfold Guess.exactSupportLog2 at h
    dsimp only at h
    split_ifs at h with h1 h2
    injection h with heq; subst heq
    have hbasePos : 0 < (b - a + 1).toNat := by
      have : (b - a + 1).toNat ≠ 0 := fun hz => h2 (by simp [hz])
      omega
    have hlog := ((ofNat_contains (b - a + 1).toNat).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hbasePos)) prec).scaleNonneg (Nat.cast_nonneg n)
    unfold exactSupportCardReal
    rw [Real.log_pow, mul_div_assoc]
    simpa [Rat.cast_natCast] using hlog
  | centeredBinomial η =>
    unfold Guess.exactSupportLog2 at h
    dsimp only at h
    injection h with heq; subst heq
    have hbasePos : 0 < 2 * η + 1 := by omega
    have hlog := ((ofNat_contains (2 * η + 1)).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hbasePos)) prec).scaleNonneg (Nat.cast_nonneg n)
    unfold exactSupportCardReal
    rw [Real.log_pow, mul_div_assoc]
    simpa [Rat.cast_natCast] using hlog
  | tUniform b =>
    unfold Guess.exactSupportLog2 at h
    dsimp only at h
    injection h with heq; subst heq
    have hbasePos : 0 < 2 ^ (b + 1) + 1 := Nat.succ_pos _
    have hlog := ((ofNat_contains (2 ^ (b + 1) + 1)).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hbasePos)) prec).scaleNonneg (Nat.cast_nonneg n)
    unfold exactSupportCardReal
    rw [Real.log_pow, mul_div_assoc]
    simpa [Rat.cast_natCast] using hlog
  | sparseTernary p m =>
    unfold Guess.exactSupportLog2 at h
    dsimp only at h
    split_ifs at h with h1 h2
    injection h with heq; subst heq
    have hc1Pos : 0 < choose n p := by
      have : choose n p ≠ 0 := fun hz => h2 (by simp [hz])
      omega
    have hc2Pos : 0 < choose (n - p) m := by
      have : choose (n - p) m ≠ 0 := fun hz => h2 (by simp [hz])
      omega
    have hlog1 := (ofNat_contains (choose n p)).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hc1Pos)) prec
    have hlog2 := (ofNat_contains (choose (n - p) m)).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hc2Pos)) prec
    have hsum := hlog1.add hlog2
    have hc1Eq : choose n p = Nat.choose n p := choose_eq_natChoose n p
    have hc2Eq : choose (n - p) m = Nat.choose (n - p) m := choose_eq_natChoose (n - p) m
    unfold exactSupportCardReal
    have hc1R : (0 : ℝ) < (Nat.choose n p : ℝ) := by rw [← hc1Eq]; exact_mod_cast hc1Pos
    have hc2R : (0 : ℝ) < (Nat.choose (n - p) m : ℝ) := by rw [← hc2Eq]; exact_mod_cast hc2Pos
    rw [Real.log_mul hc1R.ne' hc2R.ne', add_div, ← hc1Eq, ← hc2Eq]
    exact hsum
  | sparseBinomial η hw =>
    unfold Guess.exactSupportLog2 at h
    dsimp only at h
    split_ifs at h with h1 h2
    injection h with heq; subst heq
    have hc1Pos : 0 < choose n hw := by
      have : choose n hw ≠ 0 := fun hz => h2 (by simp [hz])
      omega
    have h2etaPos : 0 < 2 * η := by
      have : η ≠ 0 := fun hz => h1 (by simp [hz])
      omega
    have hlog1 := (ofNat_contains (choose n hw)).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hc1Pos)) prec
    have hlog2 := ((ofNat_contains (2 * η)).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr h2etaPos)) prec).scaleNonneg (Nat.cast_nonneg hw)
    have hsum := hlog1.add hlog2
    have hc1Eq : choose n hw = Nat.choose n hw := choose_eq_natChoose n hw
    unfold exactSupportCardReal
    have hc1R : (0 : ℝ) < (Nat.choose n hw : ℝ) := by rw [← hc1Eq]; exact_mod_cast hc1Pos
    have h2etaR : (0 : ℝ) < (2 * η : ℕ) := by exact_mod_cast h2etaPos
    rw [Real.log_mul hc1R.ne' (pow_pos h2etaR hw).ne', Real.log_pow, add_div, mul_div_assoc, ← hc1Eq]
    simpa [Rat.cast_natCast] using hsum
  | blockBinary numBlocks blockLen =>
    unfold Guess.exactSupportLog2 at h
    dsimp only at h
    split_ifs at h with h0
    injection h with heq; subst heq
    have hbPos : 0 < blockLen := by
      have : blockLen ≠ 0 := fun hz => h0 (by simp [hz])
      omega
    have hlog := ((ofNat_contains blockLen).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hbPos)) prec).scaleNonneg (Nat.cast_nonneg numBlocks)
    unfold exactSupportCardReal
    rw [Real.log_pow, mul_div_assoc]
    simpa [Rat.cast_natCast] using hlog
  | blockTernary numBlocks blockLen =>
    unfold Guess.exactSupportLog2 at h
    dsimp only at h
    split_ifs at h with h0
    injection h with heq; subst heq
    have hbPos : 0 < 2 * blockLen := by
      have : blockLen ≠ 0 := fun hz => h0 (by simp [hz])
      omega
    have hlog := ((ofNat_contains (2 * blockLen)).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hbPos)) prec).scaleNonneg (Nat.cast_nonneg numBlocks)
    unfold exactSupportCardReal
    rw [Real.log_pow, mul_div_assoc]
    simpa [Rat.cast_natCast] using hlog

/-- **Certified Secret-Support Search / MITM / Grover Lower-Bound Theorem**:
Whenever `Guess.certifySupportLowerBound` returns `true` (via `decide +kernel`),
the classical (`sqrtBarrier = false`) or MITM / Grover square-root (`sqrtBarrier = true`)
support-size lower bound holds over `ℝ`! -/
theorem Guess.certifySupportLowerBound_sound
    {rawParams : LWEParams} {targetBits : ℚ} {sqrtBarrier : Bool} {prec : ℕ}
    (hcert : Guess.certifySupportLowerBound rawParams targetBits sqrtBarrier prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      (if sqrtBarrier then (1 / 2 : ℝ) else 1) *
        (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) := by
  intro p
  unfold Guess.certifySupportLowerBound at hcert
  dsimp only at hcert
  cases hlog : Guess.exactSupportLog2 p.xs p.n prec with
  | none => rw [hlog] at hcert; simp at hcert
  | some log2S =>
    rw [hlog] at hcert
    have hC := exactSupportLog2_contains hlog
    cases sqrtBarrier with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hcert ⊢
      have htb : (targetBits : ℝ) ≤ (log2S.lo : ℝ) := by exact_mod_cast (of_decide_eq_true hcert)
      linarith [hC.1]
    | true =>
      simp only [↓reduceIte] at hcert ⊢
      have htb : (targetBits : ℝ) ≤ ((scaleNonneg (1 / 2) log2S).lo : ℝ) := by
        exact_mod_cast (of_decide_eq_true hcert)
      have hhalf := hC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
      have h1 : (targetBits : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) :=
        le_trans htb hhalf.1
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h1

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

/-- **Certified 0-Dimensional LWE Distinguisher Lower-Bound Theorem**:
Whenever `Guess.certifyDistinguishLowerBound` returns `true` (via `decide +kernel`),
the distinguishing sample complexity satisfies
`(targetBits : ℝ) ≤ dualLog2SamplesReal targetProb (√(2π) · σ_e / q)`! -/
theorem Guess.certifyDistinguishLowerBound_sound
    {rawParams : LWEParams} {targetBits targetProb : ℚ} {prec : ℕ}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hvarNn : 0 ≤ ((rawParams.normalize prec).xe.varianceInterval ((rawParams.normalize prec).m.getD 1) prec).lo)
    (hcert : Guess.certifyDistinguishLowerBound rawParams targetBits targetProb prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      dualLog2SamplesReal (targetProb : ℝ)
        (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD 1) / (p.q : ℝ)) := by
  intro p
  unfold Guess.certifyDistinguishLowerBound at hcert
  by_cases hq2 : p.q < 2
  · rw [ite_eq_left hq2] at hcert; simp at hcert
  rw [ite_eq_right hq2] at hcert
  by_cases hsigBad : (p.xe.stddevInterval (p.m.getD 1) prec).lo ≤ 0
  · rw [ite_eq_left hsigBad] at hcert; simp at hcert
  rw [ite_eq_right hsigBad] at hcert
  have hsigLoPos : 0 < (p.xe.stddevInterval (p.m.getD 1) prec).lo := lt_of_not_ge hsigBad
  have hsigE := stddevInterval_contains p.xe (p.m.getD 1) prec hvarNn
  have hsigEPos : 0 < p.xe.stddevReal (p.m.getD 1) :=
    lt_of_lt_of_le (by exact_mod_cast hsigLoPos) hsigE.1
  have hqPosQ : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
  have hqPos : (0 : ℝ) < (p.q : ℝ) := by exact_mod_cast (show 0 < p.q by omega)
  have hlogC := ((sqrtTwoPi_contains.log sqrtTwoPi_lo_pos prec).add
    (hsigE.log hsigLoPos prec)).sub (logRat_contains (p.q : ℚ) hqPosQ prec)
  have h2piPos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hlogEq : Real.log (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD 1) / (p.q : ℝ)) =
      Real.log (Real.sqrt (2 * Real.pi)) + Real.log (p.xe.stddevReal (p.m.getD 1)) - Real.log (p.q : ℝ) := by
    rw [Real.log_div (by positivity) hqPos.ne', Real.log_mul h2piPos.ne' hsigEPos.ne']
  have hlogLe : (((sqrtTwoPi.log prec |>.add ((p.xe.stddevInterval (p.m.getD 1) prec).log prec)).sub
      (logRat (p.q : ℚ) prec)).lo : ℝ) ≤
      Real.log (Real.sqrt (2 * Real.pi) * p.xe.stddevReal (p.m.getD 1) / (p.q : ℝ)) := by
    rw [hlogEq]; exact hlogC.1
  have htb : (targetBits : ℝ) ≤
      ((Dual.dualMinLog2Samples targetProb
        ((sqrtTwoPi.log prec |>.add ((p.xe.stddevInterval (p.m.getD 1) prec).log prec)).sub
          (logRat (p.q : ℚ) prec)) prec).lo : ℝ) := by
    exact_mod_cast (of_decide_eq_true hcert)
  exact le_trans htb (dualMinLog2Samples_le (prec := prec) htLo htHi (by positivity) hlogLe)

/-- Exact real `log₂` base half-vector space `log₂ L₁(ε)` in May (`CRYPTO 2021`) `Rep-0`:
`log₂(C(n, pMax + ε) · C(n - (pMax + ε), mMax + ε))`. -/
noncomputable def may21Rep0Log2L1Real (n posCnt negCnt eps : ℕ) : ℝ :=
  let pMax := posCnt - posCnt / 2
  let mMax := negCnt - negCnt / 2
  Real.log ((Nat.choose n (pMax + eps) : ℕ) : ℝ) / Real.log 2 +
    Real.log ((Nat.choose (n - (pMax + eps)) (mMax + eps) : ℕ) : ℝ) / Real.log 2

/-- Exact real `log₂` representation count `log₂ R(ε)` in May (`CRYPTO 2021`) `Rep-0`:
`log₂(C(p, p/2) · C(m, m/2) · C(z, ε) · C(z - ε, ε))` where `z = n - (p + m)`. -/
noncomputable def may21Rep0Log2RReal (n posCnt negCnt eps : ℕ) : ℝ :=
  let z := n - (posCnt + negCnt)
  Real.log ((Nat.choose posCnt (posCnt / 2) : ℕ) : ℝ) / Real.log 2 +
    Real.log ((Nat.choose negCnt (negCnt / 2) : ℕ) : ℝ) / Real.log 2 +
    (Real.log ((Nat.choose z eps : ℕ) : ℝ) / Real.log 2 +
      Real.log ((Nat.choose (z - eps) eps : ℕ) : ℝ) / Real.log 2)

private theorem log2ChooseExact_contains {n k : ℕ} (hle : k ≤ n) (prec : ℕ) :
    (Guess.log2ChooseExact n k prec).Contains
      (Real.log ((Nat.choose n k : ℕ) : ℝ) / Real.log 2) := by
  unfold Guess.log2ChooseExact
  rw [choose_eq_natChoose n k]
  have hcPos : 0 < Nat.choose n k := Nat.choose_pos hle
  exact (ofNat_contains (Nat.choose n k)).log2
    (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hcPos)) prec

/-- **Combined Disjoint-Half MITM (`|S|^{1/2}`) & All-`ε` May (`CRYPTO 2021`) `Rep-0`
Representation-MITM Lower-Bound Soundness**:
Whenever `Guess.certifyMITMAndRep0LowerBound` returns `true` (`decide +kernel`), BOTH:
1. `(targetBits : ℝ) ≤ (1 / 2) · log₂(exactSupportCardReal p.xs p.n)` (classical MITM / Grover `√|S|`), AND
2. When `p.xs = .sparseTernary posCnt negCnt`, `posCnt + negCnt ≤ p.n` and for **EVERY**
   zero-cancellation count `eps : ℕ` satisfying `2 * eps ≤ p.n - (posCnt + negCnt)` and
   `(posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n`,
   `(targetBits : ℝ) ≤ log2AddReal ((1 / 2) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
     (may21Rep0Log2L1Real p.n posCnt negCnt eps - may21Rep0Log2RReal p.n posCnt negCnt eps)`! -/
theorem Guess.certifyMITMAndRep0LowerBound_sound
    {rawParams : LWEParams} {targetBits : ℚ} {prec : ℕ}
    (hcert : Guess.certifyMITMAndRep0LowerBound rawParams targetBits prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ posCnt negCnt : ℕ, p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ eps : ℕ,
            2 * eps ≤ p.n - (posCnt + negCnt) →
            (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
            (targetBits : ℝ) ≤
              log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                (may21Rep0Log2L1Real p.n posCnt negCnt eps -
                  may21Rep0Log2RReal p.n posCnt negCnt eps)) := by
  intro p
  unfold Guess.certifyMITMAndRep0LowerBound at hcert
  dsimp only at hcert
  obtain ⟨hsup, hrep⟩ := Bool.and_eq_true_iff.mp hcert
  have hmitm := Guess.certifySupportLowerBound_sound hsup
  simp only [↓reduceIte] at hmitm
  refine ⟨hmitm, fun posCnt negCnt hxs => ?_⟩
  rw [hxs] at hrep
  dsimp only at hrep
  unfold Guess.certifyMay21Rep0AllEps at hrep
  by_cases hgt : posCnt + negCnt > p.n
  · rw [ite_eq_left hgt] at hrep; simp at hrep
  rw [ite_eq_right hgt] at hrep
  have hpmLe : posCnt + negCnt ≤ p.n := not_lt.mp hgt
  refine ⟨hpmLe, fun eps h2e hcap => ?_⟩
  set z := p.n - (posCnt + negCnt)
  set pHalf := posCnt / 2
  set pMax := posCnt - pHalf
  set mHalf := negCnt / 2
  set mMax := negCnt - mHalf
  set log2RBase := Interval.add (Guess.log2ChooseExact posCnt pHalf prec)
    (Guess.log2ChooseExact negCnt mHalf prec)
  have hRBaseC := (log2ChooseExact_contains (Nat.div_le_self posCnt 2) prec).add
    (log2ChooseExact_contains (Nat.div_le_self negCnt 2) prec)
  have hloop : ∀ (rem e0 : ℕ),
      Guess.certifyMay21Rep0AllEps.loop p.n targetBits prec z pMax mMax log2RBase e0 rem = true →
      e0 ≤ eps → eps < e0 + rem →
      (targetBits : ℝ) ≤
        log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
          (may21Rep0Log2L1Real p.n posCnt negCnt eps -
            may21Rep0Log2RReal p.n posCnt negCnt eps) := by
    intro rem
    induction rem with
    | zero => intro e0 _ h1 h2; omega
    | succ r ih =>
      intro e0 hck h1 h2
      rw [Guess.certifyMay21Rep0AllEps.loop] at hck
      have hnotSkip : ¬ (decide (2 * e0 > z) || decide (pMax + e0 + mMax + e0 > p.n)) = true := by
        simp [show ¬ 2 * e0 > z by omega, show ¬ pMax + e0 + mMax + e0 > p.n by omega]
      rw [ite_eq_right hnotSkip] at hck
      dsimp only at hck
      set log2R := Interval.add log2RBase
        (Interval.add (Guess.log2ChooseExact z e0 prec) (Guess.log2ChooseExact (z - e0) e0 prec))
      set log2L1 := Interval.add (Guess.log2ChooseExact p.n (pMax + e0) prec)
        (Guess.log2ChooseExact (p.n - (pMax + e0)) (mMax + e0) prec)
      set log2L0 := Interval.scaleNonneg (1 / 2) log2L1
      set log2Filt := Interval.sub log2L1 log2R
      set rop := RedCostModel.log2Add log2L0 log2Filt prec
      by_cases htb : targetBits ≤ rop.lo
      · rw [ite_eq_left htb] at hck
        by_cases heq : eps = e0
        · subst heq
          have hRC : log2R.Contains (may21Rep0Log2RReal p.n posCnt negCnt eps) :=
            hRBaseC.add ((log2ChooseExact_contains (by omega : eps ≤ z) prec).add
              (log2ChooseExact_contains (by omega : eps ≤ z - eps) prec))
          have hL1C : log2L1.Contains (may21Rep0Log2L1Real p.n posCnt negCnt eps) :=
            (log2ChooseExact_contains (by omega : pMax + eps ≤ p.n) prec).add
              (log2ChooseExact_contains (by omega : mMax + eps ≤ p.n - (pMax + eps)) prec)
          have hL0C : log2L0.Contains ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps) := by
            simpa [log2L0, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
              hL1C.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
          have hFiltC : log2Filt.Contains
              (may21Rep0Log2L1Real p.n posCnt negCnt eps - may21Rep0Log2RReal p.n posCnt negCnt eps) :=
            hL1C.sub hRC
          have hropC := log2Add_contains hL0C hFiltC prec
          exact le_trans (by exact_mod_cast htb) hropC.1
        · exact ih (e0 + 1) hck (by omega) (by omega)
      · rw [ite_eq_right htb] at hck; simp at hck
  exact hloop (z / 2 + 1) 0 hrep (Nat.zero_le _) (by omega)

/-- **Universal Secret-Guessing Lower-Bound Soundness (`∀` 9 `NoiseDist` constructors)**:
Whenever `Guess.certifyAnySecretGuessLowerBound` returns `true` (`decide +kernel`),
`(targetBits : ℝ) ≤ (if quantum then (1 / 2 : ℝ) else 1) * (p.n : ℝ) * hMinReal` for any
per-coordinate joint min-entropy lower bound `(hMinBits : ℝ) ≤ hMinReal` (in particular
`hMinReal = p.xs.jointMinEntropyReal p.n` via `jointMinEntropyBits_le_jointMinEntropyReal`,
covering discrete-Gaussian secrets as well as all bounded/sparse/block secrets!). -/
theorem Guess.certifyAnySecretGuessLowerBound_sound
    {rawParams : LWEParams} {targetBits hMinBits : ℚ} {quantum : Bool} {prec : ℕ}
    {hMinReal : ℝ} (hMinLe : (hMinBits : ℝ) ≤ hMinReal)
    (hcert : Guess.certifyAnySecretGuessLowerBound rawParams targetBits hMinBits quantum prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤
      (if quantum then (1 / 2 : ℝ) else 1) * (p.n : ℝ) * hMinReal := by
  intro p
  unfold Guess.certifyAnySecretGuessLowerBound at hcert
  by_cases hneg : hMinBits < 0
  · rw [ite_eq_left hneg] at hcert; simp at hcert
  rw [ite_eq_right hneg] at hcert
  dsimp only at hcert
  by_cases hn0 : (p.n == 0) = true
  · change (if (p.n == 0) = true then false else _) = true at hcert
    rw [ite_eq_left hn0] at hcert; simp at hcert
  change (if (p.n == 0) = true then false else _) = true at hcert
  rw [ite_eq_right hn0] at hcert
  have htbQ : targetBits ≤ (if quantum then (1 / 2 : ℚ) else 1) * (p.n : ℚ) * hMinBits :=
    of_decide_eq_true hcert
  have hscaleEq : (((if quantum then (1 / 2 : ℚ) else 1) : ℚ) : ℝ) =
      (if quantum then (1 / 2 : ℝ) else 1) := by
    cases quantum <;> norm_num
  have hscaleNn : 0 ≤ (if quantum then (1 / 2 : ℝ) else 1) := by
    cases quantum <;> norm_num
  have htbR : (targetBits : ℝ) ≤
      (if quantum then (1 / 2 : ℝ) else 1) * (p.n : ℝ) * (hMinBits : ℝ) := by
    have h1 : (targetBits : ℝ) ≤
        (((if quantum then (1 / 2 : ℚ) else 1) * (p.n : ℚ) * hMinBits : ℚ) : ℝ) := by
      exact_mod_cast htbQ
    rw [Rat.cast_mul, Rat.cast_mul, hscaleEq, Rat.cast_natCast] at h1
    exact h1
  exact le_trans htbR
    (mul_le_mul_of_nonneg_left hMinLe (mul_nonneg hscaleNn (Nat.cast_nonneg p.n)))

/-- **Quantum BHT/Grover Support (`(1 / 2) log₂ |S|`) & All-`ε` Quantum May (`CRYPTO 2021`)
`Rep-0` Lower-Bound Soundness**:
Whenever `Guess.certifyQuantumMITMAndRep0LowerBound` returns `true` (`decide +kernel`), BOTH:
1. `(targetBits : ℝ) ≤ (1 / 2) · log₂(exactSupportCardReal p.xs p.n)` (Grover/BHT `√|S|`), AND
2. When `p.xs = .sparseTernary posCnt negCnt`, `posCnt + negCnt ≤ p.n` and for **EVERY**
   valid zero-cancellation count `eps : ℕ`,
   `(targetBits : ℝ) ≤ (1 / 2) · log2AddReal ((1 / 2) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
     (may21Rep0Log2L1Real p.n posCnt negCnt eps - may21Rep0Log2RReal p.n posCnt negCnt eps)`! -/
theorem Guess.certifyQuantumMITMAndRep0LowerBound_sound
    {rawParams : LWEParams} {targetBits : ℚ} {prec : ℕ}
    (hcert : Guess.certifyQuantumMITMAndRep0LowerBound rawParams targetBits prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ posCnt negCnt : ℕ, p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ eps : ℕ,
            2 * eps ≤ p.n - (posCnt + negCnt) →
            (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
            (targetBits : ℝ) ≤
              (1 / 2 : ℝ) *
                log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                  (may21Rep0Log2L1Real p.n posCnt negCnt eps -
                    may21Rep0Log2RReal p.n posCnt negCnt eps)) := by
  intro p
  unfold Guess.certifyQuantumMITMAndRep0LowerBound at hcert
  dsimp only at hcert
  obtain ⟨hsup, hrep⟩ := Bool.and_eq_true_iff.mp hcert
  have hmitm := Guess.certifySupportLowerBound_sound hsup
  simp only [↓reduceIte] at hmitm
  refine ⟨hmitm, fun posCnt negCnt hxs => ?_⟩
  rw [hxs] at hrep
  dsimp only at hrep
  unfold Guess.certifyQuantumMay21Rep0AllEps at hrep
  by_cases hgt : posCnt + negCnt > p.n
  · rw [ite_eq_left hgt] at hrep; simp at hrep
  rw [ite_eq_right hgt] at hrep
  have hpmLe : posCnt + negCnt ≤ p.n := not_lt.mp hgt
  refine ⟨hpmLe, fun eps h2e hcap => ?_⟩
  set z := p.n - (posCnt + negCnt)
  set pHalf := posCnt / 2
  set pMax := posCnt - pHalf
  set mHalf := negCnt / 2
  set mMax := negCnt - mHalf
  set log2RBase := Interval.add (Guess.log2ChooseExact posCnt pHalf prec)
    (Guess.log2ChooseExact negCnt mHalf prec)
  have hRBaseC := (log2ChooseExact_contains (Nat.div_le_self posCnt 2) prec).add
    (log2ChooseExact_contains (Nat.div_le_self negCnt 2) prec)
  have hloop : ∀ (rem e0 : ℕ),
      Guess.certifyQuantumMay21Rep0AllEps.loop p.n targetBits prec z pMax mMax log2RBase e0 rem = true →
      e0 ≤ eps → eps < e0 + rem →
      (targetBits : ℝ) ≤
        (1 / 2 : ℝ) *
          log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
            (may21Rep0Log2L1Real p.n posCnt negCnt eps -
              may21Rep0Log2RReal p.n posCnt negCnt eps) := by
    intro rem
    induction rem with
    | zero => intro e0 _ h1 h2; omega
    | succ r ih =>
      intro e0 hck h1 h2
      rw [Guess.certifyQuantumMay21Rep0AllEps.loop] at hck
      have hnotSkip : ¬ (decide (2 * e0 > z) || decide (pMax + e0 + mMax + e0 > p.n)) = true := by
        simp [show ¬ 2 * e0 > z by omega, show ¬ pMax + e0 + mMax + e0 > p.n by omega]
      rw [ite_eq_right hnotSkip] at hck
      dsimp only at hck
      set log2R := Interval.add log2RBase
        (Interval.add (Guess.log2ChooseExact z e0 prec) (Guess.log2ChooseExact (z - e0) e0 prec))
      set log2L1 := Interval.add (Guess.log2ChooseExact p.n (pMax + e0) prec)
        (Guess.log2ChooseExact (p.n - (pMax + e0)) (mMax + e0) prec)
      set log2L0 := Interval.scaleNonneg (1 / 2) log2L1
      set log2Filt := Interval.sub log2L1 log2R
      set qRop := Interval.scaleNonneg (1 / 2) (RedCostModel.log2Add log2L0 log2Filt prec)
      by_cases htb : targetBits ≤ qRop.lo
      · rw [ite_eq_left htb] at hck
        by_cases heq : eps = e0
        · subst heq
          have hRC : log2R.Contains (may21Rep0Log2RReal p.n posCnt negCnt eps) :=
            hRBaseC.add ((log2ChooseExact_contains (by omega : eps ≤ z) prec).add
              (log2ChooseExact_contains (by omega : eps ≤ z - eps) prec))
          have hL1C : log2L1.Contains (may21Rep0Log2L1Real p.n posCnt negCnt eps) :=
            (log2ChooseExact_contains (by omega : pMax + eps ≤ p.n) prec).add
              (log2ChooseExact_contains (by omega : mMax + eps ≤ p.n - (pMax + eps)) prec)
          have hL0C : log2L0.Contains ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps) := by
            simpa [log2L0, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
              hL1C.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
          have hFiltC : log2Filt.Contains
              (may21Rep0Log2L1Real p.n posCnt negCnt eps - may21Rep0Log2RReal p.n posCnt negCnt eps) :=
            hL1C.sub hRC
          have hqropC : qRop.Contains
              ((1 / 2 : ℝ) *
                log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                  (may21Rep0Log2L1Real p.n posCnt negCnt eps - may21Rep0Log2RReal p.n posCnt negCnt eps)) := by
            simpa [qRop, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
              (log2Add_contains hL0C hFiltC prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
          exact le_trans (by exact_mod_cast htb) hqropC.1
        · exact ih (e0 + 1) hck (by omega) (by omega)
      · rw [ite_eq_right htb] at hck; simp at hck
  exact hloop (z / 2 + 1) 0 hrep (Nat.zero_le _) (by omega)

end GuessCert

/-! ### May (`CRYPTO 2021`) Representation-Technique MITM (`Rep-0`) Formal Proofs -/

/-- **May21 Rep-0 Overlapping-Decomposition Collision Identity**:
For ANY additive representation `s = s₁ + s₂` (including overlapping `1 + (-1) = 0`
cancellations in Rep-0!), `b = A *ᵥ s + e` implies `(b - A *ᵥ s₂) - A *ᵥ s₁ = e`
identically over `ZMod q`! -/
theorem may21_rep0_decomposition_valid {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s s₁ s₂ : Fin n → ZMod q) (e b : Fin m → ZMod q)
    (hrep : s = s₁ + s₂)
    (hlwe : b = A *ᵥ s + e) :
    (b - A *ᵥ s₂) - A *ᵥ s₁ = e := by
  subst hrep hlwe
  rw [Matrix.mulVec_add]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- **May21 Rep-0 Multinomial Representation Identity**:
The number of ways to place `ε` cancelling `(1, -1)` pairs and `ε` cancelling `(-1, 1)` pairs
among `z = n - p - m` zero coordinates satisfies the exact multinomial identity
  `C(z, ε) * C(z - ε, ε) = C(z, 2ε) * C(2ε, ε)`! -/
theorem may21_rep0_multinomial_identity (z ε : ℕ) :
    Nat.choose z ε * Nat.choose (z - ε) ε = Nat.choose z (2 * ε) * Nat.choose (2 * ε) ε := by
  have h1 := Nat.choose_mul (n := z) (k := 2 * ε) (s := ε) (by omega)
  have hsub : 2 * ε - ε = ε := by omega
  rw [hsub] at h1
  exact h1.symm

/-- **May21 Rep-0 Positive Representation Count**:
Whenever `p₁ ≤ p`, `m₁ ≤ m`, and `2 * ε ≤ z`, the Rep-0 representation count
`C(p, p₁) * C(m, m₁) * C(z, ε) * C(z - ε, ε)` is strictly positive (`≥ 1`). -/
theorem may21_rep0_count_pos {p p₁ m m₁ z ε : ℕ}
    (hp : p₁ ≤ p) (hm : m₁ ≤ m) (hz : 2 * ε ≤ z) :
    1 ≤ Nat.choose p p₁ * Nat.choose m m₁ * Nat.choose z ε * Nat.choose (z - ε) ε := by
  have h1 : 0 < Nat.choose p p₁ := Nat.choose_pos hp
  have h2 : 0 < Nat.choose m m₁ := Nat.choose_pos hm
  have h3 : 0 < Nat.choose z ε := Nat.choose_pos (by omega)
  have h4 : 0 < Nat.choose (z - ε) ε := Nat.choose_pos (by omega)
  have hpos : 0 < Nat.choose p p₁ * Nat.choose m m₁ * Nat.choose z ε * Nat.choose (z - ε) ε := by
    positivity
  omega

/-! ### May (`CRYPTO 2021`, `ePrint 2021/216` §7) Depth-4 `Rep-1` Formal Proofs -/

/-- **May21 Rep-1 Level-2 Projection Consistency (`ePrint 2021/216`, Eq. 8)**:
For any `ZMod q`-linear projection `π` (e.g. restricting to the first `r^(2)` coordinates),
if `π(A *ᵥ s₁) = t₁` and `π(A *ᵥ s₂ + e₁) = π(t) - t₁`, then their sum `s = s₁ + s₂`
automatically satisfies the Level-1 target condition on all `r^(2)` projected coordinates:
`π(A *ᵥ (s₁ + s₂) + e₁) = π(t)`! -/
theorem may21_rep1_projection_consistency {m r n q : ℕ}
    (π : (Fin m → ZMod q) →ₗ[ZMod q] (Fin r → ZMod q))
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s₁ s₂ : Fin n → ZMod q) (e₁ t : Fin m → ZMod q) (t₁ : Fin r → ZMod q)
    (h1 : π (A *ᵥ s₁) = t₁)
    (h2 : π (A *ᵥ s₂ + e₁) = π t - t₁) :
    π (A *ᵥ (s₁ + s₂) + e₁) = π t := by
  rw [Matrix.mulVec_add, add_assoc, map_add, h1, h2, add_sub_cancel]

/-- **May21 Rep-1 Depth-4 4-Sum Identity (`ePrint 2021/216`, §7.2 p. 19)**:
For any 4-way additive representation `s = s₁ + s₂ + s₃ + s₄` and error split `e = e₁ - e₂`,
the LWE equation `b = A *ᵥ s + e` is algebraically equivalent to the balanced 4-sum
  `A *ᵥ s₁ + A *ᵥ s₂ + e₁ = b - A *ᵥ s₃ - A *ᵥ s₄ + e₂` over `ZMod q`! -/
theorem may21_rep1_depth4_sum {m n q : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod q))
    (s s₁ s₂ s₃ s₄ : Fin n → ZMod q) (e e₁ e₂ b : Fin m → ZMod q)
    (hrep : s = s₁ + s₂ + s₃ + s₄)
    (herr : e = e₁ - e₂)
    (hlwe : b = A *ᵥ s + e) :
    A *ᵥ s₁ + A *ᵥ s₂ + e₁ = b - A *ᵥ s₃ - A *ᵥ s₄ + e₂ := by
  subst hrep herr hlwe
  simp only [Matrix.mulVec_add]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-! ### Block-Sparse FHE Secret Entropy Gap Theorems (`block-binary` vs `sparse-binary`) -/

private theorem choose_succ_mul_eq (N k : ℕ) :
    Nat.choose N (k + 1) * (k + 1) = N * Nat.choose (N - 1) k := by
  have h := Nat.choose_mul (n := N) (k := k + 1) (s := 1) (by omega)
  simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
  exact h

/-- **Block-Binary vs Uniform Sparse-Binary Cardinality Inequality**:
For any `k` blocks of length `B ≥ 1`, the block-binary secret space `B^k` is bounded above
by the uniform sparse-binary secret space `C(k * B, k)` of the same length and Hamming weight! -/
theorem block_binary_card_le_sparse_binary (k : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    B ^ k ≤ Nat.choose (k * B) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul := choose_succ_mul_eq ((k + 1) * B) k
    have hle : k * B ≤ (k + 1) * B - 1 := by
      have hadd : (k + 1) * B = k * B + B := by ring
      omega
    have hmono : Nat.choose (k * B) k ≤ Nat.choose ((k + 1) * B - 1) k :=
      Nat.choose_le_choose k hle
    have hstep : B ^ (k + 1) * (k + 1) ≤ Nat.choose ((k + 1) * B) (k + 1) * (k + 1) := by
      calc B ^ (k + 1) * (k + 1)
          = ((k + 1) * B) * B ^ k := by rw [pow_succ]; ring
        _ ≤ ((k + 1) * B) * Nat.choose (k * B) k := Nat.mul_le_mul_left _ ih
        _ ≤ ((k + 1) * B) * Nat.choose ((k + 1) * B - 1) k := Nat.mul_le_mul_left _ hmono
        _ = Nat.choose ((k + 1) * B) (k + 1) * (k + 1) := hmul.symm
    exact Nat.le_of_mul_le_mul_right hstep (Nat.succ_pos k)

/-- **Strict Block-Binary Secret Space Loss**:
For any `k ≥ 2` blocks of length `B ≥ 2`, `B^k < C(k * B, k)` strictly — certifying that
block-binary FHE secrets have strictly lower search-space entropy than uniform sparse binary
secrets of identical dimension `n = k * B` and Hamming weight `h = k`! -/
theorem block_binary_card_lt_sparse_binary {k B : ℕ} (hk : 2 ≤ k) (hB : 2 ≤ B) :
    B ^ k < Nat.choose (k * B) k := by
  have hbase : ∀ b : ℕ, 2 ≤ b → b ^ 2 < Nat.choose (2 * b) 2 := by
    intro b hb
    obtain ⟨d, rfl⟩ : ∃ d, b = d + 2 := ⟨b - 2, by omega⟩
    rw [Nat.choose_two_right]
    have hsub : 2 * (d + 2) - 1 = 2 * d + 3 := by omega
    rw [hsub]
    have hdiv : 2 * (d + 2) * (2 * d + 3) / 2 = (d + 2) * (2 * d + 3) := by
      rw [show 2 * (d + 2) * (2 * d + 3) = ((d + 2) * (2 * d + 3)) * 2 by ring,
          Nat.mul_div_cancel _ (by omega : 0 < 2)]
    rw [hdiv]
    nlinarith
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero => simpa using hbase B hB
  | succ m ih =>
    have hih : B ^ (m + 2) < Nat.choose ((m + 2) * B) (m + 2) := ih (by omega)
    have hmul := choose_succ_mul_eq ((m + 3) * B) (m + 2)
    have hle : (m + 2) * B ≤ (m + 3) * B - 1 := by
      have hadd : (m + 3) * B = (m + 2) * B + B := by ring
      omega
    have hmono : Nat.choose ((m + 2) * B) (m + 2) ≤ Nat.choose ((m + 3) * B - 1) (m + 2) :=
      Nat.choose_le_choose (m + 2) hle
    have hstep : B ^ (m + 3) * (m + 3) < Nat.choose ((m + 3) * B) (m + 3) * (m + 3) := by
      have hpos : 0 < (m + 3) * B := by nlinarith
      calc B ^ (m + 3) * (m + 3)
          = ((m + 3) * B) * B ^ (m + 2) := by rw [pow_succ]; ring
        _ < ((m + 3) * B) * Nat.choose ((m + 2) * B) (m + 2) := Nat.mul_lt_mul_of_pos_left hih hpos
        _ ≤ ((m + 3) * B) * Nat.choose ((m + 3) * B - 1) (m + 2) := Nat.mul_le_mul_left _ hmono
        _ = Nat.choose ((m + 3) * B) (m + 3) * (m + 3) := hmul.symm
    exact Nat.lt_of_mul_lt_mul_right hstep

/-! ### Kirshanova–May (`ePrint 2021/1255`): LSH-Meet-LWE Representation & Non-Wrap Survival Proofs -/

/-- **Kirshanova–May Rep-1 Representation Amplification (`ePrint 2021/1255`, §4)**:
Adding `ε ≥ 0` zero-cancellation `(+1, -1)` pairs on the `z = n - w` zero coordinates
(`2 ε ≤ z`) never decreases the number of additive representations `R_1 ≥ R_0`, and
strictly multiplies `R_0` whenever `ε ≥ 1` and `2 ε ≤ z` (since `C(z, ε) · C(z - ε, ε) ≥ 2`)! -/
theorem km21_lsh_rep1_count_ge_rep0 {R0 z eps : ℕ} (h2e : 2 * eps ≤ z) :
    R0 ≤ R0 * (Nat.choose z eps * Nat.choose (z - eps) eps) ∧
      (0 < R0 → 1 ≤ eps → R0 < R0 * (Nat.choose z eps * Nat.choose (z - eps) eps)) := by
  have h1 : 1 ≤ Nat.choose z eps := Nat.choose_pos (by omega)
  have h2 : 1 ≤ Nat.choose (z - eps) eps := Nat.choose_pos (by omega)
  have hprod1 : 1 ≤ Nat.choose z eps * Nat.choose (z - eps) eps := Nat.mul_le_mul h1 h2
  refine ⟨Nat.le_mul_of_pos_right R0 (by omega), fun hR0 heps => ?_⟩
  have hcz : 2 ≤ Nat.choose z eps := by
    obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
    obtain ⟨e', rfl⟩ : ∃ e', eps = e' + 1 := ⟨eps - 1, by omega⟩
    rw [Nat.choose_succ_succ]
    have ha : 1 ≤ Nat.choose z' e' := Nat.choose_pos (by omega)
    have hb : 1 ≤ Nat.choose z' (e' + 1) := Nat.choose_pos (by omega)
    simpa [Nat.succ_eq_add_one] using Nat.add_le_add ha hb
  have hprod2 : 2 ≤ Nat.choose z eps * Nat.choose (z - eps) eps := by nlinarith
  nlinarith

/-- **Kirshanova–May Odlyzko LSH Non-Wrap Survival Probability (`ePrint 2021/1255`, Lemma 1)**:
For error bound `0 < B < q / 2`, the per-coordinate LSH non-wrap collision probability
`p_1 = 1 - 2 B / q` lies strictly in `(0, 1)`, so matching `k` coordinates succeeds with
probability `p_1 ^ k ∈ (0, 1]` without enumerating error coordinates! -/
theorem km21_lsh_nonwrap_prob_bounds {B q : ℝ} (hB : 0 < B) (hBq : 2 * B < q) (k : ℕ) :
    0 < 1 - 2 * B / q ∧ 1 - 2 * B / q < 1 ∧ 0 < (1 - 2 * B / q) ^ k ∧ (1 - 2 * B / q) ^ k ≤ 1 := by
  have hq : 0 < q := by linarith
  have hdiv0 : 0 < 2 * B / q := div_pos (by linarith) hq
  have hdiv1 : 2 * B / q < 1 := (div_lt_one hq).mpr hBq
  refine ⟨by linarith, by linarith, pow_pos (by linarith) k, pow_le_one₀ (by linarith) (by linarith)⟩

/-- Representation-level `log₂` cost formulas underlying **Esser–Mukherjee–Sarkar
(`EM23`, ASIACRYPT 2023 / JoC 2024, `ePrint 2023/243`, §§3–4 & §7.1)** and `Guess.estimateEM23`:
1. Van Vredendaal polynomial-memory golden collision search on search space `D`:
   `em23VVLog2Real D = (3 / 4) · log₂ D`.
2. Single-level representation golden collision search (`Rep`) with list size `L₁` and `R₁`
   outer representations:
   `em23RepLog2Real L₁ R₁ = (3 / 2) · log₂ L₁ - log₂ R₁`.
3. Two-level Nested Collision Search (`Nested-2*`) exploiting `R₂` inner representations:
   `em23NestedLog2Real L₁ R₁ R₂ = (3 / 2) · log₂ L₁ - log₂ R₁ - (1 / 2) · log₂ R₂`.
4. Parallel Collision Search Time–Memory Trade-Off (`Nested-PCS`) with memory `M ≥ 1`:
   `em23NestedPCSLog2Real L₁ R₁ R₂ M = em23NestedLog2Real L₁ R₁ R₂ - (1 / 2) · log₂ M`. -/
noncomputable def em23VVLog2Real (D : ℝ) : ℝ :=
  (3 / 4 : ℝ) * (Real.log D / Real.log 2)

noncomputable def em23RepLog2Real (L₁ R₁ : ℝ) : ℝ :=
  (3 / 2 : ℝ) * (Real.log L₁ / Real.log 2) - Real.log R₁ / Real.log 2

noncomputable def em23NestedLog2Real (L₁ R₁ R₂ : ℝ) : ℝ :=
  em23RepLog2Real L₁ R₁ - (1 / 2 : ℝ) * (Real.log R₂ / Real.log 2)

noncomputable def em23NestedPCSLog2Real (L₁ R₁ R₂ M : ℝ) : ℝ :=
  em23NestedLog2Real L₁ R₁ R₂ - (1 / 2 : ℝ) * (Real.log M / Real.log 2)

/-- **Exact `EM23` Nested Collision Search Cancellation Identity (`ePrint 2023/243`, §4)**:
Filtering the outer list `L₁` by an arbitrary factor `K > 0` (`|L₁'| = L₁ / K`, `R₁' = R₁ / K`
surviving golden representations) and generating each element of `L₁'` via an inner collision
search with `R₂ > 0` inner representations (cost `(K / R₂)^{1/2}` per outer evaluation) yields
total work `((L₁ / K)^{3/2} / (R₁ / K)) · (K / R₂)^{1/2} = (L₁^{3/2} / R₁) · R₂^{-1/2}`
— cancelling `K` identically and accelerating single-level `Rep` by the exact factor `√R₂`! -/
theorem em23_nested_collision_algebraic_reduction {L₁ R₁ K R₂ : ℝ}
    (hL₁ : 0 < L₁) (hR₁ : 0 < R₁) (hK : 0 < K) (hR₂ : 0 < R₂) :
    ((L₁ / K) ^ (3 / 2 : ℝ) / (R₁ / K)) * (K / R₂) ^ (1 / 2 : ℝ) =
      (L₁ ^ (3 / 2 : ℝ) / R₁) * R₂ ^ (-(1 / 2 : ℝ)) ∧
    Real.log (((L₁ / K) ^ (3 / 2 : ℝ) / (R₁ / K)) * (K / R₂) ^ (1 / 2 : ℝ)) / Real.log 2 =
      em23NestedLog2Real L₁ R₁ R₂ := by
  have h1 : (L₁ / K) ^ (3 / 2 : ℝ) = L₁ ^ (3 / 2 : ℝ) / K ^ (3 / 2 : ℝ) :=
    Real.div_rpow hL₁.le hK.le _
  have h2 : (K / R₂) ^ (1 / 2 : ℝ) = K ^ (1 / 2 : ℝ) / R₂ ^ (1 / 2 : ℝ) :=
    Real.div_rpow hK.le hR₂.le _
  have hK32 : K ^ (3 / 2 : ℝ) = K * K ^ (1 / 2 : ℝ) := by
    have hsplit : (3 / 2 : ℝ) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [hsplit, Real.rpow_add hK, Real.rpow_one]
  have hKhalfPos : 0 < K ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hK _
  have hR2halfPos : 0 < R₂ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hR₂ _
  have hAlg : ((L₁ / K) ^ (3 / 2 : ℝ) / (R₁ / K)) * (K / R₂) ^ (1 / 2 : ℝ) =
      (L₁ ^ (3 / 2 : ℝ) / R₁) * R₂ ^ (-(1 / 2 : ℝ)) := by
    rw [h1, h2, hK32, Real.rpow_neg hR₂.le]
    field_simp [hK.ne', hR₁.ne', hKhalfPos.ne', hR2halfPos.ne']
  refine ⟨hAlg, ?_⟩
  rw [hAlg]
  have hL32Pos : 0 < L₁ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL₁ _
  have hR2negPos : 0 < R₂ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hR₂ _
  rw [Real.log_mul (div_pos hL32Pos hR₁).ne' hR2negPos.ne',
      Real.log_div hL32Pos.ne' hR₁.ne',
      Real.log_rpow hL₁, Real.log_rpow hR₂]
  unfold em23NestedLog2Real em23RepLog2Real
  ring

/-- **Parametric `EM23` Nested-Collision & PCS Dominance Theorem
(`ePrint 2023/243`, §§3–4 & §7.1, tied to `Guess.estimateEM23` & `Rep-0` combinatorics)**:
For EVERY real dimension `n > 0`, search space `D > 0`, outer list `L₁ > 0`, outer/inner
representation counts `R₁ ≥ 1`, `R₂ ≥ 1`, memory budget `M ≥ 1`, and sparse-secret zero-cancellation
parameters `(h, z, ε)` with `1 ≤ ε` and `2 * ε ≤ z`:
1. **Exact `v-V` base specialization**: at `L₁ = √D, R₁ = 1`, `em23RepLog2Real (√D) 1 = em23VVLog2Real D`.
2. **Representation advantage over van Vredendaal (`v-V`)**: `em23RepLog2Real L₁ R₁ < em23VVLog2Real D`
   iff `L₁ ^ (3 / 2 : ℝ) / R₁ < D ^ (3 / 4 : ℝ)`.
3. **Nested-2\* dominance over single-level `Rep`**: `em23NestedLog2Real L₁ R₁ R₂ ≤ em23RepLog2Real L₁ R₁`,
   with strict speedup `<` whenever `1 < R₂`; in particular, using exact `Rep-1` zero-cancellation
   pairs `R₂(z, ε) = C(z, ε) · C(z - ε, ε) ≥ 2` on `z` zero coordinates (`2ε ≤ z`, `ε ≥ 1`),
   `em23NestedLog2Real L₁ R₁ (R₂(z, ε)) ≤ em23RepLog2Real L₁ R₁ - 1 / 2 < em23RepLog2Real L₁ R₁`!
4. **Nested-PCS TMTO dominance & exact van Oorschot–Wiener invariant**:
   `2 * em23NestedPCSLog2Real L₁ R₁ R₂ M + log₂ M = 2 * em23NestedLog2Real L₁ R₁ R₂`, and
   `em23NestedPCSLog2Real L₁ R₁ R₂ M < em23NestedLog2Real L₁ R₁ R₂` whenever `1 < M`.
5. **Parametric exponent scaling over `n > 0` (covering all `Guess.estimateEM23` regimes)**:
   for any per-coordinate exponents `cPcs < cNest < cRep < cVV` (with `h` nonzero secret coordinates
   or arbitrary density), `2 ^ (cPcs * n) < 2 ^ (cNest * n) < 2 ^ (cRep * n) < 2 ^ (cVV * n)`! -/
theorem em23_nested_beats_vv_and_rep
    {n D L₁ R₁ R₂ M : ℝ} (hn : 0 < n) (hD : 0 < D) (hL₁ : 0 < L₁)
    (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂) (hM : 1 ≤ M)
    {h z ε : ℕ} (_hh : h ≤ z + h) (hε : 1 ≤ ε) (h2ε : 2 * ε ≤ z) :
    em23RepLog2Real (Real.sqrt D) 1 = em23VVLog2Real D ∧
    (em23RepLog2Real L₁ R₁ < em23VVLog2Real D ↔
      L₁ ^ (3 / 2 : ℝ) / R₁ < D ^ (3 / 4 : ℝ)) ∧
    em23NestedLog2Real L₁ R₁ R₂ ≤ em23RepLog2Real L₁ R₁ ∧
    (1 < R₂ → em23NestedLog2Real L₁ R₁ R₂ < em23RepLog2Real L₁ R₁) ∧
    em23NestedLog2Real L₁ R₁ ((Nat.choose z ε * Nat.choose (z - ε) ε : ℕ) : ℝ) ≤
      em23RepLog2Real L₁ R₁ - 1 / 2 ∧
    2 * em23NestedPCSLog2Real L₁ R₁ R₂ M + Real.log M / Real.log 2 =
      2 * em23NestedLog2Real L₁ R₁ R₂ ∧
    em23NestedPCSLog2Real L₁ R₁ R₂ M ≤ em23NestedLog2Real L₁ R₁ R₂ ∧
    (1 < M → em23NestedPCSLog2Real L₁ R₁ R₂ M < em23NestedLog2Real L₁ R₁ R₂) ∧
    (∀ cPcs cNest cRep cVV : ℝ, cPcs < cNest → cNest < cRep → cRep < cVV →
      (2 : ℝ) ^ (cPcs * n) < (2 : ℝ) ^ (cNest * n) ∧
      (2 : ℝ) ^ (cNest * n) < (2 : ℝ) ^ (cRep * n) ∧
      (2 : ℝ) ^ (cRep * n) < (2 : ℝ) ^ (cVV * n)) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR₁Pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one hR₁
  have h1 : em23RepLog2Real (Real.sqrt D) 1 = em23VVLog2Real D := by
    unfold em23RepLog2Real em23VVLog2Real
    rw [Real.log_sqrt hD.le, Real.log_one]
    ring
  have h2 : em23RepLog2Real L₁ R₁ < em23VVLog2Real D ↔
      L₁ ^ (3 / 2 : ℝ) / R₁ < D ^ (3 / 4 : ℝ) := by
    unfold em23RepLog2Real em23VVLog2Real
    have hL32 : 0 < L₁ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hL₁ _
    have hD34 : 0 < D ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hD _
    have hlogL : (3 / 2 : ℝ) * (Real.log L₁ / Real.log 2) - Real.log R₁ / Real.log 2 =
        Real.log (L₁ ^ (3 / 2 : ℝ) / R₁) / Real.log 2 := by
      rw [Real.log_div hL32.ne' hR₁Pos.ne', Real.log_rpow hL₁]; ring
    have hlogD : (3 / 4 : ℝ) * (Real.log D / Real.log 2) =
        Real.log (D ^ (3 / 4 : ℝ)) / Real.log 2 := by
      rw [Real.log_rpow hD]; ring
    rw [hlogL, hlogD, div_lt_div_iff_of_pos_right hln2]
    exact Real.log_lt_log_iff (div_pos hL32 hR₁Pos) hD34
  have h3 : em23NestedLog2Real L₁ R₁ R₂ ≤ em23RepLog2Real L₁ R₁ := by
    unfold em23NestedLog2Real
    have hlogNn : 0 ≤ Real.log R₂ / Real.log 2 := div_nonneg (Real.log_nonneg hR₂) hln2.le
    linarith
  have h4 : 1 < R₂ → em23NestedLog2Real L₁ R₁ R₂ < em23RepLog2Real L₁ R₁ := by
    intro hR2gt
    unfold em23NestedLog2Real
    have hlogPos : 0 < Real.log R₂ / Real.log 2 := div_pos (Real.log_pos hR2gt) hln2
    linarith
  have h5 : em23NestedLog2Real L₁ R₁ ((Nat.choose z ε * Nat.choose (z - ε) ε : ℕ) : ℝ) ≤
      em23RepLog2Real L₁ R₁ - 1 / 2 := by
    have hR2ge2Nat : 2 ≤ Nat.choose z ε * Nat.choose (z - ε) ε := by
      have hstrict := (km21_lsh_rep1_count_ge_rep0 (R0 := 1) h2ε).2 (by omega) hε
      omega
    have hR2ge2 : (2 : ℝ) ≤ ((Nat.choose z ε * Nat.choose (z - ε) ε : ℕ) : ℝ) := by
      exact_mod_cast hR2ge2Nat
    have hlogGe1 : 1 ≤ Real.log ((Nat.choose z ε * Nat.choose (z - ε) ε : ℕ) : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hln2, one_mul]
      exact Real.log_le_log (by norm_num) hR2ge2
    unfold em23NestedLog2Real
    linarith
  have h6 : 2 * em23NestedPCSLog2Real L₁ R₁ R₂ M + Real.log M / Real.log 2 =
      2 * em23NestedLog2Real L₁ R₁ R₂ := by
    unfold em23NestedPCSLog2Real; ring
  have h6le : em23NestedPCSLog2Real L₁ R₁ R₂ M ≤ em23NestedLog2Real L₁ R₁ R₂ := by
    unfold em23NestedPCSLog2Real
    have hlogNn : 0 ≤ Real.log M / Real.log 2 := div_nonneg (Real.log_nonneg hM) hln2.le
    linarith
  have h7 : 1 < M → em23NestedPCSLog2Real L₁ R₁ R₂ M < em23NestedLog2Real L₁ R₁ R₂ := by
    intro hMgt
    unfold em23NestedPCSLog2Real
    have hlogPos : 0 < Real.log M / Real.log 2 := div_pos (Real.log_pos hMgt) hln2
    linarith
  have h8 : ∀ cPcs cNest cRep cVV : ℝ, cPcs < cNest → cNest < cRep → cRep < cVV →
      (2 : ℝ) ^ (cPcs * n) < (2 : ℝ) ^ (cNest * n) ∧
      (2 : ℝ) ^ (cNest * n) < (2 : ℝ) ^ (cRep * n) ∧
      (2 : ℝ) ^ (cRep * n) < (2 : ℝ) ^ (cVV * n) := by
    intro cPcs cNest cRep cVV h12 h23 h34
    have hbase : (1 : ℝ) < 2 := by norm_num
    exact ⟨Real.rpow_lt_rpow_of_exponent_lt hbase (mul_lt_mul_of_pos_right h12 hn),
           Real.rpow_lt_rpow_of_exponent_lt hbase (mul_lt_mul_of_pos_right h23 hn),
           Real.rpow_lt_rpow_of_exponent_lt hbase (mul_lt_mul_of_pos_right h34 hn)⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h6le, h7, h8⟩

/-! ### Wave 24 — Exact `May21` `Rep-0` Ternary Fiber Counting over `Fin n → ℤ` -/

/-- **Exact `May21` `Rep-0` Ternary Decomposition Fiber Counting Theorem (`ePrint 2021/216` §3)**:
For ANY ternary target vector `s : Fin n → ℤ` (`∀ i, s i = 1 ∨ s i = -1 ∨ s i = 0`) with
`P = {i | s i = 1}`, `M = {i | s i = -1}`, `Z = {i | s i = 0}`, and any split counts `(p₁, m₁, ε)`:
1. The finite set `F_split` of all `Rep-0` additive decompositions `(s₁, s₂)` (`s₁, s₂ ∈ {-1, 0, 1}^n`,
   `s₁ + s₂ = s`) placing `p₁` ones on `P`, `m₁` minus-ones on `M`, and `ε` cancelling `(+1, -1)` /
   `ε` cancelling `(-1, +1)` pairs on `Z` has **EXACT** cardinality
   `Nat.choose P.card p₁ * Nat.choose M.card m₁ * Nat.choose Z.card ε * Nat.choose (Z.card - ε) ε`!
2. Every element `(s₁, s₂) ∈ F_split` satisfies the exact target weight equations
   `|{i | s₁ i = 1}| = p₁ + ε`, `|{i | s₁ i = -1}| = m₁ + ε`,
   `|{i | s₂ i = 1}| = (P.card - p₁) + ε`, `|{i | s₂ i = -1}| = (M.card - m₁) + ε`! -/
theorem may21_rep0_representation_card_eq {n : ℕ} (s : Fin n → ℤ)
    (hs : ∀ i : Fin n, s i = 1 ∨ s i = -1 ∨ s i = 0)
    (p₁ m₁ ε : ℕ) :
    let P : Finset (Fin n) := Finset.univ.filter (fun i => s i = 1)
    let M : Finset (Fin n) := Finset.univ.filter (fun i => s i = -1)
    let Z : Finset (Fin n) := Finset.univ.filter (fun i => s i = 0)
    let tritSet : Finset (Fin n → ℤ) :=
      Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))
    let F_split : Finset ((Fin n → ℤ) × (Fin n → ℤ)) :=
      (tritSet ×ˢ tritSet).filter fun p =>
        p.1 + p.2 = s ∧
        (P.filter (fun i => p.1 i = 1)).card = p₁ ∧
        (M.filter (fun i => p.1 i = -1)).card = m₁ ∧
        (Z.filter (fun i => p.1 i = 1)).card = ε ∧
        (Z.filter (fun i => p.1 i = -1)).card = ε
    F_split.card =
      Nat.choose P.card p₁ * Nat.choose M.card m₁ * Nat.choose Z.card ε * Nat.choose (Z.card - ε) ε ∧
    ∀ pair ∈ F_split,
      (Finset.univ.filter (fun i => pair.1 i = 1)).card = p₁ + ε ∧
      (Finset.univ.filter (fun i => pair.1 i = -1)).card = m₁ + ε ∧
      (Finset.univ.filter (fun i => pair.2 i = 1)).card = (P.card - p₁) + ε ∧
      (Finset.univ.filter (fun i => pair.2 i = -1)).card = (M.card - m₁) + ε := by
  intro P M Z tritSet F_split
  -- Build the exact bijection from `F_split` onto
  -- `P.powersetCard p₁ ×ˢ M.powersetCard m₁ ×ˢ (Z.powersetCard ε).sigma (fun A => (Z \ A).powersetCard ε)`!
  let Zpairs : Finset ((Finset (Fin n)) × (Finset (Fin n))) :=
    (Z.powersetCard ε).biUnion fun A => ((Z \ A).powersetCard ε).map
      ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩
  let Dom : Finset (Finset (Fin n) × Finset (Fin n) × (Finset (Fin n) × Finset (Fin n))) :=
    P.powersetCard p₁ ×ˢ (M.powersetCard m₁ ×ˢ Zpairs)
  have hZpairsCard : Zpairs.card = Nat.choose Z.card ε * Nat.choose (Z.card - ε) ε := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ A ∈ Z.powersetCard ε,
          (((Z \ A).powersetCard ε).map ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩).card =
            Nat.choose (Z.card - ε) ε := by
        intro A hA
        rw [Finset.card_map, Finset.card_powersetCard]
        have ⟨hsub, hcardA⟩ := Finset.mem_powersetCard.mp hA
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcardA]
      rw [Finset.sum_congr rfl (fun A hA => hterm A hA), Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]
    · intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map] at hx₁ hx₂
      obtain ⟨B₁, _, rfl⟩ := hx₁
      obtain ⟨B₂, _, hEq⟩ := hx₂
      exact hne (Prod.mk.inj hEq).1.symm
  have hDomCard : Dom.card =
      Nat.choose P.card p₁ * Nat.choose M.card m₁ * Nat.choose Z.card ε * Nat.choose (Z.card - ε) ε := by
    simp only [Dom, Finset.card_product, Finset.card_powersetCard, hZpairsCard]
    ring
  -- Helper: check `s₁ ∈ {-1, 0, 1}` membership
  have hmemTrit : ∀ f : Fin n → ℤ,
      f ∈ tritSet ↔ ∀ i : Fin n, f i = -1 ∨ f i = 0 ∨ f i = 1 := by
    intro f; simp [tritSet, Fintype.mem_piFinset]
  -- Bijection `F_split ↔ Dom`!
  have hbij : F_split.card = Dom.card := by
    refine Finset.card_bij
      (fun pair _ =>
        (P.filter (fun i => pair.1 i = 1),
         (M.filter (fun i => pair.1 i = -1),
          (Z.filter (fun i => pair.1 i = 1),
           Z.filter (fun i => pair.1 i = -1))))) ?_ ?_ ?_
    · intro pair hpair
      simp only [F_split, Finset.mem_filter, Finset.mem_product] at hpair
      obtain ⟨_, _, hp1, hm1, hz1, hzm1⟩ := hpair
      simp only [Dom, Zpairs, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_biUnion,
        Finset.mem_map]
      refine ⟨⟨Finset.filter_subset _ _, hp1⟩, ⟨Finset.filter_subset _ _, hm1⟩,
        Z.filter (fun i => pair.1 i = 1), ⟨Finset.filter_subset _ _, hz1⟩,
        Z.filter (fun i => pair.1 i = -1), ⟨?_, hzm1⟩, rfl⟩
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨hi.1, fun h1 => by omega⟩
    · intro pair₁ hp₁ pair₂ hp₂ heq
      simp only [F_split, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
      have hT1 := (hmemTrit pair₁.1).mp hp₁.1.1
      have hT1' := (hmemTrit pair₁.2).mp hp₁.1.2
      have hT2 := (hmemTrit pair₂.1).mp hp₂.1.1
      have hT2' := (hmemTrit pair₂.2).mp hp₂.1.2
      have hPeq := (Prod.mk.inj heq).1
      have hMeq := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hZ1eq := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).1
      have hZm1eq := (Prod.mk.inj (Prod.mk.inj (Prod.mk.inj heq).2).2).2
      have h1eq : pair₁.1 = pair₂.1 := by
        funext i
        have hsum1 : pair₁.1 i + pair₁.2 i = s i := by simpa [Pi.add_apply] using congrFun hp₁.2.1 i
        have hsum2 : pair₂.1 i + pair₂.2 i = s i := by simpa [Pi.add_apply] using congrFun hp₂.2.1 i
        rcases hs i with hsi | hsi | hsi
        · have hiP : i ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩
          have hiff : pair₁.1 i = 1 ↔ pair₂.1 i = 1 := by
            have := Finset.ext_iff.mp hPeq i
            simpa [hiP] using this
          rcases hT1 i with h | h | h <;> rcases hT1' i with h' | h' | h' <;>
          rcases hT2 i with k | k | k <;> rcases hT2' i with k' | k' | k' <;> omega
        · have hiM : i ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩
          have hiff : pair₁.1 i = -1 ↔ pair₂.1 i = -1 := by
            have := Finset.ext_iff.mp hMeq i
            simpa [hiM] using this
          rcases hT1 i with h | h | h <;> rcases hT1' i with h' | h' | h' <;>
          rcases hT2 i with k | k | k <;> rcases hT2' i with k' | k' | k' <;> omega
        · have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsi⟩
          have hiff1 : pair₁.1 i = 1 ↔ pair₂.1 i = 1 := by
            have := Finset.ext_iff.mp hZ1eq i
            simpa [hiZ] using this
          have hiffm1 : pair₁.1 i = -1 ↔ pair₂.1 i = -1 := by
            have := Finset.ext_iff.mp hZm1eq i
            simpa [hiZ] using this
          rcases hT1 i with h | h | h <;> rcases hT2 i with k | k | k <;> omega
      have h2eq : pair₁.2 = pair₂.2 := by
        funext i
        have hsum1 : pair₁.1 i + pair₁.2 i = s i := by simpa [Pi.add_apply] using congrFun hp₁.2.1 i
        have hsum2 : pair₂.1 i + pair₂.2 i = s i := by simpa [Pi.add_apply] using congrFun hp₂.2.1 i
        have := congrFun h1eq i
        omega
      exact Prod.ext h1eq h2eq
    · intro d hd
      simp only [Dom, Zpairs, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_biUnion,
        Finset.mem_map] at hd
      obtain ⟨⟨hAsub, hAcard⟩, ⟨hBsub, hBcard⟩, C, ⟨hCsub, hCcard⟩, D, ⟨hDsub, hDcard⟩, hCD⟩ := hd
      have hCDeq : (C, D) = d.2.2 := hCD
      let s₁ : Fin n → ℤ := fun i =>
        if i ∈ d.1 ∨ i ∈ C then 1
        else if i ∈ d.2.1 ∨ i ∈ D then -1
        else 0
      let s₂ : Fin n → ℤ := fun i => s i - s₁ i
      have hdisj : ∀ i : Fin n,
          ¬ (i ∈ d.1 ∧ i ∈ d.2.1) ∧ ¬ (i ∈ d.1 ∧ i ∈ C) ∧ ¬ (i ∈ d.1 ∧ i ∈ D) ∧
          ¬ (i ∈ d.2.1 ∧ i ∈ C) ∧ ¬ (i ∈ d.2.1 ∧ i ∈ D) ∧ ¬ (i ∈ C ∧ i ∈ D) := by
        intro i
        have hP : i ∈ d.1 → s i = 1 := fun h => (Finset.mem_filter.mp (hAsub h)).2
        have hM : i ∈ d.2.1 → s i = -1 := fun h => (Finset.mem_filter.mp (hBsub h)).2
        have hC : i ∈ C → s i = 0 := fun h => (Finset.mem_filter.mp (hCsub h)).2
        have hD : i ∈ D → s i = 0 ∧ i ∉ C := fun h => by
          have hd' := Finset.mem_sdiff.mp (hDsub h)
          exact ⟨(Finset.mem_filter.mp hd'.1).2, hd'.2⟩
        refine ⟨fun ⟨h1, h2⟩ => by linarith [hP h1, hM h2],
                fun ⟨h1, h2⟩ => by linarith [hP h1, hC h2],
                fun ⟨h1, h2⟩ => by linarith [hP h1, (hD h2).1],
                fun ⟨h1, h2⟩ => by linarith [hM h1, hC h2],
                fun ⟨h1, h2⟩ => by linarith [hM h1, (hD h2).1],
                fun ⟨h1, h2⟩ => (hD h2).2 h1⟩
      have hs₁T : s₁ ∈ tritSet := (hmemTrit s₁).mpr fun i => by
        dsimp only [s₁]; split_ifs <;> omega
      have hs₂T : s₂ ∈ tritSet := (hmemTrit s₂).mpr fun i => by
        have hP : i ∈ d.1 → s i = 1 := fun h => (Finset.mem_filter.mp (hAsub h)).2
        have hM : i ∈ d.2.1 → s i = -1 := fun h => (Finset.mem_filter.mp (hBsub h)).2
        have hC : i ∈ C → s i = 0 := fun h => (Finset.mem_filter.mp (hCsub h)).2
        have hD : i ∈ D → s i = 0 := fun h => (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hDsub h)).1).2
        dsimp only [s₂, s₁]
        rcases hs i with hsi | hsi | hsi <;> split_ifs with h1 h2
        · rcases h1 with h1 | h1
          · omega
          · linarith [hC h1]
        · rcases h2 with h2 | h2
          · linarith [hM h2]
          · linarith [hD h2]
        · omega
        · rcases h1 with h1 | h1
          · linarith [hP h1]
          · linarith [hC h1]
        · rcases h2 with h2 | h2
          · omega
          · linarith [hD h2]
        · omega
        · omega
        · omega
        · omega
      have hPf : P.filter (fun i => s₁ i = 1) = d.1 := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · intro ⟨hiP, heq1⟩
          have hsi : s i = 1 := (Finset.mem_filter.mp hiP).2
          have hnotC : i ∉ C := fun h => by linarith [(Finset.mem_filter.mp (hCsub h)).2]
          dsimp only [s₁] at heq1
          by_cases h1 : i ∈ d.1 ∨ i ∈ C
          · rcases h1 with h1 | h1
            · exact h1
            · exact False.elim (hnotC h1)
          · simp only [h1, ↓reduceIte] at heq1
            split_ifs at heq1; omega
        · intro hiA
          refine ⟨hAsub hiA, ?_⟩
          dsimp only [s₁]
          simp [hiA]
      have hMf : M.filter (fun i => s₁ i = -1) = d.2.1 := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · intro ⟨hiM, heqm1⟩
          have hsi : s i = -1 := (Finset.mem_filter.mp hiM).2
          have hnotD : i ∉ D := fun h => by
            linarith [(Finset.mem_filter.mp (Finset.mem_sdiff.mp (hDsub h)).1).2]
          dsimp only [s₁] at heqm1
          by_cases h1 : i ∈ d.1 ∨ i ∈ C
          · simp only [h1, ↓reduceIte] at heqm1; omega
          · simp only [h1, ↓reduceIte] at heqm1
            by_cases h2 : i ∈ d.2.1 ∨ i ∈ D
            · rcases h2 with h2 | h2
              · exact h2
              · exact False.elim (hnotD h2)
            · simp only [h2, ↓reduceIte] at heqm1; omega
        · intro hiB
          have ⟨h1, _, _, h4, _, _⟩ := hdisj i
          have hnot1 : ¬ (i ∈ d.1 ∨ i ∈ C) := fun h => by
            rcases h with h | h
            · exact h1 ⟨h, hiB⟩
            · exact h4 ⟨hiB, h⟩
          refine ⟨hBsub hiB, ?_⟩
          dsimp only [s₁]
          simp [hnot1, hiB]
      have hZf1 : Z.filter (fun i => s₁ i = 1) = C := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · intro ⟨hiZ, heq1⟩
          have hsi : s i = 0 := (Finset.mem_filter.mp hiZ).2
          have hnotA : i ∉ d.1 := fun h => by linarith [(Finset.mem_filter.mp (hAsub h)).2]
          dsimp only [s₁] at heq1
          by_cases h1 : i ∈ d.1 ∨ i ∈ C
          · rcases h1 with h1 | h1
            · exact False.elim (hnotA h1)
            · exact h1
          · simp only [h1, ↓reduceIte] at heq1
            split_ifs at heq1; omega
        · intro hiC
          refine ⟨hCsub hiC, ?_⟩
          dsimp only [s₁]
          simp [hiC]
      have hZfm1 : Z.filter (fun i => s₁ i = -1) = D := by
        ext i; simp only [Finset.mem_filter]
        constructor
        · intro ⟨hiZ, heqm1⟩
          have hsi : s i = 0 := (Finset.mem_filter.mp hiZ).2
          have hnotB : i ∉ d.2.1 := fun h => by linarith [(Finset.mem_filter.mp (hBsub h)).2]
          dsimp only [s₁] at heqm1
          by_cases h1 : i ∈ d.1 ∨ i ∈ C
          · simp only [h1, ↓reduceIte] at heqm1; omega
          · simp only [h1, ↓reduceIte] at heqm1
            by_cases h2 : i ∈ d.2.1 ∨ i ∈ D
            · rcases h2 with h2 | h2
              · exact False.elim (hnotB h2)
              · exact h2
            · simp only [h2, ↓reduceIte] at heqm1; omega
        · intro hiD
          have ⟨_, _, h3, _, _, h6⟩ := hdisj i
          have hnot1 : ¬ (i ∈ d.1 ∨ i ∈ C) := fun h => by
            rcases h with h | h
            · exact h3 ⟨h, hiD⟩
            · exact h6 ⟨h, hiD⟩
          refine ⟨(Finset.mem_sdiff.mp (hDsub hiD)).1, ?_⟩
          dsimp only [s₁]
          simp [hnot1, hiD]
      refine ⟨(s₁, s₂), ?_, ?_⟩
      · simp only [F_split, Finset.mem_filter, Finset.mem_product]
        refine ⟨⟨hs₁T, hs₂T⟩, ?_, by rw [hPf, hAcard], by rw [hMf, hBcard],
          by rw [hZf1, hCcard], by rw [hZfm1, hDcard]⟩
        funext i; simp only [Pi.add_apply, s₂]; ring
      · rw [hPf, hMf, hZf1, hZfm1, hCDeq]
  refine ⟨hbij.trans hDomCard, fun pair hpair => ?_⟩
  simp only [F_split, Finset.mem_filter, Finset.mem_product] at hpair
  obtain ⟨⟨hT1, hT2⟩, hsum, hp1, hm1, hz1, hzm1⟩ := hpair
  have h1T := (hmemTrit pair.1).mp hT1
  have h2T := (hmemTrit pair.2).mp hT2
  -- Disjoint decomposition of `{i | pair.1 i = 1} = (P ∩ {s₁ = 1}) ∪ (Z ∩ {s₁ = 1})`, etc.!
  have hPMZ_disj1 : Disjoint (P.filter (fun i => pair.1 i = 1)) (Z.filter (fun i => pair.1 i = 1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, Z, Finset.mem_filter] at h1 h2; linarith
  have hPMZ_disj2 : Disjoint (M.filter (fun i => pair.1 i = -1)) (Z.filter (fun i => pair.1 i = -1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [M, Z, Finset.mem_filter] at h1 h2; linarith
  have hPMZ_disj3 : Disjoint (P.filter (fun i => pair.2 i = 1)) (Z.filter (fun i => pair.2 i = 1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, Z, Finset.mem_filter] at h1 h2; linarith
  have hPMZ_disj4 : Disjoint (M.filter (fun i => pair.2 i = -1)) (Z.filter (fun i => pair.2 i = -1)) := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [M, Z, Finset.mem_filter] at h1 h2; linarith
  have h1pos : Finset.univ.filter (fun i => pair.1 i = 1) =
      P.filter (fun i => pair.1 i = 1) ∪ Z.filter (fun i => pair.1 i = 1) := by
    ext i; simp only [P, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsi := hs i
    have hsumi : pair.1 i + pair.2 i = s i := by simpa [Pi.add_apply] using congrFun hsum i
    have h2i := h2T i
    constructor
    · intro h1
      rcases hsi with h | h | h
      · exact Or.inl ⟨h, h1⟩
      · rcases h2i with k | k | k <;> omega
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have h1neg : Finset.univ.filter (fun i => pair.1 i = -1) =
      M.filter (fun i => pair.1 i = -1) ∪ Z.filter (fun i => pair.1 i = -1) := by
    ext i; simp only [M, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsi := hs i
    have hsumi : pair.1 i + pair.2 i = s i := by simpa [Pi.add_apply] using congrFun hsum i
    have h2i := h2T i
    constructor
    · intro h1
      rcases hsi with h | h | h
      · rcases h2i with k | k | k <;> omega
      · exact Or.inl ⟨h, h1⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have h2pos : Finset.univ.filter (fun i => pair.2 i = 1) =
      P.filter (fun i => pair.2 i = 1) ∪ Z.filter (fun i => pair.2 i = 1) := by
    ext i; simp only [P, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsi := hs i
    have hsumi : pair.1 i + pair.2 i = s i := by simpa [Pi.add_apply] using congrFun hsum i
    have h1i := h1T i
    constructor
    · intro h2
      rcases hsi with h | h | h
      · exact Or.inl ⟨h, h2⟩
      · rcases h1i with k | k | k <;> omega
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have h2neg : Finset.univ.filter (fun i => pair.2 i = -1) =
      M.filter (fun i => pair.2 i = -1) ∪ Z.filter (fun i => pair.2 i = -1) := by
    ext i; simp only [M, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsi := hs i
    have hsumi : pair.1 i + pair.2 i = s i := by simpa [Pi.add_apply] using congrFun hsum i
    have h1i := h1T i
    constructor
    · intro h2
      rcases hsi with h | h | h
      · rcases h1i with k | k | k <;> omega
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  have hP2Eq : P.filter (fun i => pair.2 i = 1) = P \ P.filter (fun i => pair.1 i = 1) := by
    ext i; simp only [P, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsumi : pair.1 i + pair.2 i = s i := by simpa [Pi.add_apply] using congrFun hsum i
    have h1i := h1T i; have h2i := h2T i
    constructor
    · intro ⟨hsi, h2⟩; refine ⟨hsi, fun ⟨_, h1⟩ => by omega⟩
    · intro ⟨hsi, hnot⟩
      refine ⟨hsi, ?_⟩
      rcases h1i with h1 | h1 | h1 <;> rcases h2i with h2 | h2 | h2 <;>
        (try exact False.elim (hnot ⟨hsi, h1⟩)) <;> omega
  have hM2Eq : M.filter (fun i => pair.2 i = -1) = M \ M.filter (fun i => pair.1 i = -1) := by
    ext i; simp only [M, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsumi : pair.1 i + pair.2 i = s i := by simpa [Pi.add_apply] using congrFun hsum i
    have h1i := h1T i; have h2i := h2T i
    constructor
    · intro ⟨hsi, h2⟩; refine ⟨hsi, fun ⟨_, h1⟩ => by omega⟩
    · intro ⟨hsi, hnot⟩
      refine ⟨hsi, ?_⟩
      rcases h1i with h1 | h1 | h1 <;> rcases h2i with h2 | h2 | h2 <;>
        (try exact False.elim (hnot ⟨hsi, h1⟩)) <;> omega
  have hZ2pEq : Z.filter (fun i => pair.2 i = 1) = Z.filter (fun i => pair.1 i = -1) := by
    ext i; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsumi : pair.1 i + pair.2 i = s i := by simpa [Pi.add_apply] using congrFun hsum i
    omega
  have hZ2mEq : Z.filter (fun i => pair.2 i = -1) = Z.filter (fun i => pair.1 i = 1) := by
    ext i; simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    have hsumi : pair.1 i + pair.2 i = s i := by simpa [Pi.add_apply] using congrFun hsum i
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1pos, Finset.card_union_of_disjoint hPMZ_disj1, hp1, hz1]
  · rw [h1neg, Finset.card_union_of_disjoint hPMZ_disj2, hm1, hzm1]
  · rw [h2pos, Finset.card_union_of_disjoint hPMZ_disj3, hP2Eq,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hp1, hZ2pEq, hzm1]
  · rw [h2neg, Finset.card_union_of_disjoint hPMZ_disj4, hM2Eq,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hm1, hZ2mEq, hz1]

/-! ### Wave 26 — Exact `Finset.card` Bridge into Certified `May21` `Rep-0` Bounds -/

/-- Exact ternary half-vector space `S_half(n, wPos, wNeg)` of all vectors `v ∈ {-1, 0, 1}^n`
with exactly `wPos` entries equal to `1` and `wNeg` entries equal to `-1`. -/
def may21Rep0HalfSpace (n wPos wNeg : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))).filter fun v =>
    (Finset.univ.filter (fun i => v i = 1)).card = wPos ∧
    (Finset.univ.filter (fun i => v i = -1)).card = wNeg

/-- Exact `May21` `Rep-0` balanced additive representation fiber `F_split(s, p₁, m₁, ε)` over
`{-1, 0, 1}^n × {-1, 0, 1}^n`: all pairs `(s₁, s₂)` with `s₁ + s₂ = s` placing `p₁` ones on
`P = {i | s i = 1}`, `m₁` minus-ones on `M = {i | s i = -1}`, and `ε` cancelling `(+1, -1)` /
`ε` cancelling `(-1, +1)` pairs on `Z = {i | s i = 0}`. -/
def may21Rep0Fiber {n : ℕ} (s : Fin n → ℤ) (p₁ m₁ ε : ℕ) :
    Finset ((Fin n → ℤ) × (Fin n → ℤ)) :=
  let P : Finset (Fin n) := Finset.univ.filter (fun i => s i = 1)
  let M : Finset (Fin n) := Finset.univ.filter (fun i => s i = -1)
  let Z : Finset (Fin n) := Finset.univ.filter (fun i => s i = 0)
  let tritSet : Finset (Fin n → ℤ) :=
    Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))
  (tritSet ×ˢ tritSet).filter fun p =>
    p.1 + p.2 = s ∧
    (P.filter (fun i => p.1 i = 1)).card = p₁ ∧
    (M.filter (fun i => p.1 i = -1)).card = m₁ ∧
    (Z.filter (fun i => p.1 i = 1)).card = ε ∧
    (Z.filter (fun i => p.1 i = -1)).card = ε

/-- Exact cardinality of the ternary half-vector space `may21Rep0HalfSpace n wPos wNeg`:
`C(n, wPos) · C(n - wPos, wNeg)`. -/
theorem may21Rep0HalfSpace_card_eq (n wPos wNeg : ℕ) :
    (may21Rep0HalfSpace n wPos wNeg).card =
      Nat.choose n wPos * Nat.choose (n - wPos) wNeg := by
  let U : Finset (Fin n) := Finset.univ
  let Dom : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (U.powersetCard wPos).biUnion fun A => ((U \ A).powersetCard wNeg).map
      ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩
  have hUcard : U.card = n := Fintype.card_fin n
  have hDomCard : Dom.card = Nat.choose n wPos * Nat.choose (n - wPos) wNeg := by
    rw [Finset.card_biUnion]
    · have hterm : ∀ A ∈ U.powersetCard wPos,
          (((U \ A).powersetCard wNeg).map ⟨fun B => (A, B), fun _ _ h => (Prod.mk.inj h).2⟩).card =
            Nat.choose (n - wPos) wNeg := by
        intro A hA
        rw [Finset.card_map, Finset.card_powersetCard]
        have ⟨hsub, hcardA⟩ := Finset.mem_powersetCard.mp hA
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hUcard, hcardA]
      rw [Finset.sum_congr rfl (fun A hA => hterm A hA), Finset.sum_const, Finset.card_powersetCard,
        hUcard, smul_eq_mul]
    · intro A₁ _ A₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx₁ hx₂
      simp only [Finset.mem_map] at hx₁ hx₂
      obtain ⟨B₁, _, rfl⟩ := hx₁
      obtain ⟨B₂, _, hEq⟩ := hx₂
      exact hne (Prod.mk.inj hEq).1.symm
  have hbij : (may21Rep0HalfSpace n wPos wNeg).card = Dom.card := by
    refine Finset.card_bij
      (fun v _ => (U.filter (fun i => v i = 1), U.filter (fun i => v i = -1))) ?_ ?_ ?_
    · intro v hv
      simp only [may21Rep0HalfSpace, Finset.mem_filter, Fintype.mem_piFinset] at hv
      simp only [Dom, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map]
      refine ⟨U.filter (fun i => v i = 1), ⟨Finset.filter_subset _ _, hv.2.1⟩,
        U.filter (fun i => v i = -1), ⟨?_, hv.2.2⟩, rfl⟩
      intro i hi
      simp only [Finset.mem_filter] at hi
      simp only [Finset.mem_sdiff, Finset.mem_filter]
      exact ⟨hi.1, fun h1 => by omega⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [may21Rep0HalfSpace, Finset.mem_filter, Fintype.mem_piFinset,
        Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
      have h1eq := (Prod.mk.inj heq).1
      have hm1eq := (Prod.mk.inj heq).2
      funext i
      have hiff1 : v₁ i = 1 ↔ v₂ i = 1 := by
        have := Finset.ext_iff.mp h1eq i
        simpa [U] using this
      have hiffm1 : v₁ i = -1 ↔ v₂ i = -1 := by
        have := Finset.ext_iff.mp hm1eq i
        simpa [U] using this
      rcases hv₁.1 i with h | h | h <;> rcases hv₂.1 i with k | k | k <;> omega
    · intro d hd
      simp only [Dom, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.mem_map] at hd
      obtain ⟨A, ⟨_, hAcard⟩, B, ⟨hBsub, hBcard⟩, hAB⟩ := hd
      let v : Fin n → ℤ := fun i => if i ∈ A then 1 else if i ∈ B then -1 else 0
      have hdisj : ∀ i : Fin n, ¬ (i ∈ A ∧ i ∈ B) := fun i ⟨hA, hB⟩ =>
        (Finset.mem_sdiff.mp (hBsub hB)).2 hA
      have hVf1 : U.filter (fun i => v i = 1) = A := by
        ext i; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, v]
        split_ifs with hA hB <;> simp [hA]
      have hVfm1 : U.filter (fun i => v i = -1) = B := by
        ext i; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, v]
        by_cases hA : i ∈ A
        · simp only [hA, ↓reduceIte]
          have hnotB : i ∉ B := fun hB => hdisj i ⟨hA, hB⟩
          simp [hnotB]
        · simp only [hA, ↓reduceIte]
          by_cases hB : i ∈ B <;> simp [hB]
      refine ⟨v, ?_, ?_⟩
      · simp only [may21Rep0HalfSpace, Finset.mem_filter, Fintype.mem_piFinset,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun i => by dsimp only [v]; split_ifs <;> omega, ?_, ?_⟩
        · simpa [U] using congrArg Finset.card hVf1 |>.trans hAcard
        · simpa [U] using congrArg Finset.card hVfm1 |>.trans hBcard
      · have hAB' : (A, B) = d := hAB
        rw [hVf1, hVfm1, hAB']
  exact hbij.trans hDomCard

/-- Every pair `(s₁, s₂)` in the balanced `Rep-0` fiber `may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps`
belongs to `(S₁ ×ˢ S₂).filter (fun p => p.1 + p.2 = s)` with exact half-space weights. -/
theorem may21Rep0Fiber_subset_halfSpace_prod {n posCnt negCnt eps : ℕ}
    (s : Fin n → ℤ)
    (hs : ∀ i : Fin n, s i = 1 ∨ s i = -1 ∨ s i = 0)
    (hPos : (Finset.univ.filter (fun i => s i = 1)).card = posCnt)
    (hNeg : (Finset.univ.filter (fun i => s i = -1)).card = negCnt) :
    may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps ⊆
      (may21Rep0HalfSpace n (posCnt / 2 + eps) (negCnt / 2 + eps) ×ˢ
        may21Rep0HalfSpace n ((posCnt - posCnt / 2) + eps) ((negCnt - negCnt / 2) + eps)).filter
          (fun p => p.1 + p.2 = s) := by
  intro pair hpair
  have hweights := (may21_rep0_representation_card_eq s hs (posCnt / 2) (negCnt / 2) eps).2 pair hpair
  simp only [may21Rep0Fiber, Finset.mem_filter, Finset.mem_product] at hpair
  simp only [may21Rep0HalfSpace, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨⟨hpair.1.1, hweights.1, hweights.2.1⟩,
    ⟨hpair.1.2, ?_, ?_⟩⟩, hpair.2.1⟩
  · simpa only [hPos] using hweights.2.2.1
  · simpa only [hNeg] using hweights.2.2.2

/-- Exact `Finset.card` identity for `may21Rep0Log2L1Real`:
`may21Rep0Log2L1Real n posCnt negCnt eps = log₂ |may21Rep0HalfSpace n (pMax + eps) (mMax + eps)|`. -/
theorem may21Rep0Log2L1Real_eq_log2_card {n posCnt negCnt eps : ℕ}
    (hcap : (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ n) :
    may21Rep0Log2L1Real n posCnt negCnt eps =
      Real.log (((may21Rep0HalfSpace n ((posCnt - posCnt / 2) + eps)
        ((negCnt - negCnt / 2) + eps)).card : ℕ) : ℝ) / Real.log 2 := by
  set pMax := posCnt - posCnt / 2
  set mMax := negCnt - negCnt / 2
  rw [may21Rep0HalfSpace_card_eq]
  have hc1Pos : (0 : ℝ) < (Nat.choose n (pMax + eps) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : pMax + eps ≤ n)
  have hc2Pos : (0 : ℝ) < (Nat.choose (n - (pMax + eps)) (mMax + eps) : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : mMax + eps ≤ n - (pMax + eps))
  unfold may21Rep0Log2L1Real
  dsimp only
  push_cast
  rw [Real.log_mul hc1Pos.ne' hc2Pos.ne', add_div]

/-- **Exact `Finset.card` Identity for `may21Rep0Log2RReal`**:
For ANY ternary target secret `s : Fin n → ℤ` with `hPos` entries `+1` and `hNeg` entries `-1`,
and any valid zero-cancellation count `2 * eps ≤ n - (posCnt + negCnt)`,
`may21Rep0Log2RReal n posCnt negCnt eps` is **EXACTLY EQUAL** to
`log₂ |(may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps)|` directly via
`may21_rep0_representation_card_eq`! -/
theorem may21Rep0Log2RReal_eq_log2_card {n posCnt negCnt eps : ℕ}
    (s : Fin n → ℤ)
    (hs : ∀ i : Fin n, s i = 1 ∨ s i = -1 ∨ s i = 0)
    (hPos : (Finset.univ.filter (fun i => s i = 1)).card = posCnt)
    (hNeg : (Finset.univ.filter (fun i => s i = -1)).card = negCnt)
    (h2e : 2 * eps ≤ n - (posCnt + negCnt)) :
    may21Rep0Log2RReal n posCnt negCnt eps =
      Real.log (((may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps).card : ℕ) : ℝ) / Real.log 2 := by
  set P : Finset (Fin n) := Finset.univ.filter (fun i => s i = 1)
  set M : Finset (Fin n) := Finset.univ.filter (fun i => s i = -1)
  set Z : Finset (Fin n) := Finset.univ.filter (fun i => s i = 0)
  have hPM : Disjoint P M := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, M, Finset.mem_filter] at h1 h2; omega
  have hPMZ : Disjoint (P ∪ M) Z := by
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [P, M, Z, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  have hunion : P ∪ M ∪ Z = Finset.univ := by
    ext i
    simp only [P, M, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases hs i with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hsumCard : P.card + M.card + Z.card = n := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hPMZ, Finset.card_union_of_disjoint hPM,
        Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hZcard : Z.card = n - (posCnt + negCnt) := by omega
  have hcard := (may21_rep0_representation_card_eq s hs (posCnt / 2) (negCnt / 2) eps).1
  change (may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps).card =
    Nat.choose P.card (posCnt / 2) * Nat.choose M.card (negCnt / 2) *
      Nat.choose Z.card eps * Nat.choose (Z.card - eps) eps at hcard
  rw [hcard, hPos, hNeg, hZcard]
  set z := n - (posCnt + negCnt)
  have hc1 : (0 : ℝ) < (Nat.choose posCnt (posCnt / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self posCnt 2)
  have hc2 : (0 : ℝ) < (Nat.choose negCnt (negCnt / 2) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.div_le_self negCnt 2)
  have hc3 : (0 : ℝ) < (Nat.choose z eps : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : eps ≤ z)
  have hc4 : (0 : ℝ) < (Nat.choose (z - eps) eps : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : eps ≤ z - eps)
  unfold may21Rep0Log2RReal
  dsimp only
  push_cast
  rw [Real.log_mul (by positivity) hc4.ne',
      Real.log_mul (by positivity) hc3.ne',
      Real.log_mul hc1.ne' hc2.ne']
  ring

/-- **Exact `Finset.card`-Linked Classical MITM & All-`ε` May (`CRYPTO 2021`) `Rep-0`
Lower-Bound Soundness**:
Whenever `Guess.certifyMITMAndRep0LowerBound` returns `true` (`decide +kernel`), for ANY
target ternary secret `s : Fin p.n → ℤ` matching `p.xs = .sparseTernary posCnt negCnt` and
EVERY valid zero-cancellation count `eps`, the certified lower bound `(targetBits : ℝ)` holds
directly against the exact `Finset.card` half-vector space `may21Rep0HalfSpace` and exact
additive representation fiber `may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps`! -/
theorem Guess.certifyMITMAndRep0LowerBound_card_sound
    {rawParams : LWEParams} {targetBits : ℚ} {prec : ℕ}
    (hcert : Guess.certifyMITMAndRep0LowerBound rawParams targetBits prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ (posCnt negCnt : ℕ), p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ (s : Fin p.n → ℤ),
            (∀ i : Fin p.n, s i = 1 ∨ s i = -1 ∨ s i = 0) →
            (Finset.univ.filter (fun i => s i = 1)).card = posCnt →
            (Finset.univ.filter (fun i => s i = -1)).card = negCnt →
            ∀ eps : ℕ,
              2 * eps ≤ p.n - (posCnt + negCnt) →
              (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
              let log2L1 := Real.log (((may21Rep0HalfSpace p.n
                ((posCnt - posCnt / 2) + eps) ((negCnt - negCnt / 2) + eps)).card : ℕ) : ℝ) /
                  Real.log 2
              let log2R := Real.log (((may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps).card : ℕ) : ℝ) /
                  Real.log 2
              (targetBits : ℝ) ≤ log2AddReal ((1 / 2 : ℝ) * log2L1) (log2L1 - log2R)) := by
  intro p
  obtain ⟨hmitm, hrep⟩ := Guess.certifyMITMAndRep0LowerBound_sound hcert
  refine ⟨hmitm, fun posCnt negCnt hxs => ?_⟩
  obtain ⟨hpm, heps⟩ := hrep posCnt negCnt hxs
  refine ⟨hpm, fun s hs hPos hNeg eps h2e hcap => ?_⟩
  have hL1 := may21Rep0Log2L1Real_eq_log2_card hcap
  have hR := may21Rep0Log2RReal_eq_log2_card s hs hPos hNeg h2e
  have h := heps eps h2e hcap
  change (targetBits : ℝ) ≤
    log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
      (may21Rep0Log2L1Real p.n posCnt negCnt eps -
        may21Rep0Log2RReal p.n posCnt negCnt eps) at h
  rw [hL1, hR] at h
  exact h

/-- **Exact `Finset.card`-Linked Quantum BHT/Grover & All-`ε` Quantum May (`CRYPTO 2021`) `Rep-0`
Lower-Bound Soundness**:
Whenever `Guess.certifyQuantumMITMAndRep0LowerBound` returns `true` (`decide +kernel`), for ANY
target ternary secret `s : Fin p.n → ℤ` matching `p.xs = .sparseTernary posCnt negCnt` and
EVERY valid zero-cancellation count `eps`, the certified quantum lower bound `(targetBits : ℝ)`
holds directly against the exact `Finset.card` half-vector space `may21Rep0HalfSpace` and exact
additive representation fiber `may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps`! -/
theorem Guess.certifyQuantumMITMAndRep0LowerBound_card_sound
    {rawParams : LWEParams} {targetBits : ℚ} {prec : ℕ}
    (hcert : Guess.certifyQuantumMITMAndRep0LowerBound rawParams targetBits prec = true) :
    let p := rawParams.normalize prec
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) ∧
      (∀ (posCnt negCnt : ℕ), p.xs = .sparseTernary posCnt negCnt →
        posCnt + negCnt ≤ p.n ∧
          ∀ (s : Fin p.n → ℤ),
            (∀ i : Fin p.n, s i = 1 ∨ s i = -1 ∨ s i = 0) →
            (Finset.univ.filter (fun i => s i = 1)).card = posCnt →
            (Finset.univ.filter (fun i => s i = -1)).card = negCnt →
            ∀ eps : ℕ,
              2 * eps ≤ p.n - (posCnt + negCnt) →
              (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
              let log2L1 := Real.log (((may21Rep0HalfSpace p.n
                ((posCnt - posCnt / 2) + eps) ((negCnt - negCnt / 2) + eps)).card : ℕ) : ℝ) /
                  Real.log 2
              let log2R := Real.log (((may21Rep0Fiber s (posCnt / 2) (negCnt / 2) eps).card : ℕ) : ℝ) /
                  Real.log 2
              (targetBits : ℝ) ≤
                (1 / 2 : ℝ) * log2AddReal ((1 / 2 : ℝ) * log2L1) (log2L1 - log2R)) := by
  intro p
  obtain ⟨hmitm, hrep⟩ := Guess.certifyQuantumMITMAndRep0LowerBound_sound hcert
  refine ⟨hmitm, fun posCnt negCnt hxs => ?_⟩
  obtain ⟨hpm, heps⟩ := hrep posCnt negCnt hxs
  refine ⟨hpm, fun s hs hPos hNeg eps h2e hcap => ?_⟩
  have hL1 := may21Rep0Log2L1Real_eq_log2_card hcap
  have hR := may21Rep0Log2RReal_eq_log2_card s hs hPos hNeg h2e
  have h := heps eps h2e hcap
  change (targetBits : ℝ) ≤
    (1 / 2 : ℝ) *
      log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
        (may21Rep0Log2L1Real p.n posCnt negCnt eps -
          may21Rep0Log2RReal p.n posCnt negCnt eps) at h
  rw [hL1, hR] at h
  exact h

end FormalProof4FHE.LWE.Estimator
