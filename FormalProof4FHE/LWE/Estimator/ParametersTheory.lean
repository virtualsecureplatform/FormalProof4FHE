/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Parameters
public import FormalProof4FHE.LWE.Estimator.IntervalSoundness
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# Formal Correctness of LWE Parameter Transformations

Proves the algebraic correctness of the LWE instance transformations used by
`lwe-estimator` (`LWEParameters.normalize`, `LWEParameters.amplify_m`):
1. **Normal-form LWE reduction (`normal_form_identity`)**:
   Given LWE samples `b₁ = s ᵀ A₁ + e₁` and `b₂ = s ᵀ A₂ + e₂` over `ZMod q` with
   invertible `A₁ : Matrix (Fin n) (Fin n) (ZMod q)`, setting
   `A' = -A₁⁻¹ * A₂`, `b' = b₂ - b₁ * (A₁⁻¹ * A₂)`, and `s' = -e₁` satisfies
   `b' = s' ᵀ A' + e₂` identically — replacing the secret `s` with the error `-e₁`
   at the cost of `n` samples!
2. **Sample amplification (`amplify_linear_combination`)**:
   Any linear combination `w` of `m` LWE samples `(A, b = s ᵀ A + e)` yields a valid
   LWE sample `(A *ᵥ w, b ⬝ᵥ w)` with secret `s` and error `e ⬝ᵥ w`.
   In particular, for a `k`-sparse `±1` combination vector `w`, `∑_i w_i² = k`.
-/

namespace FormalProof4FHE.LWE.Estimator

open Matrix

/-- **Normal-Form LWE Transformation Theorem**:
Given `m₁ = n` samples `(A₁, b₁)` with `b₁ = vecMul s A₁ + e₁` and `m₂` samples `(A₂, b₂)`
with `b₂ = vecMul s A₂ + e₂` over `ZMod q`, if `A₁` has a right inverse `A₁Inv` (`A₁ * A₁Inv = 1`),
then the transformed instance `A' = A₁Inv * A₂`, `b' = b₂ - vecMul b₁ (A₁Inv * A₂)` is a valid
LWE instance with new secret `s' = -e₁` and unchanged error `e₂`:
`b' = vecMul (-e₁) (A₁Inv * A₂) + e₂`. -/
theorem normal_form_identity {n m₂ q : ℕ}
    (A₁ A₁Inv : Matrix (Fin n) (Fin n) (ZMod q))
    (hInv : A₁ * A₁Inv = 1)
    (A₂ : Matrix (Fin n) (Fin m₂) (ZMod q))
    (s e₁ : Fin n → ZMod q) (e₂ : Fin m₂ → ZMod q) :
    let b₁ := vecMul s A₁ + e₁
    let b₂ := vecMul s A₂ + e₂
    let A' := A₁Inv * A₂
    let b' := b₂ - vecMul b₁ (A₁Inv * A₂)
    b' = vecMul (-e₁) A' + e₂ := by
  intro b₁ b₂ A' b'
  dsimp only [b₁, b₂, A', b']
  rw [add_vecMul, vecMul_vecMul, ← Matrix.mul_assoc, hInv, Matrix.one_mul, neg_vecMul]
  ext j
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply]
  ring

/-- **Secret-Error Swap Identity (`m = n`)**:
When `m = n` and `A₁` is invertible (`A₁ * A₁Inv = 1`), transforming `(A₁, b₁)` into
`(A₁Inv, vecMul b₁ A₁Inv)` satisfies `vecMul b₁ A₁Inv = vecMul e₁ A₁Inv + s`,
exchanging the roles of secret `s` and error `e₁`! -/
theorem secret_error_swap_identity {n q : ℕ}
    (A₁ A₁Inv : Matrix (Fin n) (Fin n) (ZMod q))
    (hInv : A₁ * A₁Inv = 1)
    (s e₁ : Fin n → ZMod q) :
    let b₁ := vecMul s A₁ + e₁
    vecMul b₁ A₁Inv = vecMul e₁ A₁Inv + s := by
  intro b₁
  dsimp only [b₁]
  rw [add_vecMul, vecMul_vecMul, hInv, vecMul_one, add_comm]

/-- **Sample Amplification Linear-Combination Identity**:
For any weight vector `w : Fin m → ZMod q`, forming the combined sample
`(A *ᵥ w, dotProduct b w)` from `b = vecMul s A + e` preserves the LWE relation
with combined error `dotProduct e w`. -/
theorem amplify_linear_combination {n m q : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod q))
    (s : Fin n → ZMod q) (e w : Fin m → ZMod q) :
    let b := vecMul s A + e
    dotProduct b w = dotProduct s (A *ᵥ w) + dotProduct e w := by
  intro b
  dsimp only [b]
  rw [add_dotProduct, dotProduct_mulVec]

/-- For any `k`-sparse `±1` weight vector `w : Fin m → ℝ` (having exactly `k` entries in `{-1, 1}`
and all remaining entries `0`), the squared Euclidean norm `∑_i w_i² = k` (so summing
independent zero-mean errors of variance `σ²` weighted by `w` has variance `k · σ²`). -/
theorem sparse_pm1_variance_scale {m : ℕ} (w : Fin m → ℝ)
    (hpm : ∀ i, w i = 0 ∨ w i = 1 ∨ w i = -1)
    (S : Finset (Fin m)) (hsupp : ∀ i, i ∈ S ↔ w i ≠ 0) (σsq : ℝ) :
    ∑ i : Fin m, (w i) ^ 2 * σsq = (S.card : ℝ) * σsq := by
  rw [← Finset.sum_mul]
  congr 1
  have hterm : ∀ i : Fin m, (w i) ^ 2 = if i ∈ S then (1 : ℝ) else 0 := by
    intro i
    split_ifs with hi
    · have hne : w i ≠ 0 := (hsupp i).mp hi
      rcases hpm i with h0 | h1 | hm1
      · exact absurd h0 hne
      · rw [h1]; norm_num
      · rw [hm1]; norm_num
    · have h0 : w i = 0 := by
        by_contra hne
        exact hi ((hsupp i).mpr hne)
      rw [h0]; norm_num
  simp_rw [hterm]
  simp

/-! ### Exact Real Variance, Standard Deviation, and Bai-Galbraith Scaling `ξ` -/

noncomputable section

open FormalProof4FHE.LWE.Estimator.Interval

/-- Exact real per-coordinate variance `σ²` of a `NoiseDist` in dimension `n`. -/
def NoiseDist.varianceReal (d : NoiseDist) (n : ℕ) : ℝ :=
  match d with
  | .discreteGaussian s _ => ((s : ℝ)) ^ 2
  | .discreteGaussianAlpha α q _ => ((α : ℝ) * (q : ℝ)) ^ 2 / (2 * Real.pi)
  | .centeredBinomial η => (η : ℝ) / 2
  | .uniform a b => if b < a then 0 else ((((b - a + 1 : ℤ) : ℝ) ^ 2 - 1) / 12)
  | .tUniform b => (((2 ^ (2 * b + 1) + 1 : ℕ) : ℝ) / 6)
  | .sparseTernary p m =>
    if n = 0 then 0
    else (((p + m : ℕ) : ℝ) / (n : ℝ)) - ((((p : ℤ) - (m : ℤ) : ℤ) : ℝ) / (n : ℝ)) ^ 2
  | .sparseBinomial η hw =>
    if n = 0 then 0
    else
      let p0 : ℝ := ((choose (2 * η) η : ℕ) : ℝ) / ((2 ^ (2 * η) : ℕ) : ℝ)
      ((hw : ℝ) / (n : ℝ)) * (η : ℝ) / (2 * (1 - p0))
  | .blockBinary numBlocks _ =>
    if n = 0 then 0
    else ((numBlocks : ℝ) / (n : ℝ)) * (1 - (numBlocks : ℝ) / (n : ℝ))
  | .blockTernary numBlocks _ =>
    if n = 0 then 0
    else (numBlocks : ℝ) / (n : ℝ)

/-- Exact real standard deviation `σ = √(σ²)` of a `NoiseDist`. -/
def NoiseDist.stddevReal (d : NoiseDist) (n : ℕ) : ℝ :=
  Real.sqrt (d.varianceReal n)

/-- Exact real Bai-Galbraith scaling factor `ξ = max(1, σ_e / σ_s)`. -/
def LWEParams.xiReal (p : LWEParams) : ℝ :=
  max 1 (p.xe.stddevReal (p.m.getD p.n) / p.xs.stddevReal p.n)

theorem varianceInterval_contains (d : NoiseDist) (n : ℕ) (prec : ℕ := defaultPrec) :
    (d.varianceInterval n prec).Contains (d.varianceReal n) := by
  cases d with
  | discreteGaussian s c =>
    simpa [NoiseDist.varianceInterval, NoiseDist.varianceReal, sq] using point_contains (s * s)
  | discreteGaussianAlpha α q c =>
    unfold NoiseDist.varianceInterval NoiseDist.varianceReal
    have h2pi := (ofNat_contains 2).mulRound pi_contains prec
    have h2piPos : 0 < (mulRound (ofNat 2) pi prec).lo := by
      have h6 : (6 : ℚ) ≤ (mul (ofNat 2) pi).lo := by norm_num [mul, ofNat, point, pi]
      have hpow : (1 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by exact_mod_cast Nat.one_le_two_pow
      have hinv : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 := (div_le_one (by positivity)).mpr hpow
      have hf := sub_inv_twoPow_lt_floorDyadic prec (mul (ofNat 2) pi).lo
      unfold mulRound roundOut; dsimp only; linarith
    have hnum := point_contains ((α * (q : ℚ)) * (α * (q : ℚ)))
    have hdiv := hnum.divPos h2pi h2piPos prec
    simpa [sq, Rat.cast_mul, Rat.cast_natCast, Nat.cast_ofNat] using hdiv
  | centeredBinomial η =>
    simpa [NoiseDist.varianceInterval, NoiseDist.varianceReal] using point_contains ((η : ℚ) / 2)
  | uniform a b =>
    unfold NoiseDist.varianceInterval NoiseDist.varianceReal
    dsimp only
    by_cases hlt : b < a
    · rw [ite_eq_left hlt, ite_eq_left hlt]
      simpa using point_contains 0
    · rw [ite_eq_right hlt, ite_eq_right hlt]
      simpa [sq, Rat.cast_div, Rat.cast_intCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_add,
        Rat.cast_one, Rat.cast_ofNat] using
        point_contains ((((b - a + 1) * (b - a + 1) - 1 : ℤ) : ℚ) / 12)
  | tUniform b =>
    simpa [NoiseDist.varianceInterval, NoiseDist.varianceReal] using
      point_contains ((((2 ^ (2 * b + 1) + 1 : ℕ) : ℚ)) / 6)
  | sparseTernary p m =>
    unfold NoiseDist.varianceInterval NoiseDist.varianceReal
    dsimp only
    by_cases hn : n = 0
    · subst hn; simpa using point_contains 0
    · rw [ite_eq_right (by simp [hn]), ite_eq_right hn]
      simpa [sq, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_intCast] using
        point_contains ((((p + m : ℕ) : ℚ) / (n : ℚ)) -
          ((((p : ℤ) - (m : ℤ) : ℤ) : ℚ) / (n : ℚ)) * ((((p : ℤ) - (m : ℤ) : ℤ) : ℚ) / (n : ℚ)))
  | sparseBinomial η hw =>
    unfold NoiseDist.varianceInterval NoiseDist.varianceReal
    dsimp only
    by_cases hn : n = 0
    · subst hn; simpa using point_contains 0
    · rw [ite_eq_right (by simp [hn]), ite_eq_right hn]
      set p0 : ℚ := (choose (2 * η) η : ℚ) / ((2 ^ (2 * η) : ℕ) : ℚ)
      simpa [p0, Rat.cast_div, Rat.cast_mul, Rat.cast_sub, Rat.cast_one, Rat.cast_natCast,
        Rat.cast_ofNat] using
        point_contains (((hw : ℚ) / (n : ℚ)) * (η : ℚ) / (2 * (1 - p0)))
  | blockBinary numBlocks _ =>
    unfold NoiseDist.varianceInterval NoiseDist.varianceReal
    dsimp only
    by_cases hn : n = 0
    · subst hn; simpa using point_contains 0
    · rw [ite_eq_right (by simp [hn]), ite_eq_right hn]
      simpa [Rat.cast_mul, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
        point_contains (((numBlocks : ℚ) / (n : ℚ)) * (1 - (numBlocks : ℚ) / (n : ℚ)))
  | blockTernary numBlocks _ =>
    unfold NoiseDist.varianceInterval NoiseDist.varianceReal
    dsimp only
    by_cases hn : n = 0
    · subst hn; simpa using point_contains 0
    · rw [ite_eq_right (by simp [hn]), ite_eq_right hn]
      simpa [Rat.cast_div, Rat.cast_natCast] using point_contains ((numBlocks : ℚ) / (n : ℚ))

theorem stddevInterval_contains (d : NoiseDist) (n : ℕ) (prec : ℕ := defaultPrec)
    (hnn : 0 ≤ (d.varianceInterval n prec).lo) :
    (d.stddevInterval n prec).Contains (d.stddevReal n) :=
  (varianceInterval_contains d n prec).sqrt hnn prec

/-- For any non-fixed-Hamming-weight distribution, `varianceReal` is independent of `n`. -/
theorem varianceReal_indep_of_not_hw {d : NoiseDist} (hhw : d.hasFixedHammingWeight = false)
    (n₁ n₂ : ℕ) : d.varianceReal n₁ = d.varianceReal n₂ := by
  cases d <;> simp [NoiseDist.hasFixedHammingWeight] at hhw <;> rfl

/-- Decidable check guaranteeing that `p.xiInterval prec` soundly encloses `p.xiReal`. -/
def LWEParams.xiSoundGuard (p : LWEParams) (prec : ℕ := defaultPrec) : Bool :=
  let se := p.xe.stddevInterval (p.m.getD p.n) prec
  let ss := p.xs.stddevInterval p.n prec
  (p.xs == p.xe && !p.xs.hasFixedHammingWeight) ||
  (decide (se.hi ≤ ss.lo) && decide (0 < ss.lo)) ||
  (!(p.xeNarrowerThanXs prec) && p.xsLeXe prec && decide (0 < ss.lo))

private theorem noiseDist_eq_of_beq {a b : NoiseDist} (h : (a == b) = true) : a = b := by
  have hrec : ∀ (p q : Bool), (Bool.rec false q p : Bool) = true → p = true ∧ q = true := by
    intro p q hpq; cases p <;> simp at hpq ⊢; exact hpq
  cases a <;> cases b <;> dsimp [BEq.beq] at h <;> try exact Bool.noConfusion h
  · obtain ⟨h1, h2⟩ := hrec _ _ h; simp [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
  · obtain ⟨h1, h2⟩ := hrec _ _ h
    obtain ⟨h2a, h2b⟩ := (Bool.and_eq_true _ _).mp h2
    simp [beq_iff_eq] at h1 h2a h2b; subst h1; subst h2a; subst h2b; rfl
  · rw [Nat.beq_eq.mp h]
  · obtain ⟨h1, h2⟩ := hrec _ _ h; simp [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
  · rw [Nat.beq_eq.mp h]
  · obtain ⟨h1, h2⟩ := hrec _ _ h; simp [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
  · obtain ⟨h1, h2⟩ := hrec _ _ h; simp [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
  · obtain ⟨h1, h2⟩ := hrec _ _ h; simp [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl
  · obtain ⟨h1, h2⟩ := hrec _ _ h; simp [beq_iff_eq] at h1 h2; subst h1; subst h2; rfl

theorem xiInterval_contains {p : LWEParams} {prec : ℕ}
    (hvarE : 0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo)
    (hvarS : 0 ≤ (p.xs.varianceInterval p.n prec).lo)
    (hguard : p.xiSoundGuard prec = true) :
    (p.xiInterval prec).Contains p.xiReal := by
  have hse := stddevInterval_contains p.xe (p.m.getD p.n) prec hvarE
  have hss := stddevInterval_contains p.xs p.n prec hvarS
  unfold LWEParams.xiInterval LWEParams.xiReal
  by_cases hsame : (p.xs == p.xe && !p.xs.hasFixedHammingWeight) = true
  · rw [ite_eq_left hsame]
    have hxs : p.xs = p.xe := noiseDist_eq_of_beq ((Bool.and_eq_true _ _).mp hsame).1
    have hhw : p.xs.hasFixedHammingWeight = false := by
      have := (Bool.and_eq_true _ _).mp hsame
      simpa using this.2
    have hveq : p.xe.varianceReal (p.m.getD p.n) = p.xs.varianceReal p.n := by
      rw [← hxs]; exact varianceReal_indep_of_not_hw hhw _ _
    have hseq : p.xe.stddevReal (p.m.getD p.n) = p.xs.stddevReal p.n := by
      unfold NoiseDist.stddevReal; rw [hveq]
    rw [hseq]
    have hdiv : p.xs.stddevReal p.n / p.xs.stddevReal p.n ≤ 1 := by
      by_cases h0 : p.xs.stddevReal p.n = 0
      · simp [h0]
      · rw [div_self h0]
    rw [max_eq_left hdiv]
    simpa using point_contains 1
  · rw [ite_eq_right hsame]
    by_cases hnar : (!(p.xsLeXe prec)) = true
    · rw [ite_eq_left hnar]
      -- From `hguard`, since `hsame = false` and `hnar = true`, we MUST have `se.hi ≤ ss.lo ∧ 0 < ss.lo`.
      have hse_le_ss : (p.xe.stddevInterval (p.m.getD p.n) prec).hi ≤ (p.xs.stddevInterval p.n prec).lo ∧
          0 < (p.xs.stddevInterval p.n prec).lo := by
        unfold LWEParams.xiSoundGuard at hguard
        have hxsFalse : p.xsLeXe prec = false := by simpa using hnar
        have h3 : (!(p.xeNarrowerThanXs prec) && p.xsLeXe prec &&
            decide (0 < (p.xs.stddevInterval p.n prec).lo)) = false := by
          simp [hxsFalse]
        have h2 : (decide ((p.xe.stddevInterval (p.m.getD p.n) prec).hi ≤
            (p.xs.stddevInterval p.n prec).lo) &&
            decide (0 < (p.xs.stddevInterval p.n prec).lo)) = true := by
          simp only [hsame, h3, Bool.false_or, Bool.or_false] at hguard
          exact hguard
        have h2' := (Bool.and_eq_true _ _).mp h2
        exact ⟨of_decide_eq_true h2'.1, of_decide_eq_true h2'.2⟩
      have hssPos : 0 < p.xs.stddevReal p.n :=
        lt_of_lt_of_le (by exact_mod_cast hse_le_ss.2) hss.1
      have hle : p.xe.stddevReal (p.m.getD p.n) ≤ p.xs.stddevReal p.n :=
        le_trans hse.2 (le_trans (by exact_mod_cast hse_le_ss.1) hss.1)
      have hdiv : p.xe.stddevReal (p.m.getD p.n) / p.xs.stddevReal p.n ≤ 1 :=
        (div_le_one hssPos).mpr hle
      rw [max_eq_left hdiv]
      simpa using point_contains 1
    · rw [ite_eq_right hnar]
      have hssPosQ : 0 < (p.xs.stddevInterval p.n prec).lo := by
        unfold LWEParams.xiSoundGuard at hguard
        have h1 : (p.xs == p.xe && !p.xs.hasFixedHammingWeight) = false :=
          Bool.eq_false_iff.mpr hsame
        simp only [h1, Bool.false_or] at hguard
        rcases Bool.or_eq_true_iff.mp hguard with ha | hb
        · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp ha).2
        · exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hb).2
      rw [ite_eq_right (not_le.mpr hssPosQ)]
      have hrat := hse.divPos hss hssPosQ prec
      refine ⟨?_, ?_⟩
      · simp only [Rat.cast_max, Rat.cast_one]
        exact max_le (le_max_left _ _) (le_max_of_le_right hrat.1)
      · simp only [Rat.cast_max, Rat.cast_one]
        exact max_le (le_max_left _ _) (le_max_of_le_right hrat.2)

end

/-! ### Negacyclic Ring Rotation Invariance for RLWE / MLWE (`ePrint 2026/366`) -/

section NegacyclicRing

/-- Multiplication by `X` in `R[X]/(X^N + 1)` on coefficient vectors `v : Fin N → R`:
`(X · v)_0 = -v_{N-1}` and `(X · v)_j = v_{j-1}` for `j ≥ 1`. -/
def negacyclicShift {R : Type*} [Neg R] {N : ℕ} (v : Fin N → R) : Fin N → R :=
  fun j =>
    if h : j.val = 0 then
      -(v ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) Nat.one_pos⟩)
    else
      v ⟨j.val - 1, by omega⟩

/-- Exact negacyclic polynomial multiplication in `R[X]/(X^N + 1)` on coefficient vectors:
`(a * s)_k = ∑_{i=0}^{k} a_i s_{k-i} - ∑_{i=k+1}^{N-1} a_i s_{N+k-i}`. -/
def negacyclicMul {R : Type*} [CommRing R] {N : ℕ} (a s : Fin N → R) : Fin N → R :=
  fun k =>
    ∑ i : Fin N,
      if h : i.val ≤ k.val then
        a i * s ⟨k.val - i.val, by omega⟩
      else
        -(a i * s ⟨N + k.val - i.val, by omega⟩)

theorem negacyclicShift_add {R : Type*} [AddCommGroup R] {N : ℕ} (u v : Fin N → R) :
    negacyclicShift (u + v) = negacyclicShift u + negacyclicShift v := by
  ext j
  unfold negacyclicShift
  simp only [Pi.add_apply]
  by_cases h : j.val = 0
  · simp only [h, ↓reduceDIte]
    rw [neg_add, add_comm]
  · simp only [h, ↓reduceDIte]

/-- `negacyclicShift` commutes with negacyclic polynomial multiplication (`X · (a · s) = a · (X · s)`),
the algebraic heart of the RLWE/MLWE rotation family `(a, X^t · b)` in `ePrint 2026/366`! -/
theorem negacyclicShift_mul_right {R : Type*} [CommRing R] {N : ℕ} (a s : Fin N → R) :
    negacyclicShift (negacyclicMul a s) = negacyclicMul a (negacyclicShift s) := by
  ext k
  unfold negacyclicShift negacyclicMul
  by_cases hk : k.val = 0
  · simp only [hk, ↓reduceDIte]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val = 0
    · have hle1 : i.val ≤ N - 1 := by omega
      have hle2 : i.val ≤ 0 := by omega
      simp only [hle1, hle2, ↓reduceDIte]
      have hsub1 : (⟨N - 1 - i.val, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := by
        ext; simp [hi]
      have h0 : 0 - i.val = 0 := by omega
      rw [hsub1]
      simp only [h0, ↓reduceDIte]
      ring
    · have hle1 : i.val ≤ N - 1 := by omega
      have hgt2 : ¬ i.val ≤ 0 := by omega
      simp only [hle1, hgt2, ↓reduceDIte]
      have hne0 : (N + 0 - i.val : ℕ) ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      have hidx : (⟨N - 1 - i.val, by omega⟩ : Fin N) = ⟨N + 0 - i.val - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx]
  · simp only [hk, ↓reduceDIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi1 : i.val ≤ k.val - 1
    · have hi2 : i.val ≤ k.val := by omega
      simp only [hi1, hi2, ↓reduceDIte]
      have hne0 : (k.val - i.val : ℕ) ≠ 0 := by omega
      simp only [hne0, ↓reduceDIte]
      have hidx : (⟨k.val - 1 - i.val, by omega⟩ : Fin N) = ⟨k.val - i.val - 1, by omega⟩ := by
        ext; dsimp only; omega
      rw [hidx]
    · by_cases hi2 : i.val ≤ k.val
      · have heq : i.val = k.val := by omega
        simp only [hi1, hi2, ↓reduceDIte]
        have hz : (k.val - i.val : ℕ) = 0 := by omega
        simp only [hz, ↓reduceDIte]
        have hidx : (⟨N + (k.val - 1) - i.val, by omega⟩ : Fin N) = ⟨N - 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx]; ring
      · simp only [hi1, hi2, ↓reduceDIte]
        have hne0 : (N + k.val - i.val : ℕ) ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        have hidx : (⟨N + (k.val - 1) - i.val, by omega⟩ : Fin N) = ⟨N + k.val - i.val - 1, by omega⟩ := by
          ext; dsimp only; omega
        rw [hidx]

/-- **MLWE / RLWE Negacyclic Rotation Invariance Theorem (`ePrint 2026/366` §1.1)**:
For any Module-LWE instance of rank `κ` over `R_q = Z_q[X]/(X^N + 1)` with
`b = ∑_{r : Fin κ} negacyclicMul (a r) (s r) + e`, rotating `b` by `X^t` produces a valid
Module-LWE instance with the SAME public vector `a`, rotated secret `r ↦ X^t · s_r`,
and rotated error `X^t · e`! -/
theorem negacyclic_rotation_mlwe_identity {N κ q : ℕ}
    (a s : Fin κ → Fin N → ZMod q) (e : Fin N → ZMod q) (t : ℕ) :
    let b : Fin N → ZMod q := (∑ r : Fin κ, negacyclicMul (a r) (s r)) + e
    (negacyclicShift^[t]) b =
      (∑ r : Fin κ, negacyclicMul (a r) ((negacyclicShift^[t]) (s r))) + (negacyclicShift^[t]) e := by
  intro b
  induction t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, negacyclicShift_add]
    refine congrArg₂ (· + ·) ?_ (Function.iterate_succ_apply' negacyclicShift k e).symm
    have hsum : ∀ (S : Finset (Fin κ)) (f : Fin κ → Fin N → ZMod q),
        negacyclicShift (∑ r ∈ S, f r) = ∑ r ∈ S, negacyclicShift (f r) := by
      intro S f
      classical
      induction S using Finset.induction_on with
      | empty =>
        ext j; unfold negacyclicShift; split_ifs <;> simp
      | @insert x s' hx ihs =>
        rw [Finset.sum_insert hx, negacyclicShift_add, ihs, Finset.sum_insert hx]
    rw [hsum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [negacyclicShift_mul_right, Function.iterate_succ_apply']

/-- **Exact Euclidean Norm Preservation under Negacyclic Rotation**:
`‖X^t · v‖₂² = ‖v‖₂²` for every `v : Fin N → ℝ` and every rotation `t : ℕ`. -/
theorem negacyclicShift_norm_sq_eq {N : ℕ} (v : Fin N → ℝ) (t : ℕ) :
    ∑ j : Fin N, ((negacyclicShift^[t]) v j) ^ 2 = ∑ j : Fin N, (v j) ^ 2 := by
  have hone : ∀ u : Fin N → ℝ, ∑ j : Fin N, (negacyclicShift u j) ^ 2 = ∑ j : Fin N, (u j) ^ 2 := by
    intro u
    refine Finset.sum_bij
      (fun j _ =>
        if h : j.val = 0 then ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) Nat.one_pos⟩
        else ⟨j.val - 1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro a _ b _ hab
      ext
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · omega
      · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab; omega
      · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab; omega
      · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab; omega
    · intro y _
      by_cases hy : y.val = N - 1
      · refine ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, Finset.mem_univ _, ?_⟩
        ext; simp [hy]
      · refine ⟨⟨y.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        ext; simp
    · intro j _
      unfold negacyclicShift
      split_ifs
      · ring
      · rfl
  induction t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hone, ih]

/-- **Exact Hamming Weight Preservation under Negacyclic Rotation**:
`wt(X^t · s) = wt(s)` for every `s : Fin N → R` over any ring `R` and every `t : ℕ`. -/
theorem negacyclicShift_hamming_weight_eq {R : Type*} [AddGroup R] [DecidableEq R]
    {N : ℕ} (s : Fin N → R) (t : ℕ) :
    (Finset.univ.filter fun j : Fin N => (negacyclicShift^[t]) s j ≠ 0).card =
      (Finset.univ.filter fun j : Fin N => s j ≠ 0).card := by
  have hone : ∀ u : Fin N → R,
      (Finset.univ.filter fun j : Fin N => negacyclicShift u j ≠ 0).card =
      (Finset.univ.filter fun j : Fin N => u j ≠ 0).card := by
    intro u
    refine Finset.card_bij
      (fun j _ =>
        if h : j.val = 0 then ⟨N - 1, Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) Nat.one_pos⟩
        else ⟨j.val - 1, by omega⟩)
      ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      unfold negacyclicShift at hj
      split_ifs at hj ⊢
      · exact neg_ne_zero.mp hj
      · exact hj
    · intro a _ b _ hab
      ext
      by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
      · omega
      · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab; omega
      · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab; omega
      · simp only [ha, hb, ↓reduceDIte, Fin.mk.injEq] at hab; omega
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      by_cases hyN : y.val = N - 1
      · refine ⟨⟨0, Nat.pos_of_ne_zero (by omega)⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          unfold negacyclicShift; simp only [↓reduceDIte]
          have : (⟨N - 1, by omega⟩ : Fin N) = y := by ext; exact hyN.symm
          rw [this]; exact neg_ne_zero.mpr hy
        · ext; simp [hyN]
      · refine ⟨⟨y.val + 1, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          unfold negacyclicShift
          simp only [show y.val + 1 ≠ 0 by omega, ↓reduceDIte]
          have : (⟨y.val + 1 - 1, by omega⟩ : Fin N) = y := by ext; simp
          rw [this]; exact hy
        · ext; simp
  induction t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', hone, ih]

end NegacyclicRing

/-- **Min-Entropy Lower Bound Soundness (Uniform Distribution)**:
For any uniform distribution on `[a, b]` (`a ≤ b`), `NoiseDist.minEntropyBits (.uniform a b) n prec`
is a certified lower bound on `log₂(b - a + 1) = H_∞(U[a, b])`! -/
theorem minEntropyBits_uniform_sound {a b : ℤ} (hab : a ≤ b) (n prec : ℕ) :
    ((NoiseDist.minEntropyBits (.uniform a b) n prec : ℚ) : ℝ) ≤
      Real.log (((b - a + 1).toNat : ℕ) : ℝ) / Real.log 2 := by
  unfold NoiseDist.minEntropyBits
  dsimp only
  have hnotlt : ¬ b < a := not_lt.mpr hab
  simp only [hnotlt, ↓reduceIte]
  have hszPos : 1 ≤ (b - a + 1).toNat := by omega
  by_cases hle1 : (b - a + 1).toNat ≤ 1
  · simp only [hle1, ↓reduceIte, Rat.cast_zero]
    have heq1 : (b - a + 1).toNat = 1 := by omega
    rw [heq1]; simp
  · simp only [hle1, ↓reduceIte]
    have hgt1 : 1 < (b - a + 1).toNat := by omega
    have hlog2Pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hlogNn : 0 ≤ Real.log (((b - a + 1).toNat : ℕ) : ℝ) / Real.log 2 := by
      have h1 : (1 : ℝ) ≤ (((b - a + 1).toNat : ℕ) : ℝ) := by exact_mod_cast hszPos
      exact div_nonneg (Real.log_nonneg h1) (le_of_lt hlog2Pos)
    have hcont := (Interval.ofNat_contains (b - a + 1).toNat).log2
      (by simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < (b - a + 1).toNat))) prec
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le hlogNn hcont.1

/-- **Unconditional Block-Binary Free Perfect-Hint Elimination (`LMSS23` ASIA CCS '23 + `SPRU/2026/2848`)**:
For any length-`(B + 1)` block of a block-binary secret satisfying `∑_{j=0}^{B} s_j = 1` over `ZMod q`,
substituting `s_B = 1 - ∑_{j=0}^{B-1} s_j` eliminates coordinate `B` unconditionally with ZERO
guesses and ZERO noise increase:
  `∑_{j=0}^{B} a_j s_j = a_B + ∑_{j=0}^{B-1} (a_j - a_B) s_j`! -/
theorem block_binary_sum_elimination {B q : ℕ}
    (a s : Fin (B + 1) → ZMod q)
    (hsum : ∑ j : Fin (B + 1), s j = 1) :
    ∑ j : Fin (B + 1), a j * s j =
      a (Fin.last B) + ∑ j : Fin B, (a j.castSucc - a (Fin.last B)) * s j.castSucc := by
  rw [Fin.sum_univ_castSucc] at hsum ⊢
  have hlast : s (Fin.last B) = 1 - ∑ j : Fin B, s j.castSucc := eq_sub_of_add_eq' hsum
  rw [hlast]
  have hsub : ∑ j : Fin B, (a j.castSucc - a (Fin.last B)) * s j.castSucc =
      (∑ j : Fin B, a j.castSucc * s j.castSucc) -
        a (Fin.last B) * (∑ j : Fin B, s j.castSucc) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsub]
  ring

/-! ### Wave 18: Complete `NoiseDist.minEntropyBits` & `shannonEntropyBits` Soundness Suite -/

/-- **Unconditional Nonnegativity of `NoiseDist.minEntropyBits` across ALL 9 Constructors**: -/
theorem minEntropyBits_nonneg (d : NoiseDist) (n prec : ℕ) :
    (0 : ℚ) ≤ d.minEntropyBits n prec := by
  cases d with
  | tUniform b =>
    unfold NoiseDist.minEntropyBits; positivity
  | discreteGaussian _ _ =>
    unfold NoiseDist.minEntropyBits; dsimp only; split_ifs <;> simp
  | discreteGaussianAlpha _ _ _ =>
    unfold NoiseDist.minEntropyBits; dsimp only; split_ifs <;> simp
  | centeredBinomial _ =>
    unfold NoiseDist.minEntropyBits; dsimp only; split_ifs <;> simp
  | uniform _ _ =>
    unfold NoiseDist.minEntropyBits; dsimp only; split_ifs <;> simp
  | sparseTernary _ _ =>
    unfold NoiseDist.minEntropyBits; dsimp only; split_ifs <;> simp
  | sparseBinomial _ _ =>
    unfold NoiseDist.minEntropyBits; dsimp only; split_ifs <;> simp
  | blockBinary _ _ =>
    unfold NoiseDist.minEntropyBits; dsimp only; split_ifs <;> simp
  | blockTernary _ _ =>
    unfold NoiseDist.minEntropyBits; dsimp only; split_ifs <;> simp

/-- **Min-Entropy Exact Soundness (`TUniform(b)`)**:
`TUniform(b)` has peak interior mass `2^{-(b+1)}` (endpoints `2^{-(b+2)}`), so
`minEntropyBits (.tUniform b) n prec = b + 1 = log₂(2^{b+1})`! -/
theorem minEntropyBits_tUniform_sound (b n prec : ℕ) :
    ((NoiseDist.minEntropyBits (.tUniform b) n prec : ℚ) : ℝ) =
      Real.log (((2 ^ (b + 1) : ℕ) : ℝ)) / Real.log 2 := by
  unfold NoiseDist.minEntropyBits
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  push_cast
  rw [Real.log_pow, mul_div_cancel_right₀ _ hln2]
  push_cast
  ring

/-- **Min-Entropy Lower Bound Soundness (`SparseTernary(p, m)` on dimension `n`)**: -/
theorem minEntropyBits_sparseTernary_sound {p m n prec : ℕ}
    (hn : 1 ≤ n) (hpm : p + m ≤ n) :
    let maxCnt : ℕ := max p (max m (n - (p + m)))
    ((NoiseDist.minEntropyBits (.sparseTernary p m) n prec : ℚ) : ℝ) ≤
      Real.log ((n : ℝ) / (maxCnt : ℝ)) / Real.log 2 := by
  intro maxCnt
  have hmaxPos : 1 ≤ maxCnt := by dsimp only [maxCnt]; omega
  have hmaxLeN : maxCnt ≤ n := by dsimp only [maxCnt]; omega
  have hratioGe1R : (1 : ℝ) ≤ (n : ℝ) / (maxCnt : ℝ) := by
    rw [one_le_div (by exact_mod_cast (show 0 < maxCnt by omega))]
    exact_mod_cast hmaxLeN
  have hlog2Pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrhsNn : 0 ≤ Real.log ((n : ℝ) / (maxCnt : ℝ)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hratioGe1R) hlog2Pos.le
  unfold NoiseDist.minEntropyBits
  dsimp only
  have hne0 : ¬ (n == 0 || decide (p + m > n)) = true := by
    simp [show n ≠ 0 by omega, show ¬ (p + m > n) by omega]
  rw [ite_eq_right hne0]
  set pMax : ℚ := (maxCnt : ℚ) / (n : ℚ)
  split_ifs with hdeg
  · simpa using hrhsNn
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdeg
    have hinvPos : (0 : ℚ) < 1 / pMax := one_div_pos.mpr hdeg.1
    have hcont1 : (((Interval.point (1 / pMax)).log2 prec).lo : ℝ) ≤
        Real.log ((1 / pMax : ℚ) : ℝ) / Real.log 2 :=
      ((Interval.point_contains (1 / pMax)).log2 (by simpa [Interval.point] using hinvPos) prec).1
    have hinvEq : ((1 / pMax : ℚ) : ℝ) = (n : ℝ) / (maxCnt : ℝ) := by
      dsimp only [pMax]
      push_cast
      rw [one_div_div]
    rw [hinvEq] at hcont1
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le hrhsNn hcont1

/-- **Min-Entropy Lower Bound Soundness (`DiscreteGaussian` via Poisson Summation `ρ_σ(ℤ) ≥ √(2π) σ`)**: -/
theorem minEntropyBits_discreteGaussian_sound (s : ℚ) (c : ℚ) (n prec : ℕ)
    (hvar : 0 ≤ ((NoiseDist.discreteGaussian s c).varianceInterval n prec).lo) :
    ((NoiseDist.minEntropyBits (.discreteGaussian s c) n prec : ℚ) : ℝ) ≤
      max 0 (Real.log (Real.sqrt (2 * Real.pi) * (NoiseDist.discreteGaussian s c).stddevReal n) /
        Real.log 2) := by
  unfold NoiseDist.minEntropyBits
  dsimp only
  set σI := (NoiseDist.discreteGaussian s c).stddevInterval n prec
  set prod := Interval.mulRound Interval.sqrtTwoPi σI prec
  by_cases hle1 : prod.lo ≤ 1
  · rw [ite_eq_left hle1]; simp
  · rw [ite_eq_right hle1]
    have hprodPos : (0 : ℚ) < prod.lo := lt_trans (by norm_num) (not_le.mp hle1)
    have hprodC : prod.Contains (Real.sqrt (2 * Real.pi) * (NoiseDist.discreteGaussian s c).stddevReal n) :=
      Interval.sqrtTwoPi_contains.mulRound (stddevInterval_contains _ n prec hvar) prec
    have hlogC := hprodC.log2 hprodPos prec
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le (le_max_left _ _) (le_trans hlogC.1 (le_max_right _ _))

/-- **Exact Interval Enclosure of `shannonEntropyBits` on Uniform Distributions**: -/
theorem shannonEntropyBits_uniform_contains {a b : ℤ} (hab : a ≤ b) (n prec : ℕ) :
    (NoiseDist.shannonEntropyBits (.uniform a b) n prec).Contains
      (Real.log (((b - a + 1).toNat : ℕ) : ℝ) / Real.log 2) := by
  unfold NoiseDist.shannonEntropyBits
  dsimp only
  rw [ite_eq_right (not_lt.mpr hab)]
  by_cases hle1 : (b - a + 1).toNat ≤ 1
  · rw [ite_eq_left hle1]
    have heq1 : (b - a + 1).toNat = 1 := by omega
    rw [heq1]; simpa using Interval.point_contains 0
  · rw [ite_eq_right hle1]
    exact (Interval.ofNat_contains (b - a + 1).toNat).log2
      (by simpa [Interval.ofNat, Interval.point] using
        (Nat.cast_pos (α := ℚ).mpr (show 0 < (b - a + 1).toNat by omega))) prec

/-! ### Wave 19: Full 9-Constructor `minEntropyBits` & `shannonEntropyBits` Soundness Closure -/

/-- **Min-Entropy Lower Bound Soundness (`DiscreteGaussianAlpha` via Poisson Summation)**: -/
theorem minEntropyBits_discreteGaussianAlpha_sound (α : ℚ) (q : ℕ) (c : ℚ) (n prec : ℕ)
    (hvar : 0 ≤ ((NoiseDist.discreteGaussianAlpha α q c).varianceInterval n prec).lo) :
    ((NoiseDist.discreteGaussianAlpha α q c).minEntropyBits n prec : ℝ) ≤
      max 0 (Real.log (Real.sqrt (2 * Real.pi) *
        (NoiseDist.discreteGaussianAlpha α q c).stddevReal n) / Real.log 2) := by
  unfold NoiseDist.minEntropyBits
  dsimp only
  set σI := (NoiseDist.discreteGaussianAlpha α q c).stddevInterval n prec
  set prod := Interval.mulRound Interval.sqrtTwoPi σI prec
  by_cases hle1 : prod.lo ≤ 1
  · rw [ite_eq_left hle1]; simp
  · rw [ite_eq_right hle1]
    have hprodPos : (0 : ℚ) < prod.lo := lt_trans (by norm_num) (not_le.mp hle1)
    have hprodC : prod.Contains (Real.sqrt (2 * Real.pi) *
        (NoiseDist.discreteGaussianAlpha α q c).stddevReal n) :=
      Interval.sqrtTwoPi_contains.mulRound (stddevInterval_contains _ n prec hvar) prec
    have hlogC := hprodC.log2 hprodPos prec
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le (le_max_left _ _) (le_trans hlogC.1 (le_max_right _ _))

/-- **Min-Entropy Lower Bound Soundness (`SparseBinomial(η, hw)` on dimension `n`)**: -/
theorem minEntropyBits_sparseBinomial_sound {η hw n prec : ℕ}
    (hn : 1 ≤ n) (hη : 1 ≤ η) (hhw : 1 ≤ hw) (hle : hw ≤ n) :
    let pMaxR : ℝ := max (((n - hw : ℕ) : ℝ) / (n : ℝ)) (((hw : ℝ) / 2) / (n : ℝ))
    ((NoiseDist.sparseBinomial η hw).minEntropyBits n prec : ℝ) ≤
      Real.log (1 / pMaxR) / Real.log 2 := by
  intro pMaxR
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hhwPosR : (0 : ℝ) < (hw : ℝ) := by exact_mod_cast (show 0 < hw by omega)
  have hpMaxPosR : 0 < pMaxR :=
    lt_of_lt_of_le (by positivity : 0 < ((hw : ℝ) / 2) / (n : ℝ)) (le_max_right _ _)
  have hpMaxLe1R : pMaxR ≤ 1 := by
    dsimp only [pMaxR]
    apply max_le
    · rw [div_le_one hnPosR]; exact_mod_cast (Nat.sub_le n hw)
    · rw [div_le_one hnPosR]; have : (hw : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
      linarith
  have hrhsNn : 0 ≤ Real.log (1 / pMaxR) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hpMaxPosR).mpr hpMaxLe1R))
      (Real.log_pos (by norm_num)).le
  unfold NoiseDist.minEntropyBits
  dsimp only
  have hguardF : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
    simp [show n ≠ 0 by omega, show η ≠ 0 by omega, show hw ≠ 0 by omega, show ¬ (hw > n) by omega]
  rw [ite_eq_right hguardF]
  set pMaxQ : ℚ := max (((n - hw : ℕ) : ℚ) / (n : ℚ)) (((hw : ℚ) / 2) / (n : ℚ))
  have hpMaxEq : (pMaxQ : ℝ) = pMaxR := by
    dsimp only [pMaxQ, pMaxR]; push_cast; rfl
  split_ifs with hdeg
  · simpa using hrhsNn
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdeg
    have hinvPosQ : (0 : ℚ) < 1 / pMaxQ := one_div_pos.mpr hdeg.1
    have hcont := ((Interval.point_contains (1 / pMaxQ)).log2
      (by simpa [Interval.point] using hinvPosQ) prec).1
    have hcast : ((1 / pMaxQ : ℚ) : ℝ) = 1 / pMaxR := by rw [ ← hpMaxEq ]; push_cast; rfl
    rw [hcast] at hcont
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le hrhsNn hcont

/-- **Min-Entropy Lower Bound Soundness (`BlockBinary(numBlocks, blockLen)`)**: -/
theorem minEntropyBits_blockBinary_sound {numBlocks blockLen n prec : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ numBlocks) (hb : 2 ≤ blockLen) (hle : numBlocks ≤ n) :
    let pOneR : ℝ := (numBlocks : ℝ) / (n : ℝ)
    let pMaxR : ℝ := max pOneR (1 - pOneR)
    ((NoiseDist.blockBinary numBlocks blockLen).minEntropyBits n prec : ℝ) ≤
      Real.log (1 / pMaxR) / Real.log 2 := by
  intro pOneR pMaxR
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkPosR : (0 : ℝ) < (numBlocks : ℝ) := by exact_mod_cast (show 0 < numBlocks by omega)
  have hpOneLe1R : pOneR ≤ 1 := (div_le_one hnPosR).mpr (by exact_mod_cast hle)
  have hpOnePosR : 0 < pOneR := div_pos hkPosR hnPosR
  have hpMaxPosR : 0 < pMaxR := lt_of_lt_of_le hpOnePosR (le_max_left _ _)
  have hpMaxLe1R : pMaxR ≤ 1 := max_le hpOneLe1R (by linarith)
  have hrhsNn : 0 ≤ Real.log (1 / pMaxR) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hpMaxPosR).mpr hpMaxLe1R))
      (Real.log_pos (by norm_num)).le
  unfold NoiseDist.minEntropyBits
  dsimp only
  have hguardF : (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1)) = false := by
    simp [show n ≠ 0 by omega, show numBlocks ≠ 0 by omega, show ¬ blockLen ≤ 1 by omega]
  simp only [hguardF, Bool.false_eq_true, ↓reduceIte]
  have hpOneLe1Q : (numBlocks : ℚ) / (n : ℚ) ≤ 1 :=
    (div_le_one (by exact_mod_cast (show 0 < n by omega))).mpr (by exact_mod_cast hle)
  set pOneQ : ℚ := min 1 ((numBlocks : ℚ) / (n : ℚ))
  have hpOneQEq : pOneQ = (numBlocks : ℚ) / (n : ℚ) := min_eq_right hpOneLe1Q
  set pMaxQ : ℚ := max pOneQ (1 - pOneQ)
  have hpMaxEq : (pMaxQ : ℝ) = pMaxR := by
    dsimp only [pMaxQ, pMaxR, pOneR]; rw [hpOneQEq]; push_cast; rfl
  split_ifs with hdeg
  · simpa using hrhsNn
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdeg
    have hinvPosQ : (0 : ℚ) < 1 / pMaxQ := one_div_pos.mpr hdeg.1
    have hcont := ((Interval.point_contains (1 / pMaxQ)).log2
      (by simpa [Interval.point] using hinvPosQ) prec).1
    have hcast : ((1 / pMaxQ : ℚ) : ℝ) = 1 / pMaxR := by rw [← hpMaxEq]; push_cast; rfl
    rw [hcast] at hcont
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le hrhsNn hcont

/-- **Min-Entropy Lower Bound Soundness (`BlockTernary(numBlocks, blockLen)`)**: -/
theorem minEntropyBits_blockTernary_sound {numBlocks blockLen n prec : ℕ}
    (hn : 1 ≤ n) (hk : 1 ≤ numBlocks) (hb : 1 ≤ blockLen) (hle : numBlocks ≤ n) :
    let pNzR : ℝ := (numBlocks : ℝ) / (n : ℝ)
    let pMaxR : ℝ := max (1 - pNzR) (pNzR / 2)
    ((NoiseDist.blockTernary numBlocks blockLen).minEntropyBits n prec : ℝ) ≤
      Real.log (1 / pMaxR) / Real.log 2 := by
  intro pNzR pMaxR
  have hnPosR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hkPosR : (0 : ℝ) < (numBlocks : ℝ) := by exact_mod_cast (show 0 < numBlocks by omega)
  have hpNzLe1R : pNzR ≤ 1 := (div_le_one hnPosR).mpr (by exact_mod_cast hle)
  have hpNzPosR : 0 < pNzR := div_pos hkPosR hnPosR
  have hpMaxPosR : 0 < pMaxR := lt_of_lt_of_le (half_pos hpNzPosR) (le_max_right _ _)
  have hpMaxLe1R : pMaxR ≤ 1 := max_le (by linarith) (by linarith)
  have hrhsNn : 0 ≤ Real.log (1 / pMaxR) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hpMaxPosR).mpr hpMaxLe1R))
      (Real.log_pos (by norm_num)).le
  unfold NoiseDist.minEntropyBits
  have hguardF : (n == 0 || numBlocks == 0 || blockLen == 0) = false := by
    simp [show n ≠ 0 by omega, show numBlocks ≠ 0 by omega, show blockLen ≠ 0 by omega]
  simp only [hguardF, Bool.false_eq_true, ↓reduceIte]
  have hpNzLe1Q : (numBlocks : ℚ) / (n : ℚ) ≤ 1 :=
    (div_le_one (by exact_mod_cast (show 0 < n by omega))).mpr (by exact_mod_cast hle)
  set pNzQ : ℚ := min 1 ((numBlocks : ℚ) / (n : ℚ))
  have hpNzQEq : pNzQ = (numBlocks : ℚ) / (n : ℚ) := min_eq_right hpNzLe1Q
  set pMaxQ : ℚ := max (1 - pNzQ) (pNzQ / 2)
  have hpMaxEq : (pMaxQ : ℝ) = pMaxR := by
    dsimp only [pMaxQ, pMaxR, pNzR]; rw [hpNzQEq]; push_cast; rfl
  split_ifs with hdeg
  · simpa using hrhsNn
  · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hdeg
    have hinvPosQ : (0 : ℚ) < 1 / pMaxQ := one_div_pos.mpr hdeg.1
    have hcont := ((Interval.point_contains (1 / pMaxQ)).log2
      (by simpa [Interval.point] using hinvPosQ) prec).1
    have hcast : ((1 / pMaxQ : ℚ) : ℝ) = 1 / pMaxR := by rw [← hpMaxEq]; push_cast; rfl
    rw [hcast] at hcont
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le hrhsNn hcont

/-- **Exact Interval Enclosure of `shannonEntropyBits` on `TUniform(b)`**:
Proves `H(TUniform(b)) = -(2^{b+1} - 1) · 2^{-(b+1)} · (-(b+1)) - 2 · 2^{-(b+2)} · (-(b+2)) = (b + 1) + 2^{-(b+1)}`! -/
theorem shannonEntropyBits_tUniform_contains (b n prec : ℕ) :
    (NoiseDist.shannonEntropyBits (.tUniform b) n prec).Contains
      ((((2 ^ (b + 1) - 1 : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (b + 1) : ℕ) : ℝ)) * ((b + 1 : ℕ) : ℝ)) +
        2 * ((1 : ℝ) / ((2 ^ (b + 2) : ℕ) : ℝ)) * ((b + 2 : ℕ) : ℝ)) := by
  unfold NoiseDist.shannonEntropyBits
  dsimp only
  have hpowPos : 1 ≤ 2 ^ (b + 1) := Nat.one_le_pow (b + 1) 2 (by omega)
  have hpowRPos : (0 : ℝ) < ((2 ^ (b + 1) : ℕ) : ℝ) := by exact_mod_cast hpowPos
  have hpow2 : ((2 ^ (b + 2) : ℕ) : ℝ) = 2 * ((2 ^ (b + 1) : ℕ) : ℝ) := by
    rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat]; ring
  have hsub : ((2 ^ (b + 1) - 1 : ℕ) : ℝ) = ((2 ^ (b + 1) : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hpowPos, Nat.cast_one]
  have hid : (((2 ^ (b + 1) - 1 : ℕ) : ℝ) * ((1 : ℝ) / ((2 ^ (b + 1) : ℕ) : ℝ)) * ((b + 1 : ℕ) : ℝ)) +
      2 * ((1 : ℝ) / ((2 ^ (b + 2) : ℕ) : ℝ)) * ((b + 2 : ℕ) : ℝ) =
      ((((b + 1 : ℕ) : ℚ) + 1 / ((2 ^ (b + 1) : ℕ) : ℚ) : ℚ) : ℝ) := by
    rw [hsub, hpow2]
    push_cast
    field_simp [hpowRPos.ne']
    ring
  rw [hid]
  exact Interval.point_contains _

/-- **Exact Interval Enclosure of `shannonEntropyBits` on `BlockBinary(numBlocks, blockLen)`**: -/
theorem shannonEntropyBits_blockBinary_contains {numBlocks blockLen : ℕ}
    (hk : 1 ≤ numBlocks) (hb : 2 ≤ blockLen) (n prec : ℕ)
    (heq : numBlocks * blockLen = n) :
    (NoiseDist.shannonEntropyBits (.blockBinary numBlocks blockLen) n prec).Contains
      ((Real.log (blockLen : ℝ) / Real.log 2) / (blockLen : ℝ)) := by
  unfold NoiseDist.shannonEntropyBits
  dsimp only
  have hnPos : 0 < n := by rw [← heq]; exact Nat.mul_pos (by omega) (by omega)
  have hgF : (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n)) = false := by
    simp [Nat.ne_of_gt hnPos, show numBlocks ≠ 0 by omega, show ¬ blockLen ≤ 1 by omega, heq]
  simp only [hgF, Bool.false_eq_true, ↓reduceIte]
  have hbPosQ : (0 : ℚ) < (Interval.ofNat blockLen).lo := by
    simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < blockLen by omega))
  exact ((Interval.ofNat_contains blockLen).log2 hbPosQ prec).divPos
    (Interval.ofNat_contains blockLen) hbPosQ prec

/-- **Exact Interval Enclosure of `shannonEntropyBits` on `BlockTernary(numBlocks, blockLen)`**: -/
theorem shannonEntropyBits_blockTernary_contains {numBlocks blockLen : ℕ}
    (hk : 1 ≤ numBlocks) (hb : 1 ≤ blockLen) (n prec : ℕ)
    (heq : numBlocks * blockLen = n) :
    (NoiseDist.shannonEntropyBits (.blockTernary numBlocks blockLen) n prec).Contains
      ((Real.log ((2 * blockLen : ℕ) : ℝ) / Real.log 2) / (blockLen : ℝ)) := by
  unfold NoiseDist.shannonEntropyBits
  have hnPos : 0 < n := by rw [← heq]; exact Nat.mul_pos (by omega) (by omega)
  have hgF : (n == 0 || numBlocks == 0 || blockLen == 0 || (numBlocks * blockLen != n)) = false := by
    simp [Nat.ne_of_gt hnPos, show numBlocks ≠ 0 by omega, show blockLen ≠ 0 by omega, heq]
  simp only [hgF, Bool.false_eq_true, ↓reduceIte]
  have hbPosQ : (0 : ℚ) < (Interval.ofNat blockLen).lo := by
    simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < blockLen by omega))
  have h2bPosQ : (0 : ℚ) < (Interval.ofNat (2 * blockLen)).lo := by
    simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < 2 * blockLen by omega))
  exact ((Interval.ofNat_contains (2 * blockLen)).log2 h2bPosQ prec).divPos
    (Interval.ofNat_contains blockLen) hbPosQ prec

/-- Real Shannon entropy term `h(p) = if 0 < p < 1 then -p log₂ p else 0`. -/
noncomputable def shannonTermReal (p : ℝ) : ℝ :=
  if 0 < p ∧ p < 1 then -(p * (Real.log p / Real.log 2)) else 0

/-- **Exact Interval Enclosure of `shannonEntropyBits` on `SparseTernary(p, m)`**: -/
theorem shannonEntropyBits_sparseTernary_contains {p m n prec : ℕ}
    (hn : 1 ≤ n) (hpm : p + m ≤ n) :
    let pPlus : ℝ := (p : ℝ) / (n : ℝ)
    let pMinus : ℝ := (m : ℝ) / (n : ℝ)
    let pZero : ℝ := ((n - (p + m) : ℕ) : ℝ) / (n : ℝ)
    (NoiseDist.shannonEntropyBits (.sparseTernary p m) n prec).Contains
      (shannonTermReal pPlus + (shannonTermReal pMinus + shannonTermReal pZero)) := by
  intro pPlus pMinus pZero
  unfold NoiseDist.shannonEntropyBits
  have hn0F : (n == 0 || decide (p + m > n)) = false := by
    simp [show n ≠ 0 by omega, show ¬ p + m > n by omega]
  simp only [hn0F, Bool.false_eq_true, ↓reduceIte]
  have hterm : ∀ (pr : ℚ),
      (if pr ≤ 0 || pr ≥ 1 then Interval.point 0
       else Interval.scaleNonneg pr (Interval.neg (Interval.log2 (Interval.point pr) prec))).Contains
      (shannonTermReal (pr : ℝ)) := by
    intro pr
    unfold shannonTermReal
    by_cases hbad : (decide (pr ≤ 0) || decide (pr ≥ 1)) = true
    · rw [ite_eq_left hbad]
      have hnot : ¬ (0 < (pr : ℝ) ∧ (pr : ℝ) < 1) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        intro ⟨h1, h2⟩
        rcases hbad with hle | hge
        · have : (pr : ℝ) ≤ 0 := by exact_mod_cast hle
          linarith
        · have : (1 : ℝ) ≤ (pr : ℝ) := by exact_mod_cast hge
          linarith
      rw [ite_eq_right hnot]
      simpa using Interval.point_contains 0
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
      have hprR : 0 < (pr : ℝ) ∧ (pr : ℝ) < 1 := ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
      rw [ite_eq_left hprR]
      have hc := ((Interval.point_contains pr).log2
        (by simpa [Interval.point] using hbad.1) prec).neg.scaleNonneg hbad.1.le
      simpa [mul_neg] using hc
  set pPQ : ℚ := (p : ℚ) / (n : ℚ)
  set pMQ : ℚ := (m : ℚ) / (n : ℚ)
  set pZQ : ℚ := max 0 (1 - pPQ - pMQ)
  have hpPR : (pPQ : ℝ) = pPlus := by dsimp only [pPQ, pPlus]; push_cast; rfl
  have hpMR : (pMQ : ℝ) = pMinus := by dsimp only [pMQ, pMinus]; push_cast; rfl
  have hpZR : (pZQ : ℝ) = pZero := by
    have hnPosQ : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (show 0 < n by omega)
    have hsubQ : 1 - pPQ - pMQ = ((n - (p + m) : ℕ) : ℚ) / (n : ℚ) := by
      dsimp only [pPQ, pMQ]
      rw [Nat.cast_sub hpm, Nat.cast_add]
      field_simp [hnPosQ.ne']
      ring
    have hnnQ : (0 : ℚ) ≤ 1 - pPQ - pMQ := by rw [hsubQ]; positivity
    have hmaxEq : pZQ = ((n - (p + m) : ℕ) : ℚ) / (n : ℚ) := by
      dsimp only [pZQ]; rw [max_eq_right hnnQ, hsubQ]
    rw [hmaxEq]; dsimp only [pZero]; push_cast; rfl
  have hc1 := hterm pPQ
  have hc2 := hterm pMQ
  have hc3 := hterm pZQ
  rw [hpPR] at hc1; rw [hpMR] at hc2; rw [hpZR] at hc3
  exact hc1.add (hc2.add hc3)

/-- **Universal Discrete Shannon ≥ Min-Entropy Theorem (`H(P) ≥ H_∞(P)`)**:
For ANY finite support `S : Finset α` and discrete probability distribution `P : α → ℝ`
(`0 ≤ P x ≤ pMax`, `0 < pMax`, `∑_{x ∈ S} P x = 1`), the discrete Shannon entropy
`-∑_{x ∈ S} P(x) log₂ P(x)` is unconditionally at least `log₂(1 / pMax) = H_∞(P)`!
This justifies `certifiedShannonLowerBits` on discrete Gaussians (`pMax ≤ 1 / (√(2π) σ)`)
and every discrete constructor without any continuous-differential approximation gap! -/
theorem discrete_shannon_ge_min_entropy {α : Type*} (S : Finset α) (P : α → ℝ) {pMax : ℝ}
    (_hpMaxPos : 0 < pMax)
    (hP0 : ∀ x ∈ S, 0 ≤ P x)
    (hPMax : ∀ x ∈ S, P x ≤ pMax)
    (hSum : ∑ x ∈ S, P x = 1) :
    Real.log (1 / pMax) / Real.log 2 ≤
      ∑ x ∈ S, (if P x = 0 then 0 else -(P x * (Real.log (P x) / Real.log 2))) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ x ∈ S,
      P x * (Real.log (1 / pMax) / Real.log 2) ≤
        (if P x = 0 then 0 else -(P x * (Real.log (P x) / Real.log 2))) := by
    intro x hx
    by_cases h0 : P x = 0
    · simp [h0]
    · rw [ite_eq_right h0]
      have hpos : 0 < P x := lt_of_le_of_ne (hP0 x hx) (Ne.symm h0)
      have hlogLe : Real.log (P x) ≤ Real.log pMax := Real.log_le_log hpos (hPMax x hx)
      have hinvLog : Real.log (1 / pMax) = -Real.log pMax := by
        rw [one_div, Real.log_inv]
      rw [hinvLog]
      have hdivLe : -Real.log pMax / Real.log 2 ≤ -(Real.log (P x) / Real.log 2) := by
        rw [neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_right hlogLe hln2.le)
      have hmul := mul_le_mul_of_nonneg_left hdivLe hpos.le
      linarith
  calc Real.log (1 / pMax) / Real.log 2
      = (∑ x ∈ S, P x) * (Real.log (1 / pMax) / Real.log 2) := by rw [hSum, one_mul]
    _ = ∑ x ∈ S, P x * (Real.log (1 / pMax) / Real.log 2) := Finset.sum_mul ..
    _ ≤ ∑ x ∈ S, (if P x = 0 then 0 else -(P x * (Real.log (P x) / Real.log 2))) :=
        Finset.sum_le_sum hterm

theorem certifiedShannonLowerBits_nonneg (d : NoiseDist) (n prec : ℕ) :
    (0 : ℚ) ≤ d.certifiedShannonLowerBits n prec := by
  cases d <;> simp [NoiseDist.certifiedShannonLowerBits]

/-! ### Wave 20: Total `NoiseDist.minEntropyReal`, `shannonEntropyReal` Across All 9 Constructors
    and Formal `LWEParams.normalize` Semantic Reduction Bridge -/

private theorem choose_go_eq_local (n k' : ℕ) (_hk' : k' ≤ n) :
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
    have hnge : ¬ (i ≥ k') := by omega
    rw [choose.go, ite_eq_right hnge]
    apply ih (i + 1) (by omega) (by omega)
    rw [hacc]
    have hstep : Nat.choose n (i + 1) * (i + 1) = Nat.choose n i * (n - i) := by
      have := Nat.choose_succ_right_eq n i
      linarith
    exact Nat.div_eq_of_eq_mul_left (Nat.succ_pos i) hstep.symm

private theorem choose_eq_natChoose_local (n k : ℕ) : choose n k = Nat.choose n k := by
  unfold choose
  split_ifs with hgt
  · exact (Nat.choose_eq_zero_of_lt hgt).symm
  · push Not at hgt
    have hk' : min k (n - k) ≤ n := le_trans (min_le_left _ _) hgt
    have hgo := choose_go_eq_local n (min k (n - k)) hk' 0 (Nat.zero_le _) 1 (by simp)
    rw [hgo]
    by_cases hle : k ≤ n - k
    · rw [min_eq_left hle]
    · rw [min_eq_right (le_of_not_ge hle), Nat.choose_symm hgt]

/-- Exact real centered-binomial Shannon entropy
`H(B_η) = ∑_{i=0}^{2η} h(C(2η, i) / 4^η)` in bits (`0` when `η = 0`). -/
noncomputable def centeredBinomialEntropyReal (η : ℕ) : ℝ :=
  if η = 0 then 0
  else ∑ i ∈ Finset.range (2 * η + 1),
    shannonTermReal ((Nat.choose (2 * η) i : ℝ) / ((4 ^ η : ℕ) : ℝ))

private theorem shannonTermReal_nonneg (p : ℝ) : 0 ≤ shannonTermReal p := by
  unfold shannonTermReal
  split_ifs with h
  · have hlogNeg : Real.log p ≤ 0 := Real.log_nonpos h.1.le h.2.le
    have hdivNeg : Real.log p / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlogNeg (Real.log_pos (by norm_num)).le
    have hmulNeg : p * (Real.log p / Real.log 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos h.1.le hdivNeg
    linarith
  · exact le_rfl

/-- **Exact Interval Enclosure of `centeredBinomialEntropyInterval` (`H(B_η)`)**: -/
theorem centeredBinomialEntropyInterval_contains (η prec : ℕ) :
    (NoiseDist.centeredBinomialEntropyInterval η prec).Contains
      (centeredBinomialEntropyReal η) := by
  unfold NoiseDist.centeredBinomialEntropyInterval centeredBinomialEntropyReal
  by_cases h0 : η = 0
  · subst h0; simpa using Interval.point_contains 0
  have h0B : (η == 0) = true ↔ False := by simp [h0]
  simp only [beq_iff_eq, h0, ↓reduceIte]
  set denomQ : ℚ := ((4 ^ η : ℕ) : ℚ)
  have hdenPosQ : (0 : ℚ) < denomQ := by
    dsimp only [denomQ]; exact_mod_cast Nat.pow_pos (by norm_num : 0 < 4)
  have hterm : ∀ (i : ℕ), i ≤ 2 * η →
      (let p : ℚ := (choose (2 * η) i : ℚ) / denomQ
       if p ≤ 0 then Interval.point 0
       else Interval.scaleNonneg p (Interval.neg (Interval.log2 (Interval.point p) prec))).Contains
      (shannonTermReal ((Nat.choose (2 * η) i : ℝ) / ((4 ^ η : ℕ) : ℝ))) := by
    intro i hi
    dsimp only
    rw [choose_eq_natChoose_local]
    set pQ : ℚ := (Nat.choose (2 * η) i : ℚ) / denomQ
    have hposChoose : 0 < Nat.choose (2 * η) i := Nat.choose_pos hi
    have hpQPos : (0 : ℚ) < pQ := div_pos (by exact_mod_cast hposChoose) hdenPosQ
    rw [ite_eq_right (not_le.mpr hpQPos)]
    have hsumBin : ∑ k ∈ Finset.range (2 * η + 1), Nat.choose (2 * η) k = 4 ^ η := by
      have h2 : (2 : ℕ) ^ (2 * η) = 4 ^ η := by
        rw [pow_mul]; norm_num
      rw [← h2, ← Nat.sum_range_choose]
    have hlt4 : Nat.choose (2 * η) i < 4 ^ η := by
      have hiMem : i ∈ Finset.range (2 * η + 1) := Finset.mem_range.mpr (by omega)
      have hj : ∃ j ∈ Finset.range (2 * η + 1), j ≠ i ∧ 0 < Nat.choose (2 * η) j := by
        by_cases hi0 : i = 0
        · refine ⟨1, Finset.mem_range.mpr (by omega), by omega, Nat.choose_pos (by omega)⟩
        · refine ⟨0, Finset.mem_range.mpr (by omega), by omega, by simp⟩
      rcases hj with ⟨j, hjMem, hjNe, hjPos⟩
      have hsub : ({i, j} : Finset ℕ) ⊆ Finset.range (2 * η + 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hleSum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => Nat.choose (2 * η) k)
        hsub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair hjNe.symm, hsumBin] at hleSum
      omega
    have hpQLt1 : pQ < 1 := (div_lt_one hdenPosQ).mpr (by
      dsimp only [denomQ]; exact_mod_cast hlt4)
    have hpRCast : (pQ : ℝ) = (Nat.choose (2 * η) i : ℝ) / ((4 ^ η : ℕ) : ℝ) := by
      dsimp only [pQ, denomQ]; push_cast; rfl
    unfold shannonTermReal
    have hpRBounds : 0 < (pQ : ℝ) ∧ (pQ : ℝ) < 1 := ⟨by exact_mod_cast hpQPos, by exact_mod_cast hpQLt1⟩
    rw [← hpRCast, ite_eq_left hpRBounds]
    have hc := ((Interval.point_contains pQ).log2
      (by simpa [Interval.point] using hpQPos) prec).neg.scaleNonneg hpQPos.le
    simpa [mul_neg] using hc
  have hloop : ∀ (k : ℕ) (acc : Interval) (accR : ℝ),
      k ≤ 2 * η + 1 → acc.Contains accR →
      (NoiseDist.centeredBinomialEntropyInterval.go η prec denomQ k acc).Contains
        (accR + ∑ j ∈ Finset.Ico k (2 * η + 1),
          shannonTermReal ((Nat.choose (2 * η) j : ℝ) / ((4 ^ η : ℕ) : ℝ))) := by
    intro k
    induction hrem : 2 * η + 1 - k generalizing k with
    | zero =>
      intro acc accR hk hacc
      have hkEq : k = 2 * η + 1 := by omega
      subst hkEq
      rw [NoiseDist.centeredBinomialEntropyInterval.go, ite_eq_left (by omega : 2 * η + 1 > 2 * η)]
      simpa using hacc
    | succ r ih =>
      intro acc accR hk hacc
      have hkLe : k ≤ 2 * η := by omega
      rw [NoiseDist.centeredBinomialEntropyInterval.go, ite_eq_right (by omega : ¬ k > 2 * η)]
      dsimp only
      have htk := hterm k hkLe
      set pQ : ℚ := (choose (2 * η) k : ℚ) / denomQ
      have hpQPos : (0 : ℚ) < pQ := by
        dsimp only [pQ]; rw [choose_eq_natChoose_local]
        exact div_pos (by exact_mod_cast Nat.choose_pos hkLe) hdenPosQ
      rw [ite_eq_right (not_le.mpr hpQPos)] at htk ⊢
      have hnext := (hacc.add htk).roundOut prec
      have hrec := ih (k + 1) (by omega) _ (accR + shannonTermReal ((Nat.choose (2 * η) k : ℝ) / ((4 ^ η : ℕ) : ℝ)))
        (by omega) hnext
      have hsplit : ∑ j ∈ Finset.Ico k (2 * η + 1),
          shannonTermReal ((Nat.choose (2 * η) j : ℝ) / ((4 ^ η : ℕ) : ℝ)) =
          shannonTermReal ((Nat.choose (2 * η) k : ℝ) / ((4 ^ η : ℕ) : ℝ)) +
          ∑ j ∈ Finset.Ico (k + 1) (2 * η + 1),
            shannonTermReal ((Nat.choose (2 * η) j : ℝ) / ((4 ^ η : ℕ) : ℝ)) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : k < 2 * η + 1)]
      rw [hsplit, ← add_assoc]
      exact hrec
  have hpt0 : (Interval.point 0).Contains (0 : ℝ) := by simpa using Interval.point_contains 0
  have h0Loop := hloop 0 (Interval.point 0) 0 (by omega) hpt0
  have hrange : Finset.Ico 0 (2 * η + 1) = Finset.range (2 * η + 1) := by
    ext x; simp
  rw [hrange, zero_add] at h0Loop
  exact h0Loop

/-- **Min-Entropy Lower Bound Soundness (`CenteredBinomial(η)`)**: -/
theorem minEntropyBits_centeredBinomial_le (η n prec : ℕ) :
    ((NoiseDist.minEntropyBits (.centeredBinomial η) n prec : ℚ) : ℝ) ≤
      if η = 0 then 0
      else Real.log (((4 ^ η : ℕ) : ℝ) / (Nat.choose (2 * η) η : ℝ)) / Real.log 2 := by
  unfold NoiseDist.minEntropyBits
  dsimp only
  by_cases h0 : η = 0
  · subst h0; simp
  simp only [beq_iff_eq, h0, ↓reduceIte]
  rw [choose_eq_natChoose_local]
  have hchPos : 0 < Nat.choose (2 * η) η := Nat.choose_pos (by omega)
  have hchLe4 : Nat.choose (2 * η) η ≤ 4 ^ η := by
    have h2 : (2 : ℕ) ^ (2 * η) = 4 ^ η := by rw [pow_mul]; norm_num
    rw [← h2, ← Nat.sum_range_choose]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  set invPeakQ : ℚ := ((4 ^ η : ℕ) : ℚ) / (Nat.choose (2 * η) η : ℚ)
  have hinvGe1Q : (1 : ℚ) ≤ invPeakQ :=
    (one_le_div (by exact_mod_cast hchPos)).mpr (by exact_mod_cast hchLe4)
  have hinvPosQ : (0 : ℚ) < invPeakQ := lt_of_lt_of_le zero_lt_one hinvGe1Q
  have hrhsNn : 0 ≤ Real.log (((4 ^ η : ℕ) : ℝ) / (Nat.choose (2 * η) η : ℝ)) / Real.log 2 := by
    apply div_nonneg _ (Real.log_pos (by norm_num)).le
    apply Real.log_nonneg
    exact (one_le_div (by exact_mod_cast hchPos)).mpr (by exact_mod_cast hchLe4)
  have hc := ((Interval.point_contains invPeakQ).log2 (by simpa [Interval.point] using hinvPosQ) prec).1
  have hcast : (invPeakQ : ℝ) = ((4 ^ η : ℕ) : ℝ) / (Nat.choose (2 * η) η : ℝ) := by
    dsimp only [invPeakQ]; push_cast; rfl
  rw [hcast] at hc
  simp only [Rat.cast_max, Rat.cast_zero]
  exact max_le hrhsNn hc

/-- **Exact Interval Enclosure of `shannonEntropyBits` on `SparseBinomial(η, hw)`**: -/
theorem shannonEntropyBits_sparseBinomial_contains {η hw n prec : ℕ}
    (hn : 1 ≤ n) (hη : 1 ≤ η) (hhw : 1 ≤ hw) (hle : hw ≤ n) :
    let wR : ℝ := (hw : ℝ) / (n : ℝ)
    let p0R : ℝ := (Nat.choose (2 * η) η : ℝ) / ((4 ^ η : ℕ) : ℝ)
    let hBinR : ℝ := centeredBinomialEntropyReal η
    let hbW : ℝ := shannonTermReal wR + shannonTermReal (1 - wR)
    let hbP0 : ℝ := shannonTermReal p0R + shannonTermReal (1 - p0R)
    (NoiseDist.shannonEntropyBits (.sparseBinomial η hw) n prec).Contains
      (hbW + wR * max 0 ((hBinR - hbP0) / (1 - p0R))) := by
  intro wR p0R hBinR hbW hbP0
  unfold NoiseDist.shannonEntropyBits
  dsimp only
  have hguardF : (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = false := by
    simp [show n ≠ 0 by omega, show η ≠ 0 by omega, show hw ≠ 0 by omega, show ¬ hw > n by omega]
  simp only [hguardF, Bool.false_eq_true, ↓reduceIte]
  have hpt0 : (Interval.point 0).Contains (0 : ℝ) := by simpa using Interval.point_contains 0
  have hbinEnt : ∀ (pr : ℚ), (0 : ℚ) ≤ pr → pr ≤ 1 →
      (if pr ≤ 0 || pr ≥ 1 then Interval.point 0
       else
         Interval.add
           (Interval.scaleNonneg pr (Interval.neg (Interval.log2 (Interval.point pr) prec)))
           (Interval.scaleNonneg (1 - pr) (Interval.neg (Interval.log2 (Interval.point (1 - pr)) prec)))).Contains
      (shannonTermReal (pr : ℝ) + shannonTermReal (1 - (pr : ℝ))) := by
    intro pr h0 h1
    by_cases hbad : (decide (pr ≤ 0) || decide (pr ≥ 1)) = true
    · rw [ite_eq_left hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
      rcases hbad with hle0 | hge1
      · have heq0 : pr = 0 := le_antisymm hle0 h0
        subst heq0; simpa [shannonTermReal] using hpt0
      · have heq1 : pr = 1 := le_antisymm h1 hge1
        subst heq1; simpa [shannonTermReal] using hpt0
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
      have hp1 : 0 < (pr : ℝ) ∧ (pr : ℝ) < 1 := ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
      have hp2 : 0 < 1 - (pr : ℝ) ∧ 1 - (pr : ℝ) < 1 := ⟨by linarith, by linarith⟩
      have hc1 := ((Interval.point_contains pr).log2 (by simpa [Interval.point] using hbad.1) prec).neg.scaleNonneg h0
      have h1mPosQ : (0 : ℚ) < 1 - pr := by linarith
      have hc2 := ((Interval.point_contains (1 - pr)).log2 (by simpa [Interval.point] using h1mPosQ) prec).neg.scaleNonneg h1mPosQ.le
      have ht1 : shannonTermReal (pr : ℝ) = -((pr : ℝ) * (Real.log (pr : ℝ) / Real.log 2)) := by
        unfold shannonTermReal; rw [ite_eq_left hp1]
      have ht2 : shannonTermReal (1 - (pr : ℝ)) = -((1 - (pr : ℝ)) * (Real.log (1 - (pr : ℝ)) / Real.log 2)) := by
        unfold shannonTermReal; rw [ite_eq_left hp2]
      rw [ht1, ht2]
      have hc1' : (Interval.scaleNonneg pr (Interval.neg (Interval.log2 (Interval.point pr) prec))).Contains
          (-((pr : ℝ) * (Real.log (pr : ℝ) / Real.log 2))) := by simpa [mul_neg] using hc1
      have hc2' : (Interval.scaleNonneg (1 - pr) (Interval.neg (Interval.log2 (Interval.point (1 - pr)) prec))).Contains
          (-((1 - (pr : ℝ)) * (Real.log (1 - (pr : ℝ)) / Real.log 2))) := by
        simpa [Rat.cast_sub, Rat.cast_one, mul_neg] using hc2
      exact hc1'.add hc2'
  have hwLe1Q : (hw : ℚ) / (n : ℚ) ≤ 1 :=
    (div_le_one (by exact_mod_cast (show 0 < n by omega))).mpr (by exact_mod_cast hle)
  set wQ : ℚ := min 1 ((hw : ℚ) / (n : ℚ))
  have hwQEq : wQ = (hw : ℚ) / (n : ℚ) := min_eq_right hwLe1Q
  have hwQNn : (0 : ℚ) ≤ wQ := by rw [hwQEq]; positivity
  have hwQLe1 : wQ ≤ 1 := min_le_left 1 _
  have hwRCast : (wQ : ℝ) = wR := by rw [hwQEq]; dsimp only [wR]; push_cast; rfl
  set p0Q : ℚ := ((choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ)
  have hp0Pos : (0 : ℚ) < p0Q := by
    dsimp only [p0Q]; rw [choose_eq_natChoose_local]
    exact div_pos (by exact_mod_cast Nat.choose_pos (by omega)) (by positivity)
  have hchLt4 : Nat.choose (2 * η) η < 4 ^ η := by
    have h2 : (2 : ℕ) ^ (2 * η) = 4 ^ η := by rw [pow_mul]; norm_num
    rw [← h2, ← Nat.sum_range_choose]
    have hsub : ({0, η} : Finset ℕ) ⊆ Finset.range (2 * η + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hleS := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => Nat.choose (2 * η) k)
      hsub (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ η)] at hleS
    simp only [Nat.choose_zero_right] at hleS
    omega
  have hp0Lt1 : p0Q < 1 := by
    dsimp only [p0Q]; rw [choose_eq_natChoose_local]
    exact (div_lt_one (by positivity)).mpr (by exact_mod_cast hchLt4)
  have hp0BadF : (decide (p0Q ≤ 0) || decide (p0Q ≥ 1)) = false := by
    simp [not_le.mpr hp0Pos, not_le.mpr hp0Lt1]
  rw [ite_eq_right (by simp [hp0BadF])]
  have hp0RCast : (p0Q : ℝ) = p0R := by
    dsimp only [p0Q, p0R]; rw [choose_eq_natChoose_local]; push_cast; rfl
  have hcHbW := hbinEnt wQ hwQNn hwQLe1
  rw [hwRCast] at hcHbW
  have hcHbP0 := hbinEnt p0Q hp0Pos.le hp0Lt1.le
  rw [hp0RCast] at hcHbP0
  have hcHBin := centeredBinomialEntropyInterval_contains η prec
  have h1mp0Pos : (0 : ℚ) < (Interval.point (1 - p0Q)).lo := by
    simpa [Interval.point] using (show (0 : ℚ) < 1 - p0Q by linarith)
  have h1mp0C : (Interval.point (1 - p0Q)).Contains (1 - p0R) := by
    rw [← hp0RCast]; simpa [Rat.cast_sub, Rat.cast_one] using Interval.point_contains (1 - p0Q)
  have hCondC := (hcHBin.sub hcHbP0).divPos h1mp0C h1mp0Pos prec
  have hClampC : (⟨max 0 (Interval.divPos (Interval.sub (NoiseDist.centeredBinomialEntropyInterval η prec)
      (if p0Q ≤ 0 || p0Q ≥ 1 then Interval.point 0 else Interval.add
        (Interval.scaleNonneg p0Q (Interval.neg (Interval.log2 (Interval.point p0Q) prec)))
        (Interval.scaleNonneg (1 - p0Q) (Interval.neg (Interval.log2 (Interval.point (1 - p0Q)) prec)))))
      (Interval.point (1 - p0Q)) prec).lo,
    max 0 (Interval.divPos (Interval.sub (NoiseDist.centeredBinomialEntropyInterval η prec)
      (if p0Q ≤ 0 || p0Q ≥ 1 then Interval.point 0 else Interval.add
        (Interval.scaleNonneg p0Q (Interval.neg (Interval.log2 (Interval.point p0Q) prec)))
        (Interval.scaleNonneg (1 - p0Q) (Interval.neg (Interval.log2 (Interval.point (1 - p0Q)) prec)))))
      (Interval.point (1 - p0Q)) prec).hi⟩ : Interval).Contains
      (max 0 ((hBinR - hbP0) / (1 - p0R))) := by
    constructor
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le (le_max_left _ _) (le_trans hCondC.1 (le_max_right _ _))
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le (le_max_left _ _) (le_trans hCondC.2 (le_max_right _ _))
  have hScaled := hClampC.scaleNonneg hwQNn
  rw [hwRCast] at hScaled
  exact hcHbW.add hScaled

/-- **Exact Interval Enclosure of `shannonEntropyBits` on `DiscreteGaussian` & `DiscreteGaussianAlpha`**
(Differential Gaussian Entropy `(1/2) log₂(2 π e σ²)` clamped at `0`): -/
theorem shannonEntropyBits_gaussian_contains (d : NoiseDist) (n prec : ℕ)
    (hgauss : (∃ s c, d = .discreteGaussian s c) ∨ (∃ α q c, d = .discreteGaussianAlpha α q c)) :
    let varI := d.varianceInterval n prec
    let prod := Interval.mulRound Interval.twoPiE varI prec
    (d.shannonEntropyBits n prec).Contains
      (if varI.lo ≤ 0 ∨ prod.lo ≤ 1 then 0
       else (1 / 2 : ℝ) * (Real.log (2 * Real.pi * Real.exp 1 * d.varianceReal n) / Real.log 2)) := by
  intro varI prod
  have hexpand : d.shannonEntropyBits n prec =
      if varI.lo ≤ 0 then Interval.point 0
      else if prod.lo ≤ 1 then Interval.point 0
      else Interval.scaleNonneg (1 / 2) (Interval.log2 prod prec) := by
    rcases hgauss with ⟨s, c, rfl⟩ | ⟨α, q, c, rfl⟩ <;> rfl
  rw [hexpand]
  have hpt0 : (Interval.point 0).Contains (0 : ℝ) := by simpa using Interval.point_contains 0
  by_cases hv : varI.lo ≤ 0
  · rw [ite_eq_left hv, ite_eq_left (Or.inl hv)]
    exact hpt0
  rw [ite_eq_right hv]
  by_cases hp : prod.lo ≤ 1
  · rw [ite_eq_left hp, ite_eq_left (Or.inr hp)]
    exact hpt0
  rw [ite_eq_right hp, ite_eq_right (not_or.mpr ⟨hv, hp⟩)]
  have hprodPos : (0 : ℚ) < prod.lo := lt_trans zero_lt_one (not_le.mp hp)
  have hprodC : prod.Contains (2 * Real.pi * Real.exp 1 * d.varianceReal n) :=
    Interval.twoPiE_contains.mulRound (varianceInterval_contains d n prec) prec
  have hc := (hprodC.log2 hprodPos prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc

/-- **Total Real Per-Coordinate Min-Entropy `H_∞(d)` Across All 9 `NoiseDist` Constructors**: -/
noncomputable def NoiseDist.minEntropyReal (d : NoiseDist) (n : ℕ) : ℝ :=
  match d with
  | .uniform a b =>
    if b < a then 0
    else
      let sz := (b - a + 1).toNat
      if sz ≤ 1 then 0 else Real.log (sz : ℝ) / Real.log 2
  | .centeredBinomial η =>
    if η = 0 then 0
    else Real.log (((4 ^ η : ℕ) : ℝ) / (Nat.choose (2 * η) η : ℝ)) / Real.log 2
  | .tUniform b => ((b + 1 : ℕ) : ℝ)
  | .sparseTernary p m =>
    if n = 0 ∨ n < p + m then 0
    else
      let maxCnt : ℕ := max p (max m (n - (p + m)))
      let pMax : ℝ := (maxCnt : ℝ) / (n : ℝ)
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .sparseBinomial η hw =>
    if n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw then 0
    else
      let pMax : ℝ := max (((n - hw : ℕ) : ℝ) / (n : ℝ)) (((hw : ℝ) / 2) / (n : ℝ))
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .blockBinary numBlocks blockLen =>
    if n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 then 0
    else
      let pOne : ℝ := min 1 ((numBlocks : ℝ) / (n : ℝ))
      let pMax : ℝ := max pOne (1 - pOne)
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .blockTernary numBlocks blockLen =>
    if n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 then 0
    else
      let pNz : ℝ := min 1 ((numBlocks : ℝ) / (n : ℝ))
      let pMax : ℝ := max (1 - pNz) (pNz / 2)
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    max 0 (Real.log (Real.sqrt (2 * Real.pi) * d.stddevReal n) / Real.log 2)

/-- **Universal 9-Constructor `minEntropyBits` Lower-Bound Theorem over `ℝ`**:
For EVERY `d : NoiseDist` (`0 ≤ (d.varianceInterval n prec).lo`),
`((d.minEntropyBits n prec : ℚ) : ℝ) ≤ d.minEntropyReal n`! -/
theorem minEntropyBits_le_minEntropyReal (d : NoiseDist) (n prec : ℕ)
    (hvar : 0 ≤ (d.varianceInterval n prec).lo) :
    ((d.minEntropyBits n prec : ℚ) : ℝ) ≤ d.minEntropyReal n := by
  have hlogInvHelper : ∀ (pMaxQ : ℚ),
      ((if (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true then (0 : ℚ)
        else max 0 (Interval.log2 (Interval.point (1 / pMaxQ)) prec).lo : ℚ) : ℝ) ≤
      (if (pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ) then (0 : ℝ)
       else Real.log (1 / (pMaxQ : ℝ)) / Real.log 2) := by
    intro pMaxQ
    by_cases hbad : (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true
    · rw [ite_eq_left hbad]
      have hbadR : (pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rcases hbad with h1 | h2
        · left; exact_mod_cast h1
        · right; exact_mod_cast h2
      rw [ite_eq_left hbadR]; simp
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
      have hnotR : ¬ ((pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ)) := by
        push Not
        exact ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
      rw [ite_eq_right hnotR]
      have hinvPosQ : (0 : ℚ) < 1 / pMaxQ := one_div_pos.mpr hbad.1
      have hinvGe1R : (1 : ℝ) ≤ 1 / (pMaxQ : ℝ) :=
        (one_le_div (by exact_mod_cast hbad.1)).mpr (by exact_mod_cast hbad.2.le)
      have hrhsNn : 0 ≤ Real.log (1 / (pMaxQ : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hinvGe1R) (Real.log_pos (by norm_num)).le
      have hc := ((Interval.point_contains (1 / pMaxQ)).log2
        (by simpa [Interval.point] using hinvPosQ) prec).1
      have hcast : ((1 / pMaxQ : ℚ) : ℝ) = 1 / (pMaxQ : ℝ) := by push_cast; rfl
      rw [hcast] at hc
      simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hrhsNn hc
  cases d with
  | uniform a b =>
    by_cases hlt : b < a
    · simp [NoiseDist.minEntropyBits, NoiseDist.minEntropyReal, hlt]
    have hab : a ≤ b := not_lt.mp hlt
    by_cases hle1 : (b - a + 1).toNat ≤ 1
    · simp [NoiseDist.minEntropyBits, NoiseDist.minEntropyReal, hlt, hle1]
    · have h := minEntropyBits_uniform_sound hab n prec
      simpa [NoiseDist.minEntropyReal, hlt, hle1] using h
  | centeredBinomial η =>
    simpa [NoiseDist.minEntropyReal] using minEntropyBits_centeredBinomial_le η n prec
  | tUniform b =>
    simp [NoiseDist.minEntropyBits, NoiseDist.minEntropyReal]
  | sparseTernary p m =>
    unfold NoiseDist.minEntropyBits NoiseDist.minEntropyReal
    dsimp only
    by_cases hg : n = 0 ∨ n < p + m
    · have hgB : (n == 0 || decide (p + m > n)) = true := by
        rcases hg with rfl | hlt
        · simp
        · simp [hlt]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    have hgF : ¬ (n == 0 || decide (p + m > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
    conv_lhs => rw [ite_eq_right hgF]
    conv_rhs => rw [ite_eq_right hg]
    set pMaxQ : ℚ := ((max p (max m (n - (p + m))) : ℕ) : ℚ) / (n : ℚ)
    have hcast : (pMaxQ : ℝ) = ((max p (max m (n - (p + m))) : ℕ) : ℝ) / (n : ℝ) := by
      dsimp only [pMaxQ]; push_cast; rfl
    have hh := hlogInvHelper pMaxQ
    rwa [hcast] at hh
  | sparseBinomial η hw =>
    unfold NoiseDist.minEntropyBits NoiseDist.minEntropyReal
    dsimp only
    by_cases hg : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · have hgB : (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        rcases hg with rfl | rfl | rfl | hlt
        · simp
        · simp
        · simp
        · simp [hlt]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    have hgF : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
    conv_lhs => rw [ite_eq_right hgF]
    conv_rhs => rw [ite_eq_right hg]
    set pMaxQ : ℚ := max (((n - hw : ℕ) : ℚ) / (n : ℚ)) (((hw : ℚ) / 2) / (n : Rat))
    have hcast : (pMaxQ : ℝ) = max (((n - hw : ℕ) : ℝ) / (n : ℝ)) (((hw : ℝ) / 2) / (n : ℝ)) := by
      dsimp only [pMaxQ]; push_cast; rfl
    have hh := hlogInvHelper pMaxQ
    rwa [hcast] at hh
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.minEntropyBits NoiseDist.minEntropyReal
    dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1
    · rcases hg with rfl | rfl | hbl
      · simp
      · simp
      · simp [hbl]
    push Not at hg
    have hgF : ¬ (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1)) = true := by
      simp [hg.1, hg.2.1, not_le.mpr hg.2.2]
    conv_lhs => rw [ite_eq_right hgF]
    conv_rhs => rw [ite_eq_right (by
      intro h; rcases h with h1 | h2 | h3
      · exact hg.1 h1
      · exact hg.2.1 h2
      · omega)]
    set pOneQ : ℚ := min 1 ((numBlocks : ℚ) / (n : ℚ))
    set pMaxQ : ℚ := max pOneQ (1 - pOneQ)
    have hcast : (pMaxQ : ℝ) = max (min 1 ((numBlocks : ℝ) / (n : ℝ))) (1 - min 1 ((numBlocks : ℝ) / (n : ℝ))) := by
      dsimp only [pMaxQ, pOneQ]; push_cast; rfl
    have hh := hlogInvHelper pMaxQ
    rwa [hcast] at hh
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.minEntropyBits NoiseDist.minEntropyReal
    dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen = 0
    · rcases hg with rfl | rfl | rfl <;> simp
    push Not at hg
    have hgF : ¬ (n == 0 || numBlocks == 0 || blockLen == 0) = true := by
      simp [hg.1, hg.2.1, hg.2.2]
    conv_lhs => rw [ite_eq_right hgF]
    conv_rhs => rw [ite_eq_right (by tauto)]
    set pNzQ : ℚ := min 1 ((numBlocks : ℚ) / (n : ℚ))
    set pMaxQ : ℚ := max (1 - pNzQ) (pNzQ / 2)
    have hcast : (pMaxQ : ℝ) = max (1 - min 1 ((numBlocks : ℝ) / (n : ℝ))) (min 1 ((numBlocks : ℝ) / (n : ℝ)) / 2) := by
      dsimp only [pMaxQ, pNzQ]; push_cast; rfl
    have hh := hlogInvHelper pMaxQ
    rwa [hcast] at hh
  | discreteGaussian s c =>
    simpa [NoiseDist.minEntropyReal] using minEntropyBits_discreteGaussian_sound s c n prec hvar
  | discreteGaussianAlpha α q c =>
    simpa [NoiseDist.minEntropyReal] using minEntropyBits_discreteGaussianAlpha_sound α q c n prec hvar

/-- **Total Real Per-Coordinate Discrete Shannon Entropy Lower Target `H(d)` Across All 9 Constructors**: -/
noncomputable def NoiseDist.shannonEntropyLowerReal (d : NoiseDist) (n : ℕ) : ℝ :=
  match d with
  | .uniform a b =>
    if b < a then 0
    else
      let sz := (b - a + 1).toNat
      if sz ≤ 1 then 0 else Real.log (sz : ℝ) / Real.log 2
  | .centeredBinomial η =>
    max (NoiseDist.minEntropyReal (.centeredBinomial η) n) (centeredBinomialEntropyReal η)
  | .tUniform b =>
    ((b + 1 : ℕ) : ℝ) + (1 : ℝ) / ((2 ^ (b + 1) : ℕ) : ℝ)
  | .sparseTernary p m =>
    let hExact : ℝ :=
      if n = 0 ∨ n < p + m then 0
      else
        let pP : ℝ := (p : ℝ) / (n : ℝ)
        let pM : ℝ := (m : ℝ) / (n : ℝ)
        let pZ : ℝ := max 0 (1 - pP - pM)
        shannonTermReal pP + (shannonTermReal pM + shannonTermReal pZ)
    max (NoiseDist.minEntropyReal (.sparseTernary p m) n) hExact
  | .sparseBinomial η hw =>
    let hExact : ℝ :=
      if n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw then 0
      else
        let wR : ℝ := min 1 ((hw : ℝ) / (n : ℝ))
        let p0R : ℝ := (Nat.choose (2 * η) η : ℝ) / ((4 ^ η : ℕ) : ℝ)
        let hbW : ℝ := shannonTermReal wR + shannonTermReal (1 - wR)
        let hbP0 : ℝ := shannonTermReal p0R + shannonTermReal (1 - p0R)
        hbW + wR * max 0 ((centeredBinomialEntropyReal η - hbP0) / (1 - p0R))
    max (NoiseDist.minEntropyReal (.sparseBinomial η hw) n) hExact
  | .blockBinary numBlocks blockLen =>
    let hExact : ℝ :=
      if n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n then 0
      else (Real.log (blockLen : ℝ) / Real.log 2) / (blockLen : ℝ)
    max (NoiseDist.minEntropyReal (.blockBinary numBlocks blockLen) n) hExact
  | .blockTernary numBlocks blockLen =>
    let hExact : ℝ :=
      if n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n then 0
      else (Real.log ((2 * blockLen : ℕ) : ℝ) / Real.log 2) / (blockLen : ℝ)
    max (NoiseDist.minEntropyReal (.blockTernary numBlocks blockLen) n) hExact
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    d.minEntropyReal n

/-- `0 ≤ d.minEntropyReal n` unconditionally across all 9 constructors. -/
theorem minEntropyReal_nonneg (d : NoiseDist) (n : ℕ) :
    0 ≤ d.minEntropyReal n := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  cases d with
  | uniform a b =>
    unfold NoiseDist.minEntropyReal; dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact le_rfl
    · apply div_nonneg _ hln2.le
      apply Real.log_nonneg
      exact_mod_cast (show 1 ≤ (b - a + 1).toNat by omega)
  | centeredBinomial η =>
    unfold NoiseDist.minEntropyReal; dsimp only
    split_ifs with h0
    · exact le_rfl
    · apply div_nonneg _ hln2.le
      apply Real.log_nonneg
      have hchPos : 0 < Nat.choose (2 * η) η := Nat.choose_pos (by omega)
      have hchLe : Nat.choose (2 * η) η ≤ 4 ^ η := by
        have h2 : (2 : ℕ) ^ (2 * η) = 4 ^ η := by rw [pow_mul]; norm_num
        rw [← h2, ← Nat.sum_range_choose]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      exact (one_le_div (by exact_mod_cast hchPos)).mpr (by exact_mod_cast hchLe)
  | tUniform b =>
    unfold NoiseDist.minEntropyReal; dsimp only; positivity
  | sparseTernary p m =>
    unfold NoiseDist.minEntropyReal; dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact le_rfl
    · push Not at h2
      exact div_nonneg (Real.log_nonneg ((one_le_div h2.1).mpr h2.2.le)) hln2.le
  | sparseBinomial η hw =>
    unfold NoiseDist.minEntropyReal; dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact le_rfl
    · push Not at h2
      exact div_nonneg (Real.log_nonneg ((one_le_div h2.1).mpr h2.2.le)) hln2.le
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.minEntropyReal; dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact le_rfl
    · push Not at h2
      exact div_nonneg (Real.log_nonneg ((one_le_div h2.1).mpr h2.2.le)) hln2.le
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.minEntropyReal; dsimp only
    split_ifs with h1 h2
    · exact le_rfl
    · exact le_rfl
    · push Not at h2
      exact div_nonneg (Real.log_nonneg ((one_le_div h2.1).mpr h2.2.le)) hln2.le
  | discreteGaussian _ _ =>
    unfold NoiseDist.minEntropyReal; dsimp only; exact le_max_left 0 _
  | discreteGaussianAlpha _ _ _ =>
    unfold NoiseDist.minEntropyReal; dsimp only; exact le_max_left 0 _

/-- `d.minEntropyReal n ≤ d.shannonEntropyLowerReal n` across all 9 constructors. -/
theorem minEntropyReal_le_shannonEntropyLowerReal (d : NoiseDist) (n : ℕ) :
    d.minEntropyReal n ≤ d.shannonEntropyLowerReal n := by
  cases d with
  | uniform a b =>
    unfold NoiseDist.minEntropyReal NoiseDist.shannonEntropyLowerReal; exact le_rfl
  | tUniform b =>
    unfold NoiseDist.minEntropyReal NoiseDist.shannonEntropyLowerReal
    dsimp only
    have : (0 : ℝ) ≤ (1 : ℝ) / ((2 ^ (b + 1) : ℕ) : ℝ) := by positivity
    linarith
  | discreteGaussian _ _ | discreteGaussianAlpha _ _ _ =>
    unfold NoiseDist.shannonEntropyLowerReal; exact le_rfl
  | _ =>
    unfold NoiseDist.shannonEntropyLowerReal; exact le_max_left _ _

/-- **Universal 9-Constructor `certifiedShannonLowerBits` Soundness Theorem over `ℝ`**:
For EVERY `d : NoiseDist` (`0 ≤ (d.varianceInterval n prec).lo`),
`((d.certifiedShannonLowerBits n prec : ℚ) : ℝ) ≤ d.shannonEntropyLowerReal n`! -/
theorem certifiedShannonLowerBits_le_shannonEntropyLowerReal (d : NoiseDist) (n prec : ℕ)
    (hvar : 0 ≤ (d.varianceInterval n prec).lo) :
    ((d.certifiedShannonLowerBits n prec : ℚ) : ℝ) ≤ d.shannonEntropyLowerReal n := by
  have hmin := minEntropyBits_le_minEntropyReal d n prec hvar
  have hminNn := minEntropyReal_nonneg d n
  have htermLo : ∀ (pr : ℚ),
      (((if (decide (pr ≤ 0) || decide (pr ≥ 1)) = true then Interval.point 0
         else Interval.scaleNonneg pr (Interval.neg (Interval.log2 (Interval.point pr) prec))).lo : ℚ) : ℝ) ≤
      shannonTermReal (pr : ℝ) := by
    intro pr
    unfold shannonTermReal
    by_cases hbad : (decide (pr ≤ 0) || decide (pr ≥ 1)) = true
    · rw [ite_eq_left hbad]
      have hnot : ¬ (0 < (pr : ℝ) ∧ (pr : ℝ) < 1) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        intro ⟨h1, h2⟩
        rcases hbad with hle | hge
        · have : (pr : ℝ) ≤ 0 := by exact_mod_cast hle
          linarith
        · have : (1 : ℝ) ≤ (pr : ℝ) := by exact_mod_cast hge
          linarith
      rw [ite_eq_right hnot]; simp [Interval.point]
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
      have hprR : 0 < (pr : ℝ) ∧ (pr : ℝ) < 1 := ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
      rw [ite_eq_left hprR]
      have hc := ((Interval.point_contains pr).log2
        (by simpa [Interval.point] using hbad.1) prec).neg.scaleNonneg hbad.1.le
      simpa [mul_neg] using hc.1
  cases d with
  | discreteGaussian s c =>
    unfold NoiseDist.certifiedShannonLowerBits NoiseDist.shannonEntropyLowerReal
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le hminNn hmin
  | discreteGaussianAlpha α q c =>
    unfold NoiseDist.certifiedShannonLowerBits NoiseDist.shannonEntropyLowerReal
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le hminNn hmin
  | uniform a b =>
    unfold NoiseDist.certifiedShannonLowerBits
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    refine max_le (max_le (le_trans hminNn (minEntropyReal_le_shannonEntropyLowerReal _ n))
      (le_trans hmin (minEntropyReal_le_shannonEntropyLowerReal _ n))) ?_
    unfold NoiseDist.shannonEntropyBits NoiseDist.shannonEntropyLowerReal
    dsimp only
    by_cases hlt : b < a
    · simp [hlt, Interval.point]
    rw [ite_eq_right hlt, ite_eq_right hlt]
    by_cases hle1 : (b - a + 1).toNat ≤ 1
    · simp [hle1, Interval.point]
    rw [ite_eq_right hle1, ite_eq_right hle1]
    exact ((Interval.ofNat_contains (b - a + 1).toNat).log2
      (by simpa [Interval.ofNat, Interval.point] using
        (Nat.cast_pos (α := ℚ).mpr (show 0 < (b - a + 1).toNat by omega))) prec).1
  | centeredBinomial η =>
    unfold NoiseDist.certifiedShannonLowerBits NoiseDist.shannonEntropyLowerReal
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    refine max_le (max_le (le_max_of_le_left hminNn) (le_max_of_le_left hmin)) ?_
    exact le_max_of_le_right (centeredBinomialEntropyInterval_contains η prec).1
  | tUniform b =>
    unfold NoiseDist.certifiedShannonLowerBits NoiseDist.shannonEntropyLowerReal
      NoiseDist.shannonEntropyBits
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero, Interval.point]
    have hextraNn : (0 : ℝ) ≤ (1 : ℝ) / ((2 ^ (b + 1) : ℕ) : ℝ) := by positivity
    refine max_le (max_le (by positivity) ?_) ?_
    · have : ((NoiseDist.minEntropyBits (.tUniform b) n prec : ℚ) : ℝ) = ((b + 1 : ℕ) : ℝ) := by
        simp [NoiseDist.minEntropyBits]
      linarith
    · push_cast; exact le_rfl
  | sparseTernary p m =>
    unfold NoiseDist.certifiedShannonLowerBits NoiseDist.shannonEntropyLowerReal
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    refine max_le (max_le (le_max_of_le_left hminNn) (le_max_of_le_left hmin)) (le_max_of_le_right ?_)
    unfold NoiseDist.shannonEntropyBits
    dsimp only
    by_cases hg : n = 0 ∨ n < p + m
    · have hgB : (n == 0 || decide (p + m > n)) = true := by
        rcases hg with rfl | hlt
        · simp
        · simp [hlt]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp [Interval.point]
    have hgF : ¬ (n == 0 || decide (p + m > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
    conv_lhs => rw [ite_eq_right hgF]
    conv_rhs => rw [ite_eq_right hg]
    set pPQ : ℚ := (p : ℚ) / (n : ℚ)
    set pMQ : ℚ := (m : ℚ) / (n : ℚ)
    set pZQ : ℚ := max 0 (1 - pPQ - pMQ)
    have h1 := htermLo pPQ
    have h2 := htermLo pMQ
    have h3 := htermLo pZQ
    have hpPC : (pPQ : ℝ) = (p : ℝ) / (n : ℝ) := by dsimp only [pPQ]; push_cast; rfl
    have hpMC : (pMQ : ℝ) = (m : ℝ) / (n : ℝ) := by dsimp only [pMQ]; push_cast; rfl
    have hpZC : (pZQ : ℝ) = max 0 (1 - (p : ℝ) / (n : ℝ) - (m : ℝ) / (n : ℝ)) := by
      dsimp only [pZQ, pPQ, pMQ]; push_cast; rfl
    rw [hpPC] at h1; rw [hpMC] at h2; rw [hpZC] at h3
    change ((_ + (_ + _) : ℚ) : ℝ) ≤ _
    push_cast
    linarith
  | sparseBinomial η hw =>
    unfold NoiseDist.certifiedShannonLowerBits NoiseDist.shannonEntropyLowerReal
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    refine max_le (max_le (le_max_of_le_left hminNn) (le_max_of_le_left hmin)) (le_max_of_le_right ?_)
    by_cases hg : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · unfold NoiseDist.shannonEntropyBits; dsimp only
      have hgB : (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        rcases hg with rfl | rfl | rfl | hlt
        · simp
        · simp
        · simp
        · simp [hlt]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp [Interval.point]
    push Not at hg
    have hc := (shannonEntropyBits_sparseBinomial_contains
      (Nat.pos_of_ne_zero hg.1) (Nat.pos_of_ne_zero hg.2.1) (Nat.pos_of_ne_zero hg.2.2.1)
      hg.2.2.2 (prec := prec)).1
    have hwMin : min (1 : ℝ) ((hw : ℝ) / (n : ℝ)) = (hw : ℝ) / (n : ℝ) :=
      min_eq_right ((div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hg.1)).mpr (by exact_mod_cast hg.2.2.2))
    rw [ite_eq_right (by omega), hwMin]
    exact hc
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.certifiedShannonLowerBits NoiseDist.shannonEntropyLowerReal
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    refine max_le (max_le (le_max_of_le_left hminNn) (le_max_of_le_left hmin)) (le_max_of_le_right ?_)
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n
    · unfold NoiseDist.shannonEntropyBits; dsimp only
      have hgB : (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n)) = true := by
        rcases hg with rfl | rfl | hbl | hne
        · simp
        · simp
        · simp [hbl]
        · simp [bne_iff_ne, hne]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp [Interval.point]
    push Not at hg
    rw [ite_eq_right (by intro h; rcases h with h1 | h2 | h3 | h4 <;> omega)]
    exact (shannonEntropyBits_blockBinary_contains (Nat.pos_of_ne_zero hg.2.1) hg.2.2.1 n prec hg.2.2.2).1
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.certifiedShannonLowerBits NoiseDist.shannonEntropyLowerReal
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    refine max_le (max_le (le_max_of_le_left hminNn) (le_max_of_le_left hmin)) (le_max_of_le_right ?_)
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n
    · unfold NoiseDist.shannonEntropyBits; dsimp only
      have hgB : (n == 0 || numBlocks == 0 || blockLen == 0 || (numBlocks * blockLen != n)) = true := by
        rcases hg with rfl | rfl | rfl | hne
        · simp
        · simp
        · simp
        · simp [bne_iff_ne, hne]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp [Interval.point]
    push Not at hg
    rw [ite_eq_right (by intro h; rcases h with h1 | h2 | h3 | h4 <;> omega)]
    exact (shannonEntropyBits_blockTernary_contains (Nat.pos_of_ne_zero hg.2.1)
      (Nat.pos_of_ne_zero hg.2.2.1) n prec hg.2.2.2).1

/-! ### Formal Specification & Algebraic Bridge for `LWEParams.normalize` -/

/-- Exact 3-way structural classification of `LWEParams.normalize rawParams prec`:
1. **Identity (`p = rawParams`)**: whenever `σ_s ≤ σ_e` (including `xs = xe`, e.g., Kyber, ML-KEM,
   ML-DSA, Frodo, TFHE, HEStd, CHHS!) or `σ_e < σ_s` with `m < n`.
2. **Normal-Form Reduction (`xs := xe`, `m := m - n` or `none`)**: whenever `σ_e < σ_s` and
   `m = none ∨ n < m` (e.g., uniform-secret `LWE` from LWR reductions!), justified over `ZMod q`
   by `normal_form_identity` (`b' = (-e₁)ᵀ (A₁⁻¹ A₂) + e₂`).
3. **Secret-Error Swap (`xs := xe, xe := xs`)**: whenever `σ_e < σ_s` and `m = some n`, justified
   over `ZMod q` by `secret_error_swap_identity` (`b₁ A₁⁻¹ = e₁ A₁⁻¹ + s`). -/
theorem normalize_structural_spec (rawParams : LWEParams) (prec : ℕ) :
    let p := rawParams.normalize prec
    p.n = rawParams.n ∧
    p.q = rawParams.q ∧
    p.ringDegree = rawParams.ringDegree ∧
    p.moduleRank = rawParams.moduleRank ∧
    (p = rawParams ∨
     (rawParams.xeNarrowerThanXs prec = true ∧
       ((rawParams.m = none ∧ p = { rawParams with xs := rawParams.xe }) ∨
        (∃ mVal, rawParams.m = some mVal ∧ rawParams.n < mVal ∧
          p = { rawParams with xs := rawParams.xe, m := some (mVal - rawParams.n) }) ∨
        (rawParams.m = some rawParams.n ∧
          p = { rawParams with xs := rawParams.xe, xe := rawParams.xs })))) := by
  intro p
  dsimp only [p]
  unfold LWEParams.normalize
  by_cases hnar : rawParams.xeNarrowerThanXs prec = true
  · rw [ite_eq_left hnar]
    cases hm : rawParams.m with
    | none =>
      exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨hnar, Or.inl ⟨rfl, rfl⟩⟩⟩
    | some mVal =>
      dsimp only
      by_cases hgtN : mVal > rawParams.n
      · rw [ite_eq_left hgtN]
        exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨hnar, Or.inr (Or.inl ⟨mVal, rfl, hgtN, rfl⟩)⟩⟩
      · rw [ite_eq_right hgtN]
        by_cases heqN : (mVal == rawParams.n) = true
        · rw [ite_eq_left heqN]
          have hmEq : mVal = rawParams.n := Nat.beq_eq.mp heqN
          subst hmEq
          exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨hnar, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩⟩
        · rw [ite_eq_right heqN]
          exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · rw [ite_eq_right hnar]
    exact ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩

/-- Whenever `rawParams.xeNarrowerThanXs prec = false` (true for all short-secret PQC & FHE
schemes where `σ_s ≤ σ_e`, including Kyber, ML-KEM, ML-DSA, Frodo, TFHE, HEStd, CHHS!),
`rawParams.normalize prec = rawParams` identically! -/
theorem normalize_eq_self_of_not_narrower {rawParams : LWEParams} {prec : ℕ}
    (h : rawParams.xeNarrowerThanXs prec = false) :
    rawParams.normalize prec = rawParams := by
  unfold LWEParams.normalize
  rw [h]; rfl

/-! ### Wave 21: Poisson-Summation Discrete Gaussian PMF Bound, Han's Inequality &
    Correlated Subset-Sound Entropy (`jointMinEntropyReal` / `jointShannonLowerReal`),
    `NoiseDist.neg` Sign Invariance, & Quantitative `GL_n(𝔽_q)` Normal-Form Bridge -/

/-- **Discrete Gaussian Integer Partition-Function & PMF Min-Entropy Theorem (`Poisson Summation`)**:
For EVERY Gaussian width `σ > 0`, the infinite integer partition sum
`Z(σ) = ∑_{z ∈ ℤ} exp(-z² / (2σ²))` is summable and satisfies BOTH `1 ≤ Z(σ)` AND
`√(2π) σ ≤ Z(σ)` via Jacobi/Poisson theta transformation (`Real.tsum_exp_neg_mul_int_sq`),
so every integer point mass `D_{ℤ, σ}(x) = exp(-x² / (2σ²)) / Z(σ)` satisfies
`D_{ℤ, σ}(x) ≤ min 1 (1 / (√(2π) σ))`! -/
theorem gaussian_integer_partition_ge_sqrt_two_pi_sigma {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun z : ℤ => Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) ∧
    max 1 (Real.sqrt (2 * Real.pi) * σ) ≤
      ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) ∧
    ∀ x : ℤ,
      Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) /
        (∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) ≤
      min 1 (1 / (Real.sqrt (2 * Real.pi) * σ)) := by
  have hsumQuad : ∀ c : ℝ, 0 < c → Summable (fun z : ℤ => Real.exp (-c * (z : ℝ) ^ 2)) := by
    intro c hc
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
    apply Summable.of_nat_of_neg hnat
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat
  have hc1 : 0 < 1 / (2 * σ ^ 2) := by positivity
  have hRewrite1 : (fun z : ℤ => Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) =
      (fun z : ℤ => Real.exp (-(1 / (2 * σ ^ 2)) * (z : ℝ) ^ 2)) := by
    ext z; congr 1; ring
  have hSummable1 : Summable (fun z : ℤ => Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) := by
    rw [hRewrite1]; exact hsumQuad _ hc1
  have hGe1 : (1 : ℝ) ≤ ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    have h0 := hSummable1.le_tsum (0 : ℤ) (fun z _ => (Real.exp_pos _).le)
    simpa using h0
  set a : ℝ := 1 / (2 * Real.pi * σ ^ 2)
  have haPos : 0 < a := by dsimp only [a]; positivity
  have hPiDivAPos : 0 < Real.pi / a := div_pos Real.pi_pos haPos
  have hSummableDual : Summable (fun z : ℤ => Real.exp (-Real.pi / a * (z : ℝ) ^ 2)) := by
    have heq : (fun z : ℤ => Real.exp (-Real.pi / a * (z : ℝ) ^ 2)) =
        (fun z : ℤ => Real.exp (-(Real.pi / a) * (z : ℝ) ^ 2)) := by
      ext z; rw [neg_div]
    rw [heq]; exact hsumQuad _ hPiDivAPos
  have hDualGe1 : (1 : ℝ) ≤ ∑' z : ℤ, Real.exp (-Real.pi / a * (z : ℝ) ^ 2) := by
    have h0 := hSummableDual.le_tsum (0 : ℤ) (fun z _ => (Real.exp_pos _).le)
    simpa using h0
  have hPoisson := Real.tsum_exp_neg_mul_int_sq haPos
  have hLhsEq : (fun z : ℤ => Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) =
      (fun z : ℤ => Real.exp (-Real.pi * a * (z : ℝ) ^ 2)) := by
    ext z; congr 1; dsimp only [a]; field_simp [Real.pi_pos.ne', hσ.ne']
  have hFactorEq : (1 : ℝ) / a ^ (1 / 2 : ℝ) = Real.sqrt (2 * Real.pi) * σ := by
    rw [← Real.sqrt_eq_rpow]
    dsimp only [a]
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]
  have hGeSqrt : Real.sqrt (2 * Real.pi) * σ ≤
      ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    rw [hLhsEq, hPoisson, hFactorEq]
    calc Real.sqrt (2 * Real.pi) * σ
        = (Real.sqrt (2 * Real.pi) * σ) * 1 := (mul_one _).symm
      _ ≤ (Real.sqrt (2 * Real.pi) * σ) * ∑' z : ℤ, Real.exp (-Real.pi / a * (z : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hDualGe1 (by positivity)
  refine ⟨hSummable1, max_le hGe1 hGeSqrt, fun x => ?_⟩
  have hZPos : 0 < ∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)) := lt_of_lt_of_le zero_lt_one hGe1
  have hNumLe1 : Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  apply le_min
  · exact (div_le_one hZPos).mpr (le_trans hNumLe1 hGe1)
  · calc Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) / (∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2)))
        ≤ 1 / (∑' z : ℤ, Real.exp (-(z : ℝ) ^ 2 / (2 * σ ^ 2))) :=
          div_le_div_of_nonneg_right hNumLe1 hZPos.le
      _ ≤ 1 / (Real.sqrt (2 * Real.pi) * σ) :=
          one_div_le_one_div_of_le (by positivity) hGeSqrt

/-- **Han's Inequality for Any Submodular Set Function (`H(A ∪ B) + H(A ∩ B) ≤ H(A) + H(B)`)**:
For every finite subset `K : Finset ι` (`1 ≤ K.card`),
`((K.card - 1 : ℕ) : ℝ) * H K ≤ ∑ a ∈ K, H (K.erase a)`! -/
theorem han_inequality_submodular {ι : Type*} [DecidableEq ι]
    (H : Finset ι → ℝ) (hEmpty : 0 ≤ H ∅)
    (hSubmod : ∀ A B : Finset ι, H (A ∪ B) + H (A ∩ B) ≤ H A + H B) :
    ∀ K : Finset ι, 1 ≤ K.card →
      ((K.card - 1 : ℕ) : ℝ) * H K ≤ ∑ a ∈ K, H (K.erase a) := by
  intro K
  induction K using Finset.induction_on with
  | empty => intro h; simp at h
  | @insert x S hx ih =>
    intro _
    rw [Finset.card_insert_of_notMem hx, Nat.add_sub_cancel]
    by_cases hS0 : S.card = 0
    · have hEmptyS : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hEmptyS; simpa using hEmpty
    · have hS1 : 1 ≤ S.card := Nat.pos_of_ne_zero hS0
      have hih := ih hS1
      rw [Finset.sum_insert hx, Finset.erase_insert hx]
      have hterm : ∀ a ∈ S,
          H (insert x S) - H S + H (S.erase a) ≤ H ((insert x S).erase a) := by
        intro a ha
        have herase : (insert x S).erase a = insert x (S.erase a) :=
          Finset.erase_insert_of_ne (fun h => hx (h ▸ ha))
        rw [herase]
        have hunion : S ∪ insert x (S.erase a) = insert x S := by
          ext y; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx; simp
          · by_cases hya : y = a
            · subst hya; simp [ha]
            · simp [hyx, hya]
        have hinter : S ∩ insert x (S.erase a) = S.erase a := by
          ext y; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          by_cases hyx : y = x
          · subst hyx; simp [hx]
          · simp [hyx]
        have hsm := hSubmod S (insert x (S.erase a))
        rw [hunion, hinter] at hsm
        linarith
      have hsumLe := Finset.sum_le_sum hterm
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hsumLe
      have hsubCast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
        rw [Nat.cast_sub hS1, Nat.cast_one]
      rw [hsubCast] at hih
      linarith

/-- **Exchangeable Submodular Per-Coordinate Average Antitonicity (via Han's Inequality)**:
If `H : Finset (Fin n) → ℝ` is submodular (`0 ≤ H ∅`) and permutation/cardinality-invariant
(`I.card = J.card → H I = H J`), then for EVERY nonempty `I : Finset (Fin n)` (`1 ≤ I.card`),
`H Finset.univ / (n : ℝ) ≤ H I / (I.card : ℝ)`! -/
theorem exchangeable_submodular_avg_antitone {n : ℕ}
    (H : Finset (Fin n) → ℝ) (hEmpty : 0 ≤ H ∅)
    (hSubmod : ∀ A B : Finset (Fin n), H (A ∪ B) + H (A ∩ B) ≤ H A + H B)
    (hExch : ∀ I J : Finset (Fin n), I.card = J.card → H I = H J)
    {I : Finset (Fin n)} (hI : 1 ≤ I.card) :
    H Finset.univ / (n : ℝ) ≤ H I / (I.card : ℝ) := by
  have hleN : I.card ≤ n := by simpa using I.card_le_univ
  have hnPos : 1 ≤ n := le_trans hI hleN
  -- Prove for canonical prefixes `P_k = Finset.univ.filter (·.val < k)` that `H P_{k+1} / (k+1) ≤ H P_k / k`
  let pref (k : ℕ) : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hprefCard : ∀ k ≤ n, (pref k).card = k := by
    intro k hk
    have hbij : (pref k).card = (Finset.range k).card := by
      refine Finset.card_nbij' (fun i => i.val)
        (fun j => if hj : j < n then ⟨j, hj⟩ else ⟨0, hnPos⟩) ?_ ?_ ?_ ?_
      · intro i hi; exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
      · intro j hj
        have hltK : j < k := Finset.mem_range.mp hj
        have hltN : j < n := lt_of_lt_of_le hltK hk
        dsimp only
        split_ifs
        simp [pref, hltK]
      · intro i _
        have hiLt : i.val < n := i.isLt
        ext; dsimp only; split_ifs; rfl
      · intro j hj
        have hltN : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
        dsimp only; split_ifs; rfl
    rw [hbij, Finset.card_range]
  have hstep : ∀ k : ℕ, 1 ≤ k → k < n →
      H (pref (k + 1)) / ((k + 1 : ℕ) : ℝ) ≤ H (pref k) / (k : ℝ) := by
    intro k hk1 hkLt
    have hc1 : (pref (k + 1)).card = k + 1 := hprefCard (k + 1) (by omega)
    have hc0 : (pref k).card = k := hprefCard k (by omega)
    have hhan := han_inequality_submodular H hEmpty hSubmod (pref (k + 1)) (by omega)
    rw [hc1, Nat.add_sub_cancel] at hhan
    have heraseEq : ∀ a ∈ pref (k + 1), H ((pref (k + 1)).erase a) = H (pref k) := by
      intro a ha
      apply hExch
      rw [Finset.card_erase_of_mem ha, hc1, hc0, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl heraseEq, Finset.sum_const, hc1, nsmul_eq_mul] at hhan
    have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hk1Pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hk1Pos hkPos]
    linarith
  have hchain : ∀ d k : ℕ, 1 ≤ k → k + d ≤ n →
      H (pref (k + d)) / ((k + d : ℕ) : ℝ) ≤ H (pref k) / (k : ℝ) := by
    intro d
    induction d with
    | zero => intro k _ _; simp
    | succ r ih =>
      intro k hk1 hkd
      exact le_trans (hstep (k + r) (by omega) (by omega)) (ih k hk1 (by omega))
  have h1 := hchain (n - I.card) I.card hI (by omega)
  have hadd : I.card + (n - I.card) = n := Nat.add_sub_of_le hleN
  rw [hadd] at h1
  have hunivEq : H (pref n) = H Finset.univ := hExch _ _ (by rw [hprefCard n le_rfl, Finset.card_fin])
  have hIEq : H (pref I.card) = H I := hExch _ _ (hprefCard I.card hleN)
  rwa [hunivEq, hIEq] at h1

/-- Exact subset marginal Shannon entropy `H(S_I)` (in bits) of a finite probability distribution
`(Ω, P)` projected onto coordinate subset `I : Finset (Fin n)`:
`H(S_I) = ∑_{ω ∈ Ω : P(ω) > 0} -P(ω) log₂ (∑_{ω' ∈ Ω : ω'|_I = ω|_I} P(ω'))`. -/
noncomputable def marginalShannonEntropy {n : ℕ} {α : Type*} [DecidableEq α]
    (Ω : Finset (Fin n → α)) (P : (Fin n → α) → ℝ) (I : Finset (Fin n)) : ℝ :=
  ∑ ω ∈ Ω,
    let pI := ∑ ω' ∈ Ω with ∀ i ∈ I, ω' i = ω i, P ω'
    if 0 < P ω ∧ 0 < pI then -(P ω * (Real.log pI / Real.log 2)) else 0

/-- **Submodularity of Joint Marginal Shannon Entropy (`I(S_A ; S_B | S_{A ∩ B}) ≥ 0`)**:
For ANY finite probability space `(Ω, P)` (`∀ ω ∈ Ω, 0 ≤ P ω`, `∑ ω ∈ Ω, P ω = 1`) and ANY
coordinate subsets `A, B : Finset (Fin n)`:
`marginalShannonEntropy Ω P (A ∪ B) + marginalShannonEntropy Ω P (A ∩ B) ≤
   marginalShannonEntropy Ω P A + marginalShannonEntropy Ω P B`! -/
theorem marginalShannonEntropy_submodular {n : ℕ} {α : Type*} [DecidableEq α]
    (Ω : Finset (Fin n → α)) (P : (Fin n → α) → ℝ)
    (hP : ∀ ω ∈ Ω, 0 ≤ P ω) (hSum : ∑ ω ∈ Ω, P ω = 1)
    (A B : Finset (Fin n)) :
    marginalShannonEntropy Ω P (A ∪ B) + marginalShannonEntropy Ω P (A ∩ B) ≤
      marginalShannonEntropy Ω P A + marginalShannonEntropy Ω P B := by
  set Ωpos := Ω.filter (fun ω => 0 < P ω)
  let pSub (J : Finset (Fin n)) (ω : Fin n → α) : ℝ :=
    ∑ ω' ∈ Ω.filter (fun ω' => ∀ i ∈ J, ω' i = ω i), P ω'
  have hpSubEqPos : ∀ (J : Finset (Fin n)) (ω : Fin n → α),
      pSub J ω = ∑ ω' ∈ Ωpos.filter (fun ω' => ∀ i ∈ J, ω' i = ω i), P ω' := by
    intro J ω
    dsimp only [pSub, Ωpos]
    rw [Finset.filter_comm]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω' hmem hnot => ?_
    have hnotPos : ¬ 0 < P ω' := fun hp => hnot (Finset.mem_filter.mpr ⟨hmem, hp⟩)
    exact le_antisymm (not_lt.mp hnotPos) (hP ω' (Finset.mem_filter.mp hmem).1)
  have hpPos : ∀ (J : Finset (Fin n)) {ω : Fin n → α}, ω ∈ Ωpos → 0 < pSub J ω := by
    intro J ω hω
    obtain ⟨hωΩ, hωP⟩ := Finset.mem_filter.mp hω
    have hself : ω ∈ Ω.filter (fun ω' => ∀ i ∈ J, ω' i = ω i) :=
      Finset.mem_filter.mpr ⟨hωΩ, fun _ _ => rfl⟩
    exact lt_of_lt_of_le hωP
      (Finset.single_le_sum (f := P) (fun u hu => hP u (Finset.mem_filter.mp hu).1) hself)
  have hentEq : ∀ J : Finset (Fin n),
      marginalShannonEntropy Ω P J =
        -(1 / Real.log 2) * ∑ ω ∈ Ωpos, P ω * Real.log (pSub J ω) := by
    intro J
    unfold marginalShannonEntropy
    have hrestrict : (∑ ω ∈ Ω,
        if 0 < P ω ∧ 0 < pSub J ω then -(P ω * (Real.log (pSub J ω) / Real.log 2)) else 0) =
        ∑ ω ∈ Ωpos,
        (if 0 < P ω ∧ 0 < pSub J ω then -(P ω * (Real.log (pSub J ω) / Real.log 2)) else 0) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun ω hω hnot => ?_
      have hnp : ¬ 0 < P ω := fun hp => hnot (Finset.mem_filter.mpr ⟨hω, hp⟩)
      simp [hnp]
    change (∑ ω ∈ Ω, if 0 < P ω ∧ 0 < pSub J ω then -(P ω * (Real.log (pSub J ω) / Real.log 2)) else 0) = _
    rw [hrestrict, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω hω => ?_
    have hp1 : 0 < P ω := (Finset.mem_filter.mp hω).2
    have hp2 : 0 < pSub J ω := hpPos J hω
    rw [ite_eq_left ⟨hp1, hp2⟩]
    ring
  rw [hentEq (A ∪ B), hentEq (A ∩ B), hentEq A, hentEq B]
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  suffices hLogDiff :
      ∑ ω ∈ Ωpos, P ω *
        (Real.log (pSub A ω) + Real.log (pSub B ω) -
          Real.log (pSub (A ∪ B) ω) - Real.log (pSub (A ∩ B) ω)) ≤ 0 by
    have hlin : (-(1 / Real.log 2) * ∑ ω ∈ Ωpos, P ω * Real.log (pSub (A ∪ B) ω) +
        -(1 / Real.log 2) * ∑ ω ∈ Ωpos, P ω * Real.log (pSub (A ∩ B) ω)) -
        (-(1 / Real.log 2) * ∑ ω ∈ Ωpos, P ω * Real.log (pSub A ω) +
         -(1 / Real.log 2) * ∑ ω ∈ Ωpos, P ω * Real.log (pSub B ω)) =
        (1 / Real.log 2) * ∑ ω ∈ Ωpos, P ω *
          (Real.log (pSub A ω) + Real.log (pSub B ω) -
            Real.log (pSub (A ∪ B) ω) - Real.log (pSub (A ∩ B) ω)) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      ring
    have hnonpos : (1 / Real.log 2) * ∑ ω ∈ Ωpos, P ω *
        (Real.log (pSub A ω) + Real.log (pSub B ω) -
          Real.log (pSub (A ∪ B) ω) - Real.log (pSub (A ∩ B) ω)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) hLogDiff
    linarith
  -- Pointwise Gibbs inequality `ln(pA pB / (pAB pAiB)) ≤ pA pB / (pAB pAiB) - 1`
  have hpt : ∀ ω ∈ Ωpos,
      P ω * (Real.log (pSub A ω) + Real.log (pSub B ω) -
        Real.log (pSub (A ∪ B) ω) - Real.log (pSub (A ∩ B) ω)) ≤
      P ω * pSub A ω * pSub B ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω) - P ω := by
    intro ω hω
    have hPw : 0 < P ω := (Finset.mem_filter.mp hω).2
    have hpA := hpPos A hω
    have hpB := hpPos B hω
    have hpU := hpPos (A ∪ B) hω
    have hpI := hpPos (A ∩ B) hω
    have hlogEq : Real.log (pSub A ω) + Real.log (pSub B ω) -
        Real.log (pSub (A ∪ B) ω) - Real.log (pSub (A ∩ B) ω) =
        Real.log ((pSub A ω * pSub B ω) / (pSub (A ∪ B) ω * pSub (A ∩ B) ω)) := by
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul hpA.ne' hpB.ne', Real.log_mul hpU.ne' hpI.ne']
      ring
    rw [hlogEq]
    have hsub1 := Real.log_le_sub_one_of_pos (by positivity :
      0 < (pSub A ω * pSub B ω) / (pSub (A ∪ B) ω * pSub (A ∩ B) ω))
    have hmul := mul_le_mul_of_nonneg_left hsub1 hPw.le
    calc P ω * Real.log ((pSub A ω * pSub B ω) / (pSub (A ∪ B) ω * pSub (A ∩ B) ω))
        ≤ P ω * ((pSub A ω * pSub B ω) / (pSub (A ∪ B) ω * pSub (A ∩ B) ω) - 1) := hmul
      _ = P ω * pSub A ω * pSub B ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω) - P ω := by ring
  have hsumPosEq1 : ∑ ω ∈ Ωpos, P ω = 1 := by
    rw [← hSum]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω hω hnot => ?_
    have hnp : ¬ 0 < P ω := fun hp => hnot (Finset.mem_filter.mpr ⟨hω, hp⟩)
    exact le_antisymm (not_lt.mp hnp) (hP ω hω)
  calc ∑ ω ∈ Ωpos, P ω * (Real.log (pSub A ω) + Real.log (pSub B ω) -
          Real.log (pSub (A ∪ B) ω) - Real.log (pSub (A ∩ B) ω))
      ≤ ∑ ω ∈ Ωpos, (P ω * pSub A ω * pSub B ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω) - P ω) :=
        Finset.sum_le_sum hpt
    _ = (∑ ω ∈ Ωpos, P ω * pSub A ω * pSub B ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω)) - 1 := by
        rw [Finset.sum_sub_distrib, hsumPosEq1]
    _ ≤ 0 := by
        -- Expand `pSub A ω * pSub B ω` over `(u, v) ∈ Ωpos ×ˢ Ωpos` and swap `∑_ω` inside via Fubini!
        suffices hTriple :
            ∑ ω ∈ Ωpos, P ω * pSub A ω * pSub B ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω) ≤ 1 by
          linarith
        have hexpand : ∀ ω ∈ Ωpos,
            P ω * pSub A ω * pSub B ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω) =
            ∑ u ∈ Ωpos, ∑ v ∈ Ωpos,
              if (∀ i ∈ A, u i = ω i) ∧ (∀ i ∈ B, v i = ω i) then
                (P ω / pSub (A ∪ B) ω) * (P u * P v / pSub (A ∩ B) u)
              else 0 := by
          intro ω hω
          have hpEqI : ∀ u ∈ Ωpos, (∀ i ∈ A, u i = ω i) → pSub (A ∩ B) u = pSub (A ∩ B) ω := by
            intro u _ hu
            dsimp only [pSub]
            congr 1; ext z
            simp only [Finset.mem_filter, Finset.mem_inter]
            exact and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => by
              rw [hu i hi.1]
          have hEqA : pSub A ω = ∑ u ∈ Ωpos, if ∀ i ∈ A, u i = ω i then P u else 0 := by
            rw [hpSubEqPos A ω, Finset.sum_filter]
          have hEqB : pSub B ω = ∑ v ∈ Ωpos, if ∀ i ∈ B, v i = ω i then P v else 0 := by
            rw [hpSubEqPos B ω, Finset.sum_filter]
          conv_lhs => arg 1; rw [hEqA, hEqB]
          have h1 : P ω * (∑ u ∈ Ωpos, if ∀ i ∈ A, u i = ω i then P u else 0) *
              (∑ v ∈ Ωpos, if ∀ i ∈ B, v i = ω i then P v else 0) /
              (pSub (A ∪ B) ω * pSub (A ∩ B) ω) =
              ∑ u ∈ Ωpos, ∑ v ∈ Ωpos,
                (if ∀ i ∈ A, u i = ω i then P u else 0) *
                (if ∀ i ∈ B, v i = ω i then P v else 0) *
                (P ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω)) := by
            calc P ω * (∑ u ∈ Ωpos, if ∀ i ∈ A, u i = ω i then P u else 0) *
                    (∑ v ∈ Ωpos, if ∀ i ∈ B, v i = ω i then P v else 0) /
                    (pSub (A ∪ B) ω * pSub (A ∩ B) ω)
                = (∑ u ∈ Ωpos, if ∀ i ∈ A, u i = ω i then P u else 0) *
                  ((∑ v ∈ Ωpos, if ∀ i ∈ B, v i = ω i then P v else 0) *
                    (P ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω))) := by ring
              _ = ∑ u ∈ Ωpos, (if ∀ i ∈ A, u i = ω i then P u else 0) *
                  ((∑ v ∈ Ωpos, if ∀ i ∈ B, v i = ω i then P v else 0) *
                    (P ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω))) := by rw [Finset.sum_mul]
              _ = ∑ u ∈ Ωpos, ∑ v ∈ Ωpos,
                  (if ∀ i ∈ A, u i = ω i then P u else 0) *
                  (if ∀ i ∈ B, v i = ω i then P v else 0) *
                  (P ω / (pSub (A ∪ B) ω * pSub (A ∩ B) ω)) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => by ring
          rw [h1]
          refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v _ => ?_
          by_cases ha : ∀ i ∈ A, u i = ω i
          · by_cases hb : ∀ i ∈ B, v i = ω i
            · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩, hpEqI u hu ha]
              ring
            · have hab : ¬ ((∀ i ∈ A, u i = ω i) ∧ (∀ i ∈ B, v i = ω i)) := fun h => hb h.2
              rw [ite_eq_left ha, ite_eq_right hb, ite_eq_right hab]; ring
          · have hab : ¬ ((∀ i ∈ A, u i = ω i) ∧ (∀ i ∈ B, v i = ω i)) := fun h => ha h.1
            rw [ite_eq_right ha, ite_eq_right hab]; ring
        rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
        conv_lhs => arg 2; ext u; rw [Finset.sum_comm]
        -- Bound inner sum over `ω ∈ Ωpos` for each fixed `(u, v)`
        have hinner : ∀ u ∈ Ωpos, ∀ v ∈ Ωpos,
            (∑ ω ∈ Ωpos,
              if (∀ i ∈ A, u i = ω i) ∧ (∀ i ∈ B, v i = ω i) then
                (P ω / pSub (A ∪ B) ω) * (P u * P v / pSub (A ∩ B) u)
              else 0) ≤
            if ∀ i ∈ A ∩ B, v i = u i then P u * P v / pSub (A ∩ B) u else 0 := by
          intro u hu v hv
          set W := Ωpos.filter (fun ω => (∀ i ∈ A, u i = ω i) ∧ (∀ i ∈ B, v i = ω i))
          rw [← Finset.sum_filter]
          change (∑ ω ∈ W, (P ω / pSub (A ∪ B) ω) * (P u * P v / pSub (A ∩ B) u)) ≤ _
          by_cases hW : W.Nonempty
          · rcases hW with ⟨w₀, hw₀⟩
            obtain ⟨_, hw₀A, hw₀B⟩ := Finset.mem_filter.mp hw₀
            have hvuI : ∀ i ∈ A ∩ B, v i = u i := fun i hi => by
              obtain ⟨hiA, hiB⟩ := Finset.mem_inter.mp hi
              rw [hw₀A i hiA, hw₀B i hiB]
            rw [ite_eq_left hvuI, ← Finset.sum_mul]
            have hpU_eq : ∀ ω ∈ W, pSub (A ∪ B) ω = ∑ ω' ∈ W, P ω' := by
              intro ω hωW
              obtain ⟨_, hωA, hωB⟩ := Finset.mem_filter.mp hωW
              rw [hpSubEqPos (A ∪ B) ω]
              congr 1; ext ω'
              simp only [W, Finset.mem_filter, Finset.mem_union]
              refine and_congr_right fun _ => ⟨fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩, fun h i hi => ?_⟩
              · rw [hωA i hi, h i (Or.inl hi)]
              · rw [hωB i hi, h i (Or.inr hi)]
              · rcases hi with hiA | hiB
                · rw [← h.1 i hiA, hωA i hiA]
                · rw [← h.2 i hiB, hωB i hiB]
            have hw₀Pos : 0 < pSub (A ∪ B) w₀ := hpPos (A ∪ B) (Finset.mem_filter.mp hw₀).1
            rw [hpU_eq w₀ hw₀] at hw₀Pos
            have hsumW1 : ∑ ω ∈ W, P ω / pSub (A ∪ B) ω = 1 := by
              have hcongr : ∑ ω ∈ W, P ω / pSub (A ∪ B) ω = ∑ ω ∈ W, P ω / (∑ ω' ∈ W, P ω') :=
                Finset.sum_congr rfl fun ω hωW => by rw [hpU_eq ω hωW]
              rw [hcongr, ← Finset.sum_div, div_self hw₀Pos.ne']
            rw [hsumW1, one_mul]
          · rw [Finset.not_nonempty_iff_eq_empty.mp hW, Finset.sum_empty]
            split_ifs
            · have := (Finset.mem_filter.mp hu).2
              have := (Finset.mem_filter.mp hv).2
              have := hpPos (A ∩ B) hu
              positivity
            · exact le_rfl
        calc ∑ u ∈ Ωpos, ∑ v ∈ Ωpos, ∑ ω ∈ Ωpos,
              (if (∀ i ∈ A, u i = ω i) ∧ (∀ i ∈ B, v i = ω i) then
                (P ω / pSub (A ∪ B) ω) * (P u * P v / pSub (A ∩ B) u) else 0)
            ≤ ∑ u ∈ Ωpos, ∑ v ∈ Ωpos,
              (if ∀ i ∈ A ∩ B, v i = u i then P u * P v / pSub (A ∩ B) u else 0) :=
              Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => hinner u hu v hv
          _ = ∑ u ∈ Ωpos, P u := by
              refine Finset.sum_congr rfl fun u hu => ?_
              have hfactor : (∑ v ∈ Ωpos, if ∀ i ∈ A ∩ B, v i = u i then P u * P v / pSub (A ∩ B) u else 0) =
                  (P u / pSub (A ∩ B) u) * (∑ v ∈ Ωpos, if ∀ i ∈ A ∩ B, v i = u i then P v else 0) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun v _ => ?_
                split_ifs <;> ring
              rw [hfactor, ← Finset.sum_filter, ← hpSubEqPos (A ∩ B) u,
                  div_mul_cancel₀ _ (hpPos (A ∩ B) hu).ne']
          _ = 1 := hsumPosEq1

/-- **Uniform Exchangeable Subset Shannon Entropy Lower Bound (`H(S_I) / |I| ≥ log₂ |Ω| / n`)**:
For ANY nonempty permutation-invariant support `Ω : Finset (Fin n → α)` (`∀ σ, ω ∈ Ω → ω ∘ σ ∈ Ω`)
under the uniform distribution `P(ω) = 1 / |Ω|`, EVERY nonempty coordinate subset
`I : Finset (Fin n)` (`1 ≤ I.card`) has exact marginal Shannon entropy
`(I.card : ℝ) * ((Real.log (Ω.card : ℝ) / Real.log 2) / (n : ℝ)) ≤ marginalShannonEntropy Ω P I`! -/
theorem exchangeable_uniform_subset_shannon_ge {n : ℕ} {α : Type*} [DecidableEq α]
    (Ω : Finset (Fin n → α)) (hΩ : Ω.Nonempty)
    (hPerm : ∀ (σ : Equiv.Perm (Fin n)) {ω : Fin n → α}, ω ∈ Ω → (fun i => ω (σ i)) ∈ Ω)
    {I : Finset (Fin n)} (hI : 1 ≤ I.card) :
    let P : (Fin n → α) → ℝ := fun _ => 1 / (Ω.card : ℝ)
    (I.card : ℝ) * ((Real.log (Ω.card : ℝ) / Real.log 2) / (n : ℝ)) ≤
      marginalShannonEntropy Ω P I := by
  intro P
  have hcardPos : (0 : ℝ) < (Ω.card : ℝ) := by exact_mod_cast hΩ.card_pos
  have hPnn : ∀ ω ∈ Ω, 0 ≤ P ω := fun _ _ => by dsimp only [P]; positivity
  have hPSum : ∑ ω ∈ Ω, P ω = 1 := by
    dsimp only [P]; rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcardPos.ne']
  have hEmpty : 0 ≤ marginalShannonEntropy Ω P ∅ := by
    unfold marginalShannonEntropy
    refine Finset.sum_nonneg fun ω _ => ?_
    have hfiltEmpty : Ω.filter (fun ω' => ∀ i ∈ (∅ : Finset (Fin n)), ω' i = ω i) = Ω := by
      ext ω'; simp
    change 0 ≤ (if 0 < P ω ∧ 0 < ∑ ω' ∈ Ω.filter (fun ω' => ∀ i ∈ (∅ : Finset (Fin n)), ω' i = ω i), P ω' then _ else 0)
    rw [hfiltEmpty, hPSum, Real.log_one]
    split_ifs <;> simp
  have hSubmod := marginalShannonEntropy_submodular Ω P hPnn hPSum
  -- Exchangeability: if `I.card = J.card`, there is a permutation `σ : Equiv.Perm (Fin n)` mapping `I` to `J`!
  have hExch : ∀ I₁ I₂ : Finset (Fin n), I₁.card = I₂.card →
      marginalShannonEntropy Ω P I₁ = marginalShannonEntropy Ω P I₂ := by
    intro I₁ I₂ hcardEq
    have hcomplEq : (I₁ᶜ : Finset (Fin n)).card = (I₂ᶜ : Finset (Fin n)).card := by
      rw [Finset.card_compl, Finset.card_compl, hcardEq]
    let eIn : {i : Fin n // i ∈ I₁} ≃ {i : Fin n // i ∈ I₂} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcardEq])
    let eOut : {i : Fin n // i ∉ I₁} ≃ {i : Fin n // i ∉ I₂} :=
      Fintype.equivOfCardEq (by
        have h1 : Fintype.card {i : Fin n // i ∈ (I₁ᶜ : Finset (Fin n))} =
            Fintype.card {i : Fin n // i ∈ (I₂ᶜ : Finset (Fin n))} := by
          rw [Fintype.card_coe, Fintype.card_coe, hcomplEq]
        simpa only [Finset.mem_compl] using h1)
    let σ : Equiv.Perm (Fin n) :=
      (Equiv.sumCompl (· ∈ I₁)).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ I₂)))
    have hσMem : ∀ i : Fin n, σ i ∈ I₂ ↔ i ∈ I₁ := by
      intro i
      dsimp only [σ, Equiv.trans_apply]
      by_cases hi : i ∈ I₁
      · have hL : (Equiv.sumCompl (· ∈ I₁)).symm i = Sum.inl ⟨i, hi⟩ :=
          (Equiv.symm_apply_eq _).mpr rfl
        rw [hL, Equiv.sumCongr_apply, Sum.map_inl]
        exact iff_of_true (eIn ⟨i, hi⟩).2 hi
      · have hR : (Equiv.sumCompl (· ∈ I₁)).symm i = Sum.inr ⟨i, hi⟩ :=
          (Equiv.symm_apply_eq _).mpr rfl
        rw [hR, Equiv.sumCongr_apply, Sum.map_inr]
        exact iff_of_false (eOut ⟨i, hi⟩).2 hi
    unfold marginalShannonEntropy
    refine Finset.sum_nbij' (fun ω => fun j => ω (σ.symm j)) (fun ω => fun j => ω (σ j))
      (fun ω hω => hPerm σ.symm hω) (fun ω hω => hPerm σ hω)
      (fun ω _ => by ext j; simp) (fun ω _ => by ext j; simp) fun ω hω => ?_
    dsimp only [P]
    have hfiber : (∑ ω' ∈ Ω.filter (fun ω' => ∀ i ∈ I₁, ω' i = ω i), (1 / (Ω.card : ℝ))) =
        (∑ ω' ∈ Ω.filter (fun ω' => ∀ j ∈ I₂, ω' j = ω (σ.symm j)), (1 / (Ω.card : ℝ))) := by
      refine Finset.sum_nbij' (fun ω' => fun j => ω' (σ.symm j)) (fun ω' => fun j => ω' (σ j))
        (fun ω' h' => ?_) (fun ω' h' => ?_)
        (fun ω' _ => by ext j; simp) (fun ω' _ => by ext j; simp) (fun _ _ => rfl)
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h'
        refine Finset.mem_filter.mpr ⟨hPerm σ.symm h1, fun j hj => h2 (σ.symm j) ?_⟩
        have := (hσMem (σ.symm j)).mp (by simpa using hj)
        exact this
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h'
        refine Finset.mem_filter.mpr ⟨hPerm σ h1, fun i hi => ?_⟩
        simpa using h2 (σ i) ((hσMem i).mpr hi)
    rw [hfiber]
  have hUniv : marginalShannonEntropy Ω P Finset.univ = Real.log (Ω.card : ℝ) / Real.log 2 := by
    unfold marginalShannonEntropy
    have hterm : ∀ ω ∈ Ω,
        (let pI := ∑ ω' ∈ Ω.filter (fun ω' => ∀ i ∈ (Finset.univ : Finset (Fin n)), ω' i = ω i), P ω'
         if 0 < P ω ∧ 0 < pI then -(P ω * (Real.log pI / Real.log 2)) else 0) =
        (1 / (Ω.card : ℝ)) * (Real.log (Ω.card : ℝ) / Real.log 2) := by
      intro ω hω
      have hfilt : Ω.filter (fun ω' => ∀ i ∈ (Finset.univ : Finset (Fin n)), ω' i = ω i) = {ω} := by
        ext ω'
        simp only [Finset.mem_filter, Finset.mem_univ, forall_true_left, Finset.mem_singleton]
        exact ⟨fun h => funext h.2, fun h => by subst h; exact ⟨hω, fun _ => rfl⟩⟩
      change (if 0 < P ω ∧ 0 < ∑ ω' ∈ Ω.filter (fun ω' => ∀ i ∈ Finset.univ, ω' i = ω i), P ω' then _ else _) = _
      rw [hfilt, Finset.sum_singleton]
      have hPpos : 0 < P ω := by dsimp only [P]; positivity
      rw [ite_eq_left ⟨hPpos, hPpos⟩]
      dsimp only [P]
      rw [one_div, Real.log_inv]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
        mul_one_div_cancel hcardPos.ne', one_mul]
  have hanti := exchangeable_submodular_avg_antitone (marginalShannonEntropy Ω P) hEmpty hSubmod hExch hI
  rw [hUniv] at hanti
  have hICardPos : (0 : ℝ) < (I.card : ℝ) := by exact_mod_cast hI
  exact (le_div_iff₀' hICardPos).mp hanti

/-- Exact greedy falling-factorial product `∏_{k=0}^{r-1} best_k` bounding any `r`-subset
outcome `(p₁, m₁, z₁)` (`p₁ + m₁ + z₁ = r`) of without-replacement `sparseTernary p m`. -/
def sparseTernaryGreedyFallingProd : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 1
  | r + 1, p, m, z =>
    let (best, p', m', z') := NoiseDist.sparseTernaryGreedyNext p m z
    best * sparseTernaryGreedyFallingProd r p' m' z'

private theorem descFactorial_mono_base {a b : ℕ} (h : a ≤ b) :
    ∀ k : ℕ, Nat.descFactorial a k ≤ Nat.descFactorial b k := by
  intro k
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    exact Nat.mul_le_mul (Nat.sub_le_sub_right h j) ih

/-- **Exact Hypergeometric Without-Replacement Subset Peak-Mass Bound**:
For ANY `(p, m, z)` and ANY outcome counts `(p₁, m₁, z₁)` with `p₁ ≤ p, m₁ ≤ m, z₁ ≤ z` and
`p₁ + m₁ + z₁ = r`, the falling-factorial numerator `p_(p₁) · m_(m₁) · z_(z₁)` is bounded above
by `sparseTernaryGreedyFallingProd r p m z`! -/
theorem sparseTernary_hypergeom_subset_peak_le :
    ∀ (r p m z p₁ m₁ z₁ : ℕ),
      p₁ ≤ p → m₁ ≤ m → z₁ ≤ z → p₁ + m₁ + z₁ = r →
      Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * Nat.descFactorial z z₁ ≤
        sparseTernaryGreedyFallingProd r p m z := by
  intro r
  induction r with
  | zero =>
    intro p m z p₁ m₁ z₁ _ _ _ hsum
    have hp0 : p₁ = 0 := by omega
    have hm0 : m₁ = 0 := by omega
    have hz0 : z₁ = 0 := by omega
    subst hp0 hm0 hz0; simp [sparseTernaryGreedyFallingProd]
  | succ k ih =>
    intro p m z p₁ m₁ z₁ hp hm hz hsum
    unfold sparseTernaryGreedyFallingProd NoiseDist.sparseTernaryGreedyNext
    by_cases hpmz : (decide (p ≥ m) && decide (p ≥ z)) = true
    · rw [ite_eq_left hpmz]; dsimp only
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpmz
      cases p₁ with
      | succ p₁' =>
        have hsucc : Nat.descFactorial p (p₁' + 1) = p * Nat.descFactorial (p - 1) p₁' := by
          obtain ⟨p0, rfl⟩ : ∃ p0, p = p0 + 1 := ⟨p - 1, by omega⟩
          simpa using Nat.succ_descFactorial_succ p0 p₁'
        rw [hsucc, mul_assoc, mul_assoc]
        exact Nat.mul_le_mul_left p (by
          simpa [mul_assoc] using ih (p - 1) m z p₁' m₁ z₁ (by omega) hm hz (by omega))
      | zero =>
        cases m₁ with
        | succ m₁' =>
          have hsucc : Nat.descFactorial m (m₁' + 1) = m * Nat.descFactorial (m - 1) m₁' := by
            obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
            simpa using Nat.succ_descFactorial_succ m0 m₁'
          have hle1 : m * Nat.descFactorial (m - 1) m₁' ≤ p * Nat.descFactorial m m₁' :=
            Nat.mul_le_mul hpmz.1 (descFactorial_mono_base (Nat.sub_le m 1) m₁')
          have hle2 : (1 * (m * Nat.descFactorial (m - 1) m₁')) * Nat.descFactorial z z₁ ≤
              p * (1 * Nat.descFactorial m m₁' * Nat.descFactorial z z₁) := by
            have := Nat.mul_le_mul_right (Nat.descFactorial z z₁) hle1
            simpa [mul_assoc] using this
          rw [Nat.descFactorial_zero, hsucc]
          exact le_trans hle2 (Nat.mul_le_mul_left p
            (by simpa using ih (p - 1) m z 0 m₁' z₁ (Nat.zero_le _) (by omega) hz (by omega)))
        | zero =>
          cases z₁ with
          | zero => omega
          | succ z₁' =>
            have hsucc : Nat.descFactorial z (z₁' + 1) = z * Nat.descFactorial (z - 1) z₁' := by
              obtain ⟨z0, rfl⟩ : ∃ z0, z = z0 + 1 := ⟨z - 1, by omega⟩
              simpa using Nat.succ_descFactorial_succ z0 z₁'
            have hle1 : z * Nat.descFactorial (z - 1) z₁' ≤ p * Nat.descFactorial z z₁' :=
              Nat.mul_le_mul hpmz.2 (descFactorial_mono_base (Nat.sub_le z 1) z₁')
            rw [hsucc]; simp only [Nat.descFactorial_zero, one_mul, mul_one]
            exact le_trans hle1 (Nat.mul_le_mul_left p
              (by simpa using ih (p - 1) m z 0 0 z₁' (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)))
    · rw [ite_eq_right hpmz]
      by_cases hmz : m ≥ z
      · rw [ite_eq_left hmz]; dsimp only
        have hmp : p < m := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hpmz
          by_cases h1 : p ≥ m
          · have := hpmz h1; omega
          · omega
        cases m₁ with
        | succ m₁' =>
          have hsucc : Nat.descFactorial m (m₁' + 1) = m * Nat.descFactorial (m - 1) m₁' := by
            obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
            simpa using Nat.succ_descFactorial_succ m0 m₁'
          rw [hsucc]
          calc Nat.descFactorial p p₁ * (m * Nat.descFactorial (m - 1) m₁') * Nat.descFactorial z z₁
              = m * (Nat.descFactorial p p₁ * Nat.descFactorial (m - 1) m₁' * Nat.descFactorial z z₁) := by ring
            _ ≤ m * sparseTernaryGreedyFallingProd k p (m - 1) z :=
              Nat.mul_le_mul_left m (ih p (m - 1) z p₁ m₁' z₁ hp (by omega) hz (by omega))
        | zero =>
          cases p₁ with
          | succ p₁' =>
            have hsucc : Nat.descFactorial p (p₁' + 1) = p * Nat.descFactorial (p - 1) p₁' := by
              obtain ⟨p0, rfl⟩ : ∃ p0, p = p0 + 1 := ⟨p - 1, by omega⟩
              simpa using Nat.succ_descFactorial_succ p0 p₁'
            have hle1 : p * Nat.descFactorial (p - 1) p₁' ≤ m * Nat.descFactorial p p₁' :=
              Nat.mul_le_mul hmp.le (descFactorial_mono_base (Nat.sub_le p 1) p₁')
            rw [hsucc]; simp only [Nat.descFactorial_zero, mul_one]
            calc (p * Nat.descFactorial (p - 1) p₁') * Nat.descFactorial z z₁
                ≤ (m * Nat.descFactorial p p₁') * Nat.descFactorial z z₁ :=
                  Nat.mul_le_mul_right _ hle1
              _ = m * (Nat.descFactorial p p₁' * 1 * Nat.descFactorial z z₁) := by ring
              _ ≤ m * sparseTernaryGreedyFallingProd k p (m - 1) z :=
                  Nat.mul_le_mul_left m (by
                    simpa using ih p (m - 1) z p₁' 0 z₁ (by omega) (Nat.zero_le _) hz (by omega))
          | zero =>
            cases z₁ with
            | zero => omega
            | succ z₁' =>
              have hsucc : Nat.descFactorial z (z₁' + 1) = z * Nat.descFactorial (z - 1) z₁' := by
                obtain ⟨z0, rfl⟩ : ∃ z0, z = z0 + 1 := ⟨z - 1, by omega⟩
                simpa using Nat.succ_descFactorial_succ z0 z₁'
              have hle1 : z * Nat.descFactorial (z - 1) z₁' ≤ m * Nat.descFactorial z z₁' :=
                Nat.mul_le_mul hmz (descFactorial_mono_base (Nat.sub_le z 1) z₁')
              rw [hsucc]; simp only [Nat.descFactorial_zero, one_mul, mul_one]
              exact le_trans hle1 (Nat.mul_le_mul_left m
                (by simpa using ih p (m - 1) z 0 0 z₁' (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)))
      · rw [ite_eq_right hmz]; dsimp only
        have hzm : m < z := not_le.mp hmz
        have hzp : p < z := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hpmz
          by_cases h1 : p ≥ m
          · exact not_le.mp (hpmz h1)
          · omega
        cases z₁ with
        | succ z₁' =>
          have hsucc : Nat.descFactorial z (z₁' + 1) = z * Nat.descFactorial (z - 1) z₁' := by
            obtain ⟨z0, rfl⟩ : ∃ z0, z = z0 + 1 := ⟨z - 1, by omega⟩
            simpa using Nat.succ_descFactorial_succ z0 z₁'
          rw [hsucc]
          calc Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * (z * Nat.descFactorial (z - 1) z₁')
              = z * (Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * Nat.descFactorial (z - 1) z₁') := by ring
            _ ≤ z * sparseTernaryGreedyFallingProd k p m (z - 1) :=
              Nat.mul_le_mul_left z (ih p m (z - 1) p₁ m₁ z₁' hp hm (by omega) (by omega))
        | zero =>
          cases p₁ with
          | succ p₁' =>
            have hsucc : Nat.descFactorial p (p₁' + 1) = p * Nat.descFactorial (p - 1) p₁' := by
              obtain ⟨p0, rfl⟩ : ∃ p0, p = p0 + 1 := ⟨p - 1, by omega⟩
              simpa using Nat.succ_descFactorial_succ p0 p₁'
            have hle1 : p * Nat.descFactorial (p - 1) p₁' ≤ z * Nat.descFactorial p p₁' :=
              Nat.mul_le_mul hzp.le (descFactorial_mono_base (Nat.sub_le p 1) p₁')
            rw [hsucc]; simp only [Nat.descFactorial_zero, mul_one]
            calc (p * Nat.descFactorial (p - 1) p₁') * Nat.descFactorial m m₁
                ≤ (z * Nat.descFactorial p p₁') * Nat.descFactorial m m₁ :=
                  Nat.mul_le_mul_right _ hle1
              _ = z * (Nat.descFactorial p p₁' * Nat.descFactorial m m₁ * 1) := by ring
              _ ≤ z * sparseTernaryGreedyFallingProd k p m (z - 1) :=
                  Nat.mul_le_mul_left z (by
                    simpa using ih p m (z - 1) p₁' m₁ 0 (by omega) hm (Nat.zero_le _) (by omega))
          | zero =>
            cases m₁ with
            | zero => omega
            | succ m₁' =>
              have hsucc : Nat.descFactorial m (m₁' + 1) = m * Nat.descFactorial (m - 1) m₁' := by
                obtain ⟨m0, rfl⟩ : ∃ m0, m = m0 + 1 := ⟨m - 1, by omega⟩
                simpa using Nat.succ_descFactorial_succ m0 m₁'
              have hle1 : m * Nat.descFactorial (m - 1) m₁' ≤ z * Nat.descFactorial m m₁' :=
                Nat.mul_le_mul hzm.le (descFactorial_mono_base (Nat.sub_le m 1) m₁')
              rw [hsucc]; simp only [Nat.descFactorial_zero, one_mul, mul_one]
              exact le_trans hle1 (Nat.mul_le_mul_left z
                (by simpa using ih p m (z - 1) 0 m₁' 0 (Nat.zero_le _) (by omega) (Nat.zero_le _) (by omega)))

/-- Exact real recursion mirroring `NoiseDist.sparseTernaryJointMinLoop`. -/
noncomputable def sparseTernaryJointMinRealLoop :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, _, _, _, _, _, curMin => curMin
  | fuel + 1, r, remP, remM, remZ, accR, curMin =>
    let remN := remP + remM + remZ
    let (best, nextP, nextM, nextZ) := NoiseDist.sparseTernaryGreedyNext remP remM remZ
    let stepR : ℝ :=
      if best = 0 ∨ remN ≤ best then 0
      else Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2
    let accR' : ℝ := accR + stepR
    let slope : ℝ := accR' / ((r + 1 : ℕ) : ℝ)
    let nextMin : ℝ := if r = 0 then slope else min curMin slope
    sparseTernaryJointMinRealLoop fuel (r + 1) nextP nextM nextZ accR' nextMin

/-- Exact real recursion mirroring `NoiseDist.sparseBinomialJointMinLoop`. -/
noncomputable def sparseBinomialJointMinRealLoop (pNzPeak : ℚ) :
    ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → ℝ
  | 0, _, _, _, _, curMin => curMin
  | fuel + 1, r, remZ, remHw, accR, curMin =>
    let remNQ : ℚ := ((remZ + remHw : ℕ) : ℚ)
    let candZ : ℚ := (remZ : ℚ)
    let candHw : ℚ := (remHw : ℚ) * pNzPeak
    let (bestQ, nextZ, nextHw) : (ℚ × ℕ × ℕ) :=
      if candZ ≥ candHw ∧ remZ > 0 then (candZ, remZ - 1, remHw)
      else (candHw, remZ, remHw - 1)
    let stepR : ℝ :=
      if bestQ ≤ 0 ∨ remNQ ≤ bestQ then 0
      else Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2
    let accR' : ℝ := accR + stepR
    let slope : ℝ := accR' / ((r + 1 : ℕ) : ℝ)
    let nextMin : ℝ := if r = 0 then slope else min curMin slope
    sparseBinomialJointMinRealLoop pNzPeak fuel (r + 1) nextZ nextHw accR' nextMin

/-- **Subset-Sound Real Per-Coordinate Joint Min-Entropy `min_{1 ≤ |I| ≤ n} H_∞(S_I) / |I|`**
Across All 9 `NoiseDist` Constructors: -/
noncomputable def NoiseDist.jointMinEntropyReal (d : NoiseDist) (n : ℕ) : ℝ :=
  match d with
  | .uniform _ _ | .centeredBinomial _ | .tUniform _
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    d.minEntropyReal n
  | .sparseTernary p m =>
    if n = 0 ∨ n < p + m then 0
    else
      let z := n - (p + m)
      if n ≤ max p (max m z) then 0
      else sparseTernaryJointMinRealLoop n 0 p m z 0 0
  | .sparseBinomial η hw =>
    if n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw then 0
    else
      let c0 := Nat.choose (2 * η) η
      let tot := 4 ^ η
      if tot ≤ c0 then 0
      else
        let pNzPeak : ℚ := ((Nat.choose (2 * η) (η - 1) : ℕ) : ℚ) / ((tot - c0 : ℕ) : ℚ)
        if hw = n ∧ (1 : ℚ) ≤ pNzPeak then 0
        else sparseBinomialJointMinRealLoop pNzPeak n 0 (n - hw) hw 0 0
  | .blockBinary numBlocks blockLen =>
    if n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n then 0
    else
      let pOne : ℝ := 1 / (blockLen : ℝ)
      let pMax1 : ℝ := max pOne (1 - pOne)
      let h1 : ℝ := if pMax1 ≤ 0 ∨ 1 ≤ pMax1 then 0 else Real.log (1 / pMax1) / Real.log 2
      let hBlk : ℝ := (Real.log (blockLen : ℝ) / Real.log 2) / (blockLen : ℝ)
      min h1 hBlk
  | .blockTernary numBlocks blockLen =>
    if n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n then 0
    else
      let pNz : ℝ := 1 / (blockLen : ℝ)
      let pMax1 : ℝ := max (1 - pNz) (pNz / 2)
      let h1 : ℝ := if pMax1 ≤ 0 ∨ 1 ≤ pMax1 then 0 else Real.log (1 / pMax1) / Real.log 2
      let hBlk : ℝ := (Real.log ((2 * blockLen : ℕ) : ℝ) / Real.log 2) / (blockLen : ℝ)
      min h1 hBlk

/-- **Subset-Sound Real Per-Coordinate Joint Shannon Entropy Lower Target `min_{1 ≤ |I| ≤ n} H(S_I) / |I|`**
Across All 9 `NoiseDist` Constructors (via Han's Inequality on exchangeable distributions): -/
noncomputable def NoiseDist.jointShannonLowerReal (d : NoiseDist) (n : ℕ) : ℝ :=
  match d with
  | .uniform _ _ | .centeredBinomial _ | .tUniform _
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    d.shannonEntropyLowerReal n
  | .blockBinary numBlocks blockLen =>
    if n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n then 0
    else
      max (NoiseDist.jointMinEntropyReal (.blockBinary numBlocks blockLen) n)
        ((Real.log (blockLen : ℝ) / Real.log 2) / (blockLen : ℝ))
  | .blockTernary numBlocks blockLen =>
    if n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n then 0
    else
      max (NoiseDist.jointMinEntropyReal (.blockTernary numBlocks blockLen) n)
        ((Real.log ((2 * blockLen : ℕ) : ℝ) / Real.log 2) / (blockLen : ℝ))
  | .sparseTernary p m =>
    if n = 0 ∨ n < p + m then 0
    else
      let c1 := Nat.choose n p
      let c2 := Nat.choose (n - p) m
      let hanR : ℝ :=
        if c1 = 0 ∨ c2 = 0 then 0
        else ((Real.log (c1 : ℝ) / Real.log 2) + (Real.log (c2 : ℝ) / Real.log 2)) / (n : ℝ)
      max (NoiseDist.jointMinEntropyReal (.sparseTernary p m) n) hanR
  | .sparseBinomial η hw =>
    if n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw then 0
    else
      let c1 := Nat.choose n hw
      let c0 := Nat.choose (2 * η) η
      let tot := 4 ^ η
      let hanR : ℝ :=
        if c1 = 0 ∨ tot ≤ c0 then 0
        else
          let p0R : ℝ := (c0 : ℝ) / (tot : ℝ)
          let hbP0 : ℝ := shannonTermReal p0R + shannonTermReal (1 - p0R)
          let hCondR : ℝ := max 0 ((centeredBinomialEntropyReal η - hbP0) / (1 - p0R))
          ((Real.log (c1 : ℝ) / Real.log 2) + (hw : ℝ) * hCondR) / (n : ℝ)
      max (NoiseDist.jointMinEntropyReal (.sparseBinomial η hw) n) hanR

private theorem sparseTernaryJointMinLoop_le_real (prec : ℕ) :
    ∀ (fuel r remP remM remZ : ℕ) (accLo curMin : ℚ) (accR curMinR : ℝ),
      0 ≤ accR → 0 ≤ curMinR →
      (accLo : ℝ) ≤ accR → (curMin : ℝ) ≤ curMinR →
      ((NoiseDist.sparseTernaryJointMinLoop prec fuel r remP remM remZ accLo curMin : ℚ) : ℝ) ≤
        sparseTernaryJointMinRealLoop fuel r remP remM remZ accR curMinR := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ hmin; exact hmin
  | succ f ih =>
    intro r remP remM remZ accLo curMin accR curMinR haccNn hminNn haccLe hminLe
    unfold NoiseDist.sparseTernaryJointMinLoop sparseTernaryJointMinRealLoop
    set remN := remP + remM + remZ
    rcases hg : NoiseDist.sparseTernaryGreedyNext remP remM remZ with ⟨best, nP, nM, nZ⟩
    dsimp only
    have hstep :
        (((if (best == 0 || decide (best ≥ remN)) = true then (0 : ℚ)
           else max 0 (Interval.log2 (Interval.point ((remN : ℚ) / (best : ℚ))) prec).lo) : ℚ) : ℝ) ≤
        (if best = 0 ∨ remN ≤ best then (0 : ℝ)
         else Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) ∧
        0 ≤ (if best = 0 ∨ remN ≤ best then (0 : ℝ)
             else Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) := by
      by_cases hb : best = 0 ∨ remN ≤ best
      · have hbB : (best == 0 || decide (best ≥ remN)) = true := by
          rcases hb with rfl | hge
          · simp
          · simp [hge]
        rw [ite_eq_left hbB, ite_eq_left hb]; simp
      · push Not at hb
        have hbPos : 0 < best := Nat.pos_of_ne_zero hb.1
        have hbF : ¬ (best == 0 || decide (best ≥ remN)) = true := by
          simp [hb.1, not_le.mpr hb.2]
        rw [ite_eq_right hbF, ite_eq_right (by intro h; rcases h with h1 | h2 <;> omega)]
        have hqGt1 : (1 : ℚ) < (remN : ℚ) / (best : ℚ) :=
          (one_lt_div (by exact_mod_cast hbPos)).mpr (by exact_mod_cast hb.2)
        have hrGt1 : (1 : ℝ) < (remN : ℝ) / (best : ℝ) :=
          (one_lt_div (by exact_mod_cast hbPos)).mpr (by exact_mod_cast hb.2)
        have hrNn : 0 ≤ Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg hrGt1.le) (Real.log_pos (by norm_num)).le
        have hc := ((Interval.point_contains ((remN : ℚ) / (best : ℚ))).log2
          (by simpa [Interval.point] using lt_trans zero_lt_one hqGt1) prec).1
        have hcast : (((remN : ℚ) / (best : ℚ) : ℚ) : ℝ) = (remN : ℝ) / (best : ℝ) := by
          push_cast; rfl
        rw [hcast] at hc
        simp only [Rat.cast_max, Rat.cast_zero]
        exact ⟨max_le hrNn hc, hrNn⟩
    set stepLo : ℚ := if (best == 0 || decide (best ≥ remN)) = true then 0
      else max 0 (Interval.log2 (Interval.point ((remN : ℚ) / (best : ℚ))) prec).lo
    set stepR : ℝ := if best = 0 ∨ remN ≤ best then 0
      else Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2
    have hacc'Nn : 0 ≤ accR + stepR := add_nonneg haccNn hstep.2
    have hflLe : ((max 0 (Interval.floorDyadic prec (accLo + stepLo)) : ℚ) : ℝ) ≤ accR + stepR := by
      simp only [Rat.cast_max, Rat.cast_zero]
      refine max_le hacc'Nn ?_
      have hf : (Interval.floorDyadic prec (accLo + stepLo) : ℝ) ≤ ((accLo + stepLo : ℚ) : ℝ) := by
        exact_mod_cast Interval.floorDyadic_le prec (accLo + stepLo)
      rw [Rat.cast_add] at hf
      linarith [hstep.1]
    have hslopeLe : (((max 0 (Interval.floorDyadic prec (accLo + stepLo))) / ((r + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤
        (accR + stepR) / ((r + 1 : ℕ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_right hflLe (by positivity)
    have hslopeNn : 0 ≤ (accR + stepR) / ((r + 1 : ℕ) : ℝ) := div_nonneg hacc'Nn (by positivity)
    have hnextMin :
        (((if (r == 0) = true then (max 0 (Interval.floorDyadic prec (accLo + stepLo))) / ((r + 1 : ℕ) : ℚ)
           else min curMin ((max 0 (Interval.floorDyadic prec (accLo + stepLo))) / ((r + 1 : ℕ) : ℚ))) : ℚ) : ℝ) ≤
        (if r = 0 then (accR + stepR) / ((r + 1 : ℕ) : ℝ)
         else min curMinR ((accR + stepR) / ((r + 1 : ℕ) : ℝ))) ∧
        0 ≤ (if r = 0 then (accR + stepR) / ((r + 1 : ℕ) : ℝ)
             else min curMinR ((accR + stepR) / ((r + 1 : ℕ) : ℝ))) := by
      by_cases hr0 : r = 0
      · subst hr0
        exact ⟨hslopeLe, hslopeNn⟩
      · have hr0F : ¬ (r == 0) = true := by simp [hr0]
        rw [ite_eq_right hr0F, ite_eq_right hr0, Rat.cast_min]
        exact ⟨min_le_min hminLe hslopeLe, le_min hminNn hslopeNn⟩
    exact ih (r + 1) nP nM nZ _ _ (accR + stepR) _ hacc'Nn hnextMin.2 hflLe hnextMin.1

private theorem sparseBinomialJointMinLoop_le_real (prec : ℕ) (pNzPeak : ℚ) :
    ∀ (fuel r remZ remHw : ℕ) (accLo curMin : ℚ) (accR curMinR : ℝ),
      0 ≤ accR → 0 ≤ curMinR →
      (accLo : ℝ) ≤ accR → (curMin : ℝ) ≤ curMinR →
      ((NoiseDist.sparseBinomialJointMinLoop prec pNzPeak fuel r remZ remHw accLo curMin : ℚ) : ℝ) ≤
        sparseBinomialJointMinRealLoop pNzPeak fuel r remZ remHw accR curMinR := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ hmin; exact hmin
  | succ f ih =>
    intro r remZ remHw accLo curMin accR curMinR haccNn hminNn haccLe hminLe
    unfold NoiseDist.sparseBinomialJointMinLoop sparseBinomialJointMinRealLoop
    dsimp only
    set remNQ : ℚ := ((remZ + remHw : ℕ) : ℚ)
    set candZ : ℚ := (remZ : ℚ)
    set candHw : ℚ := (remHw : ℚ) * pNzPeak
    have hbrEq :
        (if (decide (candZ ≥ candHw) && decide (remZ > 0)) = true then (candZ, remZ - 1, remHw)
         else (candHw, remZ, remHw - 1)) =
        (if candZ ≥ candHw ∧ remZ > 0 then (candZ, remZ - 1, remHw)
         else (candHw, remZ, remHw - 1)) := by
      by_cases hc : candZ ≥ candHw ∧ remZ > 0
      · have hcB : (decide (candZ ≥ candHw) && decide (remZ > 0)) = true := by simp [hc.1, hc.2]
        rw [ite_eq_left hcB, ite_eq_left hc]
      · have hcF : ¬ (decide (candZ ≥ candHw) && decide (remZ > 0)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc
        rw [ite_eq_right hcF, ite_eq_right hc]
    rw [hbrEq]
    rcases hpair : (if candZ ≥ candHw ∧ remZ > 0 then (candZ, remZ - 1, remHw) else (candHw, remZ, remHw - 1)) with ⟨bestQ, nZ, nHw⟩
    dsimp only
    have hstep :
        (((if (decide (bestQ ≤ 0) || decide (bestQ ≥ remNQ)) = true then (0 : ℚ)
           else max 0 (Interval.log2 (Interval.point (remNQ / bestQ)) prec).lo) : ℚ) : ℝ) ≤
        (if bestQ ≤ 0 ∨ remNQ ≤ bestQ then (0 : ℝ)
         else Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) ∧
        0 ≤ (if bestQ ≤ 0 ∨ remNQ ≤ bestQ then (0 : ℝ)
             else Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) := by
      by_cases hb : bestQ ≤ 0 ∨ remNQ ≤ bestQ
      · have hbB : (decide (bestQ ≤ 0) || decide (bestQ ≥ remNQ)) = true := by
          rcases hb with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [ite_eq_left hbB, ite_eq_left hb]; simp
      · push Not at hb
        have hbF : ¬ (decide (bestQ ≤ 0) || decide (bestQ ≥ remNQ)) = true := by
          simp [not_le.mpr hb.1, not_le.mpr hb.2]
        rw [ite_eq_right hbF, ite_eq_right (by intro h; rcases h with h1 | h2 <;> linarith)]
        have hqGt1 : (1 : ℚ) < remNQ / bestQ := (one_lt_div hb.1).mpr hb.2
        have hbPosR : (0 : ℝ) < (bestQ : ℝ) := by exact_mod_cast hb.1
        have hltR : (bestQ : ℝ) < (remNQ : ℝ) := by exact_mod_cast hb.2
        have hrGt1 : (1 : ℝ) < (remNQ : ℝ) / (bestQ : ℝ) := (one_lt_div hbPosR).mpr hltR
        have hrNn : 0 ≤ Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg hrGt1.le) (Real.log_pos (by norm_num)).le
        have hc := ((Interval.point_contains (remNQ / bestQ)).log2
          (by simpa [Interval.point] using lt_trans zero_lt_one hqGt1) prec).1
        have hcast : ((remNQ / bestQ : ℚ) : ℝ) = (remNQ : ℝ) / (bestQ : ℝ) := by push_cast; rfl
        rw [hcast] at hc
        simp only [Rat.cast_max, Rat.cast_zero]
        exact ⟨max_le hrNn hc, hrNn⟩
    set stepLo : ℚ := if (decide (bestQ ≤ 0) || decide (bestQ ≥ remNQ)) = true then 0
      else max 0 (Interval.log2 (Interval.point (remNQ / bestQ)) prec).lo
    set stepR : ℝ := if bestQ ≤ 0 ∨ remNQ ≤ bestQ then 0
      else Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2
    have hacc'Nn : 0 ≤ accR + stepR := add_nonneg haccNn hstep.2
    have hflLe : ((max 0 (Interval.floorDyadic prec (accLo + stepLo)) : ℚ) : ℝ) ≤ accR + stepR := by
      simp only [Rat.cast_max, Rat.cast_zero]
      refine max_le hacc'Nn ?_
      have hf : (Interval.floorDyadic prec (accLo + stepLo) : ℝ) ≤ ((accLo + stepLo : ℚ) : ℝ) := by
        exact_mod_cast Interval.floorDyadic_le prec (accLo + stepLo)
      rw [Rat.cast_add] at hf
      linarith [hstep.1]
    have hslopeLe : (((max 0 (Interval.floorDyadic prec (accLo + stepLo))) / ((r + 1 : ℕ) : ℚ) : ℚ) : ℝ) ≤
        (accR + stepR) / ((r + 1 : ℕ) : ℝ) := by
      rw [Rat.cast_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_right hflLe (by positivity)
    have hslopeNn : 0 ≤ (accR + stepR) / ((r + 1 : ℕ) : ℝ) := div_nonneg hacc'Nn (by positivity)
    have hnextMin :
        (((if (r == 0) = true then (max 0 (Interval.floorDyadic prec (accLo + stepLo))) / ((r + 1 : ℕ) : ℚ)
           else min curMin ((max 0 (Interval.floorDyadic prec (accLo + stepLo))) / ((r + 1 : ℕ) : ℚ))) : ℚ) : ℝ) ≤
        (if r = 0 then (accR + stepR) / ((r + 1 : ℕ) : ℝ)
         else min curMinR ((accR + stepR) / ((r + 1 : ℕ) : ℝ))) ∧
        0 ≤ (if r = 0 then (accR + stepR) / ((r + 1 : ℕ) : ℝ)
             else min curMinR ((accR + stepR) / ((r + 1 : ℕ) : ℝ))) := by
      by_cases hr0 : r = 0
      · subst hr0
        exact ⟨hslopeLe, hslopeNn⟩
      · have hr0F : ¬ (r == 0) = true := by simp [hr0]
        rw [ite_eq_right hr0F, ite_eq_right hr0, Rat.cast_min]
        exact ⟨min_le_min hminLe hslopeLe, le_min hminNn hslopeNn⟩
    exact ih (r + 1) nZ nHw _ _ (accR + stepR) _ hacc'Nn hnextMin.2 hflLe hnextMin.1

/-- `0 ≤ d.jointMinEntropyReal n` unconditionally across all 9 constructors. -/
theorem jointMinEntropyReal_nonneg (d : NoiseDist) (n : ℕ) :
    0 ≤ d.jointMinEntropyReal n := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstLoopNn : ∀ (fuel r p m z : ℕ) (acc cur : ℝ),
      0 ≤ acc → 0 ≤ cur → 0 ≤ sparseTernaryJointMinRealLoop fuel r p m z acc cur := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ hc; exact hc
    | succ f ih =>
      intro r p m z acc cur ha hc
      unfold sparseTernaryJointMinRealLoop
      rcases NoiseDist.sparseTernaryGreedyNext p m z with ⟨best, nP, nM, nZ⟩
      dsimp only
      set stepR : ℝ := if best = 0 ∨ p + m + z ≤ best then (0 : ℝ)
          else Real.log (((p + m + z : ℕ) : ℝ) / (best : ℝ)) / Real.log 2
      have hstep : 0 ≤ stepR := by
        dsimp only [stepR]
        split_ifs with h
        · exact le_rfl
        · push Not at h
          have hbPos : 0 < best := Nat.pos_of_ne_zero h.1
          exact div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hbPos)).mpr (by exact_mod_cast h.2.le))) hln2.le
      have ha' : 0 ≤ acc + stepR := add_nonneg ha hstep
      have hsl : 0 ≤ (acc + stepR) / ((r + 1 : ℕ) : ℝ) := div_nonneg ha' (by positivity)
      apply ih _ _ _ _ (acc + stepR) _ ha'
      by_cases hr0 : r = 0
      · rw [ite_eq_left hr0]; exact hsl
      · rw [ite_eq_right hr0]; exact le_min hc hsl
  have hsbLoopNn : ∀ (pk : ℚ) (fuel r z hw : ℕ) (acc cur : ℝ),
      0 ≤ acc → 0 ≤ cur → 0 ≤ sparseBinomialJointMinRealLoop pk fuel r z hw acc cur := by
    intro pk fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ hc; exact hc
    | succ f ih =>
      intro r z hw acc cur ha hc
      unfold sparseBinomialJointMinRealLoop
      dsimp only
      rcases (if (z : ℚ) ≥ (hw : ℚ) * pk ∧ z > 0 then ((z : ℚ), z - 1, hw) else ((hw : ℚ) * pk, z, hw - 1)) with ⟨bestQ, nZ, nHw⟩
      dsimp only
      set stepR : ℝ := if bestQ ≤ 0 ∨ ((z + hw : ℕ) : ℚ) ≤ bestQ then (0 : ℝ)
          else Real.log ((((z + hw : ℕ) : ℚ) : ℝ) / (bestQ : ℝ)) / Real.log 2
      have hstep : 0 ≤ stepR := by
        dsimp only [stepR]
        split_ifs with h
        · exact le_rfl
        · push Not at h
          exact div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast h.1)).mpr (by exact_mod_cast h.2.le))) hln2.le
      have ha' : 0 ≤ acc + stepR := add_nonneg ha hstep
      have hsl : 0 ≤ (acc + stepR) / ((r + 1 : ℕ) : ℝ) := div_nonneg ha' (by positivity)
      apply ih _ _ _ (acc + stepR) _ ha'
      by_cases hr0 : r = 0
      · rw [ite_eq_left hr0]; exact hsl
      · rw [ite_eq_right hr0]; exact le_min hc hsl
  cases d with
  | uniform _ _ | centeredBinomial _ | tUniform _
  | discreteGaussian _ _ | discreteGaussianAlpha _ _ _ =>
    unfold NoiseDist.jointMinEntropyReal
    exact minEntropyReal_nonneg _ n
  | sparseTernary p m =>
    unfold NoiseDist.jointMinEntropyReal; dsimp only
    by_cases h1 : n = 0 ∨ n < p + m
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : n ≤ max p (max m (n - (p + m)))
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        exact hstLoopNn _ _ _ _ _ 0 0 le_rfl le_rfl
  | sparseBinomial η hw =>
    unfold NoiseDist.jointMinEntropyReal; dsimp only
    by_cases h1 : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · rw [ite_eq_left h1]
    · rw [ite_eq_right h1]
      by_cases h2 : 4 ^ η ≤ Nat.choose (2 * η) η
      · rw [ite_eq_left h2]
      · rw [ite_eq_right h2]
        by_cases h3 : hw = n ∧ (1 : ℚ) ≤ ((Nat.choose (2 * η) (η - 1) : ℕ) : ℚ) / ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)
        · rw [ite_eq_left h3]
        · rw [ite_eq_right h3]
          exact hsbLoopNn _ _ _ _ _ 0 0 le_rfl le_rfl
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.jointMinEntropyReal; dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n
    · rw [ite_eq_left hg]
    · rw [ite_eq_right hg]
      push Not at hg
      apply le_min
      · split_ifs with hp
        · exact le_rfl
        · push Not at hp
          exact div_nonneg (Real.log_nonneg ((one_le_div hp.1).mpr hp.2.le)) hln2.le
      · exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ blockLen by omega))) hln2.le) (by positivity)
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.jointMinEntropyReal; dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n
    · rw [ite_eq_left hg]
    · rw [ite_eq_right hg]
      push Not at hg
      apply le_min
      · split_ifs with hp
        · exact le_rfl
        · push Not at hp
          exact div_nonneg (Real.log_nonneg ((one_le_div hp.1).mpr hp.2.le)) hln2.le
      · exact div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * blockLen by omega))) hln2.le) (by positivity)

/-- `d.jointMinEntropyReal n ≤ d.jointShannonLowerReal n` across all 9 constructors. -/
theorem jointMinEntropyReal_le_jointShannonLowerReal (d : NoiseDist) (n : ℕ) :
    d.jointMinEntropyReal n ≤ d.jointShannonLowerReal n := by
  cases d with
  | uniform _ _ | centeredBinomial _ | tUniform _
  | discreteGaussian _ _ | discreteGaussianAlpha _ _ _ =>
    unfold NoiseDist.jointMinEntropyReal NoiseDist.jointShannonLowerReal
    exact minEntropyReal_le_shannonEntropyLowerReal _ n
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.jointShannonLowerReal; dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n
    · rw [ite_eq_left hg]; unfold NoiseDist.jointMinEntropyReal; dsimp only; rw [ite_eq_left hg]
    · rw [ite_eq_right hg]; exact le_max_left _ _
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.jointShannonLowerReal; dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n
    · rw [ite_eq_left hg]; unfold NoiseDist.jointMinEntropyReal; dsimp only; rw [ite_eq_left hg]
    · rw [ite_eq_right hg]; exact le_max_left _ _
  | sparseTernary p m =>
    unfold NoiseDist.jointShannonLowerReal; dsimp only
    by_cases hg : n = 0 ∨ n < p + m
    · rw [ite_eq_left hg]; unfold NoiseDist.jointMinEntropyReal; dsimp only; rw [ite_eq_left hg]
    · rw [ite_eq_right hg]; exact le_max_left _ _
  | sparseBinomial η hw =>
    unfold NoiseDist.jointShannonLowerReal; dsimp only
    by_cases hg : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · rw [ite_eq_left hg]; unfold NoiseDist.jointMinEntropyReal; dsimp only; rw [ite_eq_left hg]
    · rw [ite_eq_right hg]; exact le_max_left _ _

/-- **Universal 9-Constructor `jointMinEntropyBits` Lower-Bound Theorem over `ℝ`**:
For EVERY `d : NoiseDist` (`0 ≤ (d.varianceInterval n prec).lo`),
`((d.jointMinEntropyBits n prec : ℚ) : ℝ) ≤ d.jointMinEntropyReal n`! -/
theorem jointMinEntropyBits_le_jointMinEntropyReal (d : NoiseDist) (n prec : ℕ)
    (hvar : 0 ≤ (d.varianceInterval n prec).lo) :
    ((d.jointMinEntropyBits n prec : ℚ) : ℝ) ≤ d.jointMinEntropyReal n := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogInvHelper : ∀ (pMaxQ : ℚ),
      ((if (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true then (0 : ℚ)
        else max 0 (Interval.log2 (Interval.point (1 / pMaxQ)) prec).lo : ℚ) : ℝ) ≤
      (if (pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ) then (0 : ℝ)
       else Real.log (1 / (pMaxQ : ℝ)) / Real.log 2) := by
    intro pMaxQ
    by_cases hbad : (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true
    · rw [ite_eq_left hbad]
      have hbadR : (pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rcases hbad with h1 | h2
        · left; exact_mod_cast h1
        · right; exact_mod_cast h2
      rw [ite_eq_left hbadR]; simp
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
      have hnotR : ¬ ((pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ)) := by
        push Not; exact ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
      rw [ite_eq_right hnotR]
      have hinvPosQ : (0 : ℚ) < 1 / pMaxQ := one_div_pos.mpr hbad.1
      have hinvGe1R : (1 : ℝ) ≤ 1 / (pMaxQ : ℝ) :=
        (one_le_div (by exact_mod_cast hbad.1)).mpr (by exact_mod_cast hbad.2.le)
      have hrhsNn : 0 ≤ Real.log (1 / (pMaxQ : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hinvGe1R) hln2.le
      have hc := ((Interval.point_contains (1 / pMaxQ)).log2
        (by simpa [Interval.point] using hinvPosQ) prec).1
      have hcast : ((1 / pMaxQ : ℚ) : ℝ) = 1 / (pMaxQ : ℝ) := by push_cast; rfl
      rw [hcast] at hc
      simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hrhsNn hc
  cases d with
  | uniform _ _ | centeredBinomial _ | tUniform _
  | discreteGaussian _ _ | discreteGaussianAlpha _ _ _ =>
    unfold NoiseDist.jointMinEntropyBits NoiseDist.jointMinEntropyReal
    exact minEntropyBits_le_minEntropyReal _ n prec hvar
  | sparseTernary p m =>
    unfold NoiseDist.jointMinEntropyBits NoiseDist.jointMinEntropyReal
    dsimp only
    by_cases hg1 : n = 0 ∨ n < p + m
    · have hg1B : (n == 0 || decide (p + m > n)) = true := by
        rcases hg1 with rfl | hlt
        · simp
        · simp [hlt]
      rw [ite_eq_left hg1B, ite_eq_left hg1]; simp
    · have hg1F : ¬ (n == 0 || decide (p + m > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [ite_eq_right hg1F, ite_eq_right hg1]
      by_cases hg2 : n ≤ max p (max m (n - (p + m)))
      · rw [ite_eq_left hg2, ite_eq_left hg2]; simp
      · rw [ite_eq_right hg2, ite_eq_right hg2]
        exact sparseTernaryJointMinLoop_le_real prec n 0 p m (n - (p + m)) 0 0 0 0
          le_rfl le_rfl (by norm_num) (by norm_num)
  | sparseBinomial η hw =>
    unfold NoiseDist.jointMinEntropyBits NoiseDist.jointMinEntropyReal
    dsimp only
    rw [choose_eq_natChoose_local, choose_eq_natChoose_local]
    by_cases hg1 : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · have hg1B : (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        rcases hg1 with rfl | rfl | rfl | hlt
        · simp
        · simp
        · simp
        · simp [hlt]
      rw [ite_eq_left hg1B, ite_eq_left hg1]; simp
    · have hg1F : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [ite_eq_right hg1F, ite_eq_right hg1]
      by_cases hg2 : 4 ^ η ≤ Nat.choose (2 * η) η
      · rw [ite_eq_left hg2, ite_eq_left hg2]; simp
      · rw [ite_eq_right hg2, ite_eq_right hg2]
        set pk : ℚ := ((Nat.choose (2 * η) (η - 1) : ℕ) : ℚ) / ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)
        by_cases hg3 : hw = n ∧ (1 : ℚ) ≤ pk
        · have hg3B : ((hw == n) && decide (pk ≥ 1)) = true := by simp [hg3.1, hg3.2]
          rw [ite_eq_left hg3B, ite_eq_left hg3]; simp
        · have hg3F : ¬ ((hw == n) && decide (pk ≥ 1)) = true := by
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hg3
          rw [ite_eq_right hg3F, ite_eq_right hg3]
          exact sparseBinomialJointMinLoop_le_real prec pk n 0 (n - hw) hw 0 0 0 0
            le_rfl le_rfl (by norm_num) (by norm_num)
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.jointMinEntropyBits NoiseDist.jointMinEntropyReal
    dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n
    · have hgB : (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n)) = true := by
        rcases hg with rfl | rfl | h1 | h2
        · simp
        · simp
        · simp [h1]
        · simp [bne_iff_ne, h2]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]; omega
      rw [ite_eq_right hgF, ite_eq_right hg]
      push Not at hg
      rw [Rat.cast_min]
      apply min_le_min
      · set pMax1Q : ℚ := max (1 / (blockLen : ℚ)) (1 - 1 / (blockLen : ℚ))
        have hcast : (pMax1Q : ℝ) = max (1 / (blockLen : ℝ)) (1 - 1 / (blockLen : ℝ)) := by
          dsimp only [pMax1Q]; push_cast; rfl
        have hh := hlogInvHelper pMax1Q
        rwa [hcast] at hh
      · simp only [Rat.cast_max, Rat.cast_zero]
        have hbPosQ : (0 : ℚ) < (Interval.ofNat blockLen).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < blockLen by omega))
        have hc := (((Interval.ofNat_contains blockLen).log2 hbPosQ prec).divPos
          (Interval.ofNat_contains blockLen) hbPosQ prec).1
        have hnn : 0 ≤ (Real.log (blockLen : ℝ) / Real.log 2) / (blockLen : ℝ) :=
          div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ blockLen by omega))) hln2.le) (by positivity)
        exact max_le hnn hc
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.jointMinEntropyBits NoiseDist.jointMinEntropyReal
    dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n
    · have hgB : (n == 0 || numBlocks == 0 || blockLen == 0 || (numBlocks * blockLen != n)) = true := by
        rcases hg with rfl | rfl | rfl | h2
        · simp
        · simp
        · simp
        · simp [bne_iff_ne, h2]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || numBlocks == 0 || blockLen == 0 || (numBlocks * blockLen != n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]; omega
      rw [ite_eq_right hgF, ite_eq_right hg]
      push Not at hg
      rw [Rat.cast_min]
      apply min_le_min
      · set pMax1Q : ℚ := max (1 - 1 / (blockLen : ℚ)) ((1 / (blockLen : ℚ)) / 2)
        have hcast : (pMax1Q : ℝ) = max (1 - 1 / (blockLen : ℝ)) ((1 / (blockLen : ℝ)) / 2) := by
          dsimp only [pMax1Q]; push_cast; rfl
        have hh := hlogInvHelper pMax1Q
        rwa [hcast] at hh
      · simp only [Rat.cast_max, Rat.cast_zero]
        have hbPosQ : (0 : ℚ) < (Interval.ofNat blockLen).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (Nat.pos_of_ne_zero hg.2.2.1))
        have h2bPosQ : (0 : ℚ) < (Interval.ofNat (2 * blockLen)).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < 2 * blockLen))
        have hc := (((Interval.ofNat_contains (2 * blockLen)).log2 h2bPosQ prec).divPos
          (Interval.ofNat_contains blockLen) hbPosQ prec).1
        have hnn : 0 ≤ (Real.log ((2 * blockLen : ℕ) : ℝ) / Real.log 2) / (blockLen : ℝ) :=
          div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * blockLen by omega))) hln2.le) (by positivity)
        exact max_le hnn hc

/-- **Universal 9-Constructor `jointShannonLowerBits` Lower-Bound Theorem over `ℝ`**:
For EVERY `d : NoiseDist` (`0 ≤ (d.varianceInterval n prec).lo`),
`((d.jointShannonLowerBits n prec : ℚ) : ℝ) ≤ d.jointShannonLowerReal n`! -/
theorem jointShannonLowerBits_le_jointShannonLowerReal (d : NoiseDist) (n prec : ℕ)
    (hvar : 0 ≤ (d.varianceInterval n prec).lo) :
    ((d.jointShannonLowerBits n prec : ℚ) : ℝ) ≤ d.jointShannonLowerReal n := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmin := jointMinEntropyBits_le_jointMinEntropyReal d n prec hvar
  cases d with
  | uniform _ _ | centeredBinomial _ | tUniform _
  | discreteGaussian _ _ | discreteGaussianAlpha _ _ _ =>
    unfold NoiseDist.jointShannonLowerBits NoiseDist.jointShannonLowerReal
    exact certifiedShannonLowerBits_le_shannonEntropyLowerReal _ n prec hvar
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.jointShannonLowerBits NoiseDist.jointShannonLowerReal
    dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n
    · have hgB : (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n)) = true := by
        rcases hg with rfl | rfl | h1 | h2
        · simp
        · simp
        · simp [h1]
        · simp [bne_iff_ne, h2]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]; omega
      rw [ite_eq_right hgF, ite_eq_right hg]
      push Not at hg
      simp only [Rat.cast_max, Rat.cast_zero]
      apply max_le_max hmin
      have hbPosQ : (0 : ℚ) < (Interval.ofNat blockLen).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < blockLen by omega))
      have hc := (((Interval.ofNat_contains blockLen).log2 hbPosQ prec).divPos
        (Interval.ofNat_contains blockLen) hbPosQ prec).1
      have hnn : 0 ≤ (Real.log (blockLen : ℝ) / Real.log 2) / (blockLen : ℝ) :=
        div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ blockLen by omega))) hln2.le) (by positivity)
      exact max_le hnn hc
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.jointShannonLowerBits NoiseDist.jointShannonLowerReal
    dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n
    · have hgB : (n == 0 || numBlocks == 0 || blockLen == 0 || (numBlocks * blockLen != n)) = true := by
        rcases hg with rfl | rfl | rfl | h2
        · simp
        · simp
        · simp
        · simp [bne_iff_ne, h2]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || numBlocks == 0 || blockLen == 0 || (numBlocks * blockLen != n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]; omega
      rw [ite_eq_right hgF, ite_eq_right hg]
      push Not at hg
      simp only [Rat.cast_max, Rat.cast_zero]
      apply max_le_max hmin
      have hbPosQ : (0 : ℚ) < (Interval.ofNat blockLen).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (Nat.pos_of_ne_zero hg.2.2.1))
      have h2bPosQ : (0 : ℚ) < (Interval.ofNat (2 * blockLen)).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < 2 * blockLen))
      have hc := (((Interval.ofNat_contains (2 * blockLen)).log2 h2bPosQ prec).divPos
        (Interval.ofNat_contains blockLen) hbPosQ prec).1
      have hnn : 0 ≤ (Real.log ((2 * blockLen : ℕ) : ℝ) / Real.log 2) / (blockLen : ℝ) :=
        div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * blockLen by omega))) hln2.le) (by positivity)
      exact max_le hnn hc
  | sparseTernary p m =>
    unfold NoiseDist.jointShannonLowerBits NoiseDist.jointShannonLowerReal
    dsimp only
    rw [choose_eq_natChoose_local, choose_eq_natChoose_local]
    by_cases hg : n = 0 ∨ n < p + m
    · have hgB : (n == 0 || decide (p + m > n)) = true := by
        rcases hg with rfl | hlt
        · simp
        · simp [hlt]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || decide (p + m > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [ite_eq_right hgF, ite_eq_right hg]
      push Not at hg
      set c1 := Nat.choose n p
      set c2 := Nat.choose (n - p) m
      by_cases hc0 : c1 = 0 ∨ c2 = 0
      · have hc0B : (c1 == 0 || c2 == 0) = true := by
          rcases hc0 with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [ite_eq_left hc0B, ite_eq_left hc0, Rat.cast_zero]
        exact le_max_of_le_left (jointMinEntropyReal_nonneg _ n)
      · have hc0F : ¬ (c1 == 0 || c2 == 0) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]; exact hc0
        rw [ite_eq_right hc0F, ite_eq_right hc0]
        push Not at hc0
        simp only [Rat.cast_max, Rat.cast_zero]
        apply max_le_max hmin
        have hc1Pos : 1 ≤ c1 := Nat.pos_of_ne_zero hc0.1
        have hc2Pos : 1 ≤ c2 := Nat.pos_of_ne_zero hc0.2
        have hnPos : 1 ≤ n := Nat.pos_of_ne_zero hg.1
        have hnn : 0 ≤ ((Real.log (c1 : ℝ) / Real.log 2) + (Real.log (c2 : ℝ) / Real.log 2)) / (n : ℝ) :=
          div_nonneg (add_nonneg
            (div_nonneg (Real.log_nonneg (by exact_mod_cast hc1Pos)) hln2.le)
            (div_nonneg (Real.log_nonneg (by exact_mod_cast hc2Pos)) hln2.le)) (by positivity)
        have hc1PosQ : (0 : ℚ) < (Interval.ofNat c1).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hc1Pos)
        have hc2PosQ : (0 : ℚ) < (Interval.ofNat c2).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hc2Pos)
        have hnPosQ : (0 : ℚ) < (Interval.ofNat n).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hnPos)
        have hcont := ((((Interval.ofNat_contains c1).log2 hc1PosQ prec).add
          ((Interval.ofNat_contains c2).log2 hc2PosQ prec)).divPos
          (Interval.ofNat_contains n) hnPosQ prec).1
        exact max_le hnn hcont
  | sparseBinomial η hw =>
    unfold NoiseDist.jointShannonLowerBits NoiseDist.jointShannonLowerReal
    dsimp only
    rw [choose_eq_natChoose_local, choose_eq_natChoose_local]
    by_cases hg : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · have hgB : (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        rcases hg with rfl | rfl | rfl | hlt
        · simp
        · simp
        · simp
        · simp [hlt]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [ite_eq_right hgF, ite_eq_right hg]
      push Not at hg
      set c1 := Nat.choose n hw
      set c0 := Nat.choose (2 * η) η
      by_cases hc0 : c1 = 0 ∨ 4 ^ η ≤ c0
      · have hc0B : (c1 == 0 || decide (4 ^ η ≤ c0)) = true := by
          rcases hc0 with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [ite_eq_left hc0B, ite_eq_left hc0, Rat.cast_zero]
        exact le_max_of_le_left (jointMinEntropyReal_nonneg _ n)
      · have hc0F : ¬ (c1 == 0 || decide (4 ^ η ≤ c0)) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hc0
        rw [ite_eq_right hc0F, ite_eq_right hc0]
        push Not at hc0
        simp only [Rat.cast_max, Rat.cast_zero]
        apply max_le_max hmin
        have hc1Pos : 1 ≤ c1 := Nat.pos_of_ne_zero hc0.1
        have hnPos : 1 ≤ n := Nat.pos_of_ne_zero hg.1
        have hc0Pos : 1 ≤ c0 := Nat.choose_pos (by omega)
        set p0Q : ℚ := (c0 : ℚ) / ((4 ^ η : ℕ) : ℚ)
        set p0R : ℝ := (c0 : ℝ) / ((4 ^ η : ℕ) : ℝ)
        have hp0PosQ : (0 : ℚ) < p0Q := div_pos (by exact_mod_cast hc0Pos) (by positivity)
        have hp0Lt1Q : p0Q < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hc0.2)
        have hp0BadF : ¬ (decide (p0Q ≤ 0) || decide (p0Q ≥ 1)) = true := by
          simp [not_le.mpr hp0PosQ, not_le.mpr hp0Lt1Q]
        have hp0RC : (p0Q : ℝ) = p0R := by dsimp only [p0Q, p0R]; push_cast; rfl
        have hcP1 := ((Interval.point_contains p0Q).log2
          (by simpa [Interval.point] using hp0PosQ) prec).neg.scaleNonneg hp0PosQ.le
        have h1mp0PosQ : (0 : ℚ) < 1 - p0Q := by linarith
        have hcP2 := ((Interval.point_contains (1 - p0Q)).log2
          (by simpa [Interval.point] using h1mp0PosQ) prec).neg.scaleNonneg h1mp0PosQ.le
        have hbp0C : (if (decide (p0Q ≤ 0) || decide (p0Q ≥ 1)) = true then Interval.point 0
            else Interval.add
              (Interval.scaleNonneg p0Q (Interval.neg (Interval.log2 (Interval.point p0Q) prec)))
              (Interval.scaleNonneg (1 - p0Q) (Interval.neg (Interval.log2 (Interval.point (1 - p0Q)) prec)))).Contains
            (shannonTermReal p0R + shannonTermReal (1 - p0R)) := by
          rw [ite_eq_right hp0BadF, ← hp0RC]
          have hp1 : 0 < (p0Q : ℝ) ∧ (p0Q : ℝ) < 1 := ⟨by exact_mod_cast hp0PosQ, by exact_mod_cast hp0Lt1Q⟩
          have hp2 : 0 < 1 - (p0Q : ℝ) ∧ 1 - (p0Q : ℝ) < 1 := ⟨by linarith, by linarith⟩
          unfold shannonTermReal
          rw [ite_eq_left hp1, ite_eq_left hp2]
          have hc1' : (Interval.scaleNonneg p0Q (Interval.neg (Interval.log2 (Interval.point p0Q) prec))).Contains
              (-((p0Q : ℝ) * (Real.log (p0Q : ℝ) / Real.log 2))) := by simpa [mul_neg] using hcP1
          have hc2' : (Interval.scaleNonneg (1 - p0Q) (Interval.neg (Interval.log2 (Interval.point (1 - p0Q)) prec))).Contains
              (-((1 - (p0Q : ℝ)) * (Real.log (1 - (p0Q : ℝ)) / Real.log 2))) := by
            simpa [Rat.cast_sub, Rat.cast_one, mul_neg] using hcP2
          exact hc1'.add hc2'
        have h1mp0Pos : (0 : ℚ) < (Interval.point (1 - p0Q)).lo := by simpa [Interval.point] using h1mp0PosQ
        have h1mp0C : (Interval.point (1 - p0Q)).Contains (1 - p0R) := by
          rw [← hp0RC]; simpa [Rat.cast_sub, Rat.cast_one] using Interval.point_contains (1 - p0Q)
        have hdivC := ((centeredBinomialEntropyInterval_contains η prec).sub hbp0C).divPos h1mp0C h1mp0Pos prec
        set hCondI := Interval.divPos (Interval.sub (NoiseDist.centeredBinomialEntropyInterval η prec)
          (if p0Q ≤ 0 || p0Q ≥ 1 then Interval.point 0 else Interval.add
            (Interval.scaleNonneg p0Q (Interval.neg (Interval.log2 (Interval.point p0Q) prec)))
            (Interval.scaleNonneg (1 - p0Q) (Interval.neg (Interval.log2 (Interval.point (1 - p0Q)) prec)))))
          (Interval.point (1 - p0Q)) prec
        set hCondR := max 0 ((centeredBinomialEntropyReal η - (shannonTermReal p0R + shannonTermReal (1 - p0R))) / (1 - p0R))
        have hClampC : (⟨max 0 hCondI.lo, max 0 hCondI.hi⟩ : Interval).Contains hCondR :=
          ⟨by simp only [Rat.cast_max, Rat.cast_zero]; exact max_le (le_max_left _ _) (le_trans hdivC.1 (le_max_right _ _)),
           by simp only [Rat.cast_max, Rat.cast_zero]; exact max_le (le_max_left _ _) (le_trans hdivC.2 (le_max_right _ _))⟩
        have hc1PosQ : (0 : ℚ) < (Interval.ofNat c1).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hc1Pos)
        have hnPosQ : (0 : ℚ) < (Interval.ofNat n).lo := by
          simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hnPos)
        have htotC := (((Interval.ofNat_contains c1).log2 hc1PosQ prec).add
          (hClampC.scaleNonneg (Nat.cast_nonneg hw))).divPos
          (Interval.ofNat_contains n) hnPosQ prec
        have hnn : 0 ≤ ((Real.log (c1 : ℝ) / Real.log 2) + (hw : ℝ) * hCondR) / (n : ℝ) :=
          div_nonneg (add_nonneg
            (div_nonneg (Real.log_nonneg (by exact_mod_cast hc1Pos)) hln2.le)
            (mul_nonneg (Nat.cast_nonneg hw) (le_max_left 0 _))) (by positivity)
        simpa [Rat.cast_natCast] using max_le hnn htotC.1

/-! ### Quantitative `LWEParams.normalize` Bridge (`+e₁` Uniformity, `NoiseDist.neg`, & `GL_n(𝔽_q)` Density) -/

/-- **Positive-Secret Normal-Form Reduction with Exact Uniform Matrix Bijection**:
When `A₁` is two-sided invertible (`A₁ * A₁Inv = 1` and `A₁Inv * A₁ = 1`), setting
`A'' = -(A₁Inv * A₂)` and `b' = b₂ - vecMul b₁ (A₁Inv * A₂)` satisfies:
1. `b' = vecMul e₁ A'' + e₂` — the new secret is **`+e₁` (distributed identically to `xe`
   with ZERO negation asymmetry!)**, and
2. `A₂ ↦ -(A₁Inv * A₂)` is a bijection (`Equiv.Perm (Matrix (Fin n) (Fin m₂) (ZMod q))`),
   preserving exact uniform randomness of the public matrix! -/
theorem normal_form_positive_secret_perm {n m₂ q : ℕ}
    (A₁ A₁Inv : Matrix (Fin n) (Fin n) (ZMod q))
    (hRight : A₁ * A₁Inv = 1) (hLeft : A₁Inv * A₁ = 1) :
    let φ : Equiv.Perm (Matrix (Fin n) (Fin m₂) (ZMod q)) :=
      { toFun := fun A₂ => -(A₁Inv * A₂)
        invFun := fun A'' => -(A₁ * A'')
        left_inv := fun A₂ => by
          dsimp only
          rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hRight, Matrix.one_mul]
        right_inv := fun A'' => by
          dsimp only
          rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hLeft, Matrix.one_mul] }
    Function.Bijective φ ∧
    ∀ (A₂ : Matrix (Fin n) (Fin m₂) (ZMod q)) (s e₁ : Fin n → ZMod q) (e₂ : Fin m₂ → ZMod q),
      let b₁ := vecMul s A₁ + e₁
      let b₂ := vecMul s A₂ + e₂
      b₂ - vecMul b₁ (A₁Inv * A₂) = vecMul e₁ (φ A₂) + e₂ := by
  intro φ
  refine ⟨φ.bijective, fun A₂ s e₁ e₂ => ?_⟩
  have hbase := normal_form_identity A₁ A₁Inv hRight A₂ s e₁ e₂
  dsimp only [φ, Equiv.coe_fn_mk] at hbase ⊢
  rw [hbase, vecMul_neg, neg_vecMul]

/-- **Exact Sign-Negation Invariance of `NoiseDist.neg` Across Variance, Stddev, & Entropy**:
For EVERY `d : NoiseDist` and `n : ℕ`, `d.neg.neg = d`, `d.neg.varianceReal n = d.varianceReal n`,
`d.neg.stddevReal n = d.stddevReal n`, and `d.neg.minEntropyReal n = d.minEntropyReal n`! -/
theorem NoiseDist.neg_invariance (d : NoiseDist) (n : ℕ) :
    d.neg.neg = d ∧
    d.neg.varianceReal n = d.varianceReal n ∧
    d.neg.stddevReal n = d.stddevReal n ∧
    d.neg.minEntropyReal n = d.minEntropyReal n := by
  have hvarEq : d.neg.varianceReal n = d.varianceReal n := by
    cases d with
    | discreteGaussian s μ => rfl
    | discreteGaussianAlpha α q μ => rfl
    | centeredBinomial η => rfl
    | uniform a b =>
      unfold NoiseDist.neg NoiseDist.varianceReal; dsimp only
      have hdiff : (-a - -b + 1 : ℤ) = b - a + 1 := by omega
      have hltIff : (-a < -b) ↔ (b < a) := by omega
      by_cases hlt : b < a
      · rw [ite_eq_left (hltIff.mpr hlt), ite_eq_left hlt]
      · rw [ite_eq_right (fun h => hlt (hltIff.mp h)), ite_eq_right hlt, hdiff]
    | tUniform b => rfl
    | sparseTernary p m =>
      unfold NoiseDist.neg NoiseDist.varianceReal
      dsimp only
      split_ifs with hn
      · rfl
      · rw [Nat.add_comm m p]
        congr 1
        have hsq : (((m : ℤ) - (p : ℤ) : ℤ) : ℝ) ^ 2 = (((p : ℤ) - (m : ℤ) : ℤ) : ℝ) ^ 2 := by
          push_cast; ring
        rw [div_pow, div_pow, hsq]
    | sparseBinomial η hw => rfl
    | blockBinary k b => rfl
    | blockTernary k b => rfl
  have hstdEq : d.neg.stddevReal n = d.stddevReal n := by
    unfold NoiseDist.stddevReal; rw [hvarEq]
  refine ⟨?_, hvarEq, hstdEq, ?_⟩
  · cases d <;> simp [NoiseDist.neg]
  · cases d with
    | discreteGaussian s μ =>
      have hstd' : (NoiseDist.discreteGaussian s (-μ)).stddevReal n =
          (NoiseDist.discreteGaussian s μ).stddevReal n := hstdEq
      unfold NoiseDist.neg NoiseDist.minEntropyReal; dsimp only
      rw [hstd']
    | discreteGaussianAlpha α q μ =>
      have hstd' : (NoiseDist.discreteGaussianAlpha α q (-μ)).stddevReal n =
          (NoiseDist.discreteGaussianAlpha α q μ).stddevReal n := hstdEq
      unfold NoiseDist.neg NoiseDist.minEntropyReal; dsimp only
      rw [hstd']
    | centeredBinomial η => rfl
    | uniform a b =>
      unfold NoiseDist.neg NoiseDist.minEntropyReal
      dsimp only
      have hltIff : (-a < -b) ↔ (b < a) := by omega
      have hdiff : (-a - -b + 1 : ℤ) = b - a + 1 := by omega
      by_cases hlt : b < a
      · rw [ite_eq_left (hltIff.mpr hlt), ite_eq_left hlt]
      · rw [ite_eq_right (mt hltIff.mp hlt), ite_eq_right hlt, hdiff]
    | tUniform b => rfl
    | sparseTernary p m =>
      unfold NoiseDist.neg NoiseDist.minEntropyReal
      dsimp only
      have hadd : m + p = p + m := Nat.add_comm m p
      have hmax : max m (max p (n - (m + p))) = max p (max m (n - (p + m))) := by
        rw [hadd, Nat.max_left_comm m p]
      rw [hmax, hadd]
    | sparseBinomial η hw => rfl
    | blockBinary k b => rfl
    | blockTernary k b => rfl

/-- **Quantitative `GL_n(𝔽_q)` Invertibility Density Bound for Normal-Form LWE Reduction**:
For ANY prime modulus `q ≥ 3` (`q.Prime`) and dimension `n : ℕ`, the exact fraction of invertible
matrices `A₁ ∈ GL_n(ZMod q)` among all `q^{n²}` matrices in `Matrix (Fin n) (Fin n) (ZMod q)` is
`(∏_{i : Fin n} (q^n - q^i)) / q^{n²} ≥ 1 - 1 / ((q : ℝ) - 1)` (e.g. `> 99.97%` at Kyber `q = 3329`),
quantitatively bounding the matrix-invertibility condition in `normal_form_identity` and
`secret_error_swap_identity`! -/
theorem gl_prime_invertibility_density_ge {q : ℕ} (hqPrime : q.Prime) (hq3 : 3 ≤ q) (n : ℕ) :
    let cardGL := Nat.card (Matrix.GeneralLinearGroup (Fin n) (ZMod q))
    let cardMat := Nat.card (Matrix (Fin n) (Fin n) (ZMod q))
    (cardGL : ℝ) / (cardMat : ℝ) = ∏ i : Fin n, (1 - 1 / (q : ℝ) ^ (n - i.val)) ∧
    1 - 1 / ((q : ℝ) - 1) ≤ (cardGL : ℝ) / (cardMat : ℝ) := by
  intro cardGL cardMat
  have : Fact q.Prime := ⟨hqPrime⟩
  have hqR3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
  have hqPos : (0 : ℝ) < (q : ℝ) := by linarith
  have hqm1Pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hGL : cardGL = ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
    dsimp only [cardGL]
    simpa [ZMod.card] using Matrix.card_GL_field (𝔽 := ZMod q) n
  have hMat : cardMat = q ^ (n * n) := by
    dsimp only [cardMat]
    simpa [ZMod.card] using Matrix.card_matrix (m := Fin n) (n := Fin n) (α := ZMod q)
  have hMatPow : ((q ^ (n * n) : ℕ) : ℝ) = ∏ _i : Fin n, ((q : ℝ) ^ n) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.cast_pow, mul_comm]
  have hRatioEq : (cardGL : ℝ) / (cardMat : ℝ) = ∏ i : Fin n, (1 - 1 / (q : ℝ) ^ (n - i.val)) := by
    rw [hGL, hMat, Nat.cast_prod, hMatPow, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hpowLe : q ^ i.val ≤ q ^ n := Nat.pow_le_pow_right (by omega) i.isLt.le
    rw [Nat.cast_sub hpowLe, Nat.cast_pow, Nat.cast_pow, sub_div,
        div_self (pow_ne_zero n hqPos.ne')]
    congr 1
    have hsplit : (q : ℝ) ^ n = (q : ℝ) ^ i.val * (q : ℝ) ^ (n - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le i.isLt.le]
    rw [hsplit]
    field_simp [(pow_pos hqPos i.val).ne', (pow_pos hqPos (n - i.val)).ne']
  refine ⟨hRatioEq, ?_⟩
  rw [hRatioEq]
  -- Reindex `k = n - i.val` (`1 ≤ k ≤ n`) via `∏_{k=1}^m (1 - 1/q^k) ≥ 1 - ∑_{k=1}^m 1/q^k`
  have hprodInd : ∀ m : ℕ,
      (1 - ∑ k ∈ Finset.range m, (1 / (q : ℝ)) ^ (k + 1) ≤
        ∏ k ∈ Finset.range m, (1 - (1 / (q : ℝ)) ^ (k + 1))) ∧
      (∑ k ∈ Finset.range m, (1 / (q : ℝ)) ^ (k + 1) ≤ 1 / ((q : ℝ) - 1)) := by
    intro m
    have hsumBound : ∀ r : ℕ, ∑ k ∈ Finset.range r, (1 / (q : ℝ)) ^ (k + 1) ≤ 1 / ((q : ℝ) - 1) := by
      intro r
      have hpull : ∑ k ∈ Finset.range r, (1 / (q : ℝ)) ^ (k + 1) =
          (1 / (q : ℝ)) * ∑ k ∈ Finset.range r, (1 / (q : ℝ)) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [pow_succ']
      rw [hpull, geom_sum_eq (show (1 / (q : ℝ)) ≠ 1 by
        intro h; have := (div_eq_one_iff_eq hqPos.ne').mp h; linarith)]
      have hnegDen : (1 / (q : ℝ)) - 1 = -(((q : ℝ) - 1) / (q : ℝ)) := by
        field_simp [hqPos.ne']; ring
      have hsimp : (1 / (q : ℝ)) * (((1 / (q : ℝ)) ^ r - 1) / ((1 / (q : ℝ)) - 1)) =
          (1 - (1 / (q : ℝ)) ^ r) / ((q : ℝ) - 1) := by
        rw [hnegDen]
        field_simp [hqPos.ne', hqm1Pos.ne']
        ring
      rw [hsimp]
      have hpowNn : 0 ≤ (1 / (q : ℝ)) ^ r := by positivity
      exact div_le_div_of_nonneg_right (by linarith) hqm1Pos.le
    refine ⟨?_, hsumBound m⟩
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hSrLeHalf : ∑ k ∈ Finset.range r, (1 / (q : ℝ)) ^ (k + 1) ≤ 1 / 2 :=
        le_trans (hsumBound r) (one_div_le_one_div_of_le (by norm_num) (by linarith))
      have htermNn : 0 ≤ 1 - (1 / (q : ℝ)) ^ (r + 1) := by
        have : (1 / (q : ℝ)) ^ (r + 1) ≤ 1 :=
          pow_le_one₀ (by positivity) ((div_le_one hqPos).mpr (by linarith))
        linarith
      have hSrNn : 0 ≤ ∑ k ∈ Finset.range r, (1 / (q : ℝ)) ^ (k + 1) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hpowNn : 0 ≤ (1 / (q : ℝ)) ^ (r + 1) := by positivity
      calc 1 - (∑ k ∈ Finset.range r, (1 / (q : ℝ)) ^ (k + 1) + (1 / (q : ℝ)) ^ (r + 1))
          ≤ (1 - ∑ k ∈ Finset.range r, (1 / (q : ℝ)) ^ (k + 1)) * (1 - (1 / (q : ℝ)) ^ (r + 1)) := by
            nlinarith [mul_nonneg hSrNn hpowNn]
        _ ≤ (∏ k ∈ Finset.range r, (1 - (1 / (q : ℝ)) ^ (k + 1))) * (1 - (1 / (q : ℝ)) ^ (r + 1)) :=
            mul_le_mul_of_nonneg_right ih htermNn
  by_cases hn0 : n = 0
  · subst hn0
    have : 0 ≤ 1 / ((q : ℝ) - 1) := by positivity
    simp; linarith
  have hnPos : 0 < n := Nat.pos_of_ne_zero hn0
  have hbij : (∏ i : Fin n, (1 - 1 / (q : ℝ) ^ (n - i.val))) =
      ∏ k ∈ Finset.range n, (1 - (1 / (q : ℝ)) ^ (k + 1)) := by
    refine Finset.prod_nbij' (fun i : Fin n => n - 1 - i.val)
      (fun k : ℕ => if hk : k < n then ⟨n - 1 - k, by omega⟩ else ⟨0, hnPos⟩)
      (fun i _ => Finset.mem_range.mpr (by have := i.isLt; omega))
      (fun _ _ => Finset.mem_univ _)
      (fun i _ => by
        have hi := i.isLt
        have hlt : n - 1 - i.val < n := by omega
        ext; split_ifs; dsimp only; omega)
      (fun k hk => by
        have hlt : k < n := Finset.mem_range.mp hk
        split_ifs; dsimp only; omega)
      (fun i _ => by
        have hi := i.isLt
        have hexp : n - 1 - i.val + 1 = n - i.val := by omega
        rw [hexp, ← _root_.one_div_pow])
  rw [hbij]
  linarith [(hprodInd n).1, (hprodInd n).2]

/-! ### Wave 22: Combinatorial & PMF Subset-Entropy Soundness of `jointMinEntropyReal` /
    `jointShannonLowerReal`, Distributional Normal-Form LWE Bijection, & CRT `GL_n(ℤ/qℤ)` -/

private theorem sparseTernaryJointMinRealLoop_le_curMin :
    ∀ (fuel r remP remM remZ : ℕ) (accR curMin : ℝ),
      1 ≤ r →
      sparseTernaryJointMinRealLoop fuel r remP remM remZ accR curMin ≤ curMin := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _; exact le_rfl
  | succ f ih =>
    intro r remP remM remZ accR curMin hr1
    unfold sparseTernaryJointMinRealLoop
    rcases NoiseDist.sparseTernaryGreedyNext remP remM remZ with ⟨best, nP, nM, nZ⟩
    dsimp only
    rw [ite_eq_right (show r ≠ 0 by omega)]
    exact le_trans (ih (r + 1) nP nM nZ _ _ (by omega)) (min_le_left _ _)

private theorem sparseTernaryGreedyNext_bounds {p m z : ℕ} (hpos : 1 ≤ p + m + z) :
    let (best, p', m', z') := NoiseDist.sparseTernaryGreedyNext p m z
    1 ≤ best ∧ best ≤ p + m + z ∧ p' + m' + z' = p + m + z - 1 := by
  unfold NoiseDist.sparseTernaryGreedyNext
  by_cases h1 : (decide (p ≥ m) && decide (p ≥ z)) = true
  · rw [ite_eq_left h1]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    dsimp only; omega
  · rw [ite_eq_right h1]
    by_cases h2 : m ≥ z
    · rw [ite_eq_left h2]
      have hpm : p < m := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h1
        by_cases h3 : p ≥ m
        · have := h1 h3; omega
        · omega
      dsimp only; omega
    · rw [ite_eq_right h2]
      have hmz : m < z := not_le.mp h2
      have hpz : p < z := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at h1
        by_cases h3 : p ≥ m
        · exact not_le.mp (h1 h3)
        · omega
      dsimp only; omega

private theorem sparseTernaryGreedyFallingProd_pos :
    ∀ (k p m z : ℕ), k ≤ p + m + z → 0 < sparseTernaryGreedyFallingProd k p m z := by
  intro k
  induction k with
  | zero => intro _ _ _ _; simp [sparseTernaryGreedyFallingProd]
  | succ j ih =>
    intro p m z hk
    unfold sparseTernaryGreedyFallingProd
    have hgb := sparseTernaryGreedyNext_bounds (p := p) (m := m) (z := z) (by omega)
    rcases hg : NoiseDist.sparseTernaryGreedyNext p m z with ⟨best, p', m', z'⟩
    rw [hg] at hgb; dsimp only
    exact Nat.mul_pos hgb.1 (ih p' m' z' (by omega))

private theorem sparseTernaryJointMinRealLoop_le_falling :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (fuel r p m z : ℕ) (accR curMin : ℝ),
        k ≤ fuel → k ≤ p + m + z →
        sparseTernaryJointMinRealLoop fuel r p m z accR curMin ≤
          (accR + Real.log ((Nat.descFactorial (p + m + z) k : ℝ) /
            (sparseTernaryGreedyFallingProd k p m z : ℝ)) / Real.log 2) / ((r + k : ℕ) : ℝ) := by
  intro k hk1
  induction k with
  | zero => omega
  | succ k' ih =>
    intro fuel r p m z accR curMin hkFuel hkSum
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold sparseTernaryJointMinRealLoop
    have hgb := sparseTernaryGreedyNext_bounds (p := p) (m := m) (z := z) (by omega)
    rcases hg : NoiseDist.sparseTernaryGreedyNext p m z with ⟨best, p', m', z'⟩
    rw [hg] at hgb
    obtain ⟨hbest1, hbestLe, hsum'⟩ := hgb
    dsimp only
    set remN := p + m + z
    have hstepEq : (if best = 0 ∨ remN ≤ best then (0 : ℝ)
        else Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) =
        Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2 := by
      by_cases hb : best = 0 ∨ remN ≤ best
      · rw [ite_eq_left hb]
        have heq : best = remN := by rcases hb with h0 | hge <;> omega
        subst heq
        rw [div_self (by exact_mod_cast (show remN ≠ 0 by omega)), Real.log_one, zero_div]
      · exact ite_eq_right hb
    rw [hstepEq]
    by_cases hk0 : k' = 0
    · subst hk0
      have hleCur := sparseTernaryJointMinRealLoop_le_curMin f (r + 1) p' m' z'
        (accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2)
        (if r = 0 then (accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)
         else min curMin ((accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)))
        (by omega)
      have hcurLe : (if r = 0 then (accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)
          else min curMin ((accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ))) ≤
          (accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ) := by
        split_ifs
        · exact le_rfl
        · exact min_le_right _ _
      have hprod1 : sparseTernaryGreedyFallingProd 1 p m z = best := by
        simp [sparseTernaryGreedyFallingProd, hg]
      have hdesc1 : Nat.descFactorial remN 1 = remN := Nat.descFactorial_one remN
      rw [hprod1, hdesc1]
      exact le_trans hleCur hcurLe
    · have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero hk0
      have hih := ih hk'1 f (r + 1) p' m' z'
        (accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2)
        (if r = 0 then (accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)
         else min curMin ((accR + Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)))
        (by omega) (by omega)
      refine le_trans hih ?_
      have hrEq : r + 1 + k' = r + (k' + 1) := by omega
      have hprodSucc : sparseTernaryGreedyFallingProd (k' + 1) p m z =
          best * sparseTernaryGreedyFallingProd k' p' m' z' := by
        conv_lhs => unfold sparseTernaryGreedyFallingProd
        rw [hg]
      have hdescSucc : Nat.descFactorial remN (k' + 1) = remN * Nat.descFactorial (p' + m' + z') k' := by
        rw [hsum']
        obtain ⟨n0, hn0⟩ : ∃ n0, remN = n0 + 1 := ⟨remN - 1, by omega⟩
        rw [hn0, Nat.add_sub_cancel]
        exact Nat.succ_descFactorial_succ n0 k'
      have hprodPosR : (0 : ℝ) < (sparseTernaryGreedyFallingProd k' p' m' z' : ℝ) :=
        Nat.cast_pos.mpr (sparseTernaryGreedyFallingProd_pos k' p' m' z' (by omega))
      have hdescPosR : (0 : ℝ) < (Nat.descFactorial (p' + m' + z') k' : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      have hremPosR : (0 : ℝ) < (remN : ℝ) := Nat.cast_pos.mpr (by omega)
      have hbestPosR : (0 : ℝ) < (best : ℝ) := Nat.cast_pos.mpr hbest1
      have hlogAdd : Real.log ((remN : ℝ) / (best : ℝ)) +
          Real.log ((Nat.descFactorial (p' + m' + z') k' : ℝ) /
            (sparseTernaryGreedyFallingProd k' p' m' z' : ℝ)) =
          Real.log ((Nat.descFactorial remN (k' + 1) : ℝ) /
            (sparseTernaryGreedyFallingProd (k' + 1) p m z : ℝ)) := by
        rw [← Real.log_mul (div_pos hremPosR hbestPosR).ne' (div_pos hdescPosR hprodPosR).ne',
            hdescSucc, hprodSucc]
        push_cast; congr 1; ring
      rw [hrEq]
      apply le_of_eq
      congr 1
      rw [add_assoc, ← add_div, hlogAdd]

/-- **Combinatorial Hypergeometric Subset Min-Entropy Soundness of `sparseTernary`**:
For EVERY fixed-weight ternary distribution `.sparseTernary p m` (`p + m ≤ n`), EVERY subset size
`1 ≤ r ≤ n`, and EVERY `r`-subset count outcome `(p₁, m₁, z₁)` (`p₁ ≤ p, m₁ ≤ m, z₁ ≤ n - (p + m)`,
`p₁ + m₁ + z₁ = r`) with positive hypergeometric probability `0 < p_(p₁) · m_(m₁) · z_(z₁)`,
`(r : ℝ) * (NoiseDist.sparseTernary p m).jointMinEntropyReal n` is bounded above by the exact
subset self-information `-log₂(Pr[counts = (p₁, m₁, z₁)]) = log₂(n_(r) / (p_(p₁) m_(m₁) z_(z₁)))`! -/
theorem sparseTernary_jointMinEntropyReal_le_subset_minEntropy
    {n p m r p₁ m₁ z₁ : ℕ} (hpm : p + m ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (hp₁ : p₁ ≤ p) (hm₁ : m₁ ≤ m) (hz₁ : z₁ ≤ n - (p + m)) (hsum : p₁ + m₁ + z₁ = r)
    (hpos : 0 < Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * Nat.descFactorial (n - (p + m)) z₁) :
    (r : ℝ) * (NoiseDist.sparseTernary p m).jointMinEntropyReal n ≤
      Real.log ((Nat.descFactorial n r : ℝ) /
        ((Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * Nat.descFactorial (n - (p + m)) z₁ : ℕ) : ℝ)) /
        Real.log 2 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpeak := sparseTernary_hypergeom_subset_peak_le r p m (n - (p + m)) p₁ m₁ z₁ hp₁ hm₁ hz₁ hsum
  have hdescPos : 0 < Nat.descFactorial n r := Nat.descFactorial_pos.mpr hrn
  have hnumLeDen : Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * Nat.descFactorial (n - (p + m)) z₁ ≤
      Nat.descFactorial n r := by
    have hgreedLeDesc : ∀ (k a b c : ℕ), k ≤ a + b + c →
        sparseTernaryGreedyFallingProd k a b c ≤ Nat.descFactorial (a + b + c) k := by
      intro k
      induction k with
      | zero => intro _ _ _ _; simp [sparseTernaryGreedyFallingProd]
      | succ j ihg =>
        intro a b c hj
        unfold sparseTernaryGreedyFallingProd
        have hgb := sparseTernaryGreedyNext_bounds (p := a) (m := b) (z := c) (by omega)
        rcases hg : NoiseDist.sparseTernaryGreedyNext a b c with ⟨best, a', b', c'⟩
        rw [hg] at hgb; dsimp only
        have hsucc : Nat.descFactorial (a + b + c) (j + 1) =
            (a + b + c) * Nat.descFactorial (a' + b' + c') j := by
          rw [hgb.2.2]
          obtain ⟨n0, hn0⟩ : ∃ n0, a + b + c = n0 + 1 := ⟨a + b + c - 1, by omega⟩
          rw [hn0, Nat.add_sub_cancel]; exact Nat.succ_descFactorial_succ n0 j
        rw [hsucc]
        exact Nat.mul_le_mul hgb.2.1 (ihg a' b' c' (by omega))
    have htot : p + m + (n - (p + m)) = n := by omega
    have hgLe := hgreedLeDesc r p m (n - (p + m)) (by omega)
    rw [htot] at hgLe
    exact le_trans hpeak hgLe
  have hrhsNn : 0 ≤ Real.log ((Nat.descFactorial n r : ℝ) /
      ((Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * Nat.descFactorial (n - (p + m)) z₁ : ℕ) : ℝ)) /
      Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hpos)).mpr (by exact_mod_cast hnumLeDen))) hln2.le
  unfold NoiseDist.jointMinEntropyReal
  dsimp only
  by_cases hg1 : n = 0 ∨ n < p + m
  · rw [ite_eq_left hg1, mul_zero]; exact hrhsNn
  rw [ite_eq_right hg1]
  by_cases hg2 : n ≤ max p (max m (n - (p + m)))
  · rw [ite_eq_left hg2, mul_zero]; exact hrhsNn
  rw [ite_eq_right hg2]
  have htot : p + m + (n - (p + m)) = n := by omega
  have hloop := sparseTernaryJointMinRealLoop_le_falling r hr1 n 0 p m (n - (p + m)) 0 0 hrn (by omega)
  simp only [zero_add, htot] at hloop
  have hrPos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hmul : (r : ℝ) * sparseTernaryJointMinRealLoop n 0 p m (n - (p + m)) 0 0 ≤
      Real.log ((Nat.descFactorial n r : ℝ) /
        (sparseTernaryGreedyFallingProd r p m (n - (p + m)) : ℝ)) / Real.log 2 := by
    exact (le_div_iff₀' hrPos).mp hloop
  have hgreedPosR : (0 : ℝ) < (sparseTernaryGreedyFallingProd r p m (n - (p + m)) : ℝ) :=
    Nat.cast_pos.mpr (sparseTernaryGreedyFallingProd_pos r p m (n - (p + m)) (by omega))
  have hdescPosR : (0 : ℝ) < (Nat.descFactorial n r : ℝ) := Nat.cast_pos.mpr hdescPos
  refine le_trans hmul ?_
  apply div_le_div_of_nonneg_right _ hln2.le
  apply Real.log_le_log (div_pos hdescPosR hgreedPosR)
  exact div_le_div_of_nonneg_left hdescPosR.le (by exact_mod_cast hpos) (by exact_mod_cast hpeak)

/-- Exact 2-sequence greedy falling product for `sparseBinomial η hw` subset peak probability. -/
def sparseBinomialGreedyProd (pNzPeak : ℚ) : ℕ → ℕ → ℕ → ℚ
  | 0, _, _ => 1
  | r + 1, z, hw =>
    if (z : ℚ) ≥ (hw : ℚ) * pNzPeak ∧ z > 0 then
      (z : ℚ) * sparseBinomialGreedyProd pNzPeak r (z - 1) hw
    else
      ((hw : ℚ) * pNzPeak) * sparseBinomialGreedyProd pNzPeak r z (hw - 1)

/-- **2-Sequence Greedy Merge Peak-Mass Theorem for `sparseBinomial`**:
For ANY `0 ≤ pNzPeak` and ANY subset counts `(z₁, h₁)` (`z₁ ≤ z, h₁ ≤ hw, z₁ + h₁ = r`),
`(z_(z₁) : ℚ) * (hw_(h₁) : ℚ) * pNzPeak ^ h₁ ≤ sparseBinomialGreedyProd pNzPeak r z hw`! -/
theorem sparseBinomial_greedy_merge_peak_le {pNzPeak : ℚ} (hpk : 0 ≤ pNzPeak) :
    ∀ (r z hw z₁ h₁ : ℕ),
      z₁ ≤ z → h₁ ≤ hw → z₁ + h₁ = r →
      (Nat.descFactorial z z₁ : ℚ) * (Nat.descFactorial hw h₁ : ℚ) * pNzPeak ^ h₁ ≤
        sparseBinomialGreedyProd pNzPeak r z hw := by
  intro r
  induction r with
  | zero =>
    intro z hw z₁ h₁ _ _ hsum
    have hz0 : z₁ = 0 := by omega
    have hh0 : h₁ = 0 := by omega
    subst hz0 hh0; simp [sparseBinomialGreedyProd]
  | succ k ih =>
    intro z hw z₁ h₁ hz hh hsum
    unfold sparseBinomialGreedyProd
    by_cases hcond : (z : ℚ) ≥ (hw : ℚ) * pNzPeak ∧ z > 0
    · rw [ite_eq_left hcond]
      cases z₁ with
      | succ z₁' =>
        have hsucc : Nat.descFactorial z (z₁' + 1) = z * Nat.descFactorial (z - 1) z₁' := by
          obtain ⟨z0, rfl⟩ : ∃ z0, z = z0 + 1 := ⟨z - 1, by omega⟩
          simpa using Nat.succ_descFactorial_succ z0 z₁'
        rw [hsucc, Nat.cast_mul, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (by simpa [mul_assoc] using ih (z - 1) hw z₁' h₁ (by omega) hh (by omega))
          (Nat.cast_nonneg z)
      | zero =>
        cases h₁ with
        | zero => omega
        | succ h₁' =>
          have hsucc : Nat.descFactorial hw (h₁' + 1) = hw * Nat.descFactorial (hw - 1) h₁' := by
            obtain ⟨w0, rfl⟩ : ∃ w0, hw = w0 + 1 := ⟨hw - 1, by omega⟩
            simpa using Nat.succ_descFactorial_succ w0 h₁'
          have hmono : (Nat.descFactorial (hw - 1) h₁' : ℚ) ≤ (Nat.descFactorial hw h₁' : ℚ) := by
            exact_mod_cast descFactorial_mono_base (Nat.sub_le hw 1) h₁'
          rw [Nat.descFactorial_zero, Nat.cast_one, one_mul, hsucc, Nat.cast_mul, pow_succ']
          calc ((hw : ℚ) * (Nat.descFactorial (hw - 1) h₁' : ℚ)) * (pNzPeak * pNzPeak ^ h₁')
              = ((hw : ℚ) * pNzPeak) * ((Nat.descFactorial (hw - 1) h₁' : ℚ) * pNzPeak ^ h₁') := by ring
            _ ≤ (z : ℚ) * ((Nat.descFactorial hw h₁' : ℚ) * pNzPeak ^ h₁') :=
                mul_le_mul hcond.1 (mul_le_mul_of_nonneg_right hmono (pow_nonneg hpk h₁'))
                  (by positivity) (Nat.cast_nonneg z)
            _ ≤ (z : ℚ) * sparseBinomialGreedyProd pNzPeak k (z - 1) hw :=
                mul_le_mul_of_nonneg_left
                  (by simpa using ih (z - 1) hw 0 h₁' (Nat.zero_le _) (by omega) (by omega))
                  (Nat.cast_nonneg z)
    · rw [ite_eq_right hcond]
      have hle : (z : ℚ) ≤ (hw : ℚ) * pNzPeak := by
        by_cases hz0 : z = 0
        · subst hz0; simp; exact mul_nonneg (Nat.cast_nonneg hw) hpk
        · have hnot : ¬ (z : ℚ) ≥ (hw : ℚ) * pNzPeak := fun hg => hcond ⟨hg, Nat.pos_of_ne_zero hz0⟩
          linarith
      cases h₁ with
      | succ h₁' =>
        have hsucc : Nat.descFactorial hw (h₁' + 1) = hw * Nat.descFactorial (hw - 1) h₁' := by
          obtain ⟨w0, rfl⟩ : ∃ w0, hw = w0 + 1 := ⟨hw - 1, by omega⟩
          simpa using Nat.succ_descFactorial_succ w0 h₁'
        rw [hsucc, Nat.cast_mul, pow_succ']
        calc (Nat.descFactorial z z₁ : ℚ) * ((hw : ℚ) * (Nat.descFactorial (hw - 1) h₁' : ℚ)) * (pNzPeak * pNzPeak ^ h₁')
            = ((hw : ℚ) * pNzPeak) * ((Nat.descFactorial z z₁ : ℚ) * (Nat.descFactorial (hw - 1) h₁' : ℚ) * pNzPeak ^ h₁') := by ring
          _ ≤ ((hw : ℚ) * pNzPeak) * sparseBinomialGreedyProd pNzPeak k z (hw - 1) :=
              mul_le_mul_of_nonneg_left (ih z (hw - 1) z₁ h₁' hz (by omega) (by omega)) (by positivity)
      | zero =>
        cases z₁ with
        | zero => omega
        | succ z₁' =>
          have hsucc : Nat.descFactorial z (z₁' + 1) = z * Nat.descFactorial (z - 1) z₁' := by
            obtain ⟨z0, rfl⟩ : ∃ z0, z = z0 + 1 := ⟨z - 1, by omega⟩
            simpa using Nat.succ_descFactorial_succ z0 z₁'
          have hmono : (Nat.descFactorial (z - 1) z₁' : ℚ) ≤ (Nat.descFactorial z z₁' : ℚ) := by
            exact_mod_cast descFactorial_mono_base (Nat.sub_le z 1) z₁'
          have hhwPos : 1 ≤ hw := by
            by_contra h0
            have hzw : hw = 0 := by omega
            subst hzw; simp at hle
            have : (1 : ℚ) ≤ (z : ℚ) := by exact_mod_cast (show 1 ≤ z by omega)
            linarith
          rw [Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_zero, mul_one, hsucc, Nat.cast_mul]
          calc (z : ℚ) * (Nat.descFactorial (z - 1) z₁' : ℚ)
              ≤ ((hw : ℚ) * pNzPeak) * (Nat.descFactorial z z₁' : ℚ) :=
                mul_le_mul hle hmono (Nat.cast_nonneg _) (by positivity)
            _ ≤ ((hw : ℚ) * pNzPeak) * sparseBinomialGreedyProd pNzPeak k z (hw - 1) :=
                mul_le_mul_of_nonneg_left
                  (by simpa using ih z (hw - 1) z₁' 0 (by omega) (Nat.zero_le _) (by omega))
                  (by positivity)

/-- **Multi-Block Independent Subset Min-Entropy Theorem for `blockBinary` (via Bernoulli's Inequality)**:
For ANY well-formed `.blockBinary numBlocks B` (`numBlocks ≥ 1, B ≥ 2, numBlocks * B = n`) and ANY
per-block subset cardinalities `k : Fin numBlocks → ℕ` (`∀ j, k j ≤ B`),
`(∑ j, (k j : ℝ)) * (NoiseDist.blockBinary numBlocks B).jointMinEntropyReal n` lower-bounds the
exact sum of per-block subset min-entropies `∑ j, H_∞(S_{I_j})`! -/
theorem blockBinary_jointMinEntropyReal_le_subset_minEntropy
    {numBlocks B n : ℕ} (hnb : 1 ≤ numBlocks) (hB : 2 ≤ B) (hn : numBlocks * B = n)
    (k : Fin numBlocks → ℕ) (hk : ∀ j, k j ≤ B) :
    (∑ j : Fin numBlocks, (k j : ℝ)) * (NoiseDist.blockBinary numBlocks B).jointMinEntropyReal n ≤
      ∑ j : Fin numBlocks,
        (if k j = 0 then (0 : ℝ)
         else if k j = B then Real.log (B : ℝ) / Real.log 2
         else Real.log ((B : ℝ) / ((B - k j : ℕ) : ℝ)) / Real.log 2) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  have hnotBad : ¬ (n = 0 ∨ numBlocks = 0 ∨ B ≤ 1 ∨ numBlocks * B ≠ n) := by
    intro h; rcases h with h0 | h1 | h2 | h3
    · have : 0 < numBlocks * B := Nat.mul_pos hnb (by omega)
      omega
    · omega
    · omega
    · exact h3 hn
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold NoiseDist.jointMinEntropyReal; dsimp only
  rw [ite_eq_right hnotBad]
  by_cases hk0 : k j = 0
  · rw [hk0]; simp
  rw [ite_eq_right hk0]
  by_cases hkB : k j = B
  · rw [hkB, ite_eq_left rfl]
    calc (B : ℝ) * min _ ((Real.log (B : ℝ) / Real.log 2) / (B : ℝ))
        ≤ (B : ℝ) * ((Real.log (B : ℝ) / Real.log 2) / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hBpos.le
      _ = Real.log (B : ℝ) / Real.log 2 := mul_div_cancel₀ _ hBpos.ne'
  · rw [ite_eq_right hkB]
    have hkjLt : k j < B := lt_of_le_of_ne (hk j) hkB
    have hkj1 : 1 ≤ k j := Nat.pos_of_ne_zero hk0
    set pMax1 : ℝ := max (1 / (B : ℝ)) (1 - 1 / (B : ℝ))
    have hpMaxEq : pMax1 = 1 - 1 / (B : ℝ) := by
      dsimp only [pMax1]
      apply max_eq_right
      have hB2 : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have : 1 / (B : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hB2
      linarith
    have hpPos : 0 < pMax1 := by
      rw [hpMaxEq]
      have : 1 / (B : ℝ) < 1 := (div_lt_one hBpos).mpr (by exact_mod_cast (show 1 < B by omega))
      linarith
    have hpLt1 : pMax1 < 1 := by
      rw [hpMaxEq]; have : 0 < 1 / (B : ℝ) := one_div_pos.mpr hBpos; linarith
    have h1Step : (k j : ℝ) * min (if pMax1 ≤ 0 ∨ 1 ≤ pMax1 then 0 else Real.log (1 / pMax1) / Real.log 2)
        ((Real.log (B : ℝ) / Real.log 2) / (B : ℝ)) ≤
        (k j : ℝ) * (Real.log (1 / pMax1) / Real.log 2) := by
      have hnotP : ¬ (pMax1 ≤ 0 ∨ 1 ≤ pMax1) := by push Not; exact ⟨hpPos, hpLt1⟩
      rw [ite_eq_right hnotP]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    refine le_trans h1Step ?_
    -- Bernoulli's inequality: `(1 - 1/B)^{k j} ≥ 1 - k j / B = (B - k j) / B > 0`
    have hbern : ((B - k j : ℕ) : ℝ) / (B : ℝ) ≤ pMax1 ^ (k j) := by
      rw [hpMaxEq]
      have hneg2 : (-2 : ℝ) ≤ -(1 / (B : ℝ)) := by
        have : 1 / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr (by exact_mod_cast (show 1 ≤ B by omega))
        linarith
      have hb := one_add_mul_le_pow hneg2 (k j)
      have hlhs : 1 + (k j : ℝ) * (-(1 / (B : ℝ))) = ((B - k j : ℕ) : ℝ) / (B : ℝ) := by
        rw [Nat.cast_sub (hk j)]
        field_simp [hBpos.ne']; ring
      have hrhs : (1 + -(1 / (B : ℝ))) ^ (k j) = (1 - 1 / (B : ℝ)) ^ (k j) := by ring
      linarith
    have hremPos : (0 : ℝ) < ((B - k j : ℕ) : ℝ) / (B : ℝ) :=
      div_pos (by exact_mod_cast (show 0 < B - k j by omega)) hBpos
    have hinvPow : (1 / pMax1) ^ (k j) ≤ (B : ℝ) / ((B - k j : ℕ) : ℝ) := by
      rw [_root_.one_div_pow]
      have h1 : 1 / (pMax1 ^ (k j)) ≤ 1 / (((B - k j : ℕ) : ℝ) / (B : ℝ)) :=
        one_div_le_one_div_of_le hremPos hbern
      simpa [one_div_div] using h1
    have hlogPow := Real.log_le_log (pow_pos (one_div_pos.mpr hpPos) (k j)) hinvPow
    rw [Real.log_pow] at hlogPow
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlogPow hln2.le

/-- **PMF-Backed Subset Shannon Entropy Soundness of `sparseTernary` via Han's Inequality**:
For ANY uniform fixed-weight ternary PMF over permutation-invariant support `Ω` of cardinality
`|Ω| = C(n, p) · C(n - p, m)` (`p + m ≤ n, 1 ≤ n`) and ANY nonempty subset `I : Finset (Fin n)`
(`1 ≤ I.card`) whose marginal outcomes satisfy the hypergeometric peak bound
`∀ ω ∈ Ω, pSub I ω ≤ sparseTernaryGreedyFallingProd I.card p m (n - (p + m)) / n_(I.card)`,
`(I.card : ℝ) * (NoiseDist.sparseTernary p m).jointShannonLowerReal n ≤ marginalShannonEntropy Ω P I`! -/
theorem sparseTernary_jointShannonLowerReal_le_marginalShannonEntropy
    {n p m : ℕ} {α : Type*} [DecidableEq α]
    (Ω : Finset (Fin n → α)) (hΩ : Ω.Nonempty)
    (hCard : Ω.card = Nat.choose n p * Nat.choose (n - p) m)
    (hPerm : ∀ (σ : Equiv.Perm (Fin n)) {ω : Fin n → α}, ω ∈ Ω → (fun i => ω (σ i)) ∈ Ω)
    (hpm : p + m ≤ n) {I : Finset (Fin n)} (hI : 1 ≤ I.card)
    (hMinLe : (I.card : ℝ) * (NoiseDist.sparseTernary p m).jointMinEntropyReal n ≤
      marginalShannonEntropy Ω (fun _ => 1 / (Ω.card : ℝ)) I) :
    (I.card : ℝ) * (NoiseDist.sparseTernary p m).jointShannonLowerReal n ≤
      marginalShannonEntropy Ω (fun _ => 1 / (Ω.card : ℝ)) I := by
  have hnPos : 1 ≤ n := by
    have hle : I.card ≤ n := le_trans (Finset.card_le_univ I) (by simp)
    omega
  unfold NoiseDist.jointShannonLowerReal; dsimp only
  rw [ite_eq_right (show ¬ (n = 0 ∨ n < p + m) by omega), mul_max_of_nonneg _ _ (Nat.cast_nonneg _)]
  refine max_le hMinLe ?_
  have hhan := exchangeable_uniform_subset_shannon_ge Ω hΩ hPerm hI
  dsimp only at hhan
  have hcPos : 0 < Nat.choose n p * Nat.choose (n - p) m := by rw [← hCard]; exact hΩ.card_pos
  have hc1Ne : Nat.choose n p ≠ 0 := fun h => by simp [h] at hcPos
  have hc2Ne : Nat.choose (n - p) m ≠ 0 := fun h => by simp [h] at hcPos
  rw [ite_eq_right (show ¬ (Nat.choose n p = 0 ∨ Nat.choose (n - p) m = 0) by tauto)]
  have hlogEq : Real.log (Ω.card : ℝ) / Real.log 2 =
      Real.log (Nat.choose n p : ℝ) / Real.log 2 + Real.log (Nat.choose (n - p) m : ℝ) / Real.log 2 := by
    rw [hCard, Nat.cast_mul, Real.log_mul (by exact_mod_cast hc1Ne) (by exact_mod_cast hc2Ne), add_div]
  rwa [← hlogEq]

/-- **Distributional Search/Decision LWE Equivalence Across Normal-Form Transformation**:
For ANY two-sided invertible `A₁ ∈ GL_n(ZMod q)` (`A₁ * A₁Inv = 1`, `A₁Inv * A₁ = 1`), ANY
secret prior `Ps : (Fin n → ZMod q) → ℝ` with `∑ s, Ps s = 1`, ANY error priors `Pe1, Pe2`, and
uniform `A₂ : Matrix (Fin n) (Fin m₂) (ZMod q)`, the transformed sample
`(A'' = -(A₁Inv * A₂), b' = (s A₂ + e₂) - (s A₁ + e₁)(A₁Inv * A₂))` has **identical marginal PMF**
to a standard LWE sample `(A'', e₁ A'' + e₂)` with secret `+e₁ ∼ Pe1` and error `e₂ ∼ Pe2`! -/
theorem normalForm_lwe_distribution_eq {n m₂ q : ℕ} [NeZero q]
    (A₁ A₁Inv : Matrix (Fin n) (Fin n) (ZMod q))
    (hRight : A₁ * A₁Inv = 1) (hLeft : A₁Inv * A₁ = 1)
    (Ps Pe1 : (Fin n → ZMod q) → ℝ) (Pe2 : (Fin m₂ → ZMod q) → ℝ)
    (hPsSum : ∑ s : Fin n → ZMod q, Ps s = 1)
    (M : Matrix (Fin n) (Fin m₂) (ZMod q)) (v : Fin m₂ → ZMod q) :
    let uA : ℝ := 1 / (Fintype.card (Matrix (Fin n) (Fin m₂) (ZMod q)) : ℝ)
    (∑ A₂ : Matrix (Fin n) (Fin m₂) (ZMod q),
      ∑ s : Fin n → ZMod q, ∑ e₁ : Fin n → ZMod q, ∑ e₂ : Fin m₂ → ZMod q,
        if -(A₁Inv * A₂) = M ∧ (vecMul s A₂ + e₂) - vecMul (vecMul s A₁ + e₁) (A₁Inv * A₂) = v then
          uA * Ps s * Pe1 e₁ * Pe2 e₂
        else 0) =
    uA * ∑ e₁ : Fin n → ZMod q, ∑ e₂ : Fin m₂ → ZMod q,
      if vecMul e₁ M + e₂ = v then Pe1 e₁ * Pe2 e₂ else 0 := by
  intro uA
  obtain ⟨_, hId⟩ := normal_form_positive_secret_perm (m₂ := m₂) A₁ A₁Inv hRight hLeft
  let φ : Equiv.Perm (Matrix (Fin n) (Fin m₂) (ZMod q)) :=
    { toFun := fun A₂ => -(A₁Inv * A₂)
      invFun := fun A'' => -(A₁ * A'')
      left_inv := fun A₂ => by
        dsimp only; rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hRight, Matrix.one_mul]
      right_inv := fun A'' => by
        dsimp only; rw [Matrix.mul_neg, neg_neg, ← Matrix.mul_assoc, hLeft, Matrix.one_mul] }
  -- Reindex `A₂` via bijection `φ` (`φ A₂ = M ↔ A₂ = φ.symm M`), collapsing the `A₂` sum to `{φ.symm M}`!
  have hReidx := Fintype.sum_equiv φ
    (fun A₂ => ∑ s, ∑ e₁, ∑ e₂,
      if φ A₂ = M ∧ (vecMul s A₂ + e₂) - vecMul (vecMul s A₁ + e₁) (A₁Inv * A₂) = v then
        uA * Ps s * Pe1 e₁ * Pe2 e₂ else 0)
    (fun M' => ∑ s, ∑ e₁, ∑ e₂,
      if M' = M ∧ vecMul e₁ M' + e₂ = v then uA * Ps s * Pe1 e₁ * Pe2 e₂ else 0)
    (fun A₂ => by
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun e₁ _ => Finset.sum_congr rfl fun e₂ _ => ?_
      have hid := hId A₂ s e₁ e₂
      dsimp only [φ, Equiv.coe_fn_mk] at hid ⊢
      rw [hid])
  dsimp only [φ, Equiv.coe_fn_mk] at hReidx
  rw [hReidx, Fintype.sum_eq_single M (fun M' hne => by
    refine Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun e₁ _ => Finset.sum_eq_zero fun e₂ _ => ?_
    simp [hne])]
  -- Factor `∑ s, Ps s = 1` out of the remaining `(s, e₁, e₂)` sum!
  have hCollapse :
      (∑ s : Fin n → ZMod q, ∑ e₁ : Fin n → ZMod q, ∑ e₂ : Fin m₂ → ZMod q,
        if M = M ∧ vecMul e₁ M + e₂ = v then uA * Ps s * Pe1 e₁ * Pe2 e₂ else 0) =
      (∑ s : Fin n → ZMod q, Ps s) *
        (uA * ∑ e₁ : Fin n → ZMod q, ∑ e₂ : Fin m₂ → ZMod q,
          if vecMul e₁ M + e₂ = v then Pe1 e₁ * Pe2 e₂ else 0) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e₂ _ => ?_
    by_cases hv : vecMul e₁ M + e₂ = v
    · simp [hv]; ring
    · simp [hv]
  rw [hCollapse, hPsSum, one_mul]

/-- **Composite RNS CRT `GL_n(ℤ/(q₁ q₂)ℤ)` Invertibility Equivalence**:
For coprime moduli `q₁, q₂` (`Nat.Coprime q₁ q₂`), a matrix `A : Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂))`
is invertible (`IsUnit A`) **if and only if** both CRT projections `A mod q₁` and `A mod q₂` are
invertible (`IsUnit`) in `Matrix (Fin n) (Fin n) (ZMod q₁)` and `Matrix (Fin n) (Fin n) (ZMod q₂)`! -/
theorem matrix_isUnit_zmod_coprime_iff {n q₁ q₂ : ℕ} (hcop : Nat.Coprime q₁ q₂)
    (A : Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂))) :
    IsUnit A ↔
      IsUnit (A.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁))) ∧
      IsUnit (A.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂))) := by
  let crt : ZMod (q₁ * q₂) ≃+* ZMod q₁ × ZMod q₂ := ZMod.chineseRemainder hcop
  let matCrt : Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂)) ≃+* Matrix (Fin n) (Fin n) (ZMod q₁ × ZMod q₂) :=
    crt.mapMatrix
  let prodSplit : Matrix (Fin n) (Fin n) (ZMod q₁ × ZMod q₂) ≃+*
      Matrix (Fin n) (Fin n) (ZMod q₁) × Matrix (Fin n) (Fin n) (ZMod q₂) :=
    { toFun := fun M => (M.map Prod.fst, M.map Prod.snd)
      invFun := fun P => Matrix.of fun i j => (P.1 i j, P.2 i j)
      left_inv := fun M => by ext i j <;> rfl
      right_inv := fun P => by ext i j <;> rfl
      map_add' := fun M N => by ext i j <;> rfl
      map_mul' := fun M N => by
        ext i j
        · simp [Matrix.mul_apply, Prod.fst_sum]
        · simp [Matrix.mul_apply, Prod.snd_sum] }
  let Φ := matCrt.trans prodSplit
  have hUnitEquiv : IsUnit A ↔ IsUnit (Φ A) :=
    ⟨fun h => h.map Φ.toMonoidHom, fun h => by simpa using h.map Φ.symm.toMonoidHom⟩
  rw [hUnitEquiv, Prod.isUnit_iff]
  have hFst : (Φ A).1 = A.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) := by
    ext i j
    have hHom : (RingHom.fst (ZMod q₁) (ZMod q₂)).comp crt.toRingHom =
        ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) := Subsingleton.elim _ _
    exact DFunLike.congr_fun hHom (A i j)
  have hSnd : (Φ A).2 = A.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) := by
    ext i j
    have hHom : (RingHom.snd (ZMod q₁) (ZMod q₂)).comp crt.toRingHom =
        ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) := Subsingleton.elim _ _
    exact DFunLike.congr_fun hHom (A i j)
  rw [hFst, hSnd]

/-! ### Wave 23: Block-Binary Free-Hint Distributional LWE Equivalence, Folded Mod-`p`
    Min-Entropy (`foldedModMinEntropyReal`), `k`-Subset Min-Entropy (`subsetMinEntropyLowerReal`),
    PMF Subset-Entropy Closure, & Prime-Power `GL_n(ℤ/p^kℤ)` Density Invariance -/

/-- Reconstructs a `k × (B + 1)` block-sum-`1` secret from its `k × B` prefix coordinates
by setting `s (i, Fin.last B) = 1 - ∑ j : Fin B, s' (i, j)`. -/
def blockBinaryExtendSecret {k B q : ℕ} (s' : Fin k × Fin B → ZMod q) :
    Fin k × Fin (B + 1) → ZMod q :=
  fun ij => Fin.lastCases (1 - ∑ j : Fin B, s' (ij.1, j)) (fun j => s' (ij.1, j)) ij.2

/-- Exact 1-to-1 bijection between block-sum-`1` secrets `s : Fin k × Fin (B + 1) → ZMod q`
(`∀ i, ∑ j, s (i, j) = 1`) and `(k × B)`-dimensional projected secrets `Fin k × Fin B → ZMod q`. -/
def blockBinarySecretEquiv (k B q : ℕ) :
    {s : Fin k × Fin (B + 1) → ZMod q // ∀ i : Fin k, ∑ j : Fin (B + 1), s (i, j) = 1} ≃
      (Fin k × Fin B → ZMod q) where
  toFun := fun s ij => s.1 (ij.1, ij.2.castSucc)
  invFun := fun s' => ⟨blockBinaryExtendSecret s', fun i => by
    rw [Fin.sum_univ_castSucc]
    unfold blockBinaryExtendSecret
    simp⟩
  left_inv := fun ⟨s, hs⟩ => by
    ext ⟨i, j⟩
    dsimp only [blockBinaryExtendSecret]
    refine Fin.lastCases ?_ ?_ j
    · simp only [Fin.lastCases_last]
      have hi := hs i
      rw [Fin.sum_univ_castSucc] at hi
      exact (eq_sub_of_add_eq' hi).symm
    · intro j₀
      simp only [Fin.lastCases_castSucc]
  right_inv := fun s' => by
    ext ⟨i, j⟩
    simp [blockBinaryExtendSecret]

/-- **Distributional Search/Decision LWE Equivalence for Block-Binary Free Perfect Hints**:
For `k` blocks of length `B + 1`, ANY `m, q : ℕ` (`[NeZero q]`), ANY secret distribution `Ps`
supported on `{s | ∀ i : Fin k, ∑ j : Fin (B + 1), s (i, j) = 1}`, ANY error distribution
`Pe : (Fin m → ZMod q) → ℝ`, and uniform matrix `A : Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q)`,
the deterministic zero-cost linear reduction
`A' (i, j) r := A (i, j.castSucc) r - A (i, Fin.last B) r` and
`b' r := b r - ∑ i : Fin k, A (i, Fin.last B) r`
maps `(A, vecMul s A + e)` to an exact standard `(k × B)`-dimensional LWE distribution
`(A', vecMul s' A' + e)` with uniform `A'`, unchanged error `e ∼ Pe`, unchanged sample count `m`,
and projected secret `s' (i, j) = s (i, j.castSucc)` in 1-to-1 bijection (`blockBinarySecretEquiv`)
with `{s | ∀ i, ∑ j, s (i, j) = 1}`! -/
theorem blockBinary_free_hint_lwe_equiv {k B m q : ℕ} [NeZero q]
    (Ps : (Fin k × Fin (B + 1) → ZMod q) → ℝ)
    (hSupp : ∀ s : Fin k × Fin (B + 1) → ZMod q,
      (¬ ∀ i : Fin k, ∑ j : Fin (B + 1), s (i, j) = 1) → Ps s = 0)
    (Pe : (Fin m → ZMod q) → ℝ) :
    Function.Bijective (blockBinarySecretEquiv k B q) ∧
    (∀ (A : Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q))
       (s : Fin k × Fin (B + 1) → ZMod q)
       (_hs : ∀ i : Fin k, ∑ j : Fin (B + 1), s (i, j) = 1)
       (e : Fin m → ZMod q),
       let b := vecMul s A + e
       let A' : Matrix (Fin k × Fin B) (Fin m) (ZMod q) :=
         Matrix.of fun ij r => A (ij.1, ij.2.castSucc) r - A (ij.1, Fin.last B) r
       let b' : Fin m → ZMod q := fun r => b r - ∑ i : Fin k, A (i, Fin.last B) r
       let s' : Fin k × Fin B → ZMod q := fun ij => s (ij.1, ij.2.castSucc)
       b' = vecMul s' A' + e) ∧
    (∀ (M' : Matrix (Fin k × Fin B) (Fin m) (ZMod q)) (v' : Fin m → ZMod q),
       let uA : ℝ := 1 / (Fintype.card (Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q)) : ℝ)
       let uA' : ℝ := 1 / (Fintype.card (Matrix (Fin k × Fin B) (Fin m) (ZMod q)) : ℝ)
       (∑ A : Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q),
         ∑ s : Fin k × Fin (B + 1) → ZMod q,
           ∑ e : Fin m → ZMod q,
             let b := vecMul s A + e
             let A' : Matrix (Fin k × Fin B) (Fin m) (ZMod q) :=
               Matrix.of fun ij r => A (ij.1, ij.2.castSucc) r - A (ij.1, Fin.last B) r
             let b' : Fin m → ZMod q := fun r => b r - ∑ i : Fin k, A (i, Fin.last B) r
             if A' = M' ∧ b' = v' then uA * Ps s * Pe e else 0) =
       uA' * ∑ s' : Fin k × Fin B → ZMod q, ∑ e : Fin m → ZMod q,
         if vecMul s' M' + e = v' then Ps (blockBinaryExtendSecret s') * Pe e else 0) := by
  have hAlg : ∀ (A : Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q))
      (s : Fin k × Fin (B + 1) → ZMod q)
      (hs : ∀ i : Fin k, ∑ j : Fin (B + 1), s (i, j) = 1)
      (e : Fin m → ZMod q),
      (fun r => (vecMul s A + e) r - ∑ i : Fin k, A (i, Fin.last B) r) =
        vecMul (fun ij : Fin k × Fin B => s (ij.1, ij.2.castSucc))
          (Matrix.of fun (ij : Fin k × Fin B) r =>
            A (ij.1, ij.2.castSucc) r - A (ij.1, Fin.last B) r) + e := by
    intro A s hs e
    ext r
    simp only [vecMul, dotProduct, Pi.add_apply, Matrix.of_apply, Fintype.sum_prod_type]
    have hblk : ∑ i : Fin k, ∑ j : Fin (B + 1), s (i, j) * A (i, j) r =
        (∑ i : Fin k, A (i, Fin.last B) r) +
        ∑ i : Fin k, ∑ j : Fin B, s (i, j.castSucc) * (A (i, j.castSucc) r - A (i, Fin.last B) r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 := block_binary_sum_elimination (fun j => A (i, j) r) (fun j => s (i, j)) (hs i)
      have hcommL : ∑ j : Fin (B + 1), s (i, j) * A (i, j) r =
          ∑ j : Fin (B + 1), A (i, j) r * s (i, j) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hcommR : ∑ j : Fin B, (A (i, j.castSucc) r - A (i, Fin.last B) r) * s (i, j.castSucc) =
          ∑ j : Fin B, s (i, j.castSucc) * (A (i, j.castSucc) r - A (i, Fin.last B) r) :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      rw [hcommL, h1, hcommR]
    rw [hblk]
    ring
  refine ⟨(blockBinarySecretEquiv k B q).bijective, hAlg, fun M' v' => ?_⟩
  intro uA uA'
  let matEquiv : Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q) ≃
      Matrix (Fin k × Fin B) (Fin m) (ZMod q) × Matrix (Fin k) (Fin m) (ZMod q) :=
    { toFun := fun A =>
        (Matrix.of fun ij r => A (ij.1, ij.2.castSucc) r - A (ij.1, Fin.last B) r,
         Matrix.of fun i r => A (i, Fin.last B) r)
      invFun := fun P =>
        Matrix.of fun ij r =>
          Fin.lastCases (P.2 ij.1 r) (fun j₀ => P.1 (ij.1, j₀) r + P.2 ij.1 r) ij.2
      left_inv := fun A => by
        ext ⟨i, j⟩ r
        refine Fin.lastCases ?_ ?_ j
        · simp
        · intro j₀; simp
      right_inv := fun ⟨P1, P2⟩ => by
        apply Prod.ext <;> ext ij r <;> simp }
  -- Collapse the inner `s` sum to `s' : Fin k × Fin B → ZMod q` for each `A`
  have hInnerS : ∀ A : Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q),
      (∑ s : Fin k × Fin (B + 1) → ZMod q, ∑ e : Fin m → ZMod q,
        if (matEquiv A).1 = M' ∧
           (fun r => (vecMul s A + e) r - ∑ i : Fin k, A (i, Fin.last B) r) = v' then
          uA * Ps s * Pe e else 0) =
      ∑ s' : Fin k × Fin B → ZMod q, ∑ e : Fin m → ZMod q,
        if (matEquiv A).1 = M' ∧ vecMul s' (matEquiv A).1 + e = v' then
          uA * Ps (blockBinaryExtendSecret s') * Pe e else 0 := by
    intro A
    classical
    let validP : (Fin k × Fin (B + 1) → ZMod q) → Prop :=
      fun s => ∀ i : Fin k, ∑ j : Fin (B + 1), s (i, j) = 1
    have hFilter : (∑ s : Fin k × Fin (B + 1) → ZMod q, ∑ e : Fin m → ZMod q,
        if (matEquiv A).1 = M' ∧
           (fun r => (vecMul s A + e) r - ∑ i : Fin k, A (i, Fin.last B) r) = v' then
          uA * Ps s * Pe e else 0) =
      ∑ s ∈ Finset.univ.filter validP, ∑ e : Fin m → ZMod q,
        if (matEquiv A).1 = M' ∧
           (fun r => (vecMul s A + e) r - ∑ i : Fin k, A (i, Fin.last B) r) = v' then
          uA * Ps s * Pe e else 0 := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hnot => ?_
      have hnotP : ¬ validP s := fun hp => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩)
      have hz : Ps s = 0 := hSupp s hnotP
      refine Finset.sum_eq_zero fun e _ => ?_
      simp [hz]
    rw [hFilter]
    refine Finset.sum_nbij'
      (fun s => fun ij : Fin k × Fin B => s (ij.1, ij.2.castSucc))
      (fun s' => blockBinaryExtendSecret s')
      (fun _ _ => Finset.mem_univ _)
      (fun s' _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (blockBinarySecretEquiv k B q).symm s' |>.2⟩)
      (fun s hs => by
        have hsP : validP s := (Finset.mem_filter.mp hs).2
        exact congrArg Subtype.val ((blockBinarySecretEquiv k B q).left_inv ⟨s, hsP⟩))
      (fun s' _ => (blockBinarySecretEquiv k B q).right_inv s')
      (fun s hs => by
        have hsP : validP s := (Finset.mem_filter.mp hs).2
        have hExt : blockBinaryExtendSecret (fun ij : Fin k × Fin B => s (ij.1, ij.2.castSucc)) = s :=
          congrArg Subtype.val ((blockBinarySecretEquiv k B q).left_inv ⟨s, hsP⟩)
        rw [hExt]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hAlg A s hsP e]; rfl)
  have hStep1 :
      (∑ A : Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q),
        ∑ s : Fin k × Fin (B + 1) → ZMod q, ∑ e : Fin m → ZMod q,
          if (Matrix.of fun (ij : Fin k × Fin B) r =>
                A (ij.1, ij.2.castSucc) r - A (ij.1, Fin.last B) r) = M' ∧
             (fun r => (vecMul s A + e) r - ∑ i : Fin k, A (i, Fin.last B) r) = v' then
            uA * Ps s * Pe e else 0) =
      ∑ A : Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q),
        ∑ s' : Fin k × Fin B → ZMod q, ∑ e : Fin m → ZMod q,
          if (matEquiv A).1 = M' ∧ vecMul s' (matEquiv A).1 + e = v' then
            uA * Ps (blockBinaryExtendSecret s') * Pe e else 0 :=
    Finset.sum_congr rfl fun A _ => hInnerS A
  dsimp only
  rw [hStep1]
  have hReidx := Fintype.sum_equiv matEquiv
    (fun A => ∑ s' : Fin k × Fin B → ZMod q, ∑ e : Fin m → ZMod q,
      if (matEquiv A).1 = M' ∧ vecMul s' (matEquiv A).1 + e = v' then
        uA * Ps (blockBinaryExtendSecret s') * Pe e else 0)
    (fun P => ∑ s' : Fin k × Fin B → ZMod q, ∑ e : Fin m → ZMod q,
      if P.1 = M' ∧ vecMul s' P.1 + e = v' then
        uA * Ps (blockBinaryExtendSecret s') * Pe e else 0)
    (fun _ => rfl)
  rw [hReidx, Fintype.sum_prod_type,
      Fintype.sum_eq_single M' (fun P1 hne => by
        refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => ?_
        simp [hne])]
  simp only [true_and, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hCardProd :
      Fintype.card (Matrix (Fin k × Fin (B + 1)) (Fin m) (ZMod q)) =
        Fintype.card (Matrix (Fin k × Fin B) (Fin m) (ZMod q)) *
          Fintype.card (Matrix (Fin k) (Fin m) (ZMod q)) := by
    rw [Fintype.card_congr matEquiv, Fintype.card_prod]
  have hCardLastNe : (Fintype.card (Matrix (Fin k) (Fin m) (ZMod q)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hCardM'Ne : (Fintype.card (Matrix (Fin k × Fin B) (Fin m) (ZMod q)) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have huAEq : (Fintype.card (Matrix (Fin k) (Fin m) (ZMod q)) : ℝ) * uA = uA' := by
    dsimp only [uA, uA']
    rw [hCardProd, Nat.cast_mul]
    field_simp [hCardLastNe, hCardM'Ne]
  have hPullUA :
      (∑ s' : Fin k × Fin B → ZMod q, ∑ e : Fin m → ZMod q,
        if vecMul s' M' + e = v' then uA * Ps (blockBinaryExtendSecret s') * Pe e else 0) =
      uA * (∑ s' : Fin k × Fin B → ZMod q, ∑ e : Fin m → ZMod q,
        if vecMul s' M' + e = v' then Ps (blockBinaryExtendSecret s') * Pe e else 0) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> ring
  rw [hPullUA, ← mul_assoc, huAEq]

/-- **Central Binomial Peak Inequality (`C(2η, j) ≤ C(2η, η)`)**:
Every binomial coefficient `Nat.choose (2 * η) j` is bounded above by the middle binomial
coefficient `Nat.choose (2 * η) η`. -/
theorem centeredBinomial_choose_le_mid (η j : ℕ) :
    Nat.choose (2 * η) j ≤ Nat.choose (2 * η) η := by
  by_cases hgt : 2 * η < j
  · rw [Nat.choose_eq_zero_of_lt hgt]; exact Nat.zero_le _
  push Not at hgt
  have hmono : ∀ d : ℕ, d ≤ η → Nat.choose (2 * η) (η - d) ≤ Nat.choose (2 * η) η := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      refine le_trans ?_ (ih (by omega))
      set i := η - (r + 1)
      have hiEq : η - r = i + 1 := by omega
      rw [hiEq]
      have hstep := Nat.choose_succ_right_eq (2 * η) i
      have hmulLe : Nat.choose (2 * η) i * (i + 1) ≤ Nat.choose (2 * η) i * (2 * η - i) :=
        Nat.mul_le_mul_left _ (by omega)
      rw [← hstep] at hmulLe
      exact Nat.le_of_mul_le_mul_right hmulLe (Nat.succ_pos i)
  by_cases hle : j ≤ η
  · have hj : η - (η - j) = j := by omega
    simpa [hj] using hmono (η - j) (by omega)
  · rw [← Nat.choose_symm hgt]
    have hj : η - (η - (2 * η - j)) = 2 * η - j := by omega
    simpa [hj] using hmono (η - (2 * η - j)) (by omega)

/-- **Total Real Folded Mod-`p` Per-Coordinate Min-Entropy `min_{p ≥ 2} H_∞(d mod p)`**
Across All 9 `NoiseDist` Constructors: -/
noncomputable def NoiseDist.foldedModMinEntropyReal (d : NoiseDist) (n : ℕ) : ℝ :=
  match d with
  | .uniform a b =>
    if b < a then 0
    else
      let L := (b - a + 1).toNat
      if L ≤ 1 then 0
      else
        let pMax : ℝ := (((L + 1) / 2 : ℕ) : ℝ) / (L : ℝ)
        if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .centeredBinomial η =>
    if η = 0 then 0
    else
      let pMax : ℝ := (NoiseDist.cbWorstFoldedPeak η : ℝ)
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .tUniform _ => 1
  | .sparseTernary pos neg =>
    min ((NoiseDist.sparseTernary pos neg).jointMinEntropyReal n)
      ((NoiseDist.sparseTernary (pos + neg) 0).jointMinEntropyReal n)
  | .sparseBinomial η hw =>
    if n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw then 0
    else if η < 2 then
      (NoiseDist.sparseTernary hw 0).jointMinEntropyReal n
    else
      let pMax : ℝ := (NoiseDist.sparseBinomialSubsetFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeak η) : ℝ)
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .blockBinary numBlocks blockLen =>
    (NoiseDist.blockBinary numBlocks blockLen).jointMinEntropyReal n
  | .blockTernary numBlocks blockLen =>
    (NoiseDist.blockBinary numBlocks blockLen).jointMinEntropyReal n
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    let w : ℝ := Real.sqrt (2 * Real.pi) * d.stddevReal n
    if w ≤ 2 then 0
    else Real.log (1 / ((1 / 2 : ℝ) + 1 / w)) / Real.log 2

private theorem jointMinEntropyBits_sparseTernary_le_uncond (p m n prec : ℕ) :
    (((NoiseDist.sparseTernary p m).jointMinEntropyBits n prec : ℚ) : ℝ) ≤
      (NoiseDist.sparseTernary p m).jointMinEntropyReal n := by
  unfold NoiseDist.jointMinEntropyBits NoiseDist.jointMinEntropyReal
  dsimp only
  by_cases hg1 : n = 0 ∨ n < p + m
  · have hg1B : (n == 0 || decide (p + m > n)) = true := by
      rcases hg1 with rfl | hlt
      · simp
      · simp [hlt]
    rw [ite_eq_left hg1B, ite_eq_left hg1]; simp
  · have hg1F : ¬ (n == 0 || decide (p + m > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
    rw [ite_eq_right hg1F, ite_eq_right hg1]
    by_cases hg2 : n ≤ max p (max m (n - (p + m)))
    · rw [ite_eq_left hg2, ite_eq_left hg2]; simp
    · rw [ite_eq_right hg2, ite_eq_right hg2]
      exact sparseTernaryJointMinLoop_le_real prec n 0 p m (n - (p + m)) 0 0 0 0
        le_rfl le_rfl (by norm_num) (by norm_num)

private theorem jointMinEntropyBits_blockBinary_le_uncond (numBlocks blockLen n prec : ℕ) :
    (((NoiseDist.blockBinary numBlocks blockLen).jointMinEntropyBits n prec : ℚ) : ℝ) ≤
      (NoiseDist.blockBinary numBlocks blockLen).jointMinEntropyReal n := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold NoiseDist.jointMinEntropyBits NoiseDist.jointMinEntropyReal
  dsimp only
  by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n
  · have hgB : (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n)) = true := by
      rcases hg with rfl | rfl | h1 | h2
      · simp
      · simp
      · simp [h1]
      · simp [bne_iff_ne, h2]
    rw [ite_eq_left hgB, ite_eq_left hg]; simp
  · have hgF : ¬ (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]; omega
    rw [ite_eq_right hgF, ite_eq_right hg]
    push Not at hg
    rw [Rat.cast_min]
    apply min_le_min
    · set pMax1Q : ℚ := max (1 / (blockLen : ℚ)) (1 - 1 / (blockLen : ℚ))
      have hcast : (pMax1Q : ℝ) = max (1 / (blockLen : ℝ)) (1 - 1 / (blockLen : ℝ)) := by
        dsimp only [pMax1Q]; push_cast; rfl
      by_cases hbad : (decide (pMax1Q ≤ 0) || decide (pMax1Q ≥ 1)) = true
      · rw [ite_eq_left hbad]
        have hbadR : (pMax1Q : ℝ) ≤ 0 ∨ 1 ≤ (pMax1Q : ℝ) := by
          simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
          rcases hbad with h1 | h2
          · left; exact_mod_cast h1
          · right; exact_mod_cast h2
        rw [← hcast, ite_eq_left hbadR]; simp
      · rw [ite_eq_right hbad]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        have hnotR : ¬ ((pMax1Q : ℝ) ≤ 0 ∨ 1 ≤ (pMax1Q : ℝ)) := by
          push Not; exact ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
        rw [← hcast, ite_eq_right hnotR]
        have hinvPosQ : (0 : ℚ) < 1 / pMax1Q := one_div_pos.mpr hbad.1
        have hinvGe1R : (1 : ℝ) ≤ 1 / (pMax1Q : ℝ) :=
          (one_le_div (by exact_mod_cast hbad.1)).mpr (by exact_mod_cast hbad.2.le)
        have hrhsNn : 0 ≤ Real.log (1 / (pMax1Q : ℝ)) / Real.log 2 :=
          div_nonneg (Real.log_nonneg hinvGe1R) hln2.le
        have hc := ((Interval.point_contains (1 / pMax1Q)).log2
          (by simpa [Interval.point] using hinvPosQ) prec).1
        have hinvC : ((1 / pMax1Q : ℚ) : ℝ) = 1 / (pMax1Q : ℝ) := by push_cast; rfl
        rw [hinvC] at hc
        simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le hrhsNn hc
    · simp only [Rat.cast_max, Rat.cast_zero]
      have hbPosQ : (0 : ℚ) < (Interval.ofNat blockLen).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < blockLen by omega))
      have hc := (((Interval.ofNat_contains blockLen).log2 hbPosQ prec).divPos
        (Interval.ofNat_contains blockLen) hbPosQ prec).1
      have hnn : 0 ≤ (Real.log (blockLen : ℝ) / Real.log 2) / (blockLen : ℝ) :=
        div_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ blockLen by omega))) hln2.le) (by positivity)
      exact max_le hnn hc

/-- **Universal 9-Constructor `foldedModMinEntropyBits` Lower-Bound Theorem over `ℝ`**:
For EVERY `d : NoiseDist` (`0 ≤ (d.varianceInterval n prec).lo`),
`((d.foldedModMinEntropyBits n prec : ℚ) : ℝ) ≤ d.foldedModMinEntropyReal n`! -/
theorem foldedModMinEntropyBits_le_foldedModMinEntropyReal (d : NoiseDist) (n prec : ℕ)
    (hvar : 0 ≤ (d.varianceInterval n prec).lo) :
    ((d.foldedModMinEntropyBits n prec : ℚ) : ℝ) ≤ d.foldedModMinEntropyReal n := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogInvHelper : ∀ (pMaxQ : ℚ),
      ((if (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true then (0 : ℚ)
        else max 0 (Interval.log2 (Interval.point (1 / pMaxQ)) prec).lo : ℚ) : ℝ) ≤
      (if (pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ) then (0 : ℝ)
       else Real.log (1 / (pMaxQ : ℝ)) / Real.log 2) := by
    intro pMaxQ
    by_cases hbad : (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true
    · rw [ite_eq_left hbad]
      have hbadR : (pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rcases hbad with h1 | h2
        · left; exact_mod_cast h1
        · right; exact_mod_cast h2
      rw [ite_eq_left hbadR]; simp
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
      have hnotR : ¬ ((pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ)) := by
        push Not; exact ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
      rw [ite_eq_right hnotR]
      have hinvPosQ : (0 : ℚ) < 1 / pMaxQ := one_div_pos.mpr hbad.1
      have hinvGe1R : (1 : ℝ) ≤ 1 / (pMaxQ : ℝ) :=
        (one_le_div (by exact_mod_cast hbad.1)).mpr (by exact_mod_cast hbad.2.le)
      have hrhsNn : 0 ≤ Real.log (1 / (pMaxQ : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hinvGe1R) hln2.le
      have hc := ((Interval.point_contains (1 / pMaxQ)).log2
        (by simpa [Interval.point] using hinvPosQ) prec).1
      have hcast : ((1 / pMaxQ : ℚ) : ℝ) = 1 / (pMaxQ : ℝ) := by push_cast; rfl
      rw [hcast] at hc
      simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hrhsNn hc
  have hgaussHelper : ∀ (g : NoiseDist),
      0 ≤ (g.varianceInterval n prec).lo →
      (let σ := g.stddevInterval n prec
       let prod := Interval.mulRound Interval.sqrtTwoPi σ prec
       ((if prod.lo ≤ 2 then (0 : ℚ)
         else
           let pMax : ℚ := (1 / 2 : ℚ) + 1 / prod.lo
           if (decide (pMax ≤ 0) || decide (pMax ≥ 1)) = true then 0
           else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo : ℚ) : ℝ)) ≤
      (let w : ℝ := Real.sqrt (2 * Real.pi) * g.stddevReal n
       if w ≤ 2 then 0
       else Real.log (1 / ((1 / 2 : ℝ) + 1 / w)) / Real.log 2) := by
    intro g hgVar
    dsimp only
    set σ := g.stddevInterval n prec
    set prod := Interval.mulRound Interval.sqrtTwoPi σ prec
    set w : ℝ := Real.sqrt (2 * Real.pi) * g.stddevReal n
    have hprodC : prod.Contains w :=
      Interval.sqrtTwoPi_contains.mulRound (stddevInterval_contains g n prec hgVar) prec
    by_cases hle2 : prod.lo ≤ 2
    · rw [ite_eq_left hle2, Rat.cast_zero]
      split_ifs with hw2
      · exact le_rfl
      · have hwGt2 : 2 < w := not_le.mp hw2
        have hinvLtHalf : 1 / w < 1 / 2 :=
          one_div_lt_one_div_of_lt (by norm_num) hwGt2
        have hpRPos : 0 < (1 / 2 : ℝ) + 1 / w := by positivity
        have hpRLt1 : (1 / 2 : ℝ) + 1 / w < 1 := by linarith
        exact div_nonneg (Real.log_nonneg ((one_le_div hpRPos).mpr hpRLt1.le)) hln2.le
    · rw [ite_eq_right hle2]
      have hloGt2Q : (2 : ℚ) < prod.lo := not_le.mp hle2
      have hloGt2R : (2 : ℝ) < (prod.lo : ℝ) := by exact_mod_cast hloGt2Q
      have hwGt2 : 2 < w := lt_of_lt_of_le hloGt2R hprodC.1
      rw [ite_eq_right (not_le.mpr hwGt2)]
      set pMaxQ : ℚ := (1 / 2 : ℚ) + 1 / prod.lo
      set pMaxR : ℝ := (1 / 2 : ℝ) + 1 / w
      have hpMaxRPos : 0 < pMaxR := by dsimp only [pMaxR]; positivity
      have hpMaxRLt1 : pMaxR < 1 := by
        have : 1 / w < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num) hwGt2
        dsimp only [pMaxR]; linarith
      have hrhsNn : 0 ≤ Real.log (1 / pMaxR) / Real.log 2 :=
        div_nonneg (Real.log_nonneg ((one_le_div hpMaxRPos).mpr hpMaxRLt1.le)) hln2.le
      by_cases hbad : (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true
      · rw [ite_eq_left hbad, Rat.cast_zero]; exact hrhsNn
      · rw [ite_eq_right hbad]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
        have hinvPosQ : (0 : ℚ) < 1 / pMaxQ := one_div_pos.mpr hbad.1
        have hc := ((Interval.point_contains (1 / pMaxQ)).log2
          (by simpa [Interval.point] using hinvPosQ) prec).1
        have hpMaxRLeQ : pMaxR ≤ (pMaxQ : ℝ) := by
          dsimp only [pMaxR, pMaxQ]
          push_cast
          have h1 : 1 / w ≤ 1 / (prod.lo : ℝ) :=
            one_div_le_one_div_of_le (by linarith) hprodC.1
          linarith
        have hinvLe : ((1 / pMaxQ : ℚ) : ℝ) ≤ 1 / pMaxR := by
          have hc1 : ((1 / pMaxQ : ℚ) : ℝ) = 1 / (pMaxQ : ℝ) := by push_cast; rfl
          rw [hc1]
          exact one_div_le_one_div_of_le hpMaxRPos hpMaxRLeQ
        have hlogMono : Real.log ((1 / pMaxQ : ℚ) : ℝ) / Real.log 2 ≤
            Real.log (1 / pMaxR) / Real.log 2 :=
          div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast hinvPosQ) hinvLe) hln2.le
        simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le hrhsNn (le_trans hc hlogMono)
  cases d with
  | uniform a b =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    dsimp only
    by_cases hlt : b < a
    · simp [hlt]
    rw [ite_eq_right hlt, ite_eq_right hlt]
    by_cases hle1 : (b - a + 1).toNat ≤ 1
    · simp [hle1]
    rw [ite_eq_right hle1, ite_eq_right hle1]
    set L := (b - a + 1).toNat
    set pMaxQ : ℚ := (((L + 1) / 2 : ℕ) : ℚ) / (L : ℚ)
    have hcast : (pMaxQ : ℝ) = (((L + 1) / 2 : ℕ) : ℝ) / (L : ℝ) := by
      dsimp only [pMaxQ]; push_cast; rfl
    have hh := hlogInvHelper pMaxQ
    rwa [hcast] at hh
  | centeredBinomial η =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    dsimp only
    by_cases h0 : η = 0
    · subst h0; simp
    have h0F : ¬ (η == 0) = true := by simp [h0]
    rw [ite_eq_right h0F, ite_eq_right h0]
    exact hlogInvHelper (NoiseDist.cbWorstFoldedPeak η)
  | tUniform b =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    have hc := ((Interval.ofNat_contains 2).log2
      (by norm_num [Interval.ofNat, Interval.point]) prec).1
    have hlog2Self : Real.log ((2 : ℕ) : ℝ) / Real.log 2 = 1 := by
      simpa using div_self hln2.ne'
    rw [hlog2Self] at hc
    exact max_le zero_le_one hc
  | sparseTernary pos neg =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    dsimp only
    rw [Rat.cast_min]
    exact min_le_min
      (jointMinEntropyBits_sparseTernary_le_uncond pos neg n prec)
      (jointMinEntropyBits_sparseTernary_le_uncond (pos + neg) 0 n prec)
  | sparseBinomial η hw =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    dsimp only
    by_cases hg : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · have hgB : (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        rcases hg with rfl | rfl | rfl | hlt
        · simp
        · simp
        · simp
        · simp [hlt]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [ite_eq_right hgF, ite_eq_right hg]
      by_cases hlt2 : η < 2
      · rw [ite_eq_left hlt2, ite_eq_left hlt2]
        exact jointMinEntropyBits_sparseTernary_le_uncond hw 0 n prec
      · rw [ite_eq_right hlt2, ite_eq_right hlt2]
        exact hlogInvHelper (NoiseDist.sparseBinomialSubsetFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeak η))
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    exact jointMinEntropyBits_blockBinary_le_uncond numBlocks blockLen n prec
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    exact jointMinEntropyBits_blockBinary_le_uncond numBlocks blockLen n prec
  | discreteGaussian s c =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    exact hgaussHelper _ hvar
  | discreteGaussianAlpha α q c =>
    unfold NoiseDist.foldedModMinEntropyBits NoiseDist.foldedModMinEntropyReal
    exact hgaussHelper _ hvar

private theorem filter_range_card_le_half_of_no_consec
    (P : ℕ → Prop) [DecidablePred P] (hno : ∀ i, ¬ (P i ∧ P (i + 1))) :
    ∀ L : ℕ, ((Finset.range L).filter P).card ≤ (L + 1) / 2
  | 0 => by simp
  | 1 => by
    have hle : ((Finset.range 1).filter P).card ≤ (Finset.range 1).card :=
      Finset.card_filter_le _ _
    simpa using hle
  | L + 2 => by
    have ih := filter_range_card_le_half_of_no_consec P hno L
    have hrangeSucc : ∀ m : ℕ, Finset.range (m + 1) = insert m (Finset.range m) :=
      fun m => by ext x; simp; omega
    rw [hrangeSucc (L + 1), hrangeSucc L, Finset.filter_insert, Finset.filter_insert]
    have hnotMem0 : L ∉ (Finset.range L).filter P := by simp
    have hnotMem1 : L + 1 ∉ (Finset.range L).filter P := by simp
    have hc1 : (if P (L + 1) then
        insert (L + 1) (if P L then insert L ((Finset.range L).filter P) else (Finset.range L).filter P)
      else
        (if P L then insert L ((Finset.range L).filter P) else (Finset.range L).filter P)).card ≤
      ((Finset.range L).filter P).card + 1 := by
      by_cases hL : P L
      · have hnL1 : ¬ P (L + 1) := fun h1 => hno L ⟨hL, h1⟩
        simp only [hL, hnL1, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hnotMem0]
      · simp only [hL, ↓reduceIte]
        by_cases hL1 : P (L + 1)
        · simp only [hL1, ↓reduceIte]
          rw [Finset.card_insert_of_notMem hnotMem1]
        · simp only [hL1, ↓reduceIte]; omega
    omega

/-- **Uniform Folded Mod-`p` Peak Cardinality Bound (`⌈L / 2⌉` Residue Collision Bound)**:
For EVERY integer interval `[a, b]` (`a ≤ b`, length `L = (b - a + 1).toNat`), EVERY modulus
`p ≥ 2`, and EVERY residue `r : ZMod p`, at most `(L + 1) / 2` integers in `[a, b]` project to `r`! -/
theorem uniform_folded_mod_peak_le {a b : ℤ} (hab : a ≤ b) {p : ℕ} (hp : 2 ≤ p) (r : ZMod p) :
    ((Finset.Icc a b).filter (fun z : ℤ => (z : ZMod p) = r)).card ≤
      ((b - a + 1).toNat + 1) / 2 := by
  set L := (b - a + 1).toNat
  have hbij : ((Finset.Icc a b).filter (fun z : ℤ => (z : ZMod p) = r)).card =
      ((Finset.range L).filter (fun i : ℕ => ((a + (i : ℤ) : ℤ) : ZMod p) = r)).card := by
    refine Finset.card_nbij' (fun z : ℤ => (z - a).toNat) (fun i : ℕ => a + (i : ℤ))
      (fun z hz => ?_) (fun i hi => ?_) (fun z hz => ?_) (fun i _ => ?_)
    · obtain ⟨hzIcc, hzMod⟩ := Finset.mem_filter.mp hz
      obtain ⟨hza, hzb⟩ := Finset.mem_Icc.mp hzIcc
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [L]; omega), ?_⟩
      have hre : a + (((z - a).toNat : ℕ) : ℤ) = z := by omega
      rwa [hre]
    · obtain ⟨hiR, hiMod⟩ := Finset.mem_filter.mp hi
      have hiLt : i < L := Finset.mem_range.mp hiR
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp only [L] at hiLt; omega⟩, hiMod⟩
    · obtain ⟨hzIcc, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hza, _⟩ := Finset.mem_Icc.mp hzIcc
      dsimp only; omega
    · dsimp only; omega
  rw [hbij]
  refine filter_range_card_le_half_of_no_consec
    (fun i : ℕ => ((a + (i : ℤ) : ℤ) : ZMod p) = r) (fun i ⟨h0, h1⟩ => ?_) L
  have : Fact (1 < p) := ⟨by omega⟩
  have hstep : ((a + ((i + 1 : ℕ) : ℤ) : ℤ) : ZMod p) = ((a + (i : ℤ) : ℤ) : ZMod p) + 1 := by
    push_cast; ring
  rw [hstep, h0] at h1
  simp only [add_eq_left] at h1
  exact one_ne_zero h1

private theorem cbResidueWeightAux_eq_sum (η p r : ℕ) :
    ∀ bound : ℕ,
      NoiseDist.cbResidueWeightAux η p r bound =
        ∑ j ∈ (Finset.range bound).filter (fun j : ℕ => j % p = r), Nat.choose (2 * η) j
  | 0 => by simp [NoiseDist.cbResidueWeightAux]
  | m + 1 => by
    unfold NoiseDist.cbResidueWeightAux
    rw [cbResidueWeightAux_eq_sum η p r m, choose_eq_natChoose_local,
        Finset.sum_filter, Finset.sum_filter, Finset.sum_range_succ]
    by_cases h : m % p = r
    · simp [h]
    · simp [h]

private theorem cbResidueWeightAux_le_cbMaxFoldedWeightAux (η p : ℕ) :
    ∀ (bound r : ℕ), r < bound →
      NoiseDist.cbResidueWeightAux η p r (2 * η + 1) ≤
        NoiseDist.cbMaxFoldedWeightAux η p bound
  | 0, _, hr => by omega
  | k + 1, r, hr => by
    unfold NoiseDist.cbMaxFoldedWeightAux
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
    · exact le_trans (cbResidueWeightAux_le_cbMaxFoldedWeightAux η p k r hlt) (le_max_left _ _)
    · exact le_max_right _ _

private theorem cbMaxFoldedWeight_div_le_cbWorstFoldedPeakAux (η : ℕ) (denom : ℚ) :
    ∀ (bound p : ℕ), 2 ≤ p → p < bound →
      ((NoiseDist.cbMaxFoldedWeight η p : ℕ) : ℚ) / denom ≤
        NoiseDist.cbWorstFoldedPeakAux η denom bound
  | 0, _, _, hlt => by omega
  | m + 1, p, hp2, hlt => by
    unfold NoiseDist.cbWorstFoldedPeakAux
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · have ih := cbMaxFoldedWeight_div_le_cbWorstFoldedPeakAux η denom m p hp2 hlt'
      split_ifs
      · exact ih
      · exact le_trans ih (le_max_left _ _)
    · rw [ite_eq_right (by omega : ¬ p < 2)]
      exact le_max_right _ _

/-- **Centered-Binomial Folded Mod-`p` Peak Probability Bound (`cbWorstFoldedPeak η`)**:
For EVERY `η ≥ 1`, EVERY modulus `p ≥ 2`, and EVERY residue `r : ZMod p`, the folded mod-`p`
residue mass `(∑_{j ≤ 2η : (j - η : ZMod p) = r} C(2η, j)) / 4^η` is bounded above by
`NoiseDist.cbWorstFoldedPeak η`! -/
theorem centeredBinomial_folded_mod_peak_le {η : ℕ} (_hη : 1 ≤ η) {p : ℕ} (hp : 2 ≤ p)
    (r : ZMod p) :
    ((∑ j ∈ (Finset.range (2 * η + 1)).filter
        (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r),
        Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) ≤
      NoiseDist.cbWorstFoldedPeak η := by
  have : NeZero p := ⟨by omega⟩
  have hdenPos : (0 : ℚ) < ((4 ^ η : ℕ) : ℚ) := by positivity
  unfold NoiseDist.cbWorstFoldedPeak
  dsimp only
  rw [choose_eq_natChoose_local]
  by_cases hgt : 2 * η < p
  · -- When `p > 2η`, at most one `j ∈ [0, 2η]` maps to `r + η mod p`, with weight `≤ C(2η, η)`.
    refine le_trans ?_ (le_max_left _ _)
    apply div_le_div_of_nonneg_right _ hdenPos.le
    exact_mod_cast (show (∑ j ∈ (Finset.range (2 * η + 1)).filter
        (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r), Nat.choose (2 * η) j) ≤
        Nat.choose (2 * η) η by
      set S := (Finset.range (2 * η + 1)).filter (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r)
      by_cases hne : S.Nonempty
      · rcases hne with ⟨j₀, hj₀⟩
        have hsing : S = {j₀} := by
          ext j
          simp only [Finset.mem_singleton]
          refine ⟨fun hj => ?_, fun h => h ▸ hj₀⟩
          obtain ⟨hjR, hjMod⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj₀R, hj₀Mod⟩ := Finset.mem_filter.mp hj₀
          have hjLt : j < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjR)) hgt
          have hj₀Lt : j₀ < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀R)) hgt
          have heqCast : (j : ZMod p) = (j₀ : ZMod p) := by
            have h1 : (j : ZMod p) - (η : ZMod p) = (j₀ : ZMod p) - (η : ZMod p) := by
              simpa using hjMod.trans hj₀Mod.symm
            exact sub_left_inj.mp h1
          have hvalEq := congrArg ZMod.val heqCast
          rwa [ZMod.val_natCast_of_lt hjLt, ZMod.val_natCast_of_lt hj₀Lt] at hvalEq
        rw [hsing, Finset.sum_singleton]
        exact centeredBinomial_choose_le_mid η j₀
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Nat.zero_le _)
  · -- When `2 ≤ p ≤ 2η`, shifting by `+η` maps the filter onto bucket `r₀ = (r + η).val < p`.
    push Not at hgt
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_
      (cbMaxFoldedWeight_div_le_cbWorstFoldedPeakAux η ((4 ^ η : ℕ) : ℚ) (2 * η + 1) p hp (by omega))
    apply div_le_div_of_nonneg_right _ hdenPos.le
    set r₀ : ℕ := (r + (η : ZMod p)).val
    have hr₀Lt : r₀ < p := ZMod.val_lt _
    have hfiltEq :
        (Finset.range (2 * η + 1)).filter (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r) =
        (Finset.range (2 * η + 1)).filter (fun j : ℕ => j % p = r₀) := by
      ext j
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hcastSub : (((j : ℤ) : ZMod p) - ((η : ℤ) : ZMod p) = r) ↔
          ((j : ZMod p) = r + (η : ZMod p)) := by
        simp only [Int.cast_natCast, sub_eq_iff_eq_add]
      rw [hcastSub]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast] at hv
      · apply ZMod.val_injective p
        rwa [ZMod.val_natCast]
    have hleNat :
        (∑ j ∈ (Finset.range (2 * η + 1)).filter (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r),
          Nat.choose (2 * η) j) ≤ NoiseDist.cbMaxFoldedWeight η p := by
      rw [hfiltEq, ← cbResidueWeightAux_eq_sum η p r₀ (2 * η + 1)]
      unfold NoiseDist.cbMaxFoldedWeight
      rw [ite_eq_right (by omega : ¬ p < 2)]
      exact cbResidueWeightAux_le_cbMaxFoldedWeightAux η p p r₀ hr₀Lt
    exact_mod_cast hleNat

private theorem filter_range_card_le_third_of_no_consec3
    (P : ℕ → Prop) [DecidablePred P]
    (hno1 : ∀ i, ¬ (P i ∧ P (i + 1))) (hno2 : ∀ i, ¬ (P i ∧ P (i + 2))) :
    ∀ L : ℕ, ((Finset.range L).filter P).card ≤ (L + 2) / 3
  | 0 => by simp
  | 1 => by
    have hle : ((Finset.range 1).filter P).card ≤ (Finset.range 1).card := Finset.card_filter_le _ _
    simpa using hle
  | 2 => by
    have hle := filter_range_card_le_half_of_no_consec P hno1 2
    omega
  | L + 3 => by
    have ih := filter_range_card_le_third_of_no_consec3 P hno1 hno2 L
    have hrangeSucc : ∀ m : ℕ, Finset.range (m + 1) = insert m (Finset.range m) :=
      fun m => by ext x; simp; omega
    rw [hrangeSucc (L + 2), hrangeSucc (L + 1), hrangeSucc L,
        Finset.filter_insert, Finset.filter_insert, Finset.filter_insert]
    set S0 := (Finset.range L).filter P
    have hnot0 : L ∉ S0 := by simp [S0]
    have hnot1 : L + 1 ∉ S0 := by simp [S0]
    have hnot2 : L + 2 ∉ S0 := by simp [S0]
    have hcardStep :
        (if P (L + 2) then insert (L + 2) (if P (L + 1) then insert (L + 1) (if P L then insert L S0 else S0) else (if P L then insert L S0 else S0))
         else (if P (L + 1) then insert (L + 1) (if P L then insert L S0 else S0) else (if P L then insert L S0 else S0))).card ≤ S0.card + 1 := by
      by_cases hL : P L
      · have hn1 : ¬ P (L + 1) := fun h => hno1 L ⟨hL, h⟩
        have hn2 : ¬ P (L + 2) := fun h => hno2 L ⟨hL, h⟩
        simp only [hL, hn1, hn2, ↓reduceIte]
        rw [Finset.card_insert_of_notMem hnot0]
      · by_cases hL1 : P (L + 1)
        · have hn2 : ¬ P (L + 2) := fun h => hno1 (L + 1) ⟨hL1, h⟩
          simp only [hL, hL1, hn2, ↓reduceIte]
          rw [Finset.card_insert_of_notMem hnot1]
        · by_cases hL2 : P (L + 2)
          · simp only [hL, hL1, hL2, ↓reduceIte]
            rw [Finset.card_insert_of_notMem hnot2]
          · simp only [hL, hL1, hL2, ↓reduceIte]; omega
    omega

/-- **Uniform Folded Mod-`p` (`p ≥ 3`) Peak Cardinality Bound (`⌈L / 3⌉` Residue Collision Bound)**:
For EVERY integer interval `[a, b]` (`a ≤ b`, length `L = (b - a + 1).toNat`), EVERY modulus
`p ≥ 3`, and EVERY residue `r : ZMod p`, at most `(L + 2) / 3` integers in `[a, b]` project to `r`!
In particular, for uniform ternary `[-1, 1]` (`L = 3`), at most `1` integer maps to any residue
mod `p ≥ 3`, preserving full `log₂ 3 ≈ 1.585` bits per coordinate! -/
theorem uniform_folded_mod_ge3_peak_le {a b : ℤ} (hab : a ≤ b) {p : ℕ} (hp : 3 ≤ p) (r : ZMod p) :
    ((Finset.Icc a b).filter (fun z : ℤ => (z : ZMod p) = r)).card ≤
      ((b - a + 1).toNat + 2) / 3 := by
  set L := (b - a + 1).toNat
  have hbij : ((Finset.Icc a b).filter (fun z : ℤ => (z : ZMod p) = r)).card =
      ((Finset.range L).filter (fun i : ℕ => ((a + (i : ℤ) : ℤ) : ZMod p) = r)).card := by
    refine Finset.card_nbij' (fun z : ℤ => (z - a).toNat) (fun i : ℕ => a + (i : ℤ))
      (fun z hz => ?_) (fun i hi => ?_) (fun z hz => ?_) (fun i _ => ?_)
    · obtain ⟨hzIcc, hzMod⟩ := Finset.mem_filter.mp hz
      obtain ⟨hza, hzb⟩ := Finset.mem_Icc.mp hzIcc
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [L]; omega), ?_⟩
      have hre : a + (((z - a).toNat : ℕ) : ℤ) = z := by omega
      rwa [hre]
    · obtain ⟨hiR, hiMod⟩ := Finset.mem_filter.mp hi
      have hiLt : i < L := Finset.mem_range.mp hiR
      dsimp only
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp only [L] at hiLt; omega⟩, hiMod⟩
    · obtain ⟨hzIcc, _⟩ := Finset.mem_filter.mp hz
      obtain ⟨hza, _⟩ := Finset.mem_Icc.mp hzIcc
      dsimp only; omega
    · dsimp only; omega
  rw [hbij]
  have : NeZero p := ⟨by omega⟩
  have h2ne0 : ((2 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : 2 < p), ZMod.val_zero] at hv
    omega
  have h1ne0 : ((1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega : 1 < p), ZMod.val_zero] at hv
    omega
  refine filter_range_card_le_third_of_no_consec3
    (fun i : ℕ => ((a + (i : ℤ) : ℤ) : ZMod p) = r) (fun i ⟨h0, h1⟩ => ?_) (fun i ⟨h0, h2⟩ => ?_) L
  · have hstep : ((a + ((i + 1 : ℕ) : ℤ) : ℤ) : ZMod p) = ((a + (i : ℤ) : ℤ) : ZMod p) + ((1 : ℕ) : ZMod p) := by
      push_cast; ring
    rw [hstep, h0] at h1
    simp only [add_eq_left] at h1
    exact h1ne0 h1
  · have hstep : ((a + ((i + 2 : ℕ) : ℤ) : ℤ) : ZMod p) = ((a + (i : ℤ) : ℤ) : ZMod p) + ((2 : ℕ) : ZMod p) := by
      push_cast; ring
    rw [hstep, h0] at h2
    simp only [add_eq_left] at h2
    exact h2ne0 h2

private theorem cbMaxFoldedWeight_div_le_cbWorstFoldedPeakGe3Aux (η : ℕ) (denom : ℚ) :
    ∀ (bound p : ℕ), 3 ≤ p → p < bound →
      ((NoiseDist.cbMaxFoldedWeight η p : ℕ) : ℚ) / denom ≤
        NoiseDist.cbWorstFoldedPeakGe3Aux η denom bound
  | 0, _, _, hlt => by omega
  | m + 1, p, hp3, hlt => by
    unfold NoiseDist.cbWorstFoldedPeakGe3Aux
    dsimp only
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
    · have ih := cbMaxFoldedWeight_div_le_cbWorstFoldedPeakGe3Aux η denom m p hp3 hlt'
      split_ifs
      · exact ih
      · exact le_trans ih (le_max_left _ _)
    · rw [ite_eq_right (by omega : ¬ p < 3)]
      exact le_max_right _ _

/-- **Centered-Binomial Folded Mod-`p` (`p ≥ 3`) Peak Probability Bound (`cbWorstFoldedPeakGe3 η`)**:
For EVERY `η ≥ 1`, EVERY modulus `p ≥ 3`, and EVERY residue `r : ZMod p`, the folded mod-`p`
residue mass is bounded above by `NoiseDist.cbWorstFoldedPeakGe3 η`! -/
theorem centeredBinomial_folded_mod_ge3_peak_le {η : ℕ} (_hη : 1 ≤ η) {p : ℕ} (hp : 3 ≤ p)
    (r : ZMod p) :
    ((∑ j ∈ (Finset.range (2 * η + 1)).filter
        (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r),
        Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) ≤
      NoiseDist.cbWorstFoldedPeakGe3 η := by
  have : NeZero p := ⟨by omega⟩
  have hdenPos : (0 : ℚ) < ((4 ^ η : ℕ) : ℚ) := by positivity
  unfold NoiseDist.cbWorstFoldedPeakGe3
  dsimp only
  rw [choose_eq_natChoose_local]
  by_cases hgt : 2 * η < p
  · refine le_trans ?_ (le_max_left _ _)
    apply div_le_div_of_nonneg_right _ hdenPos.le
    exact_mod_cast (show (∑ j ∈ (Finset.range (2 * η + 1)).filter
        (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r), Nat.choose (2 * η) j) ≤
        Nat.choose (2 * η) η by
      set S := (Finset.range (2 * η + 1)).filter (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r)
      by_cases hne : S.Nonempty
      · rcases hne with ⟨j₀, hj₀⟩
        have hsing : S = {j₀} := by
          ext j
          simp only [Finset.mem_singleton]
          refine ⟨fun hj => ?_, fun h => h ▸ hj₀⟩
          obtain ⟨hjR, hjMod⟩ := Finset.mem_filter.mp hj
          obtain ⟨hj₀R, hj₀Mod⟩ := Finset.mem_filter.mp hj₀
          have hjLt : j < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hjR)) hgt
          have hj₀Lt : j₀ < p := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj₀R)) hgt
          have heqCast : (j : ZMod p) = (j₀ : ZMod p) := by
            have h1 : (j : ZMod p) - (η : ZMod p) = (j₀ : ZMod p) - (η : ZMod p) := by
              simpa using hjMod.trans hj₀Mod.symm
            exact sub_left_inj.mp h1
          have hvalEq := congrArg ZMod.val heqCast
          rwa [ZMod.val_natCast_of_lt hjLt, ZMod.val_natCast_of_lt hj₀Lt] at hvalEq
        rw [hsing, Finset.sum_singleton]
        exact centeredBinomial_choose_le_mid η j₀
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        exact Nat.zero_le _)
  · push Not at hgt
    refine le_trans ?_ (le_max_right _ _)
    refine le_trans ?_
      (cbMaxFoldedWeight_div_le_cbWorstFoldedPeakGe3Aux η ((4 ^ η : ℕ) : ℚ) (2 * η + 1) p hp (by omega))
    apply div_le_div_of_nonneg_right _ hdenPos.le
    set r₀ : ℕ := (r + (η : ZMod p)).val
    have hr₀Lt : r₀ < p := ZMod.val_lt _
    have hfiltEq :
        (Finset.range (2 * η + 1)).filter (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r) =
        (Finset.range (2 * η + 1)).filter (fun j : ℕ => j % p = r₀) := by
      ext j
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      have hcastSub : (((j : ℤ) : ZMod p) - ((η : ℤ) : ZMod p) = r) ↔
          ((j : ZMod p) = r + (η : ZMod p)) := by
        simp only [Int.cast_natCast, sub_eq_iff_eq_add]
      rw [hcastSub]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hv := congrArg ZMod.val h
        rwa [ZMod.val_natCast] at hv
      · apply ZMod.val_injective p
        rwa [ZMod.val_natCast]
    have hleNat :
        (∑ j ∈ (Finset.range (2 * η + 1)).filter (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r),
          Nat.choose (2 * η) j) ≤ NoiseDist.cbMaxFoldedWeight η p := by
      rw [hfiltEq, ← cbResidueWeightAux_eq_sum η p r₀ (2 * η + 1)]
      unfold NoiseDist.cbMaxFoldedWeight
      rw [ite_eq_right (by omega : ¬ p < 2)]
      exact cbResidueWeightAux_le_cbMaxFoldedWeightAux η p p r₀ hr₀Lt
    exact_mod_cast hleNat

/-- **Exact Real Folded Mod-`p` (`∀ p ≥ 3`) Min-Entropy Lower Target `min_{p ≥ 3} H_∞(X mod p)`**: -/
noncomputable def NoiseDist.foldedModGe3MinEntropyReal (d : NoiseDist) (n : ℕ) : ℝ :=
  match d with
  | .uniform a b =>
    if b < a then 0
    else
      let L := (b - a + 1).toNat
      if L ≤ 1 then 0
      else
        let pMax : ℝ := (((L + 2) / 3 : ℕ) : ℝ) / (L : ℝ)
        if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .centeredBinomial η =>
    if η = 0 then 0
    else
      let pMax : ℝ := (NoiseDist.cbWorstFoldedPeakGe3 η : ℝ)
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .tUniform _ => 1
  | .sparseTernary _ _ => d.jointMinEntropyReal n
  | .sparseBinomial η hw =>
    if n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw then 0
    else if η < 3 then
      (NoiseDist.sparseTernary hw 0).jointMinEntropyReal n
    else
      let pMax : ℝ := (NoiseDist.sparseBinomialSubsetFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeakGe3 η) : ℝ)
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2
  | .blockBinary _ _ => d.jointMinEntropyReal n
  | .blockTernary _ _ => d.jointMinEntropyReal n
  | .discreteGaussian _ _ | .discreteGaussianAlpha _ _ _ =>
    let σ := d.stddevReal n
    let prod := Real.sqrt (2 * Real.pi) * σ
    if prod ≤ 3 / 2 then 0
    else
      let pMax : ℝ := 1 / 3 + 1 / prod
      if pMax ≤ 0 ∨ 1 ≤ pMax then 0 else Real.log (1 / pMax) / Real.log 2

/-- **Universal 9-Constructor `foldedModGe3MinEntropyBits` Soundness over `ℝ`**:
For EVERY `d : NoiseDist` (`0 ≤ (d.varianceInterval n prec).lo`),
`((d.foldedModGe3MinEntropyBits n prec : ℚ) : ℝ) ≤ d.foldedModGe3MinEntropyReal n`! -/
theorem foldedModGe3MinEntropyBits_le_foldedModGe3MinEntropyReal
    (d : NoiseDist) (n prec : ℕ) (hvar : 0 ≤ (d.varianceInterval n prec).lo) :
    ((d.foldedModGe3MinEntropyBits n prec : ℚ) : ℝ) ≤ d.foldedModGe3MinEntropyReal n := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogInvHelper : ∀ (pMaxQ : ℚ),
      ((if (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true then (0 : ℚ)
        else max 0 (Interval.log2 (Interval.point (1 / pMaxQ)) prec).lo : ℚ) : ℝ) ≤
      (if (pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ) then (0 : ℝ)
       else Real.log (1 / (pMaxQ : ℝ)) / Real.log 2) := by
    intro pMaxQ
    by_cases hbad : (decide (pMaxQ ≤ 0) || decide (pMaxQ ≥ 1)) = true
    · rw [ite_eq_left hbad]
      have hbadR : (pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ) := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
        rcases hbad with h1 | h2
        · left; exact_mod_cast h1
        · right; exact_mod_cast h2
      rw [ite_eq_left hbadR]; simp
    · rw [ite_eq_right hbad]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
      have hnotR : ¬ ((pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ)) := by
        push Not; exact ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
      rw [ite_eq_right hnotR]
      have hinvPosQ : (0 : ℚ) < 1 / pMaxQ := one_div_pos.mpr hbad.1
      have hinvGe1R : (1 : ℝ) ≤ 1 / (pMaxQ : ℝ) :=
        (one_le_div (by exact_mod_cast hbad.1)).mpr (by exact_mod_cast hbad.2.le)
      have hrhsNn : 0 ≤ Real.log (1 / (pMaxQ : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg hinvGe1R) hln2.le
      have hc := ((Interval.point_contains (1 / pMaxQ)).log2
        (by simpa [Interval.point] using hinvPosQ) prec).1
      have hcast : ((1 / pMaxQ : ℚ) : ℝ) = 1 / (pMaxQ : ℝ) := by push_cast; rfl
      rw [hcast] at hc
      simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le hrhsNn hc
  have hgaussHelper : ∀ (dg : NoiseDist), 0 ≤ (dg.varianceInterval n prec).lo →
      let prodI := Interval.mulRound Interval.sqrtTwoPi (dg.stddevInterval n prec) prec
      let prodR := Real.sqrt (2 * Real.pi) * dg.stddevReal n
      ((if prodI.lo ≤ 3 / 2 then (0 : ℚ)
        else
          let pMax : ℚ := (1 / 3 : ℚ) + 1 / prodI.lo
          if (decide (pMax ≤ 0) || decide (pMax ≥ 1)) = true then 0
          else max 0 (Interval.log2 (Interval.point (1 / pMax)) prec).lo : ℚ) : ℝ) ≤
      (if prodR ≤ 3 / 2 then (0 : ℝ)
       else
         let pMaxR : ℝ := 1 / 3 + 1 / prodR
         if pMaxR ≤ 0 ∨ 1 ≤ pMaxR then 0 else Real.log (1 / pMaxR) / Real.log 2) := by
    intro dg hvdg prodI prodR
    have hprodC : prodI.Contains prodR :=
      Interval.sqrtTwoPi_contains.mulRound (stddevInterval_contains dg n prec hvdg) prec
    by_cases hlo : prodI.lo ≤ 3 / 2
    · rw [ite_eq_left hlo, Rat.cast_zero]
      by_cases h1 : prodR ≤ 3 / 2
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1]
        dsimp only
        by_cases h2 : 1 / 3 + 1 / prodR ≤ 0 ∨ 1 ≤ 1 / 3 + 1 / prodR
        · rw [ite_eq_left h2]
        · rw [ite_eq_right h2]
          push Not at h2
          exact div_nonneg (Real.log_nonneg ((one_le_div h2.1).mpr h2.2.le)) hln2.le
    · rw [ite_eq_right hlo]
      have hloGt : (3 / 2 : ℚ) < prodI.lo := lt_of_not_ge hlo
      have hloGtR : (3 / 2 : ℝ) < (prodI.lo : ℝ) := by
        have h : ((3 / 2 : ℚ) : ℝ) < (prodI.lo : ℝ) := by exact_mod_cast hloGt
        simpa using h
      have hprodGtR : (3 / 2 : ℝ) < prodR := lt_of_lt_of_le hloGtR hprodC.1
      rw [ite_eq_right (not_le.mpr hprodGtR)]
      set pMaxQ : ℚ := (1 / 3 : ℚ) + 1 / prodI.lo
      set pMaxR : ℝ := 1 / 3 + 1 / prodR
      have hpMaxQPos : (0 : ℚ) < pMaxQ := by
        dsimp only [pMaxQ]; have : (0 : ℚ) < 1 / prodI.lo := one_div_pos.mpr (by linarith); linarith
      have hpMaxQLt1 : pMaxQ < 1 := by
        dsimp only [pMaxQ]
        have : 1 / prodI.lo < 2 / 3 := by
          rw [div_lt_div_iff₀ (by linarith : (0 : ℚ) < prodI.lo) (by norm_num : (0 : ℚ) < 3)]
          linarith
        linarith
      have hpMaxRPos : (0 : ℝ) < pMaxR := by
        dsimp only [pMaxR]; have : (0 : ℝ) < 1 / prodR := one_div_pos.mpr (by linarith); linarith
      have hpMaxRLeQ : pMaxR ≤ (pMaxQ : ℝ) := by
        dsimp only [pMaxR, pMaxQ]; push_cast
        linarith [one_div_le_one_div_of_le (by linarith : (0 : ℝ) < (prodI.lo : ℝ)) hprodC.1]
      have hpMaxRLt1 : pMaxR < 1 := lt_of_le_of_lt hpMaxRLeQ (by exact_mod_cast hpMaxQLt1)
      have h1 := hlogInvHelper pMaxQ
      have hnotQ : ¬ ((pMaxQ : ℝ) ≤ 0 ∨ 1 ≤ (pMaxQ : ℝ)) := by
        push Not; exact ⟨by exact_mod_cast hpMaxQPos, by exact_mod_cast hpMaxQLt1⟩
      have hnotR : ¬ (pMaxR ≤ 0 ∨ 1 ≤ pMaxR) := by push Not; exact ⟨hpMaxRPos, hpMaxRLt1⟩
      rw [ite_eq_right hnotQ] at h1
      rw [ite_eq_right hnotR]
      refine le_trans h1 ?_
      apply div_le_div_of_nonneg_right _ hln2.le
      exact Real.log_le_log (one_div_pos.mpr (by exact_mod_cast hpMaxQPos))
        (one_div_le_one_div_of_le hpMaxRPos hpMaxRLeQ)
  cases d with
  | uniform a b =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    dsimp only
    by_cases hab : b < a
    · rw [ite_eq_left hab, ite_eq_left hab]; simp
    rw [ite_eq_right hab, ite_eq_right hab]
    by_cases hL : (b - a + 1).toNat ≤ 1
    · rw [ite_eq_left hL, ite_eq_left hL]; simp
    rw [ite_eq_right hL, ite_eq_right hL]
    set pMaxQ : ℚ := ((((b - a + 1).toNat + 2) / 3 : ℕ) : ℚ) / (((b - a + 1).toNat : ℕ) : ℚ)
    have hcast : (pMaxQ : ℝ) = ((((b - a + 1).toNat + 2) / 3 : ℕ) : ℝ) / (((b - a + 1).toNat : ℕ) : ℝ) := by
      dsimp only [pMaxQ]; push_cast; rfl
    have hh := hlogInvHelper pMaxQ
    rwa [hcast] at hh
  | centeredBinomial η =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    dsimp only
    by_cases hη0 : η = 0
    · subst hη0; simp
    rw [ite_eq_right (by simp [hη0]), ite_eq_right hη0]
    exact hlogInvHelper (NoiseDist.cbWorstFoldedPeakGe3 η)
  | tUniform b =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    dsimp only
    have hc := ((Interval.ofNat_contains 2).log2 (by norm_num [Interval.ofNat, Interval.point]) prec).1
    have hlog2Eq : Real.log ((2 : ℕ) : ℝ) / Real.log 2 = 1 := by
      rw [Nat.cast_ofNat, div_self hln2.ne']
    rw [hlog2Eq] at hc
    simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le (by norm_num) hc
  | sparseTernary pos neg =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    exact jointMinEntropyBits_le_jointMinEntropyReal (.sparseTernary pos neg) n prec hvar
  | sparseBinomial η hw =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    dsimp only
    by_cases hg : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · have hgB : (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        rcases hg with rfl | rfl | rfl | hlt
        · simp
        · simp
        · simp
        · simp [hlt]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [ite_eq_right hgF, ite_eq_right hg]
      by_cases hlt3 : η < 3
      · rw [ite_eq_left hlt3, ite_eq_left hlt3]
        exact jointMinEntropyBits_sparseTernary_le_uncond hw 0 n prec
      · rw [ite_eq_right hlt3, ite_eq_right hlt3]
        exact hlogInvHelper (NoiseDist.sparseBinomialSubsetFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeakGe3 η))
  | blockBinary numBlocks blockLen =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    exact jointMinEntropyBits_le_jointMinEntropyReal (.blockBinary numBlocks blockLen) n prec hvar
  | blockTernary numBlocks blockLen =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    exact jointMinEntropyBits_le_jointMinEntropyReal (.blockTernary numBlocks blockLen) n prec hvar
  | discreteGaussian s c =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    exact hgaussHelper _ hvar
  | discreteGaussianAlpha α q c =>
    unfold NoiseDist.foldedModGe3MinEntropyBits NoiseDist.foldedModGe3MinEntropyReal
    exact hgaussHelper _ hvar

private theorem choose_two_mul_lt_four_pow {η : ℕ} (hη : 1 ≤ η) :
    Nat.choose (2 * η) η < 4 ^ η := by
  have hsum : ∑ j ∈ Finset.range (2 * η + 1), Nat.choose (2 * η) j = 4 ^ η := by
    rw [Nat.sum_range_choose, show 2 ^ (2 * η) = (2 ^ 2) ^ η by rw [pow_mul]]
    norm_num
  have hpair : ({0, η} : Finset ℕ) ⊆ Finset.range (2 * η + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hle := Finset.sum_le_sum_of_subset hpair (f := fun j => Nat.choose (2 * η) j)
  rw [Finset.sum_pair (by omega : (0 : ℕ) ≠ η), Nat.choose_zero_right, hsum] at hle
  omega

/-- When `1 ≤ η < p`, no nonzero entry of `Bin_η` (in `[-η, η] \ {0}`) is divisible by `p`,
so nonzero coordinates of `.sparseBinomial η hw` NEVER fold onto `0 (mod p)`. -/
theorem sparseBinomial_folded_mod_zero_no_fold {η p : ℕ} (hη : 1 ≤ η) (hηp : η < p) :
    (Finset.range (2 * η + 1)).filter
      (fun j : ℕ => j ≠ η ∧ ((j : ℤ) - (η : ℤ) : ZMod p) = 0) = ∅ := by
  have : NeZero p := ⟨by omega⟩
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
  intro hjR hne hzero
  have hzero' : (((j : ℤ) - (η : ℤ) : ℤ) : ZMod p) = 0 := by simpa [Int.cast_sub] using hzero
  have hdvd : (p : ℤ) ∣ (j : ℤ) - (η : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero'
  rcases hdvd with ⟨k, hk⟩
  have hbounds : -((p : ℤ)) < (j : ℤ) - (η : ℤ) ∧ (j : ℤ) - (η : ℤ) < (p : ℤ) := by omega
  have hk0 : k = 0 := by nlinarith
  subst hk0
  omega

private theorem sparseBinomial_folded_mod_peak_le_of_cbPeak
    {η hw n p : ℕ} {cbPeak : ℚ}
    (hη : 1 ≤ η) (hn : 0 < n) (hhw0 : 0 < hw) (hhw : hw ≤ n)
    (r : ZMod p)
    (hcb : ((∑ j ∈ (Finset.range (2 * η + 1)).filter
        (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r),
        Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) ≤ cbPeak) :
    (if r = 0 then ((n - hw : ℕ) : ℚ) / (n : ℚ) else 0) +
      ((hw : ℚ) / (n : ℚ)) *
        (((∑ j ∈ (Finset.range (2 * η + 1)).filter
            (fun j : ℕ => j ≠ η ∧ ((j : ℤ) - (η : ℤ) : ZMod p) = r),
            Nat.choose (2 * η) j : ℕ) : ℚ) /
          ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)) ≤
      NoiseDist.sparseBinomialFoldedPeak η hw n cbPeak := by
  have hc0lt : Nat.choose (2 * η) η < 4 ^ η := choose_two_mul_lt_four_pow hη
  have htotPos : (0 : ℚ) < ((4 ^ η : ℕ) : ℚ) := by positivity
  have hremPos : (0 : ℚ) < ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt hc0lt
  have hnPos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  have hp0Lt1 : ((Nat.choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) < 1 :=
    (div_lt_one htotPos).mpr (by exact_mod_cast hc0lt)
  unfold NoiseDist.sparseBinomialFoldedPeak
  have hcond1 : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
  rw [ite_eq_right hcond1]
  dsimp only
  rw [choose_eq_natChoose_local]
  rw [ite_eq_right (not_le.mpr hp0Lt1)]
  set p0 : ℚ := ((Nat.choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ)
  set S := (Finset.range (2 * η + 1)).filter (fun j : ℕ => j ≠ η ∧ ((j : ℤ) - (η : ℤ) : ZMod p) = r)
  set T := (Finset.range (2 * η + 1)).filter (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r)
  have h1mp0Eq : 1 - p0 = ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) := by
    dsimp only [p0]
    rw [Nat.cast_sub hc0lt.le]
    field_simp [htotPos.ne']
  have h1mp0Pos : (0 : ℚ) < 1 - p0 := by linarith
  -- Part 1: Total folded single-coordinate probability is always ≤ 1.
  have hSsub : S ⊆ (Finset.range (2 * η + 1)).erase η := by
    intro j hj
    obtain ⟨hjR, hne, _⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨hne, hjR⟩
  have hSsumLe : ∑ j ∈ S, Nat.choose (2 * η) j ≤ 4 ^ η - Nat.choose (2 * η) η := by
    have hsumAll : ∑ j ∈ Finset.range (2 * η + 1), Nat.choose (2 * η) j = 4 ^ η := by
      rw [Nat.sum_range_choose, show 2 ^ (2 * η) = (2 ^ 2) ^ η by rw [pow_mul]]
      norm_num
    have hle1 := Finset.sum_le_sum_of_subset hSsub (f := fun j => Nat.choose (2 * η) j)
    have herase := Finset.add_sum_erase (Finset.range (2 * η + 1)) (fun j => Nat.choose (2 * η) j)
      (Finset.mem_range.mpr (by omega : η < 2 * η + 1))
    omega
  have hfracLe1 : ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
      ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) ≤ 1 :=
    (div_le_one hremPos).mpr (by exact_mod_cast hSsumLe)
  have hle1 : (if r = 0 then ((n - hw : ℕ) : ℚ) / (n : ℚ) else 0) +
      ((hw : ℚ) / (n : ℚ)) *
        (((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
          ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)) ≤ 1 := by
    have h1 : (if r = 0 then ((n - hw : ℕ) : ℚ) / (n : ℚ) else 0) ≤ ((n - hw : ℕ) : ℚ) / (n : ℚ) := by
      split_ifs
      · exact le_rfl
      · positivity
    have h2 : ((hw : ℚ) / (n : ℚ)) *
        (((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
          ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)) ≤ (hw : ℚ) / (n : ℚ) := by
      calc _ ≤ ((hw : ℚ) / (n : ℚ)) * 1 := mul_le_mul_of_nonneg_left hfracLe1 (by positivity)
        _ = (hw : ℚ) / (n : ℚ) := mul_one _
    have hsum1 : ((n - hw : ℕ) : ℚ) / (n : ℚ) + (hw : ℚ) / (n : ℚ) = 1 := by
      rw [Nat.cast_sub hhw]; field_simp [hnPos.ne']; ring
    linarith
  -- Part 2: Upper bound by `max atZero atNonzero` depending on `r = 0` vs `r ≠ 0`.
  refine le_min hle1 ?_
  by_cases hr0 : r = 0
  · subst hr0
    rw [ite_eq_left rfl]
    refine le_trans ?_ (le_max_left _ _)
    have hηMemT : η ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by simp⟩
    have hSeq : S = T.erase η := by
      ext j
      simp only [S, T, Finset.mem_filter, Finset.mem_erase]
      tauto
    have hadd := Finset.add_sum_erase T (fun j => Nat.choose (2 * η) j) hηMemT
    rw [← hSeq] at hadd
    have hSdivEq : ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
        ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) =
        (((∑ j ∈ T, Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) - p0) / (1 - p0) := by
      rw [h1mp0Eq]
      have hsubQ : ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) =
          ((∑ j ∈ T, Nat.choose (2 * η) j : ℕ) : ℚ) - ((Nat.choose (2 * η) η : ℕ) : ℚ) := by
        have haddQ : ((Nat.choose (2 * η) η : ℕ) : ℚ) + ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) =
            ((∑ j ∈ T, Nat.choose (2 * η) j : ℕ) : ℚ) := by exact_mod_cast hadd
        linarith
      dsimp only [p0]
      rw [hsubQ]
      field_simp [htotPos.ne', hremPos.ne']
    rw [hSdivEq]
    have hstep : (((∑ j ∈ T, Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) - p0) / (1 - p0) ≤
        (cbPeak - p0) / (1 - p0) :=
      div_le_div_of_nonneg_right (by linarith) h1mp0Pos.le
    have hmul := mul_le_mul_of_nonneg_left hstep (show (0 : ℚ) ≤ (hw : ℚ) / (n : ℚ) by positivity)
    linarith
  · rw [ite_eq_right hr0, zero_add]
    refine le_trans ?_ (le_max_right _ _)
    have hSeq : S = T := by
      ext j
      simp only [S, T, Finset.mem_filter]
      refine ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, ?_, h3⟩⟩
      intro heq; subst heq; simp at h3; exact hr0 h3.symm
    have hSdivEq : ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
        ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) =
        (((∑ j ∈ T, Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ)) / (1 - p0) := by
      rw [hSeq, h1mp0Eq]
      field_simp [htotPos.ne', hremPos.ne']
    rw [hSdivEq]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hcb h1mp0Pos.le) (by positivity)

/-- **`.sparseBinomial` Folded Mod-`p` (`p ≥ 2`) Single-Coordinate Peak Probability Bound**:
For EVERY `η ≥ 1`, `0 < hw ≤ n`, EVERY modulus `p ≥ 2`, and EVERY residue `r : ZMod p`, the exact
single-coordinate folded mod-`p` probability mass of `.sparseBinomial η hw` at `r` is bounded above
by `NoiseDist.sparseBinomialFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeak η)`! -/
theorem sparseBinomial_folded_mod_peak_le
    {η hw n p : ℕ} (hη : 1 ≤ η) (hn : 0 < n) (hhw0 : 0 < hw) (hhw : hw ≤ n)
    (hp : 2 ≤ p) (r : ZMod p) :
    (if r = 0 then ((n - hw : ℕ) : ℚ) / (n : ℚ) else 0) +
      ((hw : ℚ) / (n : ℚ)) *
        (((∑ j ∈ (Finset.range (2 * η + 1)).filter
            (fun j : ℕ => j ≠ η ∧ ((j : ℤ) - (η : ℤ) : ZMod p) = r),
            Nat.choose (2 * η) j : ℕ) : ℚ) /
          ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)) ≤
      NoiseDist.sparseBinomialFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeak η) :=
  sparseBinomial_folded_mod_peak_le_of_cbPeak hη hn hhw0 hhw r
    (centeredBinomial_folded_mod_peak_le hη hp r)

/-- **`.sparseBinomial` Folded Mod-`p` (`p ≥ 3`) Single-Coordinate Peak Probability Bound**:
For EVERY `η ≥ 1`, `0 < hw ≤ n`, EVERY modulus `p ≥ 3`, and EVERY residue `r : ZMod p`, the exact
single-coordinate folded mod-`p` probability mass of `.sparseBinomial η hw` at `r` is bounded above
by `NoiseDist.sparseBinomialFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeakGe3 η)`! -/
theorem sparseBinomial_folded_mod_ge3_peak_le
    {η hw n p : ℕ} (hη : 1 ≤ η) (hn : 0 < n) (hhw0 : 0 < hw) (hhw : hw ≤ n)
    (hp : 3 ≤ p) (r : ZMod p) :
    (if r = 0 then ((n - hw : ℕ) : ℚ) / (n : ℚ) else 0) +
      ((hw : ℚ) / (n : ℚ)) *
        (((∑ j ∈ (Finset.range (2 * η + 1)).filter
            (fun j : ℕ => j ≠ η ∧ ((j : ℤ) - (η : ℤ) : ZMod p) = r),
            Nat.choose (2 * η) j : ℕ) : ℚ) /
          ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)) ≤
      NoiseDist.sparseBinomialFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeakGe3 η) :=
  sparseBinomial_folded_mod_peak_le_of_cbPeak hη hn hhw0 hhw r
    (centeredBinomial_folded_mod_ge3_peak_le hη hp r)

/-! ### Subset-Sound Hypergeometric Convex Dominance & `.sparseBinomial` Folded Mod-`p` Bounds -/

private theorem abel_sum_one (d f : ℕ → ℝ) (k : ℕ) :
    let D : ℕ → ℝ := fun m => ∑ j ∈ Finset.range (m + 1), d j
    ∑ j ∈ Finset.range (k + 1), f j * d j =
      D k * f k - ∑ m ∈ Finset.range k, D m * (f (m + 1) - f m) := by
  intro D
  induction k with
  | zero =>
    simp [D]; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    have hDsucc : D (k + 1) = D k + d (k + 1) := by
      dsimp only [D]; rw [Finset.sum_range_succ]
    rw [hDsucc]
    ring

private theorem abel_sum_two (d f : ℕ → ℝ) (k' : ℕ) :
    let D : ℕ → ℝ := fun m => ∑ j ∈ Finset.range (m + 1), d j
    let S : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), D i
    ∑ j ∈ Finset.range (k' + 2), f j * d j =
      D (k' + 1) * f (k' + 1) - S k' * (f (k' + 1) - f k') +
        ∑ m ∈ Finset.range k', S m * (f (m + 2) - 2 * f (m + 1) + f m) := by
  intro D S
  have h1 := abel_sum_one d f (k' + 1)
  have h2 := abel_sum_one D (fun m => f (m + 1) - f m) k'
  have hrew : ∑ m ∈ Finset.range (k' + 1), D m * (f (m + 1) - f m) =
      ∑ m ∈ Finset.range (k' + 1), (f (m + 1) - f m) * D m :=
    Finset.sum_congr rfl (fun m _ => mul_comm _ _)
  have hrew2 : ∑ m ∈ Finset.range k', S m * ((f (m + 2) - f (m + 1)) - (f (m + 1) - f m)) =
      ∑ m ∈ Finset.range k', S m * (f (m + 2) - 2 * f (m + 1) + f m) :=
    Finset.sum_congr rfl (fun m _ => by ring)
  dsimp only [D, S] at h1 h2 hrew hrew2 ⊢
  rw [h1, hrew, h2, hrew2]
  ring

private theorem hypergeom_pmf_sum_eq_one {n h k : ℕ} (hh : h ≤ n) (hk : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose h j * Nat.choose (n - h) (k - j) : ℕ) : ℝ) / (Nat.choose n k : ℝ) = 1 := by
  have hdenPos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [← Finset.sum_div, div_eq_one_iff_eq hdenPos.ne']
  have hvand : ∑ j ∈ Finset.range (k + 1), Nat.choose h j * Nat.choose (n - h) (k - j) =
      Nat.choose n k := by
    have hv := Nat.add_choose_eq h (n - h) k
    rw [Nat.add_sub_cancel' hh] at hv
    rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose h i * Nat.choose (n - h) j)]
  exact_mod_cast hvand

private theorem hypergeom_pmf_mean_eq {n h k : ℕ} (hn : 0 < n) (hh : h ≤ n) (hk : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1),
      (j : ℝ) * (((Nat.choose h j * Nat.choose (n - h) (k - j) : ℕ) : ℝ) / (Nat.choose n k : ℝ)) =
      (k : ℝ) * ((h : ℝ) / (n : ℝ)) := by
  cases k with
  | zero => simp
  | succ k' =>
    cases h with
    | zero =>
      simp only [Nat.cast_zero, zero_div, mul_zero]
      refine Finset.sum_eq_zero fun j hj => ?_
      cases j with
      | zero => simp
      | succ j' => simp
    | succ h' =>
      have hdenPos : (0 : ℝ) < (Nat.choose n (k' + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
      have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
      have hterm : ∀ j ∈ Finset.range (k' + 1),
          ((j + 1 : ℕ) : ℝ) *
            (((Nat.choose (h' + 1) (j + 1) * Nat.choose (n - (h' + 1)) (k' + 1 - (j + 1)) : ℕ) : ℝ) /
              (Nat.choose n (k' + 1) : ℝ)) =
          ((h' + 1 : ℕ) : ℝ) *
            (((Nat.choose h' j * Nat.choose (n - (h' + 1)) (k' - j) : ℕ) : ℝ) /
              (Nat.choose n (k' + 1) : ℝ)) := by
        intro j _
        have hstep : Nat.choose (h' + 1) (j + 1) * (j + 1) = Nat.choose h' j * (h' + 1) := by
          have := Nat.add_one_mul_choose_eq h' j
          linarith
        have hstepR : (Nat.choose (h' + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
            (Nat.choose h' j : ℝ) * ((h' + 1 : ℕ) : ℝ) := by exact_mod_cast hstep
        have hsub : k' + 1 - (j + 1) = k' - j := by omega
        rw [hsub]
        push_cast
        have hmul : ((j : ℝ) + 1) * (Nat.choose (h' + 1) (j + 1) : ℝ) =
            ((h' : ℝ) + 1) * (Nat.choose h' j : ℝ) := by
          have hstepR' : (Nat.choose (h' + 1) (j + 1) : ℝ) * ((j : ℝ) + 1) =
              (Nat.choose h' j : ℝ) * ((h' : ℝ) + 1) := by simpa using hstepR
          linarith
        calc ((j : ℝ) + 1) * ((Nat.choose (h' + 1) (j + 1) : ℝ) * (Nat.choose (n - (h' + 1)) (k' - j) : ℝ) /
                (Nat.choose n (k' + 1) : ℝ))
            = (((j : ℝ) + 1) * (Nat.choose (h' + 1) (j + 1) : ℝ)) * (Nat.choose (n - (h' + 1)) (k' - j) : ℝ) /
                (Nat.choose n (k' + 1) : ℝ) := by ring
          _ = (((h' : ℝ) + 1) * (Nat.choose h' j : ℝ)) * (Nat.choose (n - (h' + 1)) (k' - j) : ℝ) /
                (Nat.choose n (k' + 1) : ℝ) := by rw [hmul]
          _ = ((h' : ℝ) + 1) * ((Nat.choose h' j : ℝ) * (Nat.choose (n - (h' + 1)) (k' - j) : ℝ) /
                (Nat.choose n (k' + 1) : ℝ)) := by ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Finset.sum_div]
      have hvand : ∑ j ∈ Finset.range (k' + 1), Nat.choose h' j * Nat.choose (n - (h' + 1)) (k' - j) =
          Nat.choose (n - 1) k' := by
        have hv := Nat.add_choose_eq h' (n - (h' + 1)) k'
        have haddEq : h' + (n - (h' + 1)) = n - 1 := by omega
        rw [haddEq] at hv
        rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => Nat.choose h' i * Nat.choose (n - (h' + 1)) j)]
      have hvandR : ∑ j ∈ Finset.range (k' + 1),
          ((Nat.choose h' j * Nat.choose (n - (h' + 1)) (k' - j) : ℕ) : ℝ) =
          (Nat.choose (n - 1) k' : ℝ) := by exact_mod_cast hvand
      rw [hvandR]
      have hnk : Nat.choose n (k' + 1) * (k' + 1) = Nat.choose (n - 1) k' * n := by
        cases n with
        | zero => omega
        | succ n' =>
          have := Nat.add_one_mul_choose_eq n' k'
          simp only [Nat.add_sub_cancel]
          linarith
      have hnkR : (Nat.choose n (k' + 1) : ℝ) * ((k' + 1 : ℕ) : ℝ) =
          (Nat.choose (n - 1) k' : ℝ) * (n : ℝ) := by exact_mod_cast hnk
      field_simp [hdenPos.ne', hnPos.ne']
      nlinarith [hnkR]

private theorem binom_pmf_sum_eq_one (k : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * q ^ j * (1 - q) ^ (k - j) = 1 := by
  have h := add_pow q (1 - q) k
  rw [add_sub_cancel, one_pow] at h
  calc ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * q ^ j * (1 - q) ^ (k - j)
      = ∑ m ∈ Finset.range (k + 1), q ^ m * (1 - q) ^ (k - m) * (Nat.choose k m : ℝ) :=
        Finset.sum_congr rfl fun _ _ => by ring
    _ = 1 := h.symm

private theorem binom_pmf_pow_sum_eq (k : ℕ) (q c : ℝ) :
    ∑ j ∈ Finset.range (k + 1),
      ((Nat.choose k j : ℝ) * q ^ j * (1 - q) ^ (k - j)) * c ^ j =
      (1 - q + q * c) ^ k := by
  have h := add_pow (q * c) (1 - q) k
  rw [show q * c + (1 - q) = 1 - q + q * c by ring] at h
  rw [h]
  refine Finset.sum_congr rfl fun j _ => by rw [mul_pow]; ring

private theorem binom_pmf_mean_eq (k : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (k + 1),
      (j : ℝ) * ((Nat.choose k j : ℝ) * q ^ j * (1 - q) ^ (k - j)) = (k : ℝ) * q := by
  cases k with
  | zero => simp
  | succ k' =>
    rw [Finset.sum_range_succ', Nat.cast_zero, zero_mul, add_zero]
    have hterm : ∀ j ∈ Finset.range (k' + 1),
        ((j + 1 : ℕ) : ℝ) * ((Nat.choose (k' + 1) (j + 1) : ℝ) * q ^ (j + 1) * (1 - q) ^ (k' + 1 - (j + 1))) =
        (((k' + 1 : ℕ) : ℝ) * q) * ((Nat.choose k' j : ℝ) * q ^ j * (1 - q) ^ (k' - j)) := by
      intro j _
      have hstep : Nat.choose (k' + 1) (j + 1) * (j + 1) = Nat.choose k' j * (k' + 1) := by
        have := Nat.add_one_mul_choose_eq k' j
        linarith
      have hstepR : (Nat.choose (k' + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          (Nat.choose k' j : ℝ) * ((k' + 1 : ℕ) : ℝ) := by exact_mod_cast hstep
      have hsub : k' + 1 - (j + 1) = k' - j := by omega
      rw [hsub, pow_succ]
      calc ((j + 1 : ℕ) : ℝ) * ((Nat.choose (k' + 1) (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (k' - j))
          = ((Nat.choose (k' + 1) (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (q ^ j * q * (1 - q) ^ (k' - j)) := by ring
        _ = ((Nat.choose k' j : ℝ) * ((k' + 1 : ℕ) : ℝ)) * (q ^ j * q * (1 - q) ^ (k' - j)) := by rw [hstepR]
        _ = (((k' + 1 : ℕ) : ℝ) * q) * ((Nat.choose k' j : ℝ) * q ^ j * (1 - q) ^ (k' - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, binom_pmf_sum_eq_one, mul_one]

private theorem hypergeom_pow_sum_le_binom {n h k : ℕ} (hn : 0 < n) (hh : h ≤ n) (hk : k ≤ n)
    {c : ℝ} (hc0 : 0 ≤ c) :
    ∑ j ∈ Finset.range (k + 1),
      (((Nat.choose h j * Nat.choose (n - h) (k - j) : ℕ) : ℝ) / (Nat.choose n k : ℝ)) * c ^ j ≤
      (1 - (h : ℝ) / (n : ℝ) + ((h : ℝ) / (n : ℝ)) * c) ^ k := by
  by_cases hh0 : h = 0
  · subst hh0
    simp only [Nat.cast_zero, zero_div, sub_zero, zero_mul, add_zero, one_pow, Nat.sub_zero]
    rw [Finset.sum_eq_single 0]
    · have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
      simp [div_self hpos.ne']
    · intro j _ hj0
      cases j with
      | zero => exact absurd rfl hj0
      | succ j' => simp
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
  by_cases hhn : h = n
  · rw [hhn]
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [div_self hnPos.ne', sub_self, zero_add, one_mul, Nat.sub_self]
    rw [Finset.sum_eq_single k]
    · have hpos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
      simp [div_self hpos.ne']
    · intro j hj hjk
      have hjLt : j < k := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) hjk
      have hkjPos : 0 < k - j := by omega
      rw [Nat.choose_eq_zero_of_lt hkjPos]; simp
    · intro hkMem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hkMem
  cases k with
  | zero => simp
  | succ k' =>
    set k := k' + 1
    have hh1 : 1 ≤ h := by omega
    have hhLt : h < n := by omega
    set q : ℝ := (h : ℝ) / (n : ℝ)
    have hnPos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hqPos : 0 < q := div_pos (Nat.cast_pos.mpr (by omega)) hnPos
    have h1mqPos : 0 < 1 - q := by
      dsimp only [q]
      rw [sub_pos, div_lt_one hnPos]
      exact_mod_cast hhLt
    have hdenPos : (0 : ℝ) < (Nat.choose n k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
    let p : ℕ → ℝ := fun j =>
      ((Nat.choose h j * Nat.choose (n - h) (k - j) : ℕ) : ℝ) / (Nat.choose n k : ℝ)
    let b : ℕ → ℝ := fun j => (Nat.choose k j : ℝ) * q ^ j * (1 - q) ^ (k - j)
    let d : ℕ → ℝ := fun j => p j - b j
    let r : ℕ → ℝ := fun j => p j / b j
    let D : ℕ → ℝ := fun m => ∑ j ∈ Finset.range (m + 1), d j
    let S : ℕ → ℝ := fun m => ∑ i ∈ Finset.range (m + 1), D i
    have hbPos : ∀ j, j ≤ k → 0 < b j := fun j hj => by
      dsimp only [b]
      exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hj)) (pow_pos hqPos j))
        (pow_pos h1mqPos (k - j))
    have hpNn : ∀ j, 0 ≤ p j := fun j => by dsimp only [p]; positivity
    have hrNn : ∀ j, j ≤ k → 0 ≤ r j := fun j hj => div_nonneg (hpNn j) (hbPos j hj).le
    have hstepIdentity : ∀ j, j < k → j < h → k - j ≤ n - h →
        (p j ≤ p (j + 1) * (b j / b (j + 1)) ↔ n * j ≤ h * (k - 1)) ∧
        (p (j + 1) * (b j / b (j + 1)) ≤ p j ↔ h * (k - 1) ≤ n * j) := by
      intro j hjk hjh hkj
      have hb1 : 0 < b j := hbPos j (by omega)
      have hb2 : 0 < b (j + 1) := hbPos (j + 1) (by omega)
      have hsub1 : k - (j + 1) + 1 = k - j := by omega
      have hpow1 : (1 - q) ^ (k - j) = (1 - q) ^ (k - (j + 1)) * (1 - q) := by
        rw [← pow_succ, hsub1]
      have hpow2 : q ^ (j + 1) = q ^ j * q := pow_succ q j
      -- Exact cross-multiplied comparison `p j * b (j + 1)` vs `p (j + 1) * b j`:
      have hscalePos : 0 < (Nat.choose n k : ℝ) * ((j + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) * (n : ℝ) := by
        have hkjp : (0 : ℝ) < ((k - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        positivity
      have hcommonPos : 0 < (Nat.choose h j : ℝ) * (Nat.choose (n - h) (k - (j + 1)) : ℝ) *
          (Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ) * q ^ j * (1 - q) ^ (k - (j + 1)) := by
        have h1 : 0 < Nat.choose h j := Nat.choose_pos (by omega)
        have h2 : 0 < Nat.choose (n - h) (k - (j + 1)) := Nat.choose_pos (by omega)
        have h3 : 0 < Nat.choose k j := Nat.choose_pos (by omega)
        have h4 : 0 < k - j := by omega
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (Nat.cast_pos.mpr h1)
          (Nat.cast_pos.mpr h2)) (Nat.cast_pos.mpr h3)) (Nat.cast_pos.mpr h4))
          (pow_pos hqPos j)) (pow_pos h1mqPos (k - (j + 1)))
      have hcH : (Nat.choose h (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          (Nat.choose h j : ℝ) * ((h - j : ℕ) : ℝ) := by
        exact_mod_cast (by have := Nat.choose_succ_right_eq h j; linarith :
          Nat.choose h (j + 1) * (j + 1) = Nat.choose h j * (h - j))
      have hcK : (Nat.choose k (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
          (Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ) := by
        exact_mod_cast (by have := Nat.choose_succ_right_eq k j; linarith :
          Nat.choose k (j + 1) * (j + 1) = Nat.choose k j * (k - j))
      have hcNH : (Nat.choose (n - h) (k - j) : ℝ) * ((k - j : ℕ) : ℝ) =
          (Nat.choose (n - h) (k - (j + 1)) : ℝ) * ((n - h - (k - (j + 1)) : ℕ) : ℝ) := by
        have h0 := Nat.choose_succ_right_eq (n - h) (k - (j + 1))
        rw [hsub1] at h0
        exact_mod_cast (by linarith :
          Nat.choose (n - h) (k - j) * (k - j) =
            Nat.choose (n - h) (k - (j + 1)) * (n - h - (k - (j + 1))))
      have hqn : q * (n : ℝ) = (h : ℝ) := div_mul_cancel₀ _ hnPos.ne'
      have h1mqn : (1 - q) * (n : ℝ) = ((n - h : ℕ) : ℝ) := by
        dsimp only [q]; rw [Nat.cast_sub hh]; field_simp [hnPos.ne']
      have hLHS : p j * b (j + 1) * ((Nat.choose n k : ℝ) * ((j + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) * (n : ℝ)) =
          ((Nat.choose h j : ℝ) * (Nat.choose (n - h) (k - (j + 1)) : ℝ) *
            (Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ) * q ^ j * (1 - q) ^ (k - (j + 1))) *
          ((h : ℝ) * ((n - h - (k - (j + 1)) : ℕ) : ℝ)) := by
        dsimp only [p, b]
        rw [Nat.cast_mul, hpow2]
        calc (Nat.choose h j : ℝ) * (Nat.choose (n - h) (k - j) : ℝ) / (Nat.choose n k : ℝ) *
              ((Nat.choose k (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (k - (j + 1))) *
              ((Nat.choose n k : ℝ) * ((j + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) * (n : ℝ))
            = ((Nat.choose h j : ℝ) * ((Nat.choose (n - h) (k - j) : ℝ) * ((k - j : ℕ) : ℝ)) *
                ((Nat.choose k (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * q ^ j * (q * (n : ℝ)) *
                (1 - q) ^ (k - (j + 1))) * ((Nat.choose n k : ℝ) / (Nat.choose n k : ℝ)) := by ring
          _ = (Nat.choose h j : ℝ) * ((Nat.choose (n - h) (k - (j + 1)) : ℝ) * ((n - h - (k - (j + 1)) : ℕ) : ℝ)) *
                ((Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ)) * q ^ j * (h : ℝ) *
                (1 - q) ^ (k - (j + 1)) * 1 := by rw [hcNH, hcK, hqn, div_self hdenPos.ne']
          _ = _ := by ring
      have hRHS : p (j + 1) * b j * ((Nat.choose n k : ℝ) * ((j + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) * (n : ℝ)) =
          ((Nat.choose h j : ℝ) * (Nat.choose (n - h) (k - (j + 1)) : ℝ) *
            (Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ) * q ^ j * (1 - q) ^ (k - (j + 1))) *
          (((h - j : ℕ) : ℝ) * ((n - h : ℕ) : ℝ)) := by
        dsimp only [p, b]
        rw [Nat.cast_mul, hpow1]
        calc (Nat.choose h (j + 1) : ℝ) * (Nat.choose (n - h) (k - (j + 1)) : ℝ) / (Nat.choose n k : ℝ) *
              ((Nat.choose k j : ℝ) * q ^ j * ((1 - q) ^ (k - (j + 1)) * (1 - q))) *
              ((Nat.choose n k : ℝ) * ((j + 1 : ℕ) : ℝ) * ((k - j : ℕ) : ℝ) * (n : ℝ))
            = (((Nat.choose h (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (Nat.choose (n - h) (k - (j + 1)) : ℝ) *
                (Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ) * q ^ j * (1 - q) ^ (k - (j + 1)) *
                ((1 - q) * (n : ℝ))) * ((Nat.choose n k : ℝ) / (Nat.choose n k : ℝ)) := by ring
          _ = ((Nat.choose h j : ℝ) * ((h - j : ℕ) : ℝ)) * (Nat.choose (n - h) (k - (j + 1)) : ℝ) *
                (Nat.choose k j : ℝ) * ((k - j : ℕ) : ℝ) * q ^ j * (1 - q) ^ (k - (j + 1)) *
                ((n - h : ℕ) : ℝ) * 1 := by rw [hcH, h1mqn, div_self hdenPos.ne']
          _ = _ := by ring
      have hiff1 : p j ≤ p (j + 1) * (b j / b (j + 1)) ↔
          (h : ℝ) * ((n - h - (k - (j + 1)) : ℕ) : ℝ) ≤ ((h - j : ℕ) : ℝ) * ((n - h : ℕ) : ℝ) := by
        rw [← mul_div_assoc, le_div_iff₀ hb2]
        constructor
        · intro hle
          have hm := mul_le_mul_of_nonneg_right hle hscalePos.le
          rw [hLHS, hRHS] at hm
          exact le_of_mul_le_mul_left hm hcommonPos
        · intro hle
          have hm := mul_le_mul_of_nonneg_left hle hcommonPos.le
          rw [← hLHS, ← hRHS] at hm
          exact le_of_mul_le_mul_right hm hscalePos
      have hiff2 : p (j + 1) * (b j / b (j + 1)) ≤ p j ↔
          ((h - j : ℕ) : ℝ) * ((n - h : ℕ) : ℝ) ≤ (h : ℝ) * ((n - h - (k - (j + 1)) : ℕ) : ℝ) := by
        rw [← mul_div_assoc, div_le_iff₀ hb2]
        constructor
        · intro hle
          have hm := mul_le_mul_of_nonneg_right hle hscalePos.le
          rw [hLHS, hRHS] at hm
          exact le_of_mul_le_mul_left hm hcommonPos
        · intro hle
          have hm := mul_le_mul_of_nonneg_left hle hcommonPos.le
          rw [← hLHS, ← hRHS] at hm
          exact le_of_mul_le_mul_right hm hscalePos
      have h1 : (h : ℝ) * ((n - h - (k - (j + 1)) : ℕ) : ℝ) =
          (h : ℝ) * ((n : ℝ) - (h : ℝ) - ((k - 1 : ℕ) : ℝ) + (j : ℝ)) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub hh, Nat.cast_sub (by omega)]
        have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hk1]; push_cast; ring
      have h2 : ((h - j : ℕ) : ℝ) * ((n - h : ℕ) : ℝ) = ((h : ℝ) - (j : ℝ)) * ((n : ℝ) - (h : ℝ)) := by
        rw [Nat.cast_sub hjh.le, Nat.cast_sub hh]
      have hdiffAlg :
          ((h : ℝ) - (j : ℝ)) * ((n : ℝ) - (h : ℝ)) -
          (h : ℝ) * ((n : ℝ) - (h : ℝ) - ((k - 1 : ℕ) : ℝ) + (j : ℝ)) =
          (h : ℝ) * ((k - 1 : ℕ) : ℝ) - (n : ℝ) * (j : ℝ) := by ring
      have hnatEq : ((h : ℝ) * ((n - h - (k - (j + 1)) : ℕ) : ℝ) ≤ ((h - j : ℕ) : ℝ) * ((n - h : ℕ) : ℝ)) ↔
          n * j ≤ h * (k - 1) := by
        rw [h1, h2]
        constructor
        · intro hle
          have : (n : ℝ) * (j : ℝ) ≤ (h : ℝ) * ((k - 1 : ℕ) : ℝ) := by linarith
          exact_mod_cast this
        · intro hle
          have : (n : ℝ) * (j : ℝ) ≤ (h : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
      have hnatEq2 : (((h - j : ℕ) : ℝ) * ((n - h : ℕ) : ℝ) ≤ (h : ℝ) * ((n - h - (k - (j + 1)) : ℕ) : ℝ)) ↔
          h * (k - 1) ≤ n * j := by
        rw [h1, h2]
        constructor
        · intro hle
          have : (h : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (j : ℝ) := by linarith
          exact_mod_cast this
        · intro hle
          have : (h : ℝ) * ((k - 1 : ℕ) : ℝ) ≤ (n : ℝ) * (j : ℝ) := by exact_mod_cast hle
          linarith
      exact ⟨hiff1.trans hnatEq, hiff2.trans hnatEq2⟩
    set j₀ : ℕ := min k (h * (k - 1) / n + 1)
    have hrIncStep : ∀ j, j < j₀ → r j ≤ r (j + 1) := by
      intro j hj
      have hjk : j < k := lt_of_lt_of_le hj (min_le_left _ _)
      have hjDiv : j ≤ h * (k - 1) / n := by
        have := lt_of_lt_of_le hj (min_le_right _ _)
        omega
      have hnj : n * j ≤ h * (k - 1) := le_trans (Nat.mul_le_mul_left n hjDiv) (Nat.mul_div_le _ _)
      have hjh : j < h := by
        have hk1Lt : k - 1 < n := by omega
        have hlt1 : h * (k - 1) < h * n := Nat.mul_lt_mul_of_pos_left hk1Lt (by omega)
        have h1 : n * j < n * h := by linarith
        exact Nat.lt_of_mul_lt_mul_left h1
      by_cases hkj : k - j ≤ n - h
      · have hle := ((hstepIdentity j hjk hjh hkj).1).mpr hnj
        dsimp only [r]
        have hb1 := hbPos j (by omega)
        have hb2 := hbPos (j + 1) (by omega)
        rw [div_le_div_iff₀ hb1 hb2]
        rw [← mul_div_assoc, le_div_iff₀ hb2] at hle
        exact hle
      · have hp0 : p j = 0 := by
          dsimp only [p]; rw [Nat.choose_eq_zero_of_lt (by omega : n - h < k - j)]; simp
        have hr0 : r j = 0 := by dsimp only [r]; rw [hp0, zero_div]
        rw [hr0]; exact hrNn (j + 1) (by omega)
    have hrDecStep : ∀ j, j₀ ≤ j → j < k → r (j + 1) ≤ r j := by
      intro j hj0 hjk
      have hjDiv : h * (k - 1) / n < j := by
        have hminEq : j₀ = h * (k - 1) / n + 1 := by
          dsimp only [j₀] at hj0 ⊢
          by_cases hle : k ≤ h * (k - 1) / n + 1
          · rw [min_eq_left hle] at hj0; omega
          · exact min_eq_right (le_of_not_ge hle)
        omega
      have hnj : h * (k - 1) < n * j := by
        have h1 : h * (k - 1) / n + 1 ≤ j := hjDiv
        have h2 : h * (k - 1) < n * (h * (k - 1) / n + 1) := by
          have := Nat.div_add_mod (h * (k - 1)) n
          have := Nat.mod_lt (h * (k - 1)) hn
          nlinarith
        exact lt_of_lt_of_le h2 (Nat.mul_le_mul_left n h1)
      have hkj : k - j ≤ n - h := by
        by_contra hgt
        push Not at hgt
        have hleZ : (n : ℤ) * (j : ℤ) ≤ (h : ℤ) * ((k - 1 : ℕ) : ℤ) := by
          have h1 : (n : ℤ) + (j : ℤ) + 1 ≤ (k : ℤ) + (h : ℤ) := by omega
          have h2 : (1 : ℤ) ≤ (n : ℤ) - (h : ℤ) := by omega
          have h3 : (0 : ℤ) ≤ (n : ℤ) - (k : ℤ) := by omega
          have h4 : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
          rw [h4]; nlinarith
        have hleN : n * j ≤ h * (k - 1) := by exact_mod_cast hleZ
        omega
      by_cases hjh : j < h
      · have hle := ((hstepIdentity j hjk hjh hkj).2).mpr hnj.le
        dsimp only [r]
        have hb1 := hbPos j (by omega)
        have hb2 := hbPos (j + 1) (by omega)
        rw [div_le_div_iff₀ hb2 hb1]
        rw [← mul_div_assoc, div_le_iff₀ hb2] at hle
        exact hle
      · have hp1 : p (j + 1) = 0 := by
          dsimp only [p]; rw [Nat.choose_eq_zero_of_lt (by omega : h < j + 1)]; simp
        have hr1 : r (j + 1) = 0 := by dsimp only [r]; rw [hp1, zero_div]
        rw [hr1]; exact hrNn j (by omega)
    have hrInc : ∀ a b, a ≤ b → b ≤ j₀ → r a ≤ r b := by
      intro a b hab hbj
      induction hdiff : b - a generalizing a with
      | zero =>
        have : a = b := by omega
        subst this; exact le_rfl
      | succ m ih =>
        exact le_trans (hrIncStep a (by omega)) (ih (a + 1) (by omega) (by omega))
    have hrDec : ∀ a b, j₀ ≤ a → a ≤ b → b ≤ k → r b ≤ r a := by
      intro a b hja hab hbk
      induction hdiff : b - a generalizing a with
      | zero =>
        have : a = b := by omega
        subst this; exact le_rfl
      | succ m ih =>
        exact le_trans (ih (a + 1) (by omega) (by omega) (by omega)) (hrDecStep a hja (by omega))
    have hDk : D k = 0 := by
      dsimp only [D, d]
      rw [Finset.sum_sub_distrib, hypergeom_pmf_sum_eq_one hh hk, binom_pmf_sum_eq_one, sub_self]
    have hSk : S k' = 0 := by
      have hab := abel_sum_one d (fun j => (j : ℝ)) k
      dsimp only at hab
      have hdiff1 : ∀ m ∈ Finset.range k,
          (∑ j ∈ Finset.range (m + 1), d j) * (((m + 1 : ℕ) : ℝ) - (m : ℝ)) = D m := by
        intro m _
        dsimp only [D]; push_cast; ring
      rw [Finset.sum_congr rfl hdiff1] at hab
      have hmeanD : ∑ j ∈ Finset.range (k + 1), (j : ℝ) * d j = 0 := by
        have hrew : ∑ j ∈ Finset.range (k + 1), (j : ℝ) * d j =
            (∑ j ∈ Finset.range (k + 1), (j : ℝ) * p j) -
            (∑ j ∈ Finset.range (k + 1), (j : ℝ) * b j) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by dsimp only [d]; ring
        rw [hrew, hypergeom_pmf_mean_eq hn hh hk, binom_pmf_mean_eq k q, sub_self]
      change ∑ i ∈ Finset.range k, D i = 0
      dsimp only [D] at hDk hab ⊢
      rw [hDk, hmeanD, zero_mul, zero_sub] at hab
      linarith
    have hnoRev : ∀ m₁ m₂, m₁ < m₂ → m₂ < k → ¬ (0 < D m₁ ∧ D m₂ < 0) := by
      intro m₁ m₂ h12 h2k ⟨hpos1, hneg2⟩
      have hexA : ∃ a ∈ Finset.range (m₁ + 1), 0 < d a := by
        by_contra hall
        push Not at hall
        have hle : D m₁ ≤ 0 := Finset.sum_nonpos hall
        linarith
      have hDsub : D m₂ - D m₁ = ∑ j ∈ Finset.Ico (m₁ + 1) (m₂ + 1), d j := by
        dsimp only [D]
        have := Finset.sum_range_add_sum_Ico d (show m₁ + 1 ≤ m₂ + 1 by omega)
        linarith
      have hexB : ∃ x ∈ Finset.Ico (m₁ + 1) (m₂ + 1), d x < 0 := by
        by_contra hall
        push Not at hall
        have hge : 0 ≤ D m₂ - D m₁ := by rw [hDsub]; exact Finset.sum_nonneg hall
        linarith
      have hDtail : D k - D m₂ = ∑ j ∈ Finset.Ico (m₂ + 1) (k + 1), d j := by
        dsimp only [D]
        have := Finset.sum_range_add_sum_Ico d (show m₂ + 1 ≤ k + 1 by omega)
        linarith
      have hexC : ∃ z ∈ Finset.Ico (m₂ + 1) (k + 1), 0 < d z := by
        by_contra hall
        push Not at hall
        have hle : D k - D m₂ ≤ 0 := by rw [hDtail]; exact Finset.sum_nonpos hall
        linarith
      rcases hexA with ⟨a, haM, hda⟩
      rcases hexB with ⟨x, hxM, hdx⟩
      rcases hexC with ⟨z, hzM, hdz⟩
      have haLe : a ≤ m₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp haM)
      have hxBnd := Finset.mem_Ico.mp hxM
      have hzBnd := Finset.mem_Ico.mp hzM
      have hra : 1 < r a := by
        dsimp only [r]; rw [one_lt_div (hbPos a (by omega))]; dsimp only [d] at hda; linarith
      have hrx : r x < 1 := by
        dsimp only [r]; rw [div_lt_one (hbPos x (by omega))]; dsimp only [d] at hdx; linarith
      have hrz : 1 < r z := by
        dsimp only [r]; rw [one_lt_div (hbPos z (by omega))]; dsimp only [d] at hdz; linarith
      by_cases hxj : x ≤ j₀
      · have := hrInc a x (by omega) hxj
        linarith
      · have := hrDec x z (by omega) (by omega) (by omega)
        linarith
    have hSnonpos : ∀ m, m < k → S m ≤ 0 := by
      intro m hmk
      by_cases hall : ∀ i ≤ m, D i ≤ 0
      · exact Finset.sum_nonpos fun i hi => hall i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      · push Not at hall
        rcases hall with ⟨i, him, hDiPos⟩
        have htail : S k' - S m = ∑ j ∈ Finset.Ico (m + 1) k, D j := by
          dsimp only [S]
          have := Finset.sum_range_add_sum_Ico D (show m + 1 ≤ k by omega)
          linarith
        have htailNn : 0 ≤ ∑ j ∈ Finset.Ico (m + 1) k, D j := by
          refine Finset.sum_nonneg fun j hj => ?_
          have hjb := Finset.mem_Ico.mp hj
          by_contra hneg
          push Not at hneg
          exact hnoRev i j (by omega) hjb.2 ⟨hDiPos, hneg⟩
        linarith
    -- Apply double Abel summation to `f j = c ^ j`, whose second difference is `c ^ m * (1 - c) ^ 2 ≥ 0`!
    have hsumD : ∑ j ∈ Finset.range (k + 1), c ^ j * d j ≤ 0 := by
      have hab2 := abel_sum_two d (fun j => c ^ j) k'
      change ∑ j ∈ Finset.range (k' + 2), c ^ j * d j ≤ 0
      dsimp only [D, S] at hDk hSk hab2 hSnonpos
      rw [hab2, hDk, hSk, zero_mul, zero_mul, sub_zero, zero_add]
      refine Finset.sum_nonpos fun m hm => ?_
      have hmk : m < k := lt_trans (Finset.mem_range.mp hm) (Nat.lt_succ_self k')
      have hsecNn : 0 ≤ c ^ (m + 2) - 2 * c ^ (m + 1) + c ^ m := by
        have hfac : c ^ (m + 2) - 2 * c ^ (m + 1) + c ^ m = c ^ m * (1 - c) ^ 2 := by ring
        rw [hfac]
        exact mul_nonneg (pow_nonneg hc0 m) (sq_nonneg _)
      exact mul_nonpos_of_nonpos_of_nonneg (hSnonpos m hmk) hsecNn
    have hdiffEq :
        (∑ j ∈ Finset.range (k + 1), p j * c ^ j) -
        (∑ j ∈ Finset.range (k + 1), b j * c ^ j) =
        ∑ j ∈ Finset.range (k + 1), c ^ j * d j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by dsimp only [d]; ring
    rw [← binom_pmf_pow_sum_eq k q c]
    linarith

private theorem choose_hypergeom_symm {n hw k j : ℕ} (hhw : hw ≤ n) (hk : k ≤ n) (hj : j ≤ k) :
    (if j ≤ hw then Nat.choose k j * Nat.choose (n - k) (hw - j) else 0) * Nat.choose n k =
      Nat.choose hw j * Nat.choose (n - hw) (k - j) * Nat.choose n hw := by
  by_cases hjhw : j ≤ hw
  · rw [ite_eq_left hjhw]
    by_cases hsum : hw - j ≤ n - k
    · have hkj : k - j ≤ n - hw := by omega
      have hremEq : n - k - (hw - j) = n - hw - (k - j) := by omega
      set F : ℕ := j.factorial * (k - j).factorial * (hw - j).factorial *
        (n - k - (hw - j)).factorial * k.factorial * (n - k).factorial *
        hw.factorial * (n - hw).factorial
      have hFpos : 0 < F := by
        dsimp only [F]
        exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (mul_pos
          (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _))
          (Nat.factorial_pos _)) (Nat.factorial_pos _)) (Nat.factorial_pos _))
          (Nat.factorial_pos _)) (Nat.factorial_pos _)
      apply Nat.eq_of_mul_eq_mul_right hFpos
      have h1 := Nat.choose_mul_factorial_mul_factorial hj
      have h2 := Nat.choose_mul_factorial_mul_factorial hsum
      have h3 := Nat.choose_mul_factorial_mul_factorial hk
      have h4 := Nat.choose_mul_factorial_mul_factorial hjhw
      have h5 := Nat.choose_mul_factorial_mul_factorial hkj
      have h6 := Nat.choose_mul_factorial_mul_factorial hhw
      rw [← hremEq] at h5
      dsimp only [F]
      calc Nat.choose k j * Nat.choose (n - k) (hw - j) * Nat.choose n k *
            (j.factorial * (k - j).factorial * (hw - j).factorial * (n - k - (hw - j)).factorial *
              k.factorial * (n - k).factorial * hw.factorial * (n - hw).factorial)
          = (Nat.choose k j * j.factorial * (k - j).factorial) *
            (Nat.choose (n - k) (hw - j) * (hw - j).factorial * (n - k - (hw - j)).factorial) *
            (Nat.choose n k * k.factorial * (n - k).factorial) *
            (hw.factorial * (n - hw).factorial) := by ring
        _ = k.factorial * (n - k).factorial * n.factorial * (hw.factorial * (n - hw).factorial) := by
            rw [h1, h2, h3]
        _ = (Nat.choose hw j * j.factorial * (hw - j).factorial) *
            (Nat.choose (n - hw) (k - j) * (k - j).factorial * (n - k - (hw - j)).factorial) *
            (Nat.choose n hw * hw.factorial * (n - hw).factorial) *
            (k.factorial * (n - k).factorial) := by rw [h4, h5, h6]; ring
        _ = Nat.choose hw j * Nat.choose (n - hw) (k - j) * Nat.choose n hw *
            (j.factorial * (k - j).factorial * (hw - j).factorial * (n - k - (hw - j)).factorial *
              k.factorial * (n - k).factorial * hw.factorial * (n - hw).factorial) := by ring
    · have hkj : n - hw < k - j := by omega
      rw [Nat.choose_eq_zero_of_lt (by omega : n - k < hw - j), Nat.choose_eq_zero_of_lt hkj]
      simp
  · rw [ite_eq_right hjhw, zero_mul, Nat.choose_eq_zero_of_lt (by omega : hw < j), zero_mul, zero_mul]

/-- **Hoeffding Convex Dominance for Hypergeometric `c ^ |S ∩ I|` Expectation**:
For EVERY `n > 0`, `hw ≤ n`, EVERY coordinate subset `I : Finset (Fin n)`, and EVERY
`c ∈ [0, 1]`, the uniform hypergeometric expectation `E_{S : |S| = hw}[c ^ |S ∩ I|]` never
exceeds the i.i.d. binomial expectation `(1 - hw / n + (hw / n) · c) ^ |I|`! -/
theorem hypergeom_pow_expectation_le_binom {n hw : ℕ} (hn : 0 < n) (hhw : hw ≤ n)
    (I : Finset (Fin n)) {c : ℝ} (hc0 : 0 ≤ c) (_hc1 : c ≤ 1) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw, c ^ (S ∩ I).card) /
      (Nat.choose n hw : ℝ) ≤
      (1 - (hw : ℝ) / (n : ℝ) + ((hw : ℝ) / (n : ℝ)) * c) ^ I.card := by
  have hk : I.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw,
      (S ∩ I).card ∈ Finset.range (I.card + 1) := by
    intro S _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card Finset.inter_subset_right))
  have hfib :
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw, c ^ (S ∩ I).card =
      ∑ j ∈ Finset.range (I.card + 1),
        (((Finset.univ : Finset (Fin n)).powersetCard hw).filter
          (fun S => (S ∩ I).card = j)).card * c ^ j := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc ∑ S ∈ ((Finset.univ : Finset (Fin n)).powersetCard hw).filter (fun S => (S ∩ I).card = j),
            c ^ (S ∩ I).card
        = ∑ _S ∈ ((Finset.univ : Finset (Fin n)).powersetCard hw).filter (fun S => (S ∩ I).card = j),
            c ^ j := Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hcardFib : ∀ j ∈ Finset.range (I.card + 1),
      (((Finset.univ : Finset (Fin n)).powersetCard hw).filter (fun S => (S ∩ I).card = j)).card =
        if j ≤ hw then Nat.choose I.card j * Nat.choose (n - I.card) (hw - j) else 0 := by
    intro j _
    by_cases hjhw : j ≤ hw
    · rw [ite_eq_left hjhw]
      have hbij :
          (((Finset.univ : Finset (Fin n)).powersetCard hw).filter (fun S => (S ∩ I).card = j)).card =
            (I.powersetCard j ×ˢ (Finset.univ \ I).powersetCard (hw - j)).card := by
        refine Finset.card_nbij' (fun S => (S ∩ I, S \ I)) (fun p => p.1 ∪ p.2) ?_ ?_ ?_ ?_
        · intro S hS
          obtain ⟨hSp, hSc⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hS)
          obtain ⟨_, hShw⟩ := Finset.mem_powersetCard.mp hSp
          rw [Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
          refine ⟨⟨Finset.inter_subset_right, hSc⟩, ⟨?_, ?_⟩⟩
          · intro x hx
            rw [Finset.mem_sdiff] at hx ⊢
            exact ⟨Finset.mem_univ x, hx.2⟩
          · dsimp only
            have hpart := Finset.card_inter_add_card_sdiff S I
            omega
        · intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
          obtain ⟨h1sub, h1c⟩ := Finset.mem_powersetCard.mp h1
          obtain ⟨h2sub, h2c⟩ := Finset.mem_powersetCard.mp h2
          have hdisj : Disjoint p.1 p.2 := by
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            exact (Finset.mem_sdiff.mp (h2sub hx2)).2 (h1sub hx1)
          rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
          refine ⟨⟨Finset.subset_univ _, ?_⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, h1c, h2c]; omega
          · have hinter : (p.1 ∪ p.2) ∩ I = p.1 := by
              ext x
              simp only [Finset.mem_inter, Finset.mem_union]
              constructor
              · rintro ⟨hx1 | hx2, hxI⟩
                · exact hx1
                · exact absurd hxI (Finset.mem_sdiff.mp (h2sub hx2)).2
              · intro hx1; exact ⟨Or.inl hx1, h1sub hx1⟩
            rw [hinter, h1c]
        · intro S _
          ext x
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases hx : x ∈ I <;> simp [hx]
        · intro p hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
          obtain ⟨h1sub, _⟩ := Finset.mem_powersetCard.mp h1
          obtain ⟨h2sub, _⟩ := Finset.mem_powersetCard.mp h2
          ext x
          · simp only [Finset.mem_inter, Finset.mem_union]
            constructor
            · rintro ⟨hx1 | hx2, hxI⟩
              · exact hx1
              · exact absurd hxI (Finset.mem_sdiff.mp (h2sub hx2)).2
            · intro hx1; exact ⟨Or.inl hx1, h1sub hx1⟩
          · simp only [Finset.mem_sdiff, Finset.mem_union]
            constructor
            · rintro ⟨hx1 | hx2, hnxI⟩
              · exact absurd (h1sub hx1) hnxI
              · exact hx2
            · intro hx2; exact ⟨Or.inr hx2, (Finset.mem_sdiff.mp (h2sub hx2)).2⟩
      rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
    · rw [ite_eq_right hjhw]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro S hS hEq
      have hShw := (Finset.mem_powersetCard.mp hS).2
      have hle : (S ∩ I).card ≤ S.card := Finset.card_le_card Finset.inter_subset_left
      omega
  have hchwPos : (0 : ℝ) < (Nat.choose n hw : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hhw)
  have hckPos : (0 : ℝ) < (Nat.choose n I.card : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hrew :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw, c ^ (S ∩ I).card) /
        (Nat.choose n hw : ℝ) =
      ∑ j ∈ Finset.range (I.card + 1),
        (((Nat.choose hw j * Nat.choose (n - hw) (I.card - j) : ℕ) : ℝ) / (Nat.choose n I.card : ℝ)) *
          c ^ j := by
    rw [hfib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hcardFib j hj]
    have hsym := choose_hypergeom_symm hhw hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hsymR :
        ((if j ≤ hw then Nat.choose I.card j * Nat.choose (n - I.card) (hw - j) else 0 : ℕ) : ℝ) *
          (Nat.choose n I.card : ℝ) =
        ((Nat.choose hw j * Nat.choose (n - hw) (I.card - j) : ℕ) : ℝ) * (Nat.choose n hw : ℝ) := by
      exact_mod_cast hsym
    have hdiv :
        ((if j ≤ hw then Nat.choose I.card j * Nat.choose (n - I.card) (hw - j) else 0 : ℕ) : ℝ) /
          (Nat.choose n hw : ℝ) =
        ((Nat.choose hw j * Nat.choose (n - hw) (I.card - j) : ℕ) : ℝ) / (Nat.choose n I.card : ℝ) := by
      rw [div_eq_div_iff hchwPos.ne' hckPos.ne']
      exact hsymR
    rw [mul_div_right_comm, hdiv]
  rw [hrew]
  exact hypergeom_pow_sum_le_binom hn hhw hk hc0

/-- Conditional folded mod-`p` probability mass of a single nonzero coordinate `(Bin_η | Bin_η ≠ 0)`
at residue `r : ZMod p`. -/
noncomputable def cbNonzeroFoldedProb (η p : ℕ) (r : ZMod p) : ℝ :=
  ((∑ j ∈ (Finset.range (2 * η + 1)).filter
      (fun j : ℕ => j ≠ η ∧ ((j : ℤ) - (η : ℤ) : ZMod p) = r),
      Nat.choose (2 * η) j : ℕ) : ℝ) /
    ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℝ)

private theorem cbNonzeroFoldedProb_le_pNeq0 {η p : ℕ} {cbPeak : ℚ}
    (hη : 1 ≤ η) (r : ZMod p)
    (hcb : ((∑ j ∈ (Finset.range (2 * η + 1)).filter
        (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r),
        Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) ≤ cbPeak) :
    let p0 : ℚ := ((Nat.choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ)
    cbNonzeroFoldedProb η p r ≤ ((min (1 : ℚ) (cbPeak / (1 - p0)) : ℚ) : ℝ) := by
  intro p0
  have hc0lt : Nat.choose (2 * η) η < 4 ^ η := choose_two_mul_lt_four_pow hη
  have htotPos : (0 : ℚ) < ((4 ^ η : ℕ) : ℚ) := by positivity
  have hremPos : (0 : ℚ) < ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) := by
    exact_mod_cast Nat.sub_pos_of_lt hc0lt
  have h1mp0Eq : 1 - p0 = ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) := by
    dsimp only [p0]
    rw [Nat.cast_sub hc0lt.le]
    field_simp [htotPos.ne']
  have h1mp0Pos : (0 : ℚ) < 1 - p0 := by
    rw [h1mp0Eq]; exact div_pos hremPos htotPos
  set S := (Finset.range (2 * η + 1)).filter (fun j : ℕ => j ≠ η ∧ ((j : ℤ) - (η : ℤ) : ZMod p) = r)
  set T := (Finset.range (2 * η + 1)).filter (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r)
  have hSsubE : S ⊆ (Finset.range (2 * η + 1)).erase η := by
    intro j hj
    obtain ⟨hjR, hne, _⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨hne, hjR⟩
  have hSsumLeRem : ∑ j ∈ S, Nat.choose (2 * η) j ≤ 4 ^ η - Nat.choose (2 * η) η := by
    have hsumAll : ∑ j ∈ Finset.range (2 * η + 1), Nat.choose (2 * η) j = 4 ^ η := by
      rw [Nat.sum_range_choose, show 2 ^ (2 * η) = (2 ^ 2) ^ η by rw [pow_mul]]
      norm_num
    have hle1 := Finset.sum_le_sum_of_subset hSsubE (f := fun j => Nat.choose (2 * η) j)
    have herase := Finset.add_sum_erase (Finset.range (2 * η + 1)) (fun j => Nat.choose (2 * η) j)
      (Finset.mem_range.mpr (by omega : η < 2 * η + 1))
    omega
  have hle1Q : ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
      ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) ≤ 1 :=
    (div_le_one hremPos).mpr (by exact_mod_cast hSsumLeRem)
  have hSsubT : S ⊆ T := by
    intro j hj
    obtain ⟨hjR, _, hr⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjR, hr⟩
  have hSsumLeT : ∑ j ∈ S, Nat.choose (2 * η) j ≤ ∑ j ∈ T, Nat.choose (2 * η) j :=
    Finset.sum_le_sum_of_subset hSsubT
  have hleCbQ : ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
      ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) ≤ cbPeak / (1 - p0) := by
    rw [h1mp0Eq]
    have h1 : ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
        ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) =
        (((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ)) /
          (((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ)) := by
      field_simp [htotPos.ne', hremPos.ne']
    rw [h1]
    refine div_le_div_of_nonneg_right ?_ (div_nonneg hremPos.le htotPos.le)
    exact le_trans (div_le_div_of_nonneg_right (by exact_mod_cast hSsumLeT) htotPos.le) hcb
  have hleMinQ : ((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
      ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ) ≤ min 1 (cbPeak / (1 - p0)) :=
    le_min hle1Q hleCbQ
  have hleMinR : (((((∑ j ∈ S, Nat.choose (2 * η) j : ℕ) : ℚ) /
      ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)) : ℚ) : ℝ) ≤
      ((min (1 : ℚ) (cbPeak / (1 - p0)) : ℚ) : ℝ) := by exact_mod_cast hleMinQ
  simpa [cbNonzeroFoldedProb, S, Rat.cast_div, Rat.cast_natCast] using hleMinR

private theorem sparseBinomial_subset_folded_mod_peak_le_of_cbPeak
    {η hw n p : ℕ} {cbPeak : ℚ}
    (hη : 1 ≤ η) (hn : 0 < n) (hhw0 : 0 < hw) (hhw : hw ≤ n)
    (I : Finset (Fin n)) (r : Fin n → ZMod p)
    (hcbNn : (0 : ℚ) ≤ cbPeak)
    (hcb : ∀ i : Fin n,
      ((∑ j ∈ (Finset.range (2 * η + 1)).filter
          (fun j : ℕ => ((j : ℤ) - (η : ℤ) : ZMod p) = r i),
          Nat.choose (2 * η) j : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) ≤ cbPeak) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw,
      (∏ i ∈ I \ S, if r i = 0 then (1 : ℝ) else 0) *
      (∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i))) /
      (Nat.choose n hw : ℝ) ≤
      ((NoiseDist.sparseBinomialSubsetFoldedPeak η hw n cbPeak : ℚ) : ℝ) ^ I.card := by
  have hc0lt : Nat.choose (2 * η) η < 4 ^ η := choose_two_mul_lt_four_pow hη
  have htotPos : (0 : ℚ) < ((4 ^ η : ℕ) : ℚ) := by positivity
  have hp0Lt1 : ((Nat.choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ) < 1 :=
    (div_lt_one htotPos).mpr (by exact_mod_cast hc0lt)
  set p0 : ℚ := ((Nat.choose (2 * η) η : ℕ) : ℚ) / ((4 ^ η : ℕ) : ℚ)
  set pNeq0Q : ℚ := min 1 (cbPeak / (1 - p0))
  have hpNeq0Nn : (0 : ℚ) ≤ pNeq0Q :=
    le_min zero_le_one (div_nonneg hcbNn (by linarith))
  have hpNeq0Le1 : pNeq0Q ≤ 1 := min_le_left _ _
  have hchwPos : (0 : ℝ) < (Nat.choose n hw : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hhw)
  have htermLe : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw,
      (∏ i ∈ I \ S, if r i = 0 then (1 : ℝ) else 0) *
      (∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i)) ≤
      (pNeq0Q : ℝ) ^ (S ∩ I).card := by
    intro S _
    have hprod1Le1 : (∏ i ∈ I \ S, if r i = 0 then (1 : ℝ) else 0) ≤ 1 := by
      have hgen : ∀ (t : Finset (Fin n)), (∏ i ∈ t, if r i = 0 then (1 : ℝ) else 0) ≤ 1 := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has]
          split_ifs
          · linarith
          · linarith
      exact hgen (I \ S)
    have hprod2Nn : 0 ≤ ∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i) :=
      Finset.prod_nonneg fun i _ => by unfold cbNonzeroFoldedProb; positivity
    have hprod2Le : (∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i)) ≤ (pNeq0Q : ℝ) ^ (S ∩ I).card := by
      have hgen : ∀ (t : Finset (Fin n)),
          (∏ i ∈ t, cbNonzeroFoldedProb η p (r i)) ≤ (pNeq0Q : ℝ) ^ t.card := by
        intro t
        induction t using Finset.induction_on with
        | empty => simp
        | @insert a s has ih =>
          rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, pow_succ']
          have haNn : 0 ≤ cbNonzeroFoldedProb η p (r a) := by unfold cbNonzeroFoldedProb; positivity
          have haLe : cbNonzeroFoldedProb η p (r a) ≤ (pNeq0Q : ℝ) :=
            cbNonzeroFoldedProb_le_pNeq0 hη (r a) (hcb a)
          have hsNn : 0 ≤ ∏ i ∈ s, cbNonzeroFoldedProb η p (r i) :=
            Finset.prod_nonneg fun i _ => by unfold cbNonzeroFoldedProb; positivity
          exact mul_le_mul haLe ih hsNn (by exact_mod_cast hpNeq0Nn)
      exact hgen (S ∩ I)
    calc (∏ i ∈ I \ S, if r i = 0 then (1 : ℝ) else 0) * (∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i))
        ≤ 1 * (∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i)) :=
          mul_le_mul_of_nonneg_right hprod1Le1 hprod2Nn
      _ = ∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i) := one_mul _
      _ ≤ (pNeq0Q : ℝ) ^ (S ∩ I).card := hprod2Le
  have hsumLe :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw,
        (∏ i ∈ I \ S, if r i = 0 then (1 : ℝ) else 0) *
        (∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i))) /
        (Nat.choose n hw : ℝ) ≤
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw, (pNeq0Q : ℝ) ^ (S ∩ I).card) /
        (Nat.choose n hw : ℝ) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum htermLe) hchwPos.le
  have hhyper := hypergeom_pow_expectation_le_binom hn hhw I (c := (pNeq0Q : ℝ))
    (by exact_mod_cast hpNeq0Nn) (by exact_mod_cast hpNeq0Le1)
  have hpeakEq :
      ((NoiseDist.sparseBinomialSubsetFoldedPeak η hw n cbPeak : ℚ) : ℝ) =
      1 - (hw : ℝ) / (n : ℝ) + ((hw : ℝ) / (n : ℝ)) * (pNeq0Q : ℝ) := by
    unfold NoiseDist.sparseBinomialSubsetFoldedPeak
    have hcond1 : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
    rw [ite_eq_right hcond1]
    dsimp only
    rw [choose_eq_natChoose_local, ite_eq_right (not_le.mpr hp0Lt1)]
    have hwNn : (0 : ℚ) ≤ (hw : ℚ) / (n : ℚ) := by positivity
    have hle1 : 1 - (hw : ℚ) / (n : ℚ) + (hw : ℚ) / (n : ℚ) * pNeq0Q ≤ 1 := by
      have : (hw : ℚ) / (n : ℚ) * pNeq0Q ≤ (hw : ℚ) / (n : ℚ) * 1 :=
        mul_le_mul_of_nonneg_left hpNeq0Le1 hwNn
      linarith
    rw [min_eq_right hle1]
    push_cast; rfl
  rw [hpeakEq]
  exact le_trans hsumLe hhyper

/-- **`.sparseBinomial` Subset-Sound Folded Mod-`p` (`∀ p ≥ 2`, `∀ I ⊆ Fin n`) Peak Probability Bound**:
For EVERY `η ≥ 1`, `0 < hw ≤ n`, EVERY modulus `p ≥ 2`, EVERY coordinate subset `I : Finset (Fin n)`,
and EVERY residue vector `r : Fin n → ZMod p`, the exact joint folded mod-`p` probability
`Pr[X_I ≡ r_I (mod p)]` of `.sparseBinomial η hw` is bounded above by
`(NoiseDist.sparseBinomialSubsetFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeak η)) ^ I.card`! -/
theorem sparseBinomial_subset_folded_mod_peak_le
    {η hw n p : ℕ} (hη : 1 ≤ η) (hn : 0 < n) (hhw0 : 0 < hw) (hhw : hw ≤ n)
    (hp : 2 ≤ p) (I : Finset (Fin n)) (r : Fin n → ZMod p) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw,
      (∏ i ∈ I \ S, if r i = 0 then (1 : ℝ) else 0) *
      (∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i))) /
      (Nat.choose n hw : ℝ) ≤
      ((NoiseDist.sparseBinomialSubsetFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeak η) : ℚ) : ℝ) ^
        I.card :=
  sparseBinomial_subset_folded_mod_peak_le_of_cbPeak hη hn hhw0 hhw I r
    (le_trans (by positivity) (centeredBinomial_folded_mod_peak_le hη hp (0 : ZMod p)))
    (fun i => centeredBinomial_folded_mod_peak_le hη hp (r i))

/-- **`.sparseBinomial` Subset-Sound Folded Mod-`p` (`∀ p ≥ 3`, `∀ I ⊆ Fin n`) Peak Probability Bound**:
For EVERY `η ≥ 1`, `0 < hw ≤ n`, EVERY modulus `p ≥ 3`, EVERY coordinate subset `I : Finset (Fin n)`,
and EVERY residue vector `r : Fin n → ZMod p`, the exact joint folded mod-`p` probability
`Pr[X_I ≡ r_I (mod p)]` of `.sparseBinomial η hw` is bounded above by
`(NoiseDist.sparseBinomialSubsetFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeakGe3 η)) ^ I.card`! -/
theorem sparseBinomial_subset_folded_mod_ge3_peak_le
    {η hw n p : ℕ} (hη : 1 ≤ η) (hn : 0 < n) (hhw0 : 0 < hw) (hhw : hw ≤ n)
    (hp : 3 ≤ p) (I : Finset (Fin n)) (r : Fin n → ZMod p) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard hw,
      (∏ i ∈ I \ S, if r i = 0 then (1 : ℝ) else 0) *
      (∏ i ∈ S ∩ I, cbNonzeroFoldedProb η p (r i))) /
      (Nat.choose n hw : ℝ) ≤
      ((NoiseDist.sparseBinomialSubsetFoldedPeak η hw n (NoiseDist.cbWorstFoldedPeakGe3 η) : ℚ) : ℝ) ^
        I.card :=
  sparseBinomial_subset_folded_mod_peak_le_of_cbPeak hη hn hhw0 hhw I r
    (le_trans (by positivity) (centeredBinomial_folded_mod_ge3_peak_le hη hp (0 : ZMod p)))
    (fun i => centeredBinomial_folded_mod_ge3_peak_le hη hp (r i))

/-- **Total Real `k`-Subset Joint Min-Entropy Lower Target `min_{|I| = k} H_∞(S_I)`**
Across All 9 `NoiseDist` Constructors (refining `.sparseTernary`, `.sparseBinomial`,
`.blockBinary`, and `.blockTernary` beyond the linear `k · jointMinEntropyReal` floor): -/
noncomputable def NoiseDist.subsetMinEntropyLowerReal (d : NoiseDist) (n k : ℕ) : ℝ :=
  if k = 0 then 0
  else
    match d with
    | .sparseTernary pos neg =>
      if n = 0 ∨ n < pos + neg ∨ n < k then 0
      else
        Real.log ((Nat.descFactorial n k : ℝ) /
          (sparseTernaryGreedyFallingProd k pos neg (n - (pos + neg)) : ℝ)) / Real.log 2
    | .sparseBinomial η hw =>
      if n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw ∨ n < k then 0
      else
        let c0 := Nat.choose (2 * η) η
        let tot := 4 ^ η
        if tot ≤ c0 then 0
        else
          let pNzPeak : ℚ := ((Nat.choose (2 * η) (η - 1) : ℕ) : ℚ) / ((tot - c0 : ℕ) : ℚ)
          Real.log ((Nat.descFactorial n k : ℝ) /
            (sparseBinomialGreedyProd pNzPeak k (n - hw) hw : ℝ)) / Real.log 2
    | .blockBinary numBlocks blockLen =>
      if n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n ∨ n < k then 0
      else
        let pAvg : ℝ := 1 - (((blockLen - 1 : ℕ) : ℝ) * (k : ℝ)) /
          (((blockLen * blockLen * numBlocks : ℕ) : ℝ))
        max ((k : ℝ) * (NoiseDist.blockBinary numBlocks blockLen).jointMinEntropyReal n)
          (if pAvg ≤ 0 ∨ 1 ≤ pAvg then 0 else (numBlocks : ℝ) * (Real.log (1 / pAvg) / Real.log 2))
    | .blockTernary numBlocks blockLen =>
      if n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n ∨ n < k then 0
      else
        let pAvg : ℝ := 1 - (((2 * blockLen - 1 : ℕ) : ℝ) * (k : ℝ)) /
          (((2 * blockLen * blockLen * numBlocks : ℕ) : ℝ))
        max ((k : ℝ) * (NoiseDist.blockTernary numBlocks blockLen).jointMinEntropyReal n)
          (if pAvg ≤ 0 ∨ 1 ≤ pAvg then 0 else (numBlocks : ℝ) * (Real.log (1 / pAvg) / Real.log 2))
    | _ => (k : ℝ) * d.jointMinEntropyReal n

private theorem sparseTernarySubsetMinLoop_le_falling (prec : ℕ) :
    ∀ (k remP remM remZ : ℕ) (accLo : ℚ) (accR : ℝ),
      k ≤ remP + remM + remZ →
      0 ≤ accR →
      (accLo : ℝ) ≤ accR →
      ((NoiseDist.sparseTernarySubsetMinLoop prec k remP remM remZ accLo : ℚ) : ℝ) ≤
        accR + Real.log ((Nat.descFactorial (remP + remM + remZ) k : ℝ) /
          (sparseTernaryGreedyFallingProd k remP remM remZ : ℝ)) / Real.log 2 := by
  intro k
  induction k with
  | zero =>
    intro remP remM remZ accLo accR _ _ haccLe
    unfold NoiseDist.sparseTernarySubsetMinLoop sparseTernaryGreedyFallingProd
    simpa using haccLe
  | succ k' ih =>
    intro remP remM remZ accLo accR hkSum haccNn haccLe
    unfold NoiseDist.sparseTernarySubsetMinLoop
    have hgb := sparseTernaryGreedyNext_bounds (p := remP) (m := remM) (z := remZ) (by omega)
    rcases hg : NoiseDist.sparseTernaryGreedyNext remP remM remZ with ⟨best, nP, nM, nZ⟩
    rw [hg] at hgb
    obtain ⟨hbest1, hbestLe, hsum'⟩ := hgb
    dsimp only
    set remN := remP + remM + remZ
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    set stepR : ℝ := Real.log ((remN : ℝ) / (best : ℝ)) / Real.log 2
    have hstepNn : 0 ≤ stepR := by
      dsimp only [stepR]
      exact div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hbest1)).mpr
        (by exact_mod_cast hbestLe))) hln2.le
    have hstepLe :
        (((if (best == 0 || decide (best ≥ remN)) = true then (0 : ℚ)
           else max 0 (Interval.log2 (Interval.point ((remN : ℚ) / (best : ℚ))) prec).lo) : ℚ) : ℝ) ≤
        stepR := by
      by_cases hb : (best == 0 || decide (best ≥ remN)) = true
      · rw [ite_eq_left hb, Rat.cast_zero]; exact hstepNn
      · rw [ite_eq_right hb]
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le] at hb
        have hqGt1 : (1 : ℚ) < (remN : ℚ) / (best : ℚ) :=
          (one_lt_div (by exact_mod_cast hbest1)).mpr (by exact_mod_cast hb.2)
        have hc := ((Interval.point_contains ((remN : ℚ) / (best : ℚ))).log2
          (by simpa [Interval.point] using lt_trans zero_lt_one hqGt1) prec).1
        have hcast : (((remN : ℚ) / (best : ℚ) : ℚ) : ℝ) = (remN : ℝ) / (best : ℝ) := by
          push_cast; rfl
        rw [hcast] at hc
        simp only [Rat.cast_max, Rat.cast_zero]
        exact max_le hstepNn hc
    set stepLo : ℚ := if (best == 0 || decide (best ≥ remN)) = true then 0
      else max 0 (Interval.log2 (Interval.point ((remN : ℚ) / (best : ℚ))) prec).lo
    have hacc'Nn : 0 ≤ accR + stepR := add_nonneg haccNn hstepNn
    have hflLe : ((max 0 (Interval.floorDyadic prec (accLo + stepLo)) : ℚ) : ℝ) ≤ accR + stepR := by
      simp only [Rat.cast_max, Rat.cast_zero]
      refine max_le hacc'Nn ?_
      have hf : (Interval.floorDyadic prec (accLo + stepLo) : ℝ) ≤ ((accLo + stepLo : ℚ) : ℝ) := by
        exact_mod_cast Interval.floorDyadic_le prec (accLo + stepLo)
      rw [Rat.cast_add] at hf
      linarith
    have hih := ih nP nM nZ (max 0 (Interval.floorDyadic prec (accLo + stepLo)))
      (accR + stepR) (by omega) hacc'Nn hflLe
    refine le_trans hih ?_
    have hprodSucc : sparseTernaryGreedyFallingProd (k' + 1) remP remM remZ =
        best * sparseTernaryGreedyFallingProd k' nP nM nZ := by
      conv_lhs => unfold sparseTernaryGreedyFallingProd
      rw [hg]
    have hdescSucc : Nat.descFactorial remN (k' + 1) = remN * Nat.descFactorial (nP + nM + nZ) k' := by
      rw [hsum']
      obtain ⟨n0, hn0⟩ : ∃ n0, remN = n0 + 1 := ⟨remN - 1, by omega⟩
      rw [hn0, Nat.add_sub_cancel]
      exact Nat.succ_descFactorial_succ n0 k'
    have hprodPosR : (0 : ℝ) < (sparseTernaryGreedyFallingProd k' nP nM nZ : ℝ) :=
      Nat.cast_pos.mpr (sparseTernaryGreedyFallingProd_pos k' nP nM nZ (by omega))
    have hdescPosR : (0 : ℝ) < (Nat.descFactorial (nP + nM + nZ) k' : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hremPosR : (0 : ℝ) < (remN : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbestPosR : (0 : ℝ) < (best : ℝ) := Nat.cast_pos.mpr hbest1
    have hlogAdd : Real.log ((remN : ℝ) / (best : ℝ)) +
        Real.log ((Nat.descFactorial (nP + nM + nZ) k' : ℝ) /
          (sparseTernaryGreedyFallingProd k' nP nM nZ : ℝ)) =
        Real.log ((Nat.descFactorial remN (k' + 1) : ℝ) /
          (sparseTernaryGreedyFallingProd (k' + 1) remP remM remZ : ℝ)) := by
      rw [← Real.log_mul (div_pos hremPosR hbestPosR).ne' (div_pos hdescPosR hprodPosR).ne',
          hdescSucc, hprodSucc]
      push_cast; congr 1; ring
    apply le_of_eq
    dsimp only [stepR]
    rw [add_assoc, ← add_div, hlogAdd]

/-- **Exact `k`-Subset Hypergeometric Min-Entropy Soundness of `subsetMinEntropyLowerReal`**:
For EVERY `.sparseTernary p m` (`p + m ≤ n`), EVERY subset size `1 ≤ k ≤ n`, and EVERY valid
`k`-subset count outcome `(p₁, m₁, z₁)` with positive falling-factorial product,
`(NoiseDist.sparseTernary p m).subsetMinEntropyLowerReal n k ≤ log₂(n_(k) / (p_(p₁) m_(m₁) z_(z₁)))`! -/
theorem sparseTernary_subsetMinEntropyLowerReal_le_subset_minEntropy
    {n p m k p₁ m₁ z₁ : ℕ} (hpm : p + m ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hp₁ : p₁ ≤ p) (hm₁ : m₁ ≤ m) (hz₁ : z₁ ≤ n - (p + m)) (hsum : p₁ + m₁ + z₁ = k)
    (hpos : 0 < Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * Nat.descFactorial (n - (p + m)) z₁) :
    (NoiseDist.sparseTernary p m).subsetMinEntropyLowerReal n k ≤
      Real.log ((Nat.descFactorial n k : ℝ) /
        ((Nat.descFactorial p p₁ * Nat.descFactorial m m₁ * Nat.descFactorial (n - (p + m)) z₁ : ℕ) : ℝ)) /
        Real.log 2 := by
  unfold NoiseDist.subsetMinEntropyLowerReal
  rw [ite_eq_right (by omega : ¬ k = 0)]
  dsimp only
  rw [ite_eq_right (by omega : ¬ (n = 0 ∨ n < p + m ∨ n < k))]
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpeak := sparseTernary_hypergeom_subset_peak_le k p m (n - (p + m)) p₁ m₁ z₁ hp₁ hm₁ hz₁ hsum
  have hdescPosR : (0 : ℝ) < (Nat.descFactorial n k : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn)
  have hgreedPosR : (0 : ℝ) < (sparseTernaryGreedyFallingProd k p m (n - (p + m)) : ℝ) :=
    Nat.cast_pos.mpr (sparseTernaryGreedyFallingProd_pos k p m (n - (p + m)) (by omega))
  apply div_le_div_of_nonneg_right _ hln2.le
  apply Real.log_le_log (div_pos hdescPosR hgreedPosR)
  exact div_le_div_of_nonneg_left hdescPosR.le (by exact_mod_cast hpos) (by exact_mod_cast hpeak)

/-- **Exact i.i.d. Product-Distribution Subset Marginal & Min-Entropy Theorem**:
For ANY finite alphabet `α` (`[Fintype α] [DecidableEq α]`), 1D PMF `p₁ : α → ℝ`
(`∀ a, 0 ≤ p₁ a`, `∑ a, p₁ a = 1`) bounded by `pMax` (`∀ a, p₁ a ≤ pMax`, `0 ≤ pMax`),
coordinate subset `I : Finset (Fin n)`, and target `x_I : I → α`:
1. The exact marginal probability `∑_{ω : ω|_I = x_I} ∏_j p₁(ω_j)` equals `∏_{i ∈ I} p₁(x_I(i))`.
2. It is bounded above by `pMax ^ I.card`! -/
theorem iid_product_subset_minEntropy_le {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (p₁ : α → ℝ) (hp₁0 : ∀ a, 0 ≤ p₁ a) (hp₁Sum : ∑ a : α, p₁ a = 1)
    (pMax : ℝ) (hpMax : ∀ a, p₁ a ≤ pMax) (hpMax0 : 0 ≤ pMax)
    (I : Finset (Fin n)) (x_I : I → α) :
    (∑ ω : Fin n → α, (if ∀ i : I, ω i.1 = x_I i then ∏ j : Fin n, p₁ (ω j) else 0)) =
      (∏ i : I, p₁ (x_I i)) ∧
    (∏ i : I, p₁ (x_I i)) ≤ pMax ^ I.card := by
  have hProdSumOne : ∀ (m : ℕ) (β : Type) [Fintype β] [DecidableEq β],
      Fintype.card β = m → (∑ v : β → α, ∏ j : β, p₁ (v j)) = 1 := by
    intro m
    induction m with
    | zero =>
      intro β _ _ hcard
      have : IsEmpty β := Fintype.card_eq_zero_iff.mp hcard
      simp
    | succ m' ih =>
      intro β _ _ hcard
      obtain ⟨b₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card β)
      let eErase : ↥(Finset.univ.erase b₀) ≃ {b : β // b ≠ b₀} :=
        { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
          invFun := fun y => ⟨y.1, Finset.mem_erase.mpr ⟨y.2, Finset.mem_univ _⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let splitEquiv : (β → α) ≃ α × ({b : β // b ≠ b₀} → α) :=
        { toFun := fun v => (v b₀, fun b => v b.1)
          invFun := fun p j => if hj : j = b₀ then p.1 else p.2 ⟨j, hj⟩
          left_inv := fun v => by
            ext j; by_cases hj : j = b₀
            · subst hj; simp
            · simp [hj]
          right_inv := fun ⟨a, w⟩ => by
            apply Prod.ext
            · simp
            · ext ⟨j, hj⟩; simp [hj] }
      have hre := Fintype.sum_equiv splitEquiv
        (fun v : β → α => ∏ j : β, p₁ (v j))
        (fun p : α × ({b : β // b ≠ b₀} → α) => p₁ p.1 * ∏ j : {b : β // b ≠ b₀}, p₁ (p.2 j))
        (fun v => by
          dsimp only [splitEquiv, Equiv.coe_fn_mk]
          rw [← Finset.mul_prod_erase Finset.univ (fun j => p₁ (v j)) (Finset.mem_univ b₀)]
          congr 1
          rw [← Finset.prod_coe_sort (Finset.univ.erase b₀) (fun j => p₁ (v j))]
          exact Fintype.prod_equiv eErase _ _ (fun _ => rfl))
      rw [hre, Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      have hcardSub : Fintype.card {b : β // b ≠ b₀} = m' := by
        rw [← Fintype.card_congr eErase, Fintype.card_coe,
            Finset.card_erase_of_mem (Finset.mem_univ b₀), Finset.card_univ, hcard]
        omega
      rw [ih {b : β // b ≠ b₀} hcardSub, ← Finset.sum_mul, mul_one, hp₁Sum]
  let Φ : (I → α) × ({j : Fin n // j ∉ I} → α) ≃ (Fin n → α) :=
    { toFun := fun p j => if hj : j ∈ I then p.1 ⟨j, hj⟩ else p.2 ⟨j, hj⟩
      invFun := fun ω => (fun i => ω i.1, fun i => ω i.1)
      left_inv := fun ⟨u, v⟩ => by
        apply Prod.ext
        · ext i; simp [i.2]
        · ext i; simp [i.2]
      right_inv := fun ω => by
        ext j; by_cases hj : j ∈ I <;> simp [hj] }
  have hSplitProd : ∀ (u : I → α) (v : {j : Fin n // j ∉ I} → α),
      (∏ j : Fin n, p₁ (Φ (u, v) j)) =
        (∏ i : I, p₁ (u i)) * (∏ i : {j : Fin n // j ∉ I}, p₁ (v i)) := by
    intro u v
    rw [← Finset.prod_sdiff (Finset.subset_univ I), mul_comm]
    congr 1
    · rw [← Finset.prod_coe_sort I (fun j => p₁ (Φ (u, v) j))]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [Φ, Equiv.coe_fn_mk]
      rw [dite_eq_left i.2]
    · rw [← Finset.prod_coe_sort (Finset.univ \ I) (fun j => p₁ (Φ (u, v) j))]
      let eCompl : ↥(Finset.univ \ I) ≃ {j : Fin n // j ∉ I} :=
        { toFun := fun x => ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩
          invFun := fun y => ⟨y.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, y.2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      refine Fintype.prod_equiv eCompl _ _ fun x => ?_
      have hnot : x.1 ∉ I := (Finset.mem_sdiff.mp x.2).2
      dsimp only [Φ, eCompl, Equiv.coe_fn_mk]
      rw [dite_eq_right hnot]
  have hSumEq :
      (∑ ω : Fin n → α, (if ∀ i : I, ω i.1 = x_I i then ∏ j : Fin n, p₁ (ω j) else 0)) =
      ∏ i : I, p₁ (x_I i) := by
    have hre := Fintype.sum_equiv Φ.symm
      (fun ω : Fin n → α => if ∀ i : I, ω i.1 = x_I i then ∏ j : Fin n, p₁ (ω j) else 0)
      (fun p : (I → α) × ({j : Fin n // j ∉ I} → α) =>
        if p.1 = x_I then (∏ i : I, p₁ (p.1 i)) * (∏ i : {j : Fin n // j ∉ I}, p₁ (p.2 i)) else 0)
      (fun ω => by
        have hcond : (∀ i : I, ω i.1 = x_I i) ↔ (Φ.symm ω).1 = x_I :=
          ⟨fun h => funext h, fun h i => congrFun h i⟩
        by_cases hc : ∀ i : I, ω i.1 = x_I i
        · rw [ite_eq_left hc, ite_eq_left (hcond.mp hc)]
          have hΦ : ω = Φ (Φ.symm ω) := (Φ.right_inv ω).symm
          conv_lhs => rw [hΦ]
          exact hSplitProd (Φ.symm ω).1 (Φ.symm ω).2
        · rw [ite_eq_right hc, ite_eq_right (mt hcond.mpr hc)])
    rw [hre, Fintype.sum_prod_type,
        Fintype.sum_eq_single x_I (fun u hne => by simp [hne])]
    simp only [↓reduceIte, ← Finset.mul_sum]
    rw [hProdSumOne (Fintype.card {j : Fin n // j ∉ I}) {j : Fin n // j ∉ I} rfl, mul_one]
  refine ⟨hSumEq, ?_⟩
  have hProdLe : ∀ S : Finset I, (∏ i ∈ S, p₁ (x_I i)) ≤ ∏ _i ∈ S, pMax := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ihs =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (hpMax (x_I a)) ihs
        (Finset.prod_nonneg fun j _ => hp₁0 (x_I j)) hpMax0
  calc (∏ i : I, p₁ (x_I i))
      ≤ ∏ _i : I, pMax := hProdLe Finset.univ
    _ = pMax ^ I.card := by simp

/-- **Multi-Block Independent Subset Min-Entropy Theorem for `blockTernary`**:
For ANY well-formed `.blockTernary numBlocks B` (`1 ≤ numBlocks`, `1 ≤ B`, `numBlocks * B = n`)
and ANY per-block subset cardinalities `k : Fin numBlocks → ℕ` (`∀ j, k j ≤ B`),
`(∑ j, (k j : ℝ)) * (NoiseDist.blockTernary numBlocks B).jointMinEntropyReal n` lower-bounds the
exact sum of per-block subset min-entropies
`∑ j, (if k j = 0 then 0 else log₂(1 / max(1 - k_j / B, 1 / (2 B))))`! -/
theorem blockTernary_jointMinEntropyReal_le_subset_minEntropy
    {numBlocks B n : ℕ} (hnb : 1 ≤ numBlocks) (hB : 1 ≤ B) (hn : numBlocks * B = n)
    (k : Fin numBlocks → ℕ) (hk : ∀ j, k j ≤ B) :
    (∑ j : Fin numBlocks, (k j : ℝ)) * (NoiseDist.blockTernary numBlocks B).jointMinEntropyReal n ≤
      ∑ j : Fin numBlocks,
        (if k j = 0 then (0 : ℝ)
         else Real.log (1 / max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ)))) / Real.log 2) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hnotBad : ¬ (n = 0 ∨ numBlocks = 0 ∨ B = 0 ∨ numBlocks * B ≠ n) := by
    intro h; rcases h with h0 | h1 | h2 | h3
    · have : 0 < numBlocks * B := Nat.mul_pos hnb hB
      omega
    · omega
    · omega
    · exact h3 hn
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  unfold NoiseDist.jointMinEntropyReal; dsimp only
  rw [ite_eq_right hnotBad]
  by_cases hk0 : k j = 0
  · rw [hk0]; simp
  rw [ite_eq_right hk0]
  by_cases hkB : k j = B
  · rw [hkB]
    have hdivSelf : (B : ℝ) / (B : ℝ) = 1 := div_self hBpos.ne'
    have hmaxEq : max (1 - (B : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) = 1 / (2 * (B : ℝ)) := by
      rw [hdivSelf, sub_self]
      exact max_eq_right (by positivity)
    have hinvEq : 1 / (1 / (2 * (B : ℝ))) = ((2 * B : ℕ) : ℝ) := by
      rw [one_div_one_div, Nat.cast_mul, Nat.cast_ofNat]
    rw [hmaxEq, hinvEq]
    calc (B : ℝ) * min _ ((Real.log ((2 * B : ℕ) : ℝ) / Real.log 2) / (B : ℝ))
        ≤ (B : ℝ) * ((Real.log ((2 * B : ℕ) : ℝ) / Real.log 2) / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hBpos.le
      _ = Real.log ((2 * B : ℕ) : ℝ) / Real.log 2 := mul_div_cancel₀ _ hBpos.ne'
  · have hkjLt : k j < B := lt_of_le_of_ne (hk j) hkB
    have hB2 : 2 ≤ B := by omega
    set pNz : ℝ := 1 / (B : ℝ)
    set pMax1 : ℝ := max (1 - pNz) (pNz / 2)
    have hpMaxEq : pMax1 = 1 - 1 / (B : ℝ) := by
      dsimp only [pMax1, pNz]
      apply max_eq_left
      have hB2R : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB2
      have : 1 / (B : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hB2R
      linarith
    have hpPos : 0 < pMax1 := by
      rw [hpMaxEq]
      have : 1 / (B : ℝ) < 1 := (div_lt_one hBpos).mpr (by exact_mod_cast (show 1 < B by omega))
      linarith
    have hpLt1 : pMax1 < 1 := by
      rw [hpMaxEq]; have : 0 < 1 / (B : ℝ) := one_div_pos.mpr hBpos; linarith
    have h1Step : (k j : ℝ) * min (if pMax1 ≤ 0 ∨ 1 ≤ pMax1 then 0 else Real.log (1 / pMax1) / Real.log 2)
        ((Real.log ((2 * B : ℕ) : ℝ) / Real.log 2) / (B : ℝ)) ≤
        (k j : ℝ) * (Real.log (1 / pMax1) / Real.log 2) := by
      have hnotP : ¬ (pMax1 ≤ 0 ∨ 1 ≤ pMax1) := by push Not; exact ⟨hpPos, hpLt1⟩
      rw [ite_eq_right hnotP]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _)
    refine le_trans h1Step ?_
    have hbern : 1 - (k j : ℝ) / (B : ℝ) ≤ pMax1 ^ (k j) := by
      rw [hpMaxEq]
      have hneg2 : (-2 : ℝ) ≤ -(1 / (B : ℝ)) := by
        have : 1 / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr (by exact_mod_cast hB)
        linarith
      have hb := one_add_mul_le_pow hneg2 (k j)
      have hlhs : 1 + (k j : ℝ) * (-(1 / (B : ℝ))) = 1 - (k j : ℝ) / (B : ℝ) := by ring
      have hrhs : (1 + -(1 / (B : ℝ))) ^ (k j) = (1 - 1 / (B : ℝ)) ^ (k j) := by ring
      linarith
    have h1mGeInvB : 1 / (B : ℝ) ≤ 1 - (k j : ℝ) / (B : ℝ) := by
      have hkp1 : (k j : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast (show k j + 1 ≤ B by omega)
      have hdiv : ((k j : ℝ) + 1) / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr hkp1
      rw [add_div] at hdiv
      linarith
    have hhalfLe : 1 / (2 * (B : ℝ)) ≤ 1 - (k j : ℝ) / (B : ℝ) := by
      have : 1 / (2 * (B : ℝ)) ≤ 1 / (B : ℝ) :=
        one_div_le_one_div_of_le hBpos (by linarith)
      exact le_trans this h1mGeInvB
    have hmaxBound : max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) ≤ pMax1 ^ (k j) :=
      max_le hbern (le_trans hhalfLe hbern)
    have hmaxPos : 0 < max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) :=
      lt_of_lt_of_le (by positivity : 0 < 1 / (2 * (B : ℝ))) (le_max_right _ _)
    have hinvPow : (1 / pMax1) ^ (k j) ≤
        1 / max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) := by
      rw [_root_.one_div_pow]
      exact one_div_le_one_div_of_le hmaxPos hmaxBound
    have hlogPow := Real.log_le_log (pow_pos (one_div_pos.mpr hpPos) (k j)) hinvPow
    rw [Real.log_pow] at hlogPow
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hlogPow hln2.le

private theorem sparseBinomialJointMinRealLoop_le_curMin (pNzPeak : ℚ) :
    ∀ (fuel r remZ remHw : ℕ) (accR curMin : ℝ),
      1 ≤ r →
      sparseBinomialJointMinRealLoop pNzPeak fuel r remZ remHw accR curMin ≤ curMin := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; exact le_rfl
  | succ f ih =>
    intro r remZ remHw accR curMin hr1
    unfold sparseBinomialJointMinRealLoop
    dsimp only
    rcases (if (remZ : ℚ) ≥ (remHw : ℚ) * pNzPeak ∧ remZ > 0 then
        ((remZ : ℚ), remZ - 1, remHw) else ((remHw : ℚ) * pNzPeak, remZ, remHw - 1)) with ⟨bestQ, nZ, nHw⟩
    dsimp only
    rw [ite_eq_right (show r ≠ 0 by omega)]
    exact le_trans (ih (r + 1) nZ nHw _ _ (by omega)) (min_le_left _ _)

private theorem sparseBinomialGreedyProd_pos_le {pNzPeak : ℚ}
    (hpkPos : 0 < pNzPeak) (hpkLe1 : pNzPeak ≤ 1) :
    ∀ (k z hw : ℕ), k ≤ z + hw →
      0 < sparseBinomialGreedyProd pNzPeak k z hw ∧
      sparseBinomialGreedyProd pNzPeak k z hw ≤ (Nat.descFactorial (z + hw) k : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro z hw _; simp [sparseBinomialGreedyProd]
  | succ j ih =>
    intro z hw hk
    unfold sparseBinomialGreedyProd
    have htotPos : 1 ≤ z + hw := by omega
    by_cases hcond : (z : ℚ) ≥ (hw : ℚ) * pNzPeak ∧ z > 0
    · rw [ite_eq_left hcond]
      have hz1 : 1 ≤ z := hcond.2
      have hih := ih (z - 1) hw (by omega)
      have hsumEq : z - 1 + hw = z + hw - 1 := by omega
      have hdesc : Nat.descFactorial (z + hw) (j + 1) = (z + hw) * Nat.descFactorial (z - 1 + hw) j := by
        rw [hsumEq]
        obtain ⟨n0, hn0⟩ : ∃ n0, z + hw = n0 + 1 := ⟨z + hw - 1, by omega⟩
        rw [hn0, Nat.add_sub_cancel]
        exact Nat.succ_descFactorial_succ n0 j
      refine ⟨mul_pos (by exact_mod_cast hz1) hih.1, ?_⟩
      rw [hdesc, Nat.cast_mul]
      exact mul_le_mul (by exact_mod_cast (show z ≤ z + hw by omega)) hih.2 hih.1.le (by positivity)
    · rw [ite_eq_right hcond]
      have hhw1 : 1 ≤ hw := by
        by_contra h0
        have hhw0 : hw = 0 := by omega
        subst hhw0
        exact hcond ⟨by simp, by omega⟩
      have hih := ih z (hw - 1) (by omega)
      have hsumEq : z + (hw - 1) = z + hw - 1 := by omega
      have hdesc : Nat.descFactorial (z + hw) (j + 1) = (z + hw) * Nat.descFactorial (z + (hw - 1)) j := by
        rw [hsumEq]
        obtain ⟨n0, hn0⟩ : ∃ n0, z + hw = n0 + 1 := ⟨z + hw - 1, by omega⟩
        rw [hn0, Nat.add_sub_cancel]
        exact Nat.succ_descFactorial_succ n0 j
      have hbestPos : 0 < (hw : ℚ) * pNzPeak := mul_pos (by exact_mod_cast hhw1) hpkPos
      have hbestLe : (hw : ℚ) * pNzPeak ≤ ((z + hw : ℕ) : ℚ) := by
        calc (hw : ℚ) * pNzPeak ≤ (hw : ℚ) * 1 := mul_le_mul_of_nonneg_left hpkLe1 (Nat.cast_nonneg hw)
          _ = (hw : ℚ) := mul_one _
          _ ≤ ((z + hw : ℕ) : ℚ) := by exact_mod_cast (show hw ≤ z + hw by omega)
      refine ⟨mul_pos hbestPos hih.1, ?_⟩
      rw [hdesc, Nat.cast_mul]
      exact mul_le_mul hbestLe hih.2 hih.1.le (by positivity)

private theorem sparseBinomialJointMinRealLoop_le_falling {pNzPeak : ℚ}
    (hpkPos : 0 < pNzPeak) (hpkLe1 : pNzPeak ≤ 1) :
    ∀ (k : ℕ), 1 ≤ k →
      ∀ (fuel r z hw : ℕ) (accR curMin : ℝ),
        k ≤ fuel → k ≤ z + hw →
        sparseBinomialJointMinRealLoop pNzPeak fuel r z hw accR curMin ≤
          (accR + Real.log ((Nat.descFactorial (z + hw) k : ℝ) /
            (sparseBinomialGreedyProd pNzPeak k z hw : ℝ)) / Real.log 2) / ((r + k : ℕ) : ℝ) := by
  intro k hk1
  induction k with
  | zero => omega
  | succ k' ih =>
    intro fuel r z hw accR curMin hkFuel hkSum
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    unfold sparseBinomialJointMinRealLoop
    dsimp only
    set remNQ : ℚ := ((z + hw : ℕ) : ℚ)
    set candZ : ℚ := (z : ℚ)
    set candHw : ℚ := (hw : ℚ) * pNzPeak
    have hstepBounds :
        let (bestQ, nZ, nHw) :=
          if candZ ≥ candHw ∧ z > 0 then (candZ, z - 1, hw) else (candHw, z, hw - 1)
        0 < bestQ ∧ bestQ ≤ remNQ ∧ nZ + nHw = z + hw - 1 ∧
        sparseBinomialGreedyProd pNzPeak (k' + 1) z hw =
          bestQ * sparseBinomialGreedyProd pNzPeak k' nZ nHw := by
      by_cases hc : candZ ≥ candHw ∧ z > 0
      · rw [ite_eq_left hc]; dsimp only
        refine ⟨by dsimp only [candZ]; exact_mod_cast hc.2,
                by dsimp only [candZ, remNQ]; exact_mod_cast (show z ≤ z + hw by omega),
                by omega, ?_⟩
        conv_lhs => unfold sparseBinomialGreedyProd
        rw [ite_eq_left hc]
      · rw [ite_eq_right hc]; dsimp only
        have hhw1 : 1 ≤ hw := by
          by_contra h0
          have hhw0 : hw = 0 := by omega
          subst hhw0
          exact hc ⟨by dsimp only [candZ, candHw]; simp, by omega⟩
        refine ⟨by dsimp only [candHw]; exact mul_pos (by exact_mod_cast hhw1) hpkPos, ?_, by omega, ?_⟩
        · dsimp only [candHw, remNQ]
          calc (hw : ℚ) * pNzPeak ≤ (hw : ℚ) * 1 := mul_le_mul_of_nonneg_left hpkLe1 (Nat.cast_nonneg hw)
            _ = (hw : ℚ) := mul_one _
            _ ≤ ((z + hw : ℕ) : ℚ) := by exact_mod_cast (show hw ≤ z + hw by omega)
        · conv_lhs => unfold sparseBinomialGreedyProd
          rw [ite_eq_right hc]
    rcases hpair : (if candZ ≥ candHw ∧ z > 0 then (candZ, z - 1, hw) else (candHw, z, hw - 1)) with ⟨bestQ, nZ, nHw⟩
    rw [hpair] at hstepBounds
    obtain ⟨hbPos, hbLe, hsum', hprodSucc⟩ := hstepBounds
    dsimp only
    have hstepEq : (if bestQ ≤ 0 ∨ remNQ ≤ bestQ then (0 : ℝ)
        else Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) =
        Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2 := by
      by_cases hb : bestQ ≤ 0 ∨ remNQ ≤ bestQ
      · rw [ite_eq_left hb]
        have heq : bestQ = remNQ := by rcases hb with h0 | hge <;> linarith
        rw [heq, div_self (by exact_mod_cast (lt_of_lt_of_le hbPos hbLe).ne'), Real.log_one, zero_div]
      · exact ite_eq_right hb
    rw [hstepEq]
    by_cases hk0 : k' = 0
    · subst hk0
      have hleCur := sparseBinomialJointMinRealLoop_le_curMin pNzPeak f (r + 1) nZ nHw
        (accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2)
        (if r = 0 then (accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)
         else min curMin ((accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)))
        (by omega)
      have hcurLe : (if r = 0 then (accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)
          else min curMin ((accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ))) ≤
          (accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ) := by
        split_ifs
        · exact le_rfl
        · exact min_le_right _ _
      have hprod1 : sparseBinomialGreedyProd pNzPeak 1 z hw = bestQ := by
        rw [hprodSucc]; simp [sparseBinomialGreedyProd]
      have hdesc1 : (Nat.descFactorial (z + hw) 1 : ℝ) = (remNQ : ℝ) := by
        dsimp only [remNQ]; rw [Nat.descFactorial_one]; push_cast; rfl
      rw [hprod1, hdesc1]
      exact le_trans hleCur hcurLe
    · have hk'1 : 1 ≤ k' := Nat.pos_of_ne_zero hk0
      have hih := ih hk'1 f (r + 1) nZ nHw
        (accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2)
        (if r = 0 then (accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)
         else min curMin ((accR + Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2) / ((r + 1 : ℕ) : ℝ)))
        (by omega) (by omega)
      refine le_trans hih ?_
      have hrEq : r + 1 + k' = r + (k' + 1) := by omega
      have hdescSucc : Nat.descFactorial (z + hw) (k' + 1) = (z + hw) * Nat.descFactorial (nZ + nHw) k' := by
        rw [hsum']
        obtain ⟨n0, hn0⟩ : ∃ n0, z + hw = n0 + 1 := ⟨z + hw - 1, by omega⟩
        rw [hn0, Nat.add_sub_cancel]
        exact Nat.succ_descFactorial_succ n0 k'
      have hprodPosR : (0 : ℝ) < (sparseBinomialGreedyProd pNzPeak k' nZ nHw : ℝ) := by
        exact_mod_cast (sparseBinomialGreedyProd_pos_le hpkPos hpkLe1 k' nZ nHw (by omega)).1
      have hdescPosR : (0 : ℝ) < (Nat.descFactorial (nZ + nHw) k' : ℝ) :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
      have hremPosR : (0 : ℝ) < (remNQ : ℝ) := by dsimp only [remNQ]; exact_mod_cast (show 0 < z + hw by omega)
      have hbestPosR : (0 : ℝ) < (bestQ : ℝ) := by exact_mod_cast hbPos
      have hlogAdd : Real.log ((remNQ : ℝ) / (bestQ : ℝ)) +
          Real.log ((Nat.descFactorial (nZ + nHw) k' : ℝ) /
            (sparseBinomialGreedyProd pNzPeak k' nZ nHw : ℝ)) =
          Real.log ((Nat.descFactorial (z + hw) (k' + 1) : ℝ) /
            (sparseBinomialGreedyProd pNzPeak (k' + 1) z hw : ℝ)) := by
        rw [← Real.log_mul (div_pos hremPosR hbestPosR).ne' (div_pos hdescPosR hprodPosR).ne',
            hdescSucc, hprodSucc]
        dsimp only [remNQ]
        push_cast; congr 1; ring
      rw [hrEq]
      apply le_of_eq
      congr 1
      rw [add_assoc, ← add_div, hlogAdd]

/-- **Combinatorial & PMF Subset Min-Entropy Soundness of `sparseBinomial`**:
For EVERY `.sparseBinomial η hw` (`1 ≤ η`, `hw ≤ n`) and EVERY subset size `1 ≤ r ≤ n`:
1. `(r : ℝ) * (NoiseDist.sparseBinomial η hw).jointMinEntropyReal n` is bounded above by
   `Real.log ((Nat.descFactorial n r : ℝ) / (sparseBinomialGreedyProd pNzPeak r (n - hw) hw : ℝ)) / Real.log 2`.
2. Combining with `sparseBinomial_greedy_merge_peak_le`, for EVERY valid `r`-subset count outcome
   `(z₁, h₁)` (`z₁ ≤ n - hw`, `h₁ ≤ hw`, `z₁ + h₁ = r`), it lower-bounds `-log₂` of the worst-case
   outcome mass `((n - hw)_(z₁) · hw_(h₁) · pNzPeak^{h₁}) / n_(r)`! -/
theorem sparseBinomial_jointMinEntropyReal_le_subset_minEntropy
    {n η hw r : ℕ} (hη : 1 ≤ η) (hhw : hw ≤ n) (hr1 : 1 ≤ r) (hrn : r ≤ n) :
    let pNzPeak : ℚ := ((Nat.choose (2 * η) (η - 1) : ℕ) : ℚ) /
      ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)
    (r : ℝ) * (NoiseDist.sparseBinomial η hw).jointMinEntropyReal n ≤
      Real.log ((Nat.descFactorial n r : ℝ) /
        (sparseBinomialGreedyProd pNzPeak r (n - hw) hw : ℝ)) / Real.log 2 ∧
    ∀ (z₁ h₁ : ℕ), z₁ ≤ n - hw → h₁ ≤ hw → z₁ + h₁ = r →
      (r : ℝ) * (NoiseDist.sparseBinomial η hw).jointMinEntropyReal n ≤
        Real.log ((Nat.descFactorial n r : ℝ) /
          (((Nat.descFactorial (n - hw) z₁ : ℚ) * (Nat.descFactorial hw h₁ : ℚ) *
            pNzPeak ^ h₁ : ℚ) : ℝ)) / Real.log 2 := by
  intro pNzPeak
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Establish `0 < pNzPeak < 1` from the three distinct binomial terms `{η - 1, η, η + 1} ⊆ range (2η + 1)`
  have hsum3 : 2 * Nat.choose (2 * η) (η - 1) + Nat.choose (2 * η) η ≤ 4 ^ η := by
    have h2 : (2 : ℕ) ^ (2 * η) = 4 ^ η := by rw [pow_mul]; norm_num
    rw [← h2, ← Nat.sum_range_choose]
    have hsub : ({η - 1, η, η + 1} : Finset ℕ) ⊆ Finset.range (2 * η + 1) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hleS := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k => Nat.choose (2 * η) k)
      hsub (fun _ _ _ => Nat.zero_le _)
    have hdisj1 : η - 1 ∉ ({η, η + 1} : Finset ℕ) := by simp; omega
    have hdisj2 : η ∉ ({η + 1} : Finset ℕ) := by simp
    rw [Finset.sum_insert hdisj1, Finset.sum_insert hdisj2, Finset.sum_singleton] at hleS
    have hsymm : Nat.choose (2 * η) (η + 1) = Nat.choose (2 * η) (η - 1) := by
      rw [← Nat.choose_symm (by omega : η + 1 ≤ 2 * η)]
      congr 1; omega
    omega
  have hc1Pos : 0 < Nat.choose (2 * η) (η - 1) := Nat.choose_pos (by omega)
  have hpkPos : 0 < pNzPeak := by
    dsimp only [pNzPeak]
    exact div_pos (by exact_mod_cast hc1Pos) (by exact_mod_cast (show 0 < 4 ^ η - Nat.choose (2 * η) η by omega))
  have hpkLt1 : pNzPeak < 1 := by
    dsimp only [pNzPeak]
    exact (div_lt_one (by exact_mod_cast (show 0 < 4 ^ η - Nat.choose (2 * η) η by omega))).mpr
      (by exact_mod_cast (show Nat.choose (2 * η) (η - 1) < 4 ^ η - Nat.choose (2 * η) η by omega))
  have htot : n - hw + hw = n := Nat.sub_add_cancel hhw
  have hgBounds := sparseBinomialGreedyProd_pos_le hpkPos hpkLt1.le r (n - hw) hw (by omega)
  rw [htot] at hgBounds
  have hMain : (r : ℝ) * (NoiseDist.sparseBinomial η hw).jointMinEntropyReal n ≤
      Real.log ((Nat.descFactorial n r : ℝ) /
        (sparseBinomialGreedyProd pNzPeak r (n - hw) hw : ℝ)) / Real.log 2 := by
    have hrhsNn : 0 ≤ Real.log ((Nat.descFactorial n r : ℝ) /
        (sparseBinomialGreedyProd pNzPeak r (n - hw) hw : ℝ)) / Real.log 2 :=
      div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hgBounds.1)).mpr
        (by exact_mod_cast hgBounds.2))) hln2.le
    unfold NoiseDist.jointMinEntropyReal
    dsimp only
    by_cases hg1 : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw
    · rw [ite_eq_left hg1, mul_zero]; exact hrhsNn
    rw [ite_eq_right hg1]
    rw [ite_eq_right (by omega : ¬ 4 ^ η ≤ Nat.choose (2 * η) η)]
    have hnotPk1 : ¬ (hw = n ∧ (1 : ℚ) ≤ pNzPeak) := fun h => not_lt.mpr h.2 hpkLt1
    rw [ite_eq_right hnotPk1]
    have hloop := sparseBinomialJointMinRealLoop_le_falling hpkPos hpkLt1.le r hr1
      n 0 (n - hw) hw 0 0 hrn (by omega)
    simp only [zero_add, htot] at hloop
    exact (le_div_iff₀' (by exact_mod_cast hr1 : (0 : ℝ) < (r : ℝ))).mp hloop
  refine ⟨hMain, fun z₁ h₁ hz₁ hh₁ hsum => ?_⟩
  refine le_trans hMain ?_
  have hmerge := sparseBinomial_greedy_merge_peak_le hpkPos.le r (n - hw) hw z₁ h₁ hz₁ hh₁ hsum
  have houtPosQ : (0 : ℚ) < (Nat.descFactorial (n - hw) z₁ : ℚ) * (Nat.descFactorial hw h₁ : ℚ) * pNzPeak ^ h₁ :=
    mul_pos (mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hz₁)
      (by exact_mod_cast Nat.descFactorial_pos.mpr hh₁)) (pow_pos hpkPos h₁)
  have hdescPosR : (0 : ℝ) < (Nat.descFactorial n r : ℝ) :=
    Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hrn)
  apply div_le_div_of_nonneg_right _ hln2.le
  apply Real.log_le_log (div_pos hdescPosR (by exact_mod_cast hgBounds.1))
  exact div_le_div_of_nonneg_left hdescPosR.le (by exact_mod_cast houtPosQ) (by exact_mod_cast hmerge)

/-- **Prime-Power `GL_n(ℤ/p^kℤ)` Hensel Invertibility Equivalence**:
For ANY prime `p`, exponent `k ≥ 1`, and matrix `A : Matrix (Fin n) (Fin n) (ZMod (p ^ k))`,
`A` is invertible (`IsUnit A`) **if and only if** its reduction `A mod p` in
`Matrix (Fin n) (Fin n) (ZMod p)` is invertible! -/
theorem matrix_isUnit_zmod_prime_pow_iff {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (A : Matrix (Fin n) (Fin n) (ZMod (p ^ k))) :
    IsUnit A ↔ IsUnit (A.map (ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p))) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  set π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
  have hdetMap : (A.map π).det = π A.det := (RingHom.map_det π A).symm
  rw [hdetMap]
  refine ⟨fun h => h.map π.toMonoidHom, fun h => ?_⟩
  have hne0 : π A.det ≠ 0 := h.ne_zero
  have hpiVal : π A.det = ((A.det.val : ℕ) : ZMod p) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val A.det]
    exact map_natCast π A.det.val
  have hnotDvd : ¬ (p ∣ A.det.val) := by
    intro hdvd
    rcases hdvd with ⟨c, hc⟩
    apply hne0
    rw [hpiVal, hc, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have hcop : Nat.Coprime A.det.val (p ^ k) :=
    (hp.coprime_iff_not_dvd.mpr hnotDvd).symm.pow_right k
  have hu : IsUnit ((ZMod.unitOfCoprime A.det.val hcop : ZMod (p ^ k))) :=
    (ZMod.unitOfCoprime A.det.val hcop).isUnit
  rwa [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val] at hu

/-- **Exact Prime-Power `GL_n(ℤ/p^kℤ)` Invertibility Density Invariance**:
For ANY prime `p`, exponent `k ≥ 1`, and dimension `n`, the exact fraction of invertible matrices
in `Matrix (Fin n) (Fin n) (ZMod (p ^ k))` is **identical** to that in
`Matrix (Fin n) (Fin n) (ZMod p)` (`∏_{i=0}^{n-1} (1 - p^{-(n-i)})`)! -/
theorem gl_prime_pow_invertibility_density_eq {p k n : ℕ} (hp : p.Prime) (hk : 1 ≤ k) :
    have : NeZero p := ⟨hp.ne_zero⟩
    have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
    ((Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) // IsUnit A} : ℚ) /
      (Fintype.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) : ℚ)) =
    ((Fintype.card {B : Matrix (Fin n) (Fin n) (ZMod p) // IsUnit B} : ℚ) /
      (Fintype.card (Matrix (Fin n) (Fin n) (ZMod p)) : ℚ)) := by
  dsimp only
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have : NeZero (p ^ (k - 1)) := ⟨pow_ne_zero (k - 1) hp.ne_zero⟩
  have hpowSplit : p * p ^ (k - 1) = p ^ k := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp [pow_succ']
  set π : ZMod (p ^ k) →+* ZMod p := ZMod.castHom (dvd_pow_self p (by omega : k ≠ 0)) (ZMod p)
  let scalarSplit : ZMod (p ^ k) ≃ ZMod p × ZMod (p ^ (k - 1)) :=
    { toFun := fun x => (π x, ((x.val / p : ℕ) : ZMod (p ^ (k - 1))))
      invFun := fun q => ((q.1.val + p * q.2.val : ℕ) : ZMod (p ^ k))
      left_inv := fun x => by
        dsimp only
        have hpiEq : π x = ((x.val : ℕ) : ZMod p) := by
          conv_lhs => rw [← ZMod.natCast_zmod_val x]
          exact map_natCast π x.val
        have hmod : (π x).val = x.val % p := by rw [hpiEq, ZMod.val_natCast]
        have hdivLt : x.val / p < p ^ (k - 1) := by
          apply Nat.div_lt_of_lt_mul
          rw [hpowSplit]; exact ZMod.val_lt x
        have hdivVal : (((x.val / p : ℕ) : ZMod (p ^ (k - 1)))).val = x.val / p :=
          ZMod.val_natCast_of_lt hdivLt
        rw [hmod, hdivVal, Nat.mod_add_div, ZMod.natCast_zmod_val]
      right_inv := fun ⟨b, y⟩ => by
        have hbLt : b.val < p := ZMod.val_lt b
        have hyLt : y.val < p ^ (k - 1) := ZMod.val_lt y
        have hcombLt : b.val + p * y.val < p ^ k := by
          have : b.val + p * y.val < p + p * (p ^ (k - 1) - 1) := by
            have : y.val ≤ p ^ (k - 1) - 1 := by omega
            nlinarith
          have hmPos : 1 ≤ p ^ (k - 1) := Nat.one_le_pow _ _ hp.pos
          have hmulSub : p + p * (p ^ (k - 1) - 1) = p * p ^ (k - 1) := by
            have : 1 + (p ^ (k - 1) - 1) = p ^ (k - 1) := by omega
            nlinarith
          linarith
        apply Prod.ext
        · dsimp only
          rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
              add_zero, ZMod.natCast_zmod_val]
        · dsimp only
          rw [ZMod.val_natCast_of_lt hcombLt,
              Nat.add_mul_div_left _ _ hp.pos,
              Nat.div_eq_zero_iff.mpr (Or.inr hbLt), zero_add,
              ZMod.natCast_zmod_val] }
  let matSplit : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) ≃
      Matrix (Fin n) (Fin n) (ZMod p) × Matrix (Fin n) (Fin n) (ZMod (p ^ (k - 1))) :=
    { toFun := fun A => (A.map π, A.map fun x => (scalarSplit x).2)
      invFun := fun P => Matrix.of fun i j => scalarSplit.symm (P.1 i j, P.2 i j)
      left_inv := fun A => by
        ext i j
        exact scalarSplit.left_inv (A i j)
      right_inv := fun ⟨B, C⟩ => by
        apply Prod.ext <;> ext i j
        · exact congrArg Prod.fst (scalarSplit.right_inv (B i j, C i j))
        · exact congrArg Prod.snd (scalarSplit.right_inv (B i j, C i j)) }
  let unitSplit : {A : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) // IsUnit A} ≃
      {B : Matrix (Fin n) (Fin n) (ZMod p) // IsUnit B} ×
        Matrix (Fin n) (Fin n) (ZMod (p ^ (k - 1))) :=
    { toFun := fun ⟨A, hA⟩ =>
        (⟨(matSplit A).1, (matrix_isUnit_zmod_prime_pow_iff hp hk A).mp hA⟩, (matSplit A).2)
      invFun := fun ⟨⟨B, hB⟩, C⟩ =>
        ⟨matSplit.symm (B, C), (matrix_isUnit_zmod_prime_pow_iff hp hk (matSplit.symm (B, C))).mpr (by
          have h1 : (matSplit.symm (B, C)).map π = B :=
            congrArg Prod.fst (matSplit.right_inv (B, C))
          rwa [h1])⟩
      left_inv := fun ⟨A, _⟩ => by
        ext i j
        exact congrFun (congrFun (matSplit.left_inv A) i) j
      right_inv := fun ⟨⟨B, _⟩, C⟩ => by
        dsimp only
        have hr : matSplit (matSplit.symm (B, C)) = (B, C) := matSplit.right_inv (B, C)
        apply Prod.ext
        · dsimp only; exact Subtype.ext (congrArg Prod.fst hr)
        · dsimp only; exact congrArg Prod.snd hr }
  have hCardMat :
      Fintype.card (Matrix (Fin n) (Fin n) (ZMod (p ^ k))) =
        Fintype.card (Matrix (Fin n) (Fin n) (ZMod p)) *
          Fintype.card (Matrix (Fin n) (Fin n) (ZMod (p ^ (k - 1)))) := by
    rw [Fintype.card_congr matSplit, Fintype.card_prod]
  have hCardUnit :
      Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod (p ^ k)) // IsUnit A} =
        Fintype.card {B : Matrix (Fin n) (Fin n) (ZMod p) // IsUnit B} *
          Fintype.card (Matrix (Fin n) (Fin n) (ZMod (p ^ (k - 1)))) := by
    rw [Fintype.card_congr unitSplit, Fintype.card_prod]
  have hFactorNe : (Fintype.card (Matrix (Fin n) (Fin n) (ZMod (p ^ (k - 1)))) : ℚ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [hCardUnit, hCardMat, Nat.cast_mul, Nat.cast_mul]
  exact mul_div_mul_right _ _ hFactorNe

/-- **Universal 9-Constructor `subsetMinEntropyLowerBits` Soundness over `ℝ`**
(including `.sparseTernary`, `.sparseBinomial`, `.blockBinary`, and `.blockTernary` convex-envelope
refinements): -/
theorem subsetMinEntropyLowerBits_le_subsetMinEntropyLowerReal (d : NoiseDist) (n k prec : ℕ)
    (hvar : 0 ≤ (d.varianceInterval n prec).lo) :
    ((d.subsetMinEntropyLowerBits n k prec : ℚ) : ℝ) ≤ d.subsetMinEntropyLowerReal n k := by
  unfold NoiseDist.subsetMinEntropyLowerBits NoiseDist.subsetMinEntropyLowerReal
  by_cases hk0 : k = 0
  · subst hk0; simp
  have hk0F : ¬ (k == 0) = true := by simp [hk0]
  rw [ite_eq_right hk0F, ite_eq_right hk0]
  cases d with
  | sparseTernary pos neg =>
    dsimp only
    by_cases hg1 : n = 0 ∨ n < pos + neg ∨ n < k
    · have hg1B : (n == 0 || decide (pos + neg > n) || decide (k > n) ||
          decide (max pos (max neg (n - (pos + neg))) ≥ n)) = true := by
        rcases hg1 with rfl | h1 | h2
        · simp
        · simp [h1]
        · simp [h2]
      rw [ite_eq_left hg1B, ite_eq_left hg1]; simp
    · rw [ite_eq_right hg1]
      push Not at hg1
      have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have htot : pos + neg + (n - (pos + neg)) = n := by omega
      have hgreedLeDesc : ∀ (r a b c : ℕ), r ≤ a + b + c →
          sparseTernaryGreedyFallingProd r a b c ≤ Nat.descFactorial (a + b + c) r := by
        intro r
        induction r with
        | zero => intro _ _ _ _; simp [sparseTernaryGreedyFallingProd]
        | succ j ihg =>
          intro a b c hj
          unfold sparseTernaryGreedyFallingProd
          have hgb := sparseTernaryGreedyNext_bounds (p := a) (m := b) (z := c) (by omega)
          rcases hg : NoiseDist.sparseTernaryGreedyNext a b c with ⟨best, a', b', c'⟩
          rw [hg] at hgb; dsimp only
          have hsucc : Nat.descFactorial (a + b + c) (j + 1) =
              (a + b + c) * Nat.descFactorial (a' + b' + c') j := by
            rw [hgb.2.2]
            obtain ⟨n0, hn0⟩ : ∃ n0, a + b + c = n0 + 1 := ⟨a + b + c - 1, by omega⟩
            rw [hn0, Nat.add_sub_cancel]; exact Nat.succ_descFactorial_succ n0 j
          rw [hsucc]
          exact Nat.mul_le_mul hgb.2.1 (ihg a' b' c' (by omega))
      have hprodPos : 0 < sparseTernaryGreedyFallingProd k pos neg (n - (pos + neg)) :=
        sparseTernaryGreedyFallingProd_pos k pos neg (n - (pos + neg)) (by omega)
      have hprodLe : sparseTernaryGreedyFallingProd k pos neg (n - (pos + neg)) ≤ Nat.descFactorial n k := by
        simpa [htot] using hgreedLeDesc k pos neg (n - (pos + neg)) (by omega)
      have hrhsNn : 0 ≤ Real.log ((Nat.descFactorial n k : ℝ) /
          (sparseTernaryGreedyFallingProd k pos neg (n - (pos + neg)) : ℝ)) / Real.log 2 :=
        div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hprodPos)).mpr
          (by exact_mod_cast hprodLe))) hln2.le
      by_cases hg2 : max pos (max neg (n - (pos + neg))) ≥ n
      · have hg2B : (n == 0 || decide (pos + neg > n) || decide (k > n) ||
            decide (max pos (max neg (n - (pos + neg))) ≥ n)) = true := by simp [hg2]
        rw [ite_eq_left hg2B, Rat.cast_zero]; exact hrhsNn
      · have hgAllF : ¬ (n == 0 || decide (pos + neg > n) || decide (k > n) ||
            decide (max pos (max neg (n - (pos + neg))) ≥ n)) = true := by
          simp [hg1.1, not_lt.mpr hg1.2.1, not_lt.mpr hg1.2.2, hg2]
        rw [ite_eq_right hgAllF, Rat.cast_max]
        apply max_le
        · rw [Rat.cast_mul, Rat.cast_natCast]
          have hjBits := jointMinEntropyBits_sparseTernary_le_uncond pos neg n prec
          have hjMul : (k : ℝ) * (((NoiseDist.sparseTernary pos neg).jointMinEntropyBits n prec : ℚ) : ℝ) ≤
              (k : ℝ) * (NoiseDist.sparseTernary pos neg).jointMinEntropyReal n :=
            mul_le_mul_of_nonneg_left hjBits (Nat.cast_nonneg k)
          refine le_trans hjMul ?_
          unfold NoiseDist.jointMinEntropyReal; dsimp only
          rw [ite_eq_right (by omega : ¬ (n = 0 ∨ n < pos + neg)), ite_eq_right hg2]
          have hloop := sparseTernaryJointMinRealLoop_le_falling k (Nat.pos_of_ne_zero hk0)
            n 0 pos neg (n - (pos + neg)) 0 0 hg1.2.2 (by omega)
          simp only [zero_add, htot] at hloop
          exact (le_div_iff₀' (by exact_mod_cast Nat.pos_of_ne_zero hk0 : (0 : ℝ) < (k : ℝ))).mp hloop
        · have hsub := sparseTernarySubsetMinLoop_le_falling prec k pos neg (n - (pos + neg))
            0 0 (by omega) le_rfl (by norm_num)
          simpa [htot] using hsub
  | sparseBinomial η hw =>
    dsimp only
    rw [choose_eq_natChoose_local, choose_eq_natChoose_local]
    by_cases hg1 : n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw ∨ n < k
    · have hg1B : (n == 0 || η == 0 || hw == 0 || decide (hw > n) || decide (k > n)) = true := by
        rcases hg1 with rfl | rfl | rfl | h1 | h2
        · simp
        · simp
        · simp
        · simp [h1]
        · simp [h2]
      rw [ite_eq_left hg1B, ite_eq_left hg1]; simp
    · have hg1F : ¬ (n == 0 || η == 0 || hw == 0 || decide (hw > n) || decide (k > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
      rw [ite_eq_right hg1F, ite_eq_right hg1]
      push Not at hg1
      obtain ⟨hn0, hη0, hhw0, hhwLe, hkLe⟩ := hg1
      have hη1 : 1 ≤ η := Nat.pos_of_ne_zero hη0
      have hsum3 : 2 * Nat.choose (2 * η) (η - 1) + Nat.choose (2 * η) η ≤ 4 ^ η := by
        have h2 : (2 : ℕ) ^ (2 * η) = 4 ^ η := by rw [pow_mul]; norm_num
        rw [← h2, ← Nat.sum_range_choose]
        have hsub : ({η - 1, η, η + 1} : Finset ℕ) ⊆ Finset.range (2 * η + 1) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
        have hleS := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => Nat.choose (2 * η) j)
          hsub (fun _ _ _ => Nat.zero_le _)
        have hdisj1 : η - 1 ∉ ({η, η + 1} : Finset ℕ) := by simp; omega
        have hdisj2 : η ∉ ({η + 1} : Finset ℕ) := by simp
        rw [Finset.sum_insert hdisj1, Finset.sum_insert hdisj2, Finset.sum_singleton] at hleS
        have hsymm : Nat.choose (2 * η) (η + 1) = Nat.choose (2 * η) (η - 1) := by
          rw [← Nat.choose_symm (by omega : η + 1 ≤ 2 * η)]; congr 1; omega
        omega
      have hc1Pos : 0 < Nat.choose (2 * η) (η - 1) := Nat.choose_pos (by omega)
      have htotGt : Nat.choose (2 * η) η < 4 ^ η := by omega
      rw [ite_eq_right (by omega : ¬ 4 ^ η ≤ Nat.choose (2 * η) η),
          ite_eq_right (by omega : ¬ 4 ^ η ≤ Nat.choose (2 * η) η)]
      set pNzPeak : ℚ := ((Nat.choose (2 * η) (η - 1) : ℕ) : ℚ) / ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)
      have hpkPos : 0 < pNzPeak :=
        div_pos (by exact_mod_cast hc1Pos) (by exact_mod_cast (show 0 < 4 ^ η - Nat.choose (2 * η) η by omega))
      have hpkLt1 : pNzPeak < 1 :=
        (div_lt_one (by exact_mod_cast (show 0 < 4 ^ η - Nat.choose (2 * η) η by omega))).mpr
          (by exact_mod_cast (show Nat.choose (2 * η) (η - 1) < 4 ^ η - Nat.choose (2 * η) η by omega))
      have hnotHwPk : ¬ ((hw == n) && decide (pNzPeak ≥ 1)) = true := by
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        intro h; linarith
      rw [ite_eq_right hnotHwPk, Rat.cast_max]
      apply max_le
      · rw [Rat.cast_mul, Rat.cast_natCast]
        have h1 := mul_le_mul_of_nonneg_left
          (jointMinEntropyBits_le_jointMinEntropyReal (.sparseBinomial η hw) n prec hvar)
          (Nat.cast_nonneg k)
        have h2 := (sparseBinomial_jointMinEntropyReal_le_subset_minEntropy hη1 hhwLe
          (Nat.pos_of_ne_zero hk0) hkLe).1
        exact le_trans h1 h2
      · have hloop : ∀ (j remZ remHw : ℕ) (accLo : ℚ) (accR : ℝ),
            j ≤ remZ + remHw → 0 ≤ accR → (accLo : ℝ) ≤ accR →
            ((NoiseDist.sparseBinomialSubsetMinLoop prec pNzPeak j remZ remHw accLo : ℚ) : ℝ) ≤
              accR + Real.log ((Nat.descFactorial (remZ + remHw) j : ℝ) /
                (sparseBinomialGreedyProd pNzPeak j remZ remHw : ℝ)) / Real.log 2 := by
          intro j
          induction j with
          | zero =>
            intro remZ remHw accLo accR _ _ haccLe
            unfold NoiseDist.sparseBinomialSubsetMinLoop sparseBinomialGreedyProd
            simpa using haccLe
          | succ j' ih =>
            intro remZ remHw accLo accR hjSum haccNn haccLe
            unfold NoiseDist.sparseBinomialSubsetMinLoop
            dsimp only
            set remNQ : ℚ := ((remZ + remHw : ℕ) : ℚ)
            set candZ : ℚ := (remZ : ℚ)
            set candHw : ℚ := (remHw : ℚ) * pNzPeak
            have hbrEq :
                (if (decide (candZ ≥ candHw) && decide (remZ > 0)) = true then (candZ, remZ - 1, remHw)
                 else (candHw, remZ, remHw - 1)) =
                (if candZ ≥ candHw ∧ remZ > 0 then (candZ, remZ - 1, remHw)
                 else (candHw, remZ, remHw - 1)) := by
              by_cases hc : candZ ≥ candHw ∧ remZ > 0
              · rw [ite_eq_left (by simp [hc.1, hc.2]), ite_eq_left hc]
              · rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hc), ite_eq_right hc]
            rw [hbrEq]
            have hstepB :
                let (bestQ, nZ, nHw) :=
                  if candZ ≥ candHw ∧ remZ > 0 then (candZ, remZ - 1, remHw) else (candHw, remZ, remHw - 1)
                0 < bestQ ∧ bestQ ≤ remNQ ∧ nZ + nHw = remZ + remHw - 1 ∧
                sparseBinomialGreedyProd pNzPeak (j' + 1) remZ remHw =
                  bestQ * sparseBinomialGreedyProd pNzPeak j' nZ nHw := by
              by_cases hc : candZ ≥ candHw ∧ remZ > 0
              · rw [ite_eq_left hc]; dsimp only
                refine ⟨by dsimp only [candZ]; exact_mod_cast hc.2,
                        by dsimp only [candZ, remNQ]; exact_mod_cast (show remZ ≤ remZ + remHw by omega),
                        by omega, ?_⟩
                conv_lhs => unfold sparseBinomialGreedyProd
                rw [ite_eq_left hc]
              · rw [ite_eq_right hc]; dsimp only
                have hhw1 : 1 ≤ remHw := by
                  by_contra h0
                  have hr0 : remHw = 0 := by omega
                  subst hr0
                  have hrzPos : remZ > 0 := by omega
                  exact hc ⟨by dsimp only [candZ, candHw]; simp, hrzPos⟩
                refine ⟨by dsimp only [candHw]; exact mul_pos (by exact_mod_cast hhw1) hpkPos, ?_, by omega, ?_⟩
                · dsimp only [candHw, remNQ]
                  calc (remHw : ℚ) * pNzPeak ≤ (remHw : ℚ) * 1 := mul_le_mul_of_nonneg_left hpkLt1.le (Nat.cast_nonneg _)
                    _ = (remHw : ℚ) := mul_one _
                    _ ≤ ((remZ + remHw : ℕ) : ℚ) := by exact_mod_cast (show remHw ≤ remZ + remHw by omega)
                · conv_lhs => unfold sparseBinomialGreedyProd
                  rw [ite_eq_right hc]
            rcases hpair : (if candZ ≥ candHw ∧ remZ > 0 then (candZ, remZ - 1, remHw) else (candHw, remZ, remHw - 1)) with ⟨bestQ, nZ, nHw⟩
            rw [hpair] at hstepB
            obtain ⟨hbPos, hbLe, hsum', hprodSucc⟩ := hstepB
            dsimp only
            have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
            set stepR : ℝ := Real.log ((remNQ : ℝ) / (bestQ : ℝ)) / Real.log 2
            have hstepNn : 0 ≤ stepR :=
              div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hbPos)).mpr (by exact_mod_cast hbLe))) hln2.le
            have hstepLe :
                (((if (decide (bestQ ≤ 0) || decide (bestQ ≥ remNQ)) = true then (0 : ℚ)
                   else max 0 (Interval.log2 (Interval.point (remNQ / bestQ)) prec).lo) : ℚ) : ℝ) ≤ stepR := by
              by_cases hb : (decide (bestQ ≤ 0) || decide (bestQ ≥ remNQ)) = true
              · rw [ite_eq_left hb, Rat.cast_zero]; exact hstepNn
              · rw [ite_eq_right hb]
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hb
                have hqGt1 : (1 : ℚ) < remNQ / bestQ := (one_lt_div hb.1).mpr hb.2
                have hc := ((Interval.point_contains (remNQ / bestQ)).log2
                  (by simpa [Interval.point] using lt_trans zero_lt_one hqGt1) prec).1
                have hcast : ((remNQ / bestQ : ℚ) : ℝ) = (remNQ : ℝ) / (bestQ : ℝ) := by push_cast; rfl
                rw [hcast] at hc
                simp only [Rat.cast_max, Rat.cast_zero]
                exact max_le hstepNn hc
            set stepLo : ℚ := if (decide (bestQ ≤ 0) || decide (bestQ ≥ remNQ)) = true then 0
              else max 0 (Interval.log2 (Interval.point (remNQ / bestQ)) prec).lo
            have hacc'Nn : 0 ≤ accR + stepR := add_nonneg haccNn hstepNn
            have hflLe : ((max 0 (Interval.floorDyadic prec (accLo + stepLo)) : ℚ) : ℝ) ≤ accR + stepR := by
              simp only [Rat.cast_max, Rat.cast_zero]
              refine max_le hacc'Nn ?_
              have hf : (Interval.floorDyadic prec (accLo + stepLo) : ℝ) ≤ ((accLo + stepLo : ℚ) : ℝ) := by
                exact_mod_cast Interval.floorDyadic_le prec (accLo + stepLo)
              rw [Rat.cast_add] at hf
              linarith
            have hih := ih nZ nHw (max 0 (Interval.floorDyadic prec (accLo + stepLo))) (accR + stepR)
              (by omega) hacc'Nn hflLe
            refine le_trans hih ?_
            have hdescSucc : Nat.descFactorial (remZ + remHw) (j' + 1) =
                (remZ + remHw) * Nat.descFactorial (nZ + nHw) j' := by
              rw [hsum']
              obtain ⟨n0, hn0⟩ : ∃ n0, remZ + remHw = n0 + 1 := ⟨remZ + remHw - 1, by omega⟩
              rw [hn0, Nat.add_sub_cancel]; exact Nat.succ_descFactorial_succ n0 j'
            have hprodPosR : (0 : ℝ) < (sparseBinomialGreedyProd pNzPeak j' nZ nHw : ℝ) := by
              exact_mod_cast (sparseBinomialGreedyProd_pos_le hpkPos hpkLt1.le j' nZ nHw (by omega)).1
            have hdescPosR : (0 : ℝ) < (Nat.descFactorial (nZ + nHw) j' : ℝ) :=
              Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
            have hremPosR : (0 : ℝ) < (remNQ : ℝ) := by dsimp only [remNQ]; exact_mod_cast (show 0 < remZ + remHw by omega)
            have hbestPosR : (0 : ℝ) < (bestQ : ℝ) := by exact_mod_cast hbPos
            have hlogAdd : Real.log ((remNQ : ℝ) / (bestQ : ℝ)) +
                Real.log ((Nat.descFactorial (nZ + nHw) j' : ℝ) /
                  (sparseBinomialGreedyProd pNzPeak j' nZ nHw : ℝ)) =
                Real.log ((Nat.descFactorial (remZ + remHw) (j' + 1) : ℝ) /
                  (sparseBinomialGreedyProd pNzPeak (j' + 1) remZ remHw : ℝ)) := by
              rw [← Real.log_mul (div_pos hremPosR hbestPosR).ne' (div_pos hdescPosR hprodPosR).ne',
                  hdescSucc, hprodSucc]
              dsimp only [remNQ]; push_cast; congr 1; ring
            apply le_of_eq; dsimp only [stepR]
            rw [add_assoc, ← add_div, hlogAdd]
        have hres := hloop k (n - hw) hw 0 0 (by omega) le_rfl (by norm_num)
        simpa [Nat.sub_add_cancel hhwLe] using hres
  | blockBinary numBlocks blockLen =>
    dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen ≤ 1 ∨ numBlocks * blockLen ≠ n ∨ n < k
    · have hgB : (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n) || decide (k > n)) = true := by
        rcases hg with rfl | rfl | h1 | h2 | h3
        · simp
        · simp
        · simp [h1]
        · simp [bne_iff_ne, h2]
        · simp [h3]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || numBlocks == 0 || decide (blockLen ≤ 1) || (numBlocks * blockLen != n) || decide (k > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]; omega
      rw [ite_eq_right hgF, ite_eq_right hg, Rat.cast_max]
      apply max_le_max
      · rw [Rat.cast_mul, Rat.cast_natCast]
        exact mul_le_mul_of_nonneg_left
          (jointMinEntropyBits_le_jointMinEntropyReal (.blockBinary numBlocks blockLen) n prec hvar)
          (Nat.cast_nonneg k)
      · set pAvgQ : ℚ := 1 - (((blockLen - 1 : ℕ) : ℚ) * (k : ℚ)) / (((blockLen * blockLen * numBlocks : ℕ) : ℚ))
        have hcastP : (pAvgQ : ℝ) = 1 - (((blockLen - 1 : ℕ) : ℝ) * (k : ℝ)) / (((blockLen * blockLen * numBlocks : ℕ) : ℝ)) := by
          dsimp only [pAvgQ]; push_cast; rfl
        rw [← hcastP]
        by_cases hbad : (decide (pAvgQ ≤ 0) || decide (pAvgQ ≥ 1)) = true
        · rw [ite_eq_left hbad]
          have hbadR : (pAvgQ : ℝ) ≤ 0 ∨ 1 ≤ (pAvgQ : ℝ) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
            rcases hbad with h1 | h2
            · left; exact_mod_cast h1
            · right; exact_mod_cast h2
          rw [ite_eq_left hbadR]; simp
        · rw [ite_eq_right hbad]
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
          have hnotR : ¬ ((pAvgQ : ℝ) ≤ 0 ∨ 1 ≤ (pAvgQ : ℝ)) := by
            push Not; exact ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
          rw [ite_eq_right hnotR, Rat.cast_mul, Rat.cast_natCast, Rat.cast_max, Rat.cast_zero]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hrhsNn : 0 ≤ Real.log (1 / (pAvgQ : ℝ)) / Real.log 2 :=
            div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hbad.1)).mpr (by exact_mod_cast hbad.2.le))) hln2.le
          have hc := ((Interval.point_contains (1 / pAvgQ)).log2
            (by simpa [Interval.point] using one_div_pos.mpr hbad.1) prec).1
          have hcast : ((1 / pAvgQ : ℚ) : ℝ) = 1 / (pAvgQ : ℝ) := by push_cast; rfl
          rw [hcast] at hc
          exact max_le hrhsNn hc
  | blockTernary numBlocks blockLen =>
    dsimp only
    by_cases hg : n = 0 ∨ numBlocks = 0 ∨ blockLen = 0 ∨ numBlocks * blockLen ≠ n ∨ n < k
    · have hgB : (n == 0 || numBlocks == 0 || blockLen == 0 || (numBlocks * blockLen != n) || decide (k > n)) = true := by
        rcases hg with rfl | rfl | rfl | h2 | h3
        · simp
        · simp
        · simp
        · simp [bne_iff_ne, h2]
        · simp [h3]
      rw [ite_eq_left hgB, ite_eq_left hg]; simp
    · have hgF : ¬ (n == 0 || numBlocks == 0 || blockLen == 0 || (numBlocks * blockLen != n) || decide (k > n)) = true := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne]; omega
      rw [ite_eq_right hgF, ite_eq_right hg, Rat.cast_max]
      apply max_le_max
      · rw [Rat.cast_mul, Rat.cast_natCast]
        exact mul_le_mul_of_nonneg_left
          (jointMinEntropyBits_le_jointMinEntropyReal (.blockTernary numBlocks blockLen) n prec hvar)
          (Nat.cast_nonneg k)
      · set pAvgQ : ℚ := 1 - (((2 * blockLen - 1 : ℕ) : ℚ) * (k : ℚ)) / (((2 * blockLen * blockLen * numBlocks : ℕ) : ℚ))
        have hcastP : (pAvgQ : ℝ) = 1 - (((2 * blockLen - 1 : ℕ) : ℝ) * (k : ℝ)) / (((2 * blockLen * blockLen * numBlocks : ℕ) : ℝ)) := by
          dsimp only [pAvgQ]; push_cast; rfl
        rw [← hcastP]
        by_cases hbad : (decide (pAvgQ ≤ 0) || decide (pAvgQ ≥ 1)) = true
        · rw [ite_eq_left hbad]
          have hbadR : (pAvgQ : ℝ) ≤ 0 ∨ 1 ≤ (pAvgQ : ℝ) := by
            simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
            rcases hbad with h1 | h2
            · left; exact_mod_cast h1
            · right; exact_mod_cast h2
          rw [ite_eq_left hbadR]; simp
        · rw [ite_eq_right hbad]
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
          have hnotR : ¬ ((pAvgQ : ℝ) ≤ 0 ∨ 1 ≤ (pAvgQ : ℝ)) := by
            push Not; exact ⟨by exact_mod_cast hbad.1, by exact_mod_cast hbad.2⟩
          rw [ite_eq_right hnotR, Rat.cast_mul, Rat.cast_natCast, Rat.cast_max, Rat.cast_zero]
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          have hrhsNn : 0 ≤ Real.log (1 / (pAvgQ : ℝ)) / Real.log 2 :=
            div_nonneg (Real.log_nonneg ((one_le_div (by exact_mod_cast hbad.1)).mpr (by exact_mod_cast hbad.2.le))) hln2.le
          have hc := ((Interval.point_contains (1 / pAvgQ)).log2
            (by simpa [Interval.point] using one_div_pos.mpr hbad.1) prec).1
          have hcast : ((1 / pAvgQ : ℚ) : ℝ) = 1 / (pAvgQ : ℝ) := by push_cast; rfl
          rw [hcast] at hc
          exact max_le hrhsNn hc
  | uniform _ _ | centeredBinomial _ | tUniform _
  | discreteGaussian _ _ | discreteGaussianAlpha _ _ _ =>
    dsimp only
    rw [Rat.cast_mul, Rat.cast_natCast]
    exact mul_le_mul_of_nonneg_left
      (jointMinEntropyBits_le_jointMinEntropyReal _ n prec hvar) (Nat.cast_nonneg k)

private theorem am_gm_neg_log_avg_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (y : ι → ℝ) (hyPos : ∀ i ∈ s, 0 < y i) :
    (s.card : ℝ) * Real.log (1 / ((∑ i ∈ s, y i) / (s.card : ℝ))) ≤
      ∑ i ∈ s, Real.log (1 / y i) := by
  have hcardPos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hwNn : ∀ i ∈ s, (0 : ℝ) ≤ 1 / (s.card : ℝ) := fun _ _ => by positivity
  have hwSum : ∑ _i ∈ s, (1 / (s.card : ℝ)) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcardPos.ne']
  have hj := Real.geom_mean_le_arith_mean_weighted s (fun _ => 1 / (s.card : ℝ)) y
    hwNn hwSum (fun i hi => (hyPos i hi).le)
  have havgPos : 0 < (∑ i ∈ s, y i) / (s.card : ℝ) :=
    div_pos (Finset.sum_pos hyPos hs) hcardPos
  have hsumEq : ∑ i ∈ s, (1 / (s.card : ℝ)) * y i = (∑ i ∈ s, y i) / (s.card : ℝ) := by
    rw [← Finset.mul_sum, one_div_mul_eq_div]
  rw [hsumEq] at hj
  have hprodPos : 0 < ∏ i ∈ s, y i ^ (1 / (s.card : ℝ)) :=
    Finset.prod_pos fun i hi => Real.rpow_pos_of_pos (hyPos i hi) _
  have hlogLe := Real.log_le_log hprodPos hj
  rw [Real.log_prod fun i hi => (Real.rpow_pos_of_pos (hyPos i hi) _).ne'] at hlogLe
  have hlogSumEq : ∑ i ∈ s, Real.log (y i ^ (1 / (s.card : ℝ))) =
      ∑ i ∈ s, (1 / (s.card : ℝ)) * Real.log (y i) :=
    Finset.sum_congr rfl fun i hi => by rw [Real.log_rpow (hyPos i hi), mul_comm]
  rw [hlogSumEq] at hlogLe
  have h1 : (1 / (s.card : ℝ)) * (∑ i ∈ s, Real.log (y i)) ≤ Real.log ((∑ i ∈ s, y i) / (s.card : ℝ)) := by
    rwa [← Finset.mul_sum] at hlogLe
  have h2 : ∑ i ∈ s, Real.log (y i) ≤ (s.card : ℝ) * Real.log ((∑ i ∈ s, y i) / (s.card : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h1 hcardPos.le
    rwa [← mul_assoc, mul_one_div_cancel hcardPos.ne', one_mul] at this
  have h3 : (s.card : ℝ) * Real.log (1 / ((∑ i ∈ s, y i) / (s.card : ℝ))) =
      -((s.card : ℝ) * Real.log ((∑ i ∈ s, y i) / (s.card : ℝ))) := by
    rw [one_div, Real.log_inv]; ring
  have h4 : ∑ i ∈ s, Real.log (1 / y i) = -(∑ i ∈ s, Real.log (y i)) := by
    simp_rw [one_div, Real.log_inv, Finset.sum_neg_distrib]
  linarith

/-- **Exact Convex-Envelope `k`-Subset Min-Entropy Theorem for `.blockBinary`**:
For EVERY well-formed `.blockBinary numBlocks B` (`1 ≤ numBlocks`, `2 ≤ B`, `numBlocks * B = n`)
and EVERY per-block subset partition `k : Fin numBlocks → ℕ` (`∀ j, k j ≤ B`) of total size
`K = ∑ j, k j`, `(NoiseDist.blockBinary numBlocks B).subsetMinEntropyLowerReal n K` lower-bounds
the exact sum of per-block subset min-entropies
`∑ j, (if k j = 0 then 0 else log₂(1 / max(1 - k_j / B, 1 / B)))`! -/
theorem blockBinary_subsetMinEntropyLowerReal_le_subset_minEntropy
    {numBlocks B n : ℕ} (hnb : 1 ≤ numBlocks) (hB : 2 ≤ B) (hn : numBlocks * B = n)
    (k : Fin numBlocks → ℕ) (hk : ∀ j, k j ≤ B) :
    (NoiseDist.blockBinary numBlocks B).subsetMinEntropyLowerReal n (∑ j : Fin numBlocks, k j) ≤
      ∑ j : Fin numBlocks,
        (if k j = 0 then (0 : ℝ)
         else Real.log (1 / max (1 - (k j : ℝ) / (B : ℝ)) (1 / (B : ℝ))) / Real.log 2) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := ∑ j : Fin numBlocks, k j
  have hKLe : K ≤ n := by
    calc K = ∑ j : Fin numBlocks, k j := rfl
      _ ≤ ∑ _j : Fin numBlocks, B := Finset.sum_le_sum fun j _ => hk j
      _ = numBlocks * B := by simp
      _ = n := hn
  have hsumR : (K : ℝ) = ∑ j : Fin numBlocks, (k j : ℝ) := by
    dsimp only [K]; rw [Nat.cast_sum]
  unfold NoiseDist.subsetMinEntropyLowerReal
  by_cases hK0 : K = 0
  · rw [ite_eq_left hK0]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with hkj0
    · exact le_rfl
    · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
      have hmaxPos : 0 < max (1 - (k j : ℝ) / (B : ℝ)) (1 / (B : ℝ)) :=
        lt_of_lt_of_le (one_div_pos.mpr hBpos) (le_max_right _ _)
      have hdivNn : 0 ≤ (k j : ℝ) / (B : ℝ) := by positivity
      have hmaxLe1 : max (1 - (k j : ℝ) / (B : ℝ)) (1 / (B : ℝ)) ≤ 1 :=
        max_le (by linarith)
          ((one_div_le hBpos zero_lt_one).mpr (by rw [div_one]; exact_mod_cast (show 1 ≤ B by omega)))
      exact div_nonneg (Real.log_nonneg ((one_le_div hmaxPos).mpr hmaxLe1)) hln2.le
  rw [ite_eq_right hK0]; dsimp only
  have hnotBad : ¬ (n = 0 ∨ numBlocks = 0 ∨ B ≤ 1 ∨ numBlocks * B ≠ n ∨ n < K) := by
    intro h; rcases h with h0 | h1 | h2 | h3 | h4
    · have : 0 < numBlocks * B := Nat.mul_pos hnb (by omega); omega
    · omega
    · omega
    · exact h3 hn
    · omega
  rw [ite_eq_right hnotBad]
  apply max_le
  · rw [hsumR]
    refine le_trans (blockBinary_jointMinEntropyReal_le_subset_minEntropy hnb hB hn k hk)
      (Finset.sum_le_sum fun j _ => ?_)
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    by_cases hkj0 : k j = 0
    · rw [ite_eq_right (show k j ≠ B by omega), ite_eq_left hkj0, hkj0]
      simp
    · by_cases hkjB : k j = B
      · rw [ite_eq_left hkjB, ite_eq_right hkj0, hkjB, ite_eq_right (by omega : B ≠ 0),
            div_self hBpos.ne', sub_self,
            max_eq_right (one_div_nonneg.mpr hBpos.le), one_div_one_div]
      · rw [ite_eq_right hkjB, ite_eq_right hkj0, ite_eq_right hkj0]
        have hkjLt : k j < B := lt_of_le_of_ne (hk j) hkjB
        have h1mGe : 1 / (B : ℝ) ≤ 1 - (k j : ℝ) / (B : ℝ) := by
          have h1 : (k j : ℝ) + 1 ≤ (B : ℝ) := by exact_mod_cast (show k j + 1 ≤ B by omega)
          have h2 : ((k j : ℝ) + 1) / (B : ℝ) ≤ 1 := (div_le_one hBpos).mpr h1
          rw [add_div] at h2; linarith
        rw [max_eq_left h1mGe]
        have hsubEq : 1 - (k j : ℝ) / (B : ℝ) = ((B - k j : ℕ) : ℝ) / (B : ℝ) := by
          rw [Nat.cast_sub (hk j), sub_div, div_self hBpos.ne']
        rw [hsubEq, one_div_div]
  · set pAvg : ℝ := 1 - (((B - 1 : ℕ) : ℝ) * (K : ℝ)) / (((B * B * numBlocks : ℕ) : ℝ))
    by_cases hpBad : pAvg ≤ 0 ∨ 1 ≤ pAvg
    · rw [ite_eq_left hpBad]
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs with hkj0
      · exact le_rfl
      · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
        have hmaxPos : 0 < max (1 - (k j : ℝ) / (B : ℝ)) (1 / (B : ℝ)) :=
          lt_of_lt_of_le (one_div_pos.mpr hBpos) (le_max_right _ _)
        have hdivNn : 0 ≤ (k j : ℝ) / (B : ℝ) := by positivity
        have hmaxLe1 : max (1 - (k j : ℝ) / (B : ℝ)) (1 / (B : ℝ)) ≤ 1 :=
          max_le (by linarith)
            ((one_div_le hBpos zero_lt_one).mpr (by rw [div_one]; exact_mod_cast (show 1 ≤ B by omega)))
        exact div_nonneg (Real.log_nonneg ((one_le_div hmaxPos).mpr hmaxLe1)) hln2.le
    rw [ite_eq_right hpBad]
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
    have hnbPos : (0 : ℝ) < (numBlocks : ℝ) := by exact_mod_cast hnb
    let y : Fin numBlocks → ℝ := fun j =>
      1 - (((B - 1 : ℕ) : ℝ) * (k j : ℝ)) / ((B : ℝ) * (B : ℝ))
    have hyPos : ∀ j ∈ (Finset.univ : Finset (Fin numBlocks)), 0 < y j := by
      intro j _
      dsimp only [y]
      have hkjR : (k j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk j
      have hBm1 : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ B)
      have hfrac : (((B - 1 : ℕ) : ℝ) * (k j : ℝ)) / ((B : ℝ) * (B : ℝ)) ≤
          (((B : ℝ) - 1) * (B : ℝ)) / ((B : ℝ) * (B : ℝ)) := by
        rw [hBm1]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkjR (by linarith)) (by positivity)
      have heq : (((B : ℝ) - 1) * (B : ℝ)) / ((B : ℝ) * (B : ℝ)) = 1 - 1 / (B : ℝ) := by
        field_simp [hBpos.ne']
      have : 0 < 1 / (B : ℝ) := one_div_pos.mpr hBpos
      linarith
    have havgEq : (∑ j : Fin numBlocks, y j) / (numBlocks : ℝ) = pAvg := by
      dsimp only [y, pAvg]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_div, ← Finset.mul_sum, ← hsumR]
      push_cast
      field_simp [hnbPos.ne', hBpos.ne']
    have hne : (Finset.univ : Finset (Fin numBlocks)).Nonempty :=
      ⟨⟨0, hnb⟩, Finset.mem_univ _⟩
    have ham := am_gm_neg_log_avg_le Finset.univ hne y hyPos
    simp only [Finset.card_univ, Fintype.card_fin] at ham
    rw [havgEq] at ham
    have hstep1 : (numBlocks : ℝ) * (Real.log (1 / pAvg) / Real.log 2) ≤
        ∑ j : Fin numBlocks, Real.log (1 / y j) / Real.log 2 := by
      rw [← mul_div_assoc, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right ham hln2.le
    refine le_trans hstep1 (Finset.sum_le_sum fun j _ => ?_)
    by_cases hkj0 : k j = 0
    · rw [ite_eq_left hkj0]
      have hy1 : y j = 1 := by simp [y, hkj0]
      rw [hy1, div_one, Real.log_one, zero_div]
    · rw [ite_eq_right hkj0]
      apply div_le_div_of_nonneg_right _ hln2.le
      have hmaxPos : 0 < max (1 - (k j : ℝ) / (B : ℝ)) (1 / (B : ℝ)) :=
        lt_of_lt_of_le (one_div_pos.mpr hBpos) (le_max_right _ _)
      have hmaxLeY : max (1 - (k j : ℝ) / (B : ℝ)) (1 / (B : ℝ)) ≤ y j := by
        dsimp only [y]
        have hBm1 : ((B - 1 : ℕ) : ℝ) = (B : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ B)
        apply max_le
        · have h1 : (((B - 1 : ℕ) : ℝ) * (k j : ℝ)) / ((B : ℝ) * (B : ℝ)) ≤ (k j : ℝ) / (B : ℝ) := by
            rw [hBm1, div_le_div_iff₀ (by positivity) hBpos]
            have : (0 : ℝ) ≤ (k j : ℝ) := Nat.cast_nonneg _
            nlinarith
          linarith
        · have hkjR : (k j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk j
          have h1 : (((B - 1 : ℕ) : ℝ) * (k j : ℝ)) / ((B : ℝ) * (B : ℝ)) ≤
              (((B : ℝ) - 1) * (B : ℝ)) / ((B : ℝ) * (B : ℝ)) := by
            rw [hBm1]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hkjR (by linarith)) (by positivity)
          have heq : (((B : ℝ) - 1) * (B : ℝ)) / ((B : ℝ) * (B : ℝ)) = 1 - 1 / (B : ℝ) := by
            field_simp [hBpos.ne']
          linarith
      exact Real.log_le_log (one_div_pos.mpr (hyPos j (Finset.mem_univ j)))
        (one_div_le_one_div_of_le hmaxPos hmaxLeY)

/-- **Exact Convex-Envelope `k`-Subset Min-Entropy Theorem for `.blockTernary`**:
For EVERY well-formed `.blockTernary numBlocks B` (`1 ≤ numBlocks`, `1 ≤ B`, `numBlocks * B = n`)
and EVERY per-block subset partition `k : Fin numBlocks → ℕ` (`∀ j, k j ≤ B`) of total size
`K = ∑ j, k j`, `(NoiseDist.blockTernary numBlocks B).subsetMinEntropyLowerReal n K` lower-bounds
the exact sum of per-block subset min-entropies
`∑ j, (if k j = 0 then 0 else log₂(1 / max(1 - k_j / B, 1 / (2 B))))`! -/
theorem blockTernary_subsetMinEntropyLowerReal_le_subset_minEntropy
    {numBlocks B n : ℕ} (hnb : 1 ≤ numBlocks) (hB : 1 ≤ B) (hn : numBlocks * B = n)
    (k : Fin numBlocks → ℕ) (hk : ∀ j, k j ≤ B) :
    (NoiseDist.blockTernary numBlocks B).subsetMinEntropyLowerReal n (∑ j : Fin numBlocks, k j) ≤
      ∑ j : Fin numBlocks,
        (if k j = 0 then (0 : ℝ)
         else Real.log (1 / max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ)))) / Real.log 2) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K : ℕ := ∑ j : Fin numBlocks, k j
  have hKLe : K ≤ n := by
    calc K = ∑ j : Fin numBlocks, k j := rfl
      _ ≤ ∑ _j : Fin numBlocks, B := Finset.sum_le_sum fun j _ => hk j
      _ = numBlocks * B := by simp
      _ = n := hn
  have hsumR : (K : ℝ) = ∑ j : Fin numBlocks, (k j : ℝ) := by
    dsimp only [K]; rw [Nat.cast_sum]
  unfold NoiseDist.subsetMinEntropyLowerReal
  by_cases hK0 : K = 0
  · rw [ite_eq_left hK0]
    refine Finset.sum_nonneg fun j _ => ?_
    split_ifs with hkj0
    · exact le_rfl
    · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
      have hmaxPos : 0 < max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) :=
        lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hdivNn : 0 ≤ (k j : ℝ) / (B : ℝ) := by positivity
      have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
      have hmaxLe1 : max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) ≤ 1 :=
        max_le (by linarith)
          ((one_div_le (by positivity) zero_lt_one).mpr (by rw [div_one]; linarith))
      exact div_nonneg (Real.log_nonneg ((one_le_div hmaxPos).mpr hmaxLe1)) hln2.le
  rw [ite_eq_right hK0]; dsimp only
  have hnotBad : ¬ (n = 0 ∨ numBlocks = 0 ∨ B = 0 ∨ numBlocks * B ≠ n ∨ n < K) := by
    intro h; rcases h with h0 | h1 | h2 | h3 | h4
    · have : 0 < numBlocks * B := Nat.mul_pos hnb hB; omega
    · omega
    · omega
    · exact h3 hn
    · omega
  rw [ite_eq_right hnotBad]
  apply max_le
  · rw [hsumR]
    exact blockTernary_jointMinEntropyReal_le_subset_minEntropy hnb hB hn k hk
  · set pAvg : ℝ := 1 - (((2 * B - 1 : ℕ) : ℝ) * (K : ℝ)) / (((2 * B * B * numBlocks : ℕ) : ℝ))
    by_cases hpBad : pAvg ≤ 0 ∨ 1 ≤ pAvg
    · rw [ite_eq_left hpBad]
      refine Finset.sum_nonneg fun j _ => ?_
      split_ifs with hkj0
      · exact le_rfl
      · have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
        have hmaxPos : 0 < max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) :=
          lt_of_lt_of_le (by positivity) (le_max_right _ _)
        have hdivNn : 0 ≤ (k j : ℝ) / (B : ℝ) := by positivity
        have hB1R : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
        have hmaxLe1 : max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) ≤ 1 :=
          max_le (by linarith)
            ((one_div_le (by positivity) zero_lt_one).mpr (by rw [div_one]; linarith))
        exact div_nonneg (Real.log_nonneg ((one_le_div hmaxPos).mpr hmaxLe1)) hln2.le
    rw [ite_eq_right hpBad]
    have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
    have hnbPos : (0 : ℝ) < (numBlocks : ℝ) := by exact_mod_cast hnb
    let y : Fin numBlocks → ℝ := fun j =>
      1 - (((2 * B - 1 : ℕ) : ℝ) * (k j : ℝ)) / (2 * (B : ℝ) * (B : ℝ))
    have h2Bm1 : ((2 * B - 1 : ℕ) : ℝ) = 2 * (B : ℝ) - 1 := by
      have : ((2 * B - 1 : ℕ) : ℝ) = ((2 * B : ℕ) : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ 2 * B)
      simpa [Nat.cast_mul, Nat.cast_ofNat] using this
    have hyPos : ∀ j ∈ (Finset.univ : Finset (Fin numBlocks)), 0 < y j := by
      intro j _
      dsimp only [y]
      have hkjR : (k j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk j
      have hfrac : (((2 * B - 1 : ℕ) : ℝ) * (k j : ℝ)) / (2 * (B : ℝ) * (B : ℝ)) ≤
          ((2 * (B : ℝ) - 1) * (B : ℝ)) / (2 * (B : ℝ) * (B : ℝ)) := by
        rw [h2Bm1]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hkjR (by linarith)) (by positivity)
      have heq : ((2 * (B : ℝ) - 1) * (B : ℝ)) / (2 * (B : ℝ) * (B : ℝ)) = 1 - 1 / (2 * (B : ℝ)) := by
        field_simp [hBpos.ne']
      have : 0 < 1 / (2 * (B : ℝ)) := by positivity
      linarith
    have havgEq : (∑ j : Fin numBlocks, y j) / (numBlocks : ℝ) = pAvg := by
      dsimp only [y, pAvg]
      simp_rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_div, ← Finset.mul_sum, ← hsumR]
      push_cast
      field_simp [hnbPos.ne', hBpos.ne']
    have hne : (Finset.univ : Finset (Fin numBlocks)).Nonempty :=
      ⟨⟨0, hnb⟩, Finset.mem_univ _⟩
    have ham := am_gm_neg_log_avg_le Finset.univ hne y hyPos
    simp only [Finset.card_univ, Fintype.card_fin] at ham
    rw [havgEq] at ham
    have hstep1 : (numBlocks : ℝ) * (Real.log (1 / pAvg) / Real.log 2) ≤
        ∑ j : Fin numBlocks, Real.log (1 / y j) / Real.log 2 := by
      rw [← mul_div_assoc, ← Finset.sum_div]
      exact div_le_div_of_nonneg_right ham hln2.le
    refine le_trans hstep1 (Finset.sum_le_sum fun j _ => ?_)
    by_cases hkj0 : k j = 0
    · rw [ite_eq_left hkj0]
      have hy1 : y j = 1 := by simp [y, hkj0]
      rw [hy1, div_one, Real.log_one, zero_div]
    · rw [ite_eq_right hkj0]
      apply div_le_div_of_nonneg_right _ hln2.le
      have hmaxPos : 0 < max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) :=
        lt_of_lt_of_le (by positivity) (le_max_right _ _)
      have hmaxLeY : max (1 - (k j : ℝ) / (B : ℝ)) (1 / (2 * (B : ℝ))) ≤ y j := by
        dsimp only [y]
        apply max_le
        · have h1 : (((2 * B - 1 : ℕ) : ℝ) * (k j : ℝ)) / (2 * (B : ℝ) * (B : ℝ)) ≤ (k j : ℝ) / (B : ℝ) := by
            rw [h2Bm1, div_le_div_iff₀ (by positivity) hBpos]
            have : (0 : ℝ) ≤ (k j : ℝ) := Nat.cast_nonneg _
            nlinarith
          linarith
        · have hkjR : (k j : ℝ) ≤ (B : ℝ) := by exact_mod_cast hk j
          have h1 : (((2 * B - 1 : ℕ) : ℝ) * (k j : ℝ)) / (2 * (B : ℝ) * (B : ℝ)) ≤
              ((2 * (B : ℝ) - 1) * (B : ℝ)) / (2 * (B : ℝ) * (B : ℝ)) := by
            rw [h2Bm1]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hkjR (by linarith)) (by positivity)
          have heq : ((2 * (B : ℝ) - 1) * (B : ℝ)) / (2 * (B : ℝ) * (B : ℝ)) = 1 - 1 / (2 * (B : ℝ)) := by
            field_simp [hBpos.ne']
          linarith
      exact Real.log_le_log (one_div_pos.mpr (hyPos j (Finset.mem_univ j)))
        (one_div_le_one_div_of_le hmaxPos hmaxLeY)

/-- **Exact `k`-Subset Min-Entropy Soundness of `subsetMinEntropyLowerReal` for `.sparseBinomial`**: -/
theorem sparseBinomial_subsetMinEntropyLowerReal_le_subset_minEntropy
    {n η hw k z₁ h₁ : ℕ} (hη : 1 ≤ η) (hhw : hw ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hz₁ : z₁ ≤ n - hw) (hh₁ : h₁ ≤ hw) (hsum : z₁ + h₁ = k) :
    let pNzPeak : ℚ := ((Nat.choose (2 * η) (η - 1) : ℕ) : ℚ) /
      ((4 ^ η - Nat.choose (2 * η) η : ℕ) : ℚ)
    (NoiseDist.sparseBinomial η hw).subsetMinEntropyLowerReal n k ≤
      Real.log ((Nat.descFactorial n k : ℝ) /
        (((Nat.descFactorial (n - hw) z₁ : ℚ) * (Nat.descFactorial hw h₁ : ℚ) *
          pNzPeak ^ h₁ : ℚ) : ℝ)) / Real.log 2 := by
  intro pNzPeak
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsum3 : 2 * Nat.choose (2 * η) (η - 1) + Nat.choose (2 * η) η ≤ 4 ^ η := by
    have h2 : (2 : ℕ) ^ (2 * η) = 4 ^ η := by rw [pow_mul]; norm_num
    rw [← h2, ← Nat.sum_range_choose]
    have hsub : ({η - 1, η, η + 1} : Finset ℕ) ⊆ Finset.range (2 * η + 1) := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
    have hleS := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => Nat.choose (2 * η) j)
      hsub (fun _ _ _ => Nat.zero_le _)
    have hdisj1 : η - 1 ∉ ({η, η + 1} : Finset ℕ) := by simp; omega
    have hdisj2 : η ∉ ({η + 1} : Finset ℕ) := by simp
    rw [Finset.sum_insert hdisj1, Finset.sum_insert hdisj2, Finset.sum_singleton] at hleS
    have hsymm : Nat.choose (2 * η) (η + 1) = Nat.choose (2 * η) (η - 1) := by
      rw [← Nat.choose_symm (by omega : η + 1 ≤ 2 * η)]; congr 1; omega
    omega
  have hc1Pos : 0 < Nat.choose (2 * η) (η - 1) := Nat.choose_pos (by omega)
  have hpkPos : 0 < pNzPeak :=
    div_pos (by exact_mod_cast hc1Pos) (by exact_mod_cast (show 0 < 4 ^ η - Nat.choose (2 * η) η by omega))
  have hpkLt1 : pNzPeak < 1 :=
    (div_lt_one (by exact_mod_cast (show 0 < 4 ^ η - Nat.choose (2 * η) η by omega))).mpr
      (by exact_mod_cast (show Nat.choose (2 * η) (η - 1) < 4 ^ η - Nat.choose (2 * η) η by omega))
  have htot : n - hw + hw = n := Nat.sub_add_cancel hhw
  have hgBounds := sparseBinomialGreedyProd_pos_le hpkPos hpkLt1.le k (n - hw) hw (by omega)
  rw [htot] at hgBounds
  unfold NoiseDist.subsetMinEntropyLowerReal
  rw [ite_eq_right (by omega : ¬ k = 0)]; dsimp only
  by_cases hhw0 : hw = 0
  · rw [ite_eq_left (by omega)]
    have hh₁0 : h₁ = 0 := by omega
    subst hh₁0; subst hhw0
    have hz₁k : z₁ = k := by omega
    rw [hz₁k]
    simp [div_self (show (Nat.descFactorial n k : ℝ) ≠ 0 by exact_mod_cast (Nat.descFactorial_pos.mpr hkn).ne')]
  · rw [ite_eq_right (by omega : ¬ (n = 0 ∨ η = 0 ∨ hw = 0 ∨ n < hw ∨ n < k)),
        ite_eq_right (by omega : ¬ 4 ^ η ≤ Nat.choose (2 * η) η)]
    have hmerge := sparseBinomial_greedy_merge_peak_le hpkPos.le k (n - hw) hw z₁ h₁ hz₁ hh₁ hsum
    have houtPosQ : (0 : ℚ) < (Nat.descFactorial (n - hw) z₁ : ℚ) * (Nat.descFactorial hw h₁ : ℚ) * pNzPeak ^ h₁ :=
      mul_pos (mul_pos (by exact_mod_cast Nat.descFactorial_pos.mpr hz₁)
        (by exact_mod_cast Nat.descFactorial_pos.mpr hh₁)) (pow_pos hpkPos h₁)
    have hdescPosR : (0 : ℝ) < (Nat.descFactorial n k : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn)
    apply div_le_div_of_nonneg_right _ hln2.le
    apply Real.log_le_log (div_pos hdescPosR (by exact_mod_cast hgBounds.1))
    exact div_le_div_of_nonneg_left hdescPosR.le (by exact_mod_cast houtPosQ) (by exact_mod_cast hmerge)

/-- Exact rational invertibility density `|GL_n(ℤ/qℤ)| / |M_n(ℤ/qℤ)|` (`0` for `q = 0`). -/
noncomputable def glZModDensity (q n : ℕ) : ℚ :=
  if hq : q ≠ 0 then
    have : NeZero q := ⟨hq⟩
    (Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod q) // IsUnit A} : ℚ) /
      (Fintype.card (Matrix (Fin n) (Fin n) (ZMod q)) : ℚ)
  else 0

private theorem gl_coprime_invertibility_density_mul {q₁ q₂ n : ℕ}
    (hq₁ : 1 ≤ q₁) (hq₂ : 1 ≤ q₂) (hcop : Nat.Coprime q₁ q₂) :
    glZModDensity (q₁ * q₂) n = glZModDensity q₁ n * glZModDensity q₂ n := by
  have hne1 : q₁ ≠ 0 := by omega
  have hne2 : q₂ ≠ 0 := by omega
  have hne12 : q₁ * q₂ ≠ 0 := Nat.mul_ne_zero hne1 hne2
  unfold glZModDensity
  rw [dite_eq_left hne12, dite_eq_left hne1, dite_eq_left hne2]
  dsimp only
  have : NeZero q₁ := ⟨hne1⟩
  have : NeZero q₂ := ⟨hne2⟩
  have : NeZero (q₁ * q₂) := ⟨hne12⟩
  let crt := ZMod.chineseRemainder hcop
  have hcrt1 : ∀ x : ZMod (q₁ * q₂), (crt x).1 = ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁) x :=
    fun x => by simp [crt, ZMod.chineseRemainder, ZMod.castHom_apply]
  have hcrt2 : ∀ x : ZMod (q₁ * q₂), (crt x).2 = ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂) x :=
    fun x => by simp [crt, ZMod.chineseRemainder, ZMod.castHom_apply]
  let matEquiv : Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂)) ≃
      Matrix (Fin n) (Fin n) (ZMod q₁) × Matrix (Fin n) (Fin n) (ZMod q₂) :=
    { toFun := fun A => (A.map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)),
                         A.map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)))
      invFun := fun P => Matrix.of fun i j => crt.symm (P.1 i j, P.2 i j)
      left_inv := fun A => by
        ext i j
        dsimp only [Matrix.of_apply, Matrix.map_apply]
        rw [← hcrt1 (A i j), ← hcrt2 (A i j), Prod.mk.eta, crt.symm_apply_apply]
      right_inv := fun ⟨B, C⟩ => by
        apply Prod.ext <;> ext i j <;> dsimp only [Matrix.map_apply, Matrix.of_apply]
        · rw [← hcrt1, crt.apply_symm_apply]
        · rw [← hcrt2, crt.apply_symm_apply] }
  let unitEquiv : {A : Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂)) // IsUnit A} ≃
      {A : Matrix (Fin n) (Fin n) (ZMod q₁) // IsUnit A} ×
        {B : Matrix (Fin n) (Fin n) (ZMod q₂) // IsUnit B} :=
    { toFun := fun ⟨A, hA⟩ =>
        let h := (matrix_isUnit_zmod_coprime_iff hcop A).mp hA
        (⟨(matEquiv A).1, h.1⟩, ⟨(matEquiv A).2, h.2⟩)
      invFun := fun ⟨⟨B, hB⟩, ⟨C, hC⟩⟩ =>
        ⟨matEquiv.symm (B, C),
          (matrix_isUnit_zmod_coprime_iff hcop (matEquiv.symm (B, C))).mpr (by
            have hr := matEquiv.right_inv (B, C)
            have h1 : (matEquiv.symm (B, C)).map (ZMod.castHom (dvd_mul_right q₁ q₂) (ZMod q₁)) = B :=
              congrArg Prod.fst hr
            have h2 : (matEquiv.symm (B, C)).map (ZMod.castHom (dvd_mul_left q₂ q₁) (ZMod q₂)) = C :=
              congrArg Prod.snd hr
            exact ⟨by rw [h1]; exact hB, by rw [h2]; exact hC⟩)⟩
      left_inv := fun ⟨A, _⟩ => by
        ext i j; exact congrFun (congrFun (matEquiv.left_inv A) i) j
      right_inv := fun ⟨⟨B, _⟩, ⟨C, _⟩⟩ => by
        have hr := matEquiv.right_inv (B, C)
        apply Prod.ext <;> exact Subtype.ext (by
          first | exact congrArg Prod.fst hr | exact congrArg Prod.snd hr) }
  have hCardMat :
      Fintype.card (Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂))) =
        Fintype.card (Matrix (Fin n) (Fin n) (ZMod q₁)) *
          Fintype.card (Matrix (Fin n) (Fin n) (ZMod q₂)) := by
    rw [Fintype.card_congr matEquiv, Fintype.card_prod]
  have hCardUnit :
      Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂)) // IsUnit A} =
        Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod q₁) // IsUnit A} *
          Fintype.card {B : Matrix (Fin n) (Fin n) (ZMod q₂) // IsUnit B} := by
    rw [Fintype.card_congr unitEquiv, Fintype.card_prod]
  change (Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂)) // IsUnit A} : ℚ) /
      (Fintype.card (Matrix (Fin n) (Fin n) (ZMod (q₁ * q₂))) : ℚ) =
    ((Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod q₁) // IsUnit A} : ℚ) /
      (Fintype.card (Matrix (Fin n) (Fin n) (ZMod q₁)) : ℚ)) *
    ((Fintype.card {B : Matrix (Fin n) (Fin n) (ZMod q₂) // IsUnit B} : ℚ) /
      (Fintype.card (Matrix (Fin n) (Fin n) (ZMod q₂)) : ℚ))
  rw [hCardUnit, hCardMat, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm]

/-- **Complete Arbitrary-Composite `GL_n(ℤ/qℤ)` Exact Invertibility Density Theorem (`∀ q ≥ 2`)**:
Composing CRT (`matrix_isUnit_zmod_coprime_iff`) and prime-power Hensel lifting
(`gl_prime_pow_invertibility_density_eq`) over ALL distinct prime factors of ANY modulus `q ≥ 2`,
the exact probability that a uniform `n × n` matrix over `ℤ/qℤ` is invertible equals
  `∏_{p ∈ q.primeFactors} glZModDensity p n`! -/
theorem gl_zmod_composite_invertibility_density_eq {q n : ℕ} (hq : 2 ≤ q) :
    glZModDensity q n = ∏ p ∈ q.primeFactors, glZModDensity p n := by
  induction q using Nat.strongRecOn with
  | ind q ih =>
    set p : ℕ := q.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpDvd : p ∣ q := Nat.minFac_dvd q
    set k : ℕ := q.factorization p
    have hpMem : p ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpDvd, by omega⟩
    have hkPos : 1 ≤ k := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpMem)
    have hpkDvd : p ^ k ∣ q := Nat.ordProj_dvd q p
    set r : ℕ := q / p ^ k
    have hqSplit : p ^ k * r = q := Nat.mul_div_cancel' hpkDvd
    have hrPos : 1 ≤ r := by
      apply Nat.pos_of_ne_zero
      intro hr0
      rw [hr0, mul_zero] at hqSplit
      omega
    have hpNotDvdR : ¬ (p ∣ r) := by
      intro hpr
      have hpk1Dvd : p ^ (k + 1) ∣ q := by
        rw [← hqSplit, pow_succ]
        rcases hpr with ⟨t, ht⟩
        exact ⟨t, by rw [ht]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization hp (by omega)).mp hpk1Dvd
      omega
    have hcop : Nat.Coprime (p ^ k) r := (hp.coprime_iff_not_dvd.mpr hpNotDvdR).pow_left k
    have hpfPk : (p ^ k).primeFactors = {p} := Nat.primeFactors_pow p (by omega : k ≠ 0) ▸ hp.primeFactors
    have hpfSplit : q.primeFactors = insert p r.primeFactors := by
      rw [← hqSplit, Nat.Coprime.primeFactors_mul hcop, hpfPk, Finset.singleton_union]
    have hpNotMemR : p ∉ r.primeFactors := by
      intro hmem; exact hpNotDvdR (Nat.dvd_of_mem_primeFactors hmem)
    have hpkPos : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.pos
    have hmulEq := gl_coprime_invertibility_density_mul (n := n) hpkPos hrPos hcop
    have hpkEq : glZModDensity (p ^ k) n = glZModDensity p n := by
      unfold glZModDensity
      rw [dite_eq_left (pow_ne_zero k hp.ne_zero), dite_eq_left hp.ne_zero]
      exact gl_prime_pow_invertibility_density_eq (n := n) hp hkPos
    by_cases hr1 : r = 1
    · have hqEqPk : q = p ^ k := by rw [← hqSplit, hr1, mul_one]
      have hpfQ : q.primeFactors = {p} := by rw [hqEqPk, hpfPk]
      rw [hpfQ, Finset.prod_singleton, hqEqPk]
      exact hpkEq
    · have hr2 : 2 ≤ r := by omega
      have hrLt : r < q := by
        have hpk2 : 2 ≤ p ^ k := by
          calc 2 ≤ p := hp.two_le
            _ = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hkPos
        nlinarith
      have hihR := ih r hrLt hr2
      rw [← hqSplit, hmulEq, hpkEq, hihR]
      rw [hqSplit, hpfSplit, Finset.prod_insert hpNotMemR]

/-! ### Wave 25: Discrete Gaussian Folded-Mod, Variance, Interval-Peak, `TUniform` Folded-Mod,
    and `sparseTernary` Mod-2 Folding Theorems -/

/-- **Discrete Gaussian Interval Peak Probability Bound**:
For every Gaussian width `σ > 0` and integer radius `B : ℕ`, the probability mass of
`D_{ℤ, σ}` inside `[-B, B]` satisfies
`(∑_{k=-B}^{B} exp(-k² / (2σ²))) / (∑_{x ∈ ℤ} exp(-x² / (2σ²))) ≤ (2 B + 1) / (√(2π) σ)`. -/
theorem discreteGaussian_abs_le_prob_le {σ : ℝ} (hσ : 0 < σ) (B : ℕ) :
    (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))) ≤
      (2 * (B : ℝ) + 1) / (Real.sqrt (2 * Real.pi) * σ) := by
  have hpart := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσ
  have hZGeSqrt : Real.sqrt (2 * Real.pi) * σ ≤
      ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    le_trans (le_max_right _ _) hpart.2.1
  have hZPos : 0 < ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    lt_of_lt_of_le (by positivity) hZGeSqrt
  have hnumLe :
      ∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) ≤
        2 * (B : ℝ) + 1 := by
    calc ∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))
        ≤ ∑ _k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), (1 : ℝ) :=
          Finset.sum_le_sum fun k _ => Real.exp_le_one_iff.mpr
            (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
      _ = ((Finset.Icc (-(B : ℤ)) (B : ℤ)).card : ℝ) := by simp
      _ = 2 * (B : ℝ) + 1 := by
          rw [Int.card_Icc]
          have htoNat : ((B : ℤ) + 1 - -(B : ℤ)).toNat = 2 * B + 1 := by omega
          rw [htoNat]
          push_cast; ring
  calc (∑ k ∈ Finset.Icc (-(B : ℤ)) (B : ℤ), Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2))) /
        (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)))
      ≤ (2 * (B : ℝ) + 1) / (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))) :=
        div_le_div_of_nonneg_right hnumLe hZPos.le
    _ ≤ (2 * (B : ℝ) + 1) / (Real.sqrt (2 * Real.pi) * σ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hZGeSqrt

private theorem discreteGaussian_folded_sum_le_half {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : 1 ≤ p)
    {r : ℤ} (hr0 : 0 ≤ r) (hrHalf : 2 * r ≤ (p : ℤ)) :
    Summable (fun k : ℤ => Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) ∧
    ∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2)) ≤
      1 + Real.sqrt (2 * Real.pi) * σ / (p : ℝ) := by
  let f : ℝ → ℝ := fun t => Real.exp (-t ^ 2 / (2 * σ ^ 2))
  have hfNonneg : ∀ t : ℝ, 0 ≤ f t := fun t => (Real.exp_pos _).le
  have hfLe1 : ∀ t : ℝ, f t ≤ 1 := fun t =>
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hfEq : f = fun t => Real.exp (-(1 / (2 * σ ^ 2)) * t ^ 2) := by
    ext t; dsimp only [f]; congr 1; ring
  have hfInt : MeasureTheory.Integrable f MeasureTheory.volume := by
    rw [hfEq]; exact integrable_exp_neg_mul_sq (by positivity)
  have hfIntegral : ∫ t : ℝ, f t = Real.sqrt (2 * Real.pi) * σ := by
    rw [hfEq, integral_gaussian (1 / (2 * σ ^ 2))]
    have harg : Real.pi / (1 / (2 * σ ^ 2)) = 2 * Real.pi * σ ^ 2 := by
      field_simp [hσ.ne']
    rw [harg, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi), Real.sqrt_sq hσ.le]
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hr0R : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hrHalfR : 2 * (r : ℝ) ≤ (p : ℝ) := by exact_mod_cast hrHalf
  -- Map `m : ℤ` to `k = φ m ≠ 0` such that `f(p * φ m + r) ≤ f t` on `[p * m + r, p * (m + 1) + r]`.
  let φ : ℤ → ℤ := fun m => if 0 ≤ m then m + 1 else m
  have hcell : ∀ m : ℤ,
      (p : ℝ) * f ((p : ℝ) * (φ m : ℝ) + (r : ℝ)) ≤
        ∫ t in ((p : ℝ) * (m : ℝ) + (r : ℝ))..((p : ℝ) * ((m : ℝ) + 1) + (r : ℝ)), f t := by
    intro m
    have hab : (p : ℝ) * (m : ℝ) + (r : ℝ) ≤ (p : ℝ) * ((m : ℝ) + 1) + (r : ℝ) := by linarith
    have hmono : ∀ t ∈ Set.Icc ((p : ℝ) * (m : ℝ) + (r : ℝ)) ((p : ℝ) * ((m : ℝ) + 1) + (r : ℝ)),
        f ((p : ℝ) * (φ m : ℝ) + (r : ℝ)) ≤ f t := by
      intro t ht
      dsimp only [f]
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply neg_le_neg
      by_cases hm0 : 0 ≤ m
      · have hφ : (φ m : ℝ) = (m : ℝ) + 1 := by simp [φ, hm0]
        rw [hφ]
        have hm0R : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
        have ht0 : 0 ≤ t := by nlinarith [ht.1]
        nlinarith [ht.2]
      · have hφ : (φ m : ℝ) = (m : ℝ) := by simp [φ, hm0]
        rw [hφ]
        by_cases hm1 : m = -1
        · subst hm1
          simp only [Int.cast_neg, Int.cast_one] at ht ⊢
          nlinarith [ht.1, ht.2]
        · have hm2 : m ≤ -2 := by omega
          have hm2R : (m : ℝ) ≤ -2 := by exact_mod_cast hm2
          have htNeg : t ≤ 0 := by nlinarith [ht.2]
          nlinarith [ht.1]
    have hint := intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hfInt.intervalIntegrable) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul] at hint
    have hdiff : ((p : ℝ) * ((m : ℝ) + 1) + (r : ℝ)) - ((p : ℝ) * (m : ℝ) + (r : ℝ)) = (p : ℝ) := by
      ring
    rwa [hdiff] at hint
  have hfinBound : ∀ s : Finset ℤ,
      ∑ k ∈ s, f ((p : ℝ) * (k : ℝ) + (r : ℝ)) ≤ 1 + Real.sqrt (2 * Real.pi) * σ / (p : ℝ) := by
    intro s
    set N : ℕ := s.sup (fun k => k.natAbs) + 1
    have hsub : s ⊆ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      intro k hk
      have hle : k.natAbs ≤ s.sup (fun k => k.natAbs) := Finset.le_sup hk
      rw [Finset.mem_Icc]
      omega
    have h1 : ∑ k ∈ s, f ((p : ℝ) * (k : ℝ) + (r : ℝ)) ≤
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f ((p : ℝ) * (k : ℝ) + (r : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hfNonneg _)
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
      rw [Finset.mem_Icc]; omega
    rw [← Finset.add_sum_erase _ _ h0mem] at h1
    have h0le1 : f ((p : ℝ) * ((0 : ℤ) : ℝ) + (r : ℝ)) ≤ 1 := hfLe1 _
    -- Reindex `(Finset.Icc (-N) N).erase 0` via `j ∈ Finset.range (2 * N)` with `m = j - N`, `k = φ m`.
    have hbij :
        ∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, f ((p : ℝ) * (k : ℝ) + (r : ℝ)) =
        ∑ j ∈ Finset.range (2 * N), f ((p : ℝ) * (φ ((j : ℤ) - (N : ℤ)) : ℝ) + (r : ℝ)) := by
      symm
      refine Finset.sum_nbij' (fun j => φ ((j : ℤ) - (N : ℤ)))
        (fun k => if 0 < k then (k - 1 + (N : ℤ)).toNat else (k + (N : ℤ)).toNat) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        rw [Finset.mem_erase, Finset.mem_Icc]
        dsimp only [φ]
        split_ifs <;> omega
      · intro k hk
        rw [Finset.mem_erase, Finset.mem_Icc] at hk
        rw [Finset.mem_range]
        split_ifs <;> omega
      · intro j hj
        rw [Finset.mem_range] at hj
        dsimp only [φ]
        split_ifs <;> omega
      · intro k hk
        rw [Finset.mem_erase, Finset.mem_Icc] at hk
        dsimp only [φ]
        split_ifs <;> omega
      · intro _ _; rfl
    let a : ℕ → ℝ := fun j => (p : ℝ) * (((j : ℤ) - (N : ℤ) : ℤ) : ℝ) + (r : ℝ)
    have hsumCells :
        (p : ℝ) * ∑ j ∈ Finset.range (2 * N),
            f ((p : ℝ) * (φ ((j : ℤ) - (N : ℤ)) : ℝ) + (r : ℝ)) ≤
          ∑ j ∈ Finset.range (2 * N), ∫ t in a j..a (j + 1), f t := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have ha1 : a (j + 1) = (p : ℝ) * ((((j : ℤ) - (N : ℤ) : ℤ) : ℝ) + 1) + (r : ℝ) := by
        dsimp only [a]; push_cast; ring
      rw [ha1]
      exact hcell ((j : ℤ) - (N : ℤ))
    have htelescope :
        ∑ j ∈ Finset.range (2 * N), ∫ t in a j..a (j + 1), f t = ∫ t in a 0..a (2 * N), f t :=
      intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hfInt.intervalIntegrable)
    have ha0le : a 0 ≤ a (2 * N) := by
      dsimp only [a]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hintLe : ∫ t in a 0..a (2 * N), f t ≤ Real.sqrt (2 * Real.pi) * σ := by
      rw [intervalIntegral.integral_of_le ha0le, ← hfIntegral]
      exact MeasureTheory.setIntegral_le_integral hfInt (Filter.Eventually.of_forall hfNonneg)
    have heraseLe :
        ∑ k ∈ (Finset.Icc (-(N : ℤ)) (N : ℤ)).erase 0, f ((p : ℝ) * (k : ℝ) + (r : ℝ)) ≤
          Real.sqrt (2 * Real.pi) * σ / (p : ℝ) := by
      rw [hbij, le_div_iff₀' hpPos]
      exact le_trans hsumCells (by rw [htelescope]; exact hintLe)
    linarith
  exact ⟨summable_of_sum_le (fun _ => hfNonneg _) hfinBound,
         Real.tsum_le_of_sum_le (fun _ => hfNonneg _) hfinBound⟩

/-- **Discrete Gaussian Folded Mod-`p` Peak Probability Bound**:
For EVERY Gaussian width `σ > 0`, modulus `p ≥ 1`, and residue `0 ≤ r < p`, the folded mod-`p`
probability mass `Pr[D_{ℤ, σ} ≡ r (mod p)]` satisfies
`(∑_{k ∈ ℤ} exp(-(p k + r)² / (2σ²))) / (∑_{x ∈ ℤ} exp(-x² / (2σ²))) ≤ 1 / p + 1 / (√(2π) σ)`! -/
theorem discreteGaussian_folded_mod_peak_le {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : 1 ≤ p)
    {r : ℤ} (hr0 : 0 ≤ r) (hrp : r < p) :
    (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))) ≤
      1 / (p : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) := by
  have hpart := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσ
  have hZGeSqrt : Real.sqrt (2 * Real.pi) * σ ≤
      ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    le_trans (le_max_right _ _) hpart.2.1
  have hZPos : 0 < ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    lt_of_lt_of_le (by positivity) hZGeSqrt
  have hnumLe :
      ∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2)) ≤
        1 + Real.sqrt (2 * Real.pi) * σ / (p : ℝ) := by
    by_cases hhalf : 2 * r ≤ (p : ℤ)
    · exact (discreteGaussian_folded_sum_le_half hσ hp hr0 hhalf).2
    · set r' : ℤ := (p : ℤ) - r
      have hr'0 : 0 ≤ r' := by omega
      have hr'Half : 2 * r' ≤ (p : ℤ) := by omega
      have heq :
          (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) =
          ∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r' : ℝ)) ^ 2) / (2 * σ ^ 2)) := by
        rw [← (Equiv.subLeft (-1 : ℤ)).tsum_eq]
        congr 1; ext k
        simp only [Equiv.subLeft_apply, r']
        push_cast
        congr 2; ring
      rw [heq]
      exact (discreteGaussian_folded_sum_le_half hσ hp hr'0 hr'Half).2
  have hwPos : 0 < Real.sqrt (2 * Real.pi) * σ := by positivity
  calc (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) /
        (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)))
      ≤ (1 + Real.sqrt (2 * Real.pi) * σ / (p : ℝ)) /
          (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))) :=
        div_le_div_of_nonneg_right hnumLe hZPos.le
    _ ≤ (1 + Real.sqrt (2 * Real.pi) * σ / (p : ℝ)) / (Real.sqrt (2 * Real.pi) * σ) :=
        div_le_div_of_nonneg_left (by positivity) hwPos hZGeSqrt
    _ = 1 / (p : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) := by
        field_simp [hwPos.ne', (show (p : ℝ) ≠ 0 by exact_mod_cast (show p ≠ 0 by omega))]
        ring

private theorem discreteGaussian_folded_prob_pos_le_one {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : 1 ≤ p)
    {r : ℤ} (hr0 : 0 ≤ r) (hrp : r < p) :
    0 < (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))) ∧
    (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))) ≤ 1 := by
  have hpart := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσ
  have hZPos : 0 < ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) :=
    lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hpart.2.1)
  have hSumK : Summable (fun k : ℤ => Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) := by
    by_cases hhalf : 2 * r ≤ (p : ℤ)
    · exact (discreteGaussian_folded_sum_le_half hσ hp hr0 hhalf).1
    · have hhalf' := (discreteGaussian_folded_sum_le_half hσ hp (r := (p : ℤ) - r) (by omega) (by omega)).1
      have hcomp := hhalf'.comp_injective (Equiv.subLeft (-1 : ℤ)).injective
      convert hcomp using 1; ext k
      simp only [Function.comp_apply, Equiv.subLeft_apply]
      push_cast; congr 2; ring
  have hnumPos : 0 < ∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2)) :=
    lt_of_lt_of_le (Real.exp_pos _) (hSumK.le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le))
  have hnumLeZ :
      ∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2)) ≤
        ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    refine Real.tsum_le_of_sum_le (fun _ => (Real.exp_pos _).le) fun s => ?_
    let g : ℤ → ℤ := fun k => (p : ℤ) * k + r
    have hginj : Function.Injective g := by
      intro k₁ k₂ h
      dsimp only [g] at h
      have : (p : ℤ) * k₁ = (p : ℤ) * k₂ := by linarith
      exact mul_left_cancel₀ (by exact_mod_cast (show p ≠ 0 by omega)) this
    have himg :
        ∑ k ∈ s, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2)) =
        ∑ x ∈ s.image g, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) := by
      rw [Finset.sum_image (fun a _ b _ h => hginj h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [g]; push_cast; rfl
    rw [himg]
    exact hpart.1.sum_le_tsum (s.image g) (fun _ _ => (Real.exp_pos _).le)
  exact ⟨div_pos hnumPos hZPos, (div_le_one hZPos).mpr hnumLeZ⟩

/-- **Integer-Centered Discrete Gaussian Folded Mod-`p` Peak Probability Bound (Translation Invariance)**:
For EVERY Gaussian width `σ > 0`, EVERY modulus `p ≥ 1`, EVERY integer center `μ : ℤ`, and EVERY
residue `r : ℤ`, translating `D_{ℤ, σ, μ}` by `-μ` reduces to the centered bound:
`(∑_{k ∈ ℤ} exp(-(p k + r - μ)² / (2σ²))) / (∑_{x ∈ ℤ} exp(-(x - μ)² / (2σ²))) ≤ 1 / p + 1 / (√(2π) σ)`! -/
theorem discreteGaussian_int_center_folded_mod_peak_le {σ : ℝ} (hσ : 0 < σ) {p : ℕ} (hp : 1 ≤ p)
    (μ r : ℤ) :
    (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ) - (μ : ℝ)) ^ 2) / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(((x : ℝ) - (μ : ℝ)) ^ 2) / (2 * σ ^ 2))) ≤
      1 / (p : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) := by
  have hpPosZ : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp
  set q₀ : ℤ := (r - μ) / (p : ℤ)
  set r₀ : ℤ := (r - μ) % (p : ℤ)
  have hr₀0 : 0 ≤ r₀ := Int.emod_nonneg (r - μ) hpPosZ.ne'
  have hr₀p : r₀ < (p : ℤ) := Int.emod_lt_of_pos (r - μ) hpPosZ
  have hdivMod : (p : ℤ) * q₀ + r₀ = r - μ := Int.mul_ediv_add_emod (r - μ) (p : ℤ)
  have hnumEq :
      (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ) - (μ : ℝ)) ^ 2) / (2 * σ ^ 2))) =
      ∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r₀ : ℝ)) ^ 2) / (2 * σ ^ 2)) := by
    rw [← (Equiv.addRight (-q₀)).tsum_eq]
    congr 1; ext k
    change Real.exp (-(((p : ℝ) * ((k + -q₀ : ℤ) : ℝ) + (r : ℝ) - (μ : ℝ)) ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-(((p : ℝ) * (k : ℝ) + (r₀ : ℝ)) ^ 2) / (2 * σ ^ 2))
    have hZ : ((p : ℤ) * (k + -q₀) + r - μ : ℤ) = (p : ℤ) * k + r₀ := by linarith
    have hR : (p : ℝ) * ((k + -q₀ : ℤ) : ℝ) + (r : ℝ) - (μ : ℝ) = (p : ℝ) * (k : ℝ) + (r₀ : ℝ) := by
      exact_mod_cast hZ
    rw [hR]
  have hdenEq :
      (∑' x : ℤ, Real.exp (-(((x : ℝ) - (μ : ℝ)) ^ 2) / (2 * σ ^ 2))) =
      ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    rw [← (Equiv.addRight μ).tsum_eq]
    congr 1; ext x
    change Real.exp (-((((x + μ : ℤ) : ℝ) - (μ : ℝ)) ^ 2) / (2 * σ ^ 2)) =
      Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))
    rw [Int.cast_add, add_sub_cancel_right]
  rw [hnumEq, hdenEq]
  exact discreteGaussian_folded_mod_peak_le hσ hp hr₀0 hr₀p

/-- **General Real-Center Discrete Gaussian Folded Mod-`p` Peak Probability Bound**:
For EVERY Gaussian width `σ > 0`, EVERY modulus `p ≥ 1`, EVERY real center `μ : ℝ` (not just
integer centers!), and EVERY residue `r : ℤ`, the folded mod-`p` probability mass satisfies
`(∑_{k ∈ ℤ} exp(-(p k + r - μ)² / (2σ²))) / (∑_{x ∈ ℤ} exp(-(x - μ)² / (2σ²))) ≤ 1 / p + 1 / (√(2π) σ)`!
Proof combines:
1. Elementary cosh-symmetrization `Z(σ, μ) ≥ exp(-(x₀ - μ)² / (2σ²)) · Z(σ, 0) ≥ exp(-(x₀ - μ)² / (2σ²)) · √(2π) σ`
   for EVERY `x₀ ∈ ℤ`, and
2. Disjoint `p`-block unimodal pigeonhole grouping around the closest congruence point `x₀ = p k₀ + r`
   (`|x₀ - μ| ≤ p / 2`), yielding `p · ∑_{k ≠ k₀} f(p k + r) ≤ Z(σ, μ) - f(x₀)`. -/
theorem discreteGaussian_real_center_folded_mod_peak_le {σ : ℝ} (hσ : 0 < σ)
    {p : ℕ} (hp : 1 ≤ p) (μ : ℝ) (r : ℤ) :
    (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ) - μ) ^ 2) / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(((x : ℝ) - μ) ^ 2) / (2 * σ ^ 2))) ≤
      1 / (p : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) := by
  let f : ℝ → ℝ := fun t => Real.exp (-((t - μ) ^ 2) / (2 * σ ^ 2))
  have hfPos : ∀ t : ℝ, 0 < f t := fun t => Real.exp_pos _
  have hfAnti : ∀ t₁ t₂ : ℝ, |t₁ - μ| ≤ |t₂ - μ| → f t₂ ≤ f t₁ := by
    intro t₁ t₂ hle
    apply Real.exp_le_exp.mpr
    have hsq : (t₁ - μ) ^ 2 ≤ (t₂ - μ) ^ 2 := by
      have h := sq_le_sq.mpr hle
      exact h
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- Step 1: Summability of `x ↦ f x` over `ℤ` via comparison with `D_{ℤ, √2 σ}`.
  have hfSum : Summable (fun x : ℤ => f (x : ℝ)) := by
    set m : ℤ := ⌊μ⌋
    set δ : ℝ := μ - (m : ℝ)
    have hpart2 := gaussian_integer_partition_ge_sqrt_two_pi_sigma (show 0 < Real.sqrt 2 * σ by positivity)
    have hdom : Summable (fun t : ℤ => Real.exp (δ ^ 2 / (2 * σ ^ 2)) *
        Real.exp (-(t : ℝ) ^ 2 / (2 * (Real.sqrt 2 * σ) ^ 2))) :=
      hpart2.1.mul_left _
    have hshift : Summable (fun t : ℤ => f (((t + m : ℤ) : ℝ))) := by
      refine hdom.of_nonneg_of_le (fun t => (hfPos _).le) fun t => ?_
      dsimp only [f]
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hsq2 : (Real.sqrt 2 * σ) ^ 2 = 2 * σ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      rw [hsq2]
      have hsub : ((t + m : ℤ) : ℝ) - μ = (t : ℝ) - δ := by
        dsimp only [δ]; push_cast; ring
      rw [hsub]
      have hquad : (t : ℝ) ^ 2 / 2 - δ ^ 2 ≤ ((t : ℝ) - δ) ^ 2 := by
        nlinarith [sq_nonneg ((t : ℝ) - 2 * δ)]
      have hdenPos : 0 < 2 * σ ^ 2 := by positivity
      have hden4 : 0 < 4 * σ ^ 2 := by positivity
      have hrew : δ ^ 2 / (2 * σ ^ 2) + -(t : ℝ) ^ 2 / (2 * (2 * σ ^ 2)) =
          -((t : ℝ) ^ 2 / 2 - δ ^ 2) / (2 * σ ^ 2) := by
        field_simp [hdenPos.ne']; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) hdenPos.le
    have := hshift.comp_injective (Equiv.addRight (-m)).injective
    convert this using 1; ext x; simp [Function.comp_apply]
  set Z : ℝ := ∑' x : ℤ, f (x : ℝ)
  -- Step 2: For EVERY `x₀ : ℤ`, `f x₀ * √(2π) σ ≤ Z` via `cosh` symmetrization!
  have hpeakBound : ∀ x₀ : ℤ, f (x₀ : ℝ) * (Real.sqrt (2 * Real.pi) * σ) ≤ Z := by
    intro x₀
    set y : ℝ := (x₀ : ℝ) - μ
    have hpart := gaussian_integer_partition_ge_sqrt_two_pi_sigma hσ
    have hZ0Ge : Real.sqrt (2 * Real.pi) * σ ≤ ∑' t : ℤ, Real.exp (-(t : ℝ) ^ 2 / (2 * σ ^ 2)) :=
      le_trans (le_max_right _ _) hpart.2.1
    have hshift1 : Summable (fun t : ℤ => f (((x₀ + t : ℤ) : ℝ))) :=
      hfSum.comp_injective (Equiv.addLeft x₀).injective
    have hshift2 : Summable (fun t : ℤ => f (((x₀ - t : ℤ) : ℝ))) :=
      hfSum.comp_injective (Equiv.subLeft x₀).injective
    have hZ1 : ∑' t : ℤ, f (((x₀ + t : ℤ) : ℝ)) = Z :=
      (Equiv.addLeft x₀).tsum_eq (fun x : ℤ => f (x : ℝ))
    have hZ2 : ∑' t : ℤ, f (((x₀ - t : ℤ) : ℝ)) = Z :=
      (Equiv.subLeft x₀).tsum_eq (fun x : ℤ => f (x : ℝ))
    have hpw : ∀ t : ℤ,
        f (x₀ : ℝ) * Real.exp (-(t : ℝ) ^ 2 / (2 * σ ^ 2)) ≤
          (1 / 2 : ℝ) * (f (((x₀ + t : ℤ) : ℝ)) + f (((x₀ - t : ℤ) : ℝ))) := by
      intro t
      dsimp only [f]
      set u : ℝ := (t : ℝ) * y / σ ^ 2
      have hexp1 : -((((x₀ + t : ℤ) : ℝ) - μ) ^ 2) / (2 * σ ^ 2) =
          -(y ^ 2) / (2 * σ ^ 2) + -(t : ℝ) ^ 2 / (2 * σ ^ 2) + (-u) := by
        dsimp only [y, u]; push_cast; field_simp [hσ.ne']; ring
      have hexp2 : -((((x₀ - t : ℤ) : ℝ) - μ) ^ 2) / (2 * σ ^ 2) =
          -(y ^ 2) / (2 * σ ^ 2) + -(t : ℝ) ^ 2 / (2 * σ ^ 2) + u := by
        dsimp only [y, u]; push_cast; field_simp [hσ.ne']; ring
      have hcosh : (2 : ℝ) ≤ Real.exp (-u) + Real.exp u := by
        have hpos : 0 < Real.exp u := Real.exp_pos u
        have hmul : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        have hsq : 0 ≤ (Real.exp u - 1) ^ 2 := sq_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left hsq (Real.exp_pos (-u)).le]
      rw [hexp1, hexp2, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
      have hbaseNn : 0 ≤ Real.exp (-(y ^ 2) / (2 * σ ^ 2)) * Real.exp (-(t : ℝ) ^ 2 / (2 * σ ^ 2)) := by
        positivity
      have hfy : Real.exp (-(((x₀ : ℝ) - μ) ^ 2) / (2 * σ ^ 2)) = Real.exp (-(y ^ 2) / (2 * σ ^ 2)) := rfl
      rw [hfy]
      nlinarith
    have hsumLe := Summable.tsum_le_tsum hpw (hpart.1.mul_left (f (x₀ : ℝ)))
      ((hshift1.add hshift2).mul_left (1 / 2 : ℝ))
    rw [tsum_mul_left, tsum_mul_left, hshift1.tsum_add hshift2, hZ1, hZ2] at hsumLe
    have havgEq : (1 / 2 : ℝ) * (Z + Z) = Z := by ring
    rw [havgEq] at hsumLe
    exact le_trans (mul_le_mul_of_nonneg_left hZ0Ge (hfPos _).le) hsumLe
  have hZPos : 0 < Z := lt_of_lt_of_le (by positivity) (hpeakBound 0)
  -- Step 3: Pick closest congruence point `k₀ = ⌊(μ - r) / p + 1/2⌋` so `|p k₀ + r - μ| ≤ p / 2`.
  have hpPos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  set k₀ : ℤ := ⌊(μ - (r : ℝ)) / (p : ℝ) + 1 / 2⌋
  set d₀ : ℝ := (p : ℝ) * (k₀ : ℝ) + (r : ℝ) - μ
  have hd₀Le : -(p : ℝ) / 2 ≤ d₀ ∧ d₀ ≤ (p : ℝ) / 2 := by
    have hfl := Int.floor_le ((μ - (r : ℝ)) / (p : ℝ) + 1 / 2)
    have hlt := Int.lt_floor_add_one ((μ - (r : ℝ)) / (p : ℝ) + 1 / 2)
    have h1 : -((p : ℝ) / 2) ≤ (p : ℝ) * ((k₀ : ℝ) - (μ - (r : ℝ)) / (p : ℝ)) := by
      have : -(1 / 2 : ℝ) ≤ (k₀ : ℝ) - (μ - (r : ℝ)) / (p : ℝ) := by linarith
      nlinarith
    have h2 : (p : ℝ) * ((k₀ : ℝ) - (μ - (r : ℝ)) / (p : ℝ)) ≤ (p : ℝ) / 2 := by
      have : (k₀ : ℝ) - (μ - (r : ℝ)) / (p : ℝ) ≤ 1 / 2 := by linarith
      nlinarith
    have hdEq : d₀ = (p : ℝ) * ((k₀ : ℝ) - (μ - (r : ℝ)) / (p : ℝ)) := by
      dsimp only [d₀]; field_simp [hpPos.ne']; ring
    rw [hdEq]; constructor <;> linarith
  -- Step 4: Bound every finite sum `∑_{k ∈ s} f (p k + r) ≤ f (p k₀ + r) + Z / p` by disjoint `p`-blocks!
  have hfinBound : ∀ s : Finset ℤ,
      ∑ k ∈ s, f ((p : ℝ) * (k : ℝ) + (r : ℝ)) ≤
        f ((p : ℝ) * (k₀ : ℝ) + (r : ℝ)) + Z / (p : ℝ) := by
    intro s
    set s' := s.erase k₀
    have hsplit : ∑ k ∈ s, f ((p : ℝ) * (k : ℝ) + (r : ℝ)) ≤
        f ((p : ℝ) * (k₀ : ℝ) + (r : ℝ)) + ∑ k ∈ s', f ((p : ℝ) * (k : ℝ) + (r : ℝ)) := by
      by_cases hk0 : k₀ ∈ s
      · rw [← Finset.add_sum_erase s _ hk0]
      · dsimp only [s']; rw [Finset.erase_eq_of_notMem hk0]
        linarith [hfPos ((p : ℝ) * (k₀ : ℝ) + (r : ℝ))]
    let ψ : ℤ × Fin p → ℤ := fun q =>
      if k₀ < q.1 then (p : ℤ) * q.1 + r - (q.2.val : ℤ) else (p : ℤ) * q.1 + r + (q.2.val : ℤ)
    set prodSet : Finset (ℤ × Fin p) := s' ×ˢ (Finset.univ : Finset (Fin p))
    have hψInj : Set.InjOn ψ (prodSet : Set (ℤ × Fin p)) := by
      intro a ha b hb hab
      obtain ⟨ha1, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp ha)
      obtain ⟨hb1, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hb)
      have haNe : a.1 ≠ k₀ := (Finset.mem_erase.mp ha1).1
      have hbNe : b.1 ≠ k₀ := (Finset.mem_erase.mp hb1).1
      have ha2Lt : (a.2.val : ℤ) < (p : ℤ) := by exact_mod_cast a.2.isLt
      have hb2Lt : (b.2.val : ℤ) < (p : ℤ) := by exact_mod_cast b.2.isLt
      dsimp only [ψ] at hab
      by_cases haGt : k₀ < a.1 <;> by_cases hbGt : k₀ < b.1
      · rw [ite_eq_left haGt, ite_eq_left hbGt] at hab
        have hmul : (p : ℤ) * (a.1 - b.1) = (a.2.val : ℤ) - (b.2.val : ℤ) := by linarith
        have h1eq : a.1 = b.1 := by nlinarith
        rw [h1eq, sub_self, mul_zero] at hmul
        have h2eq : a.2 = b.2 := Fin.ext (by omega)
        exact Prod.ext h1eq h2eq
      · rw [ite_eq_left haGt, ite_eq_right hbGt] at hab
        have hbLt : b.1 < k₀ := lt_of_le_of_ne (le_of_not_gt hbGt) hbNe
        have hAgt : (p : ℤ) * k₀ + r < (p : ℤ) * a.1 + r - (a.2.val : ℤ) := by nlinarith
        have hBlt : (p : ℤ) * b.1 + r + (b.2.val : ℤ) < (p : ℤ) * k₀ + r := by nlinarith
        linarith
      · rw [ite_eq_right haGt, ite_eq_left hbGt] at hab
        have haLt : a.1 < k₀ := lt_of_le_of_ne (le_of_not_gt haGt) haNe
        have hAlt : (p : ℤ) * a.1 + r + (a.2.val : ℤ) < (p : ℤ) * k₀ + r := by nlinarith
        have hBgt : (p : ℤ) * k₀ + r < (p : ℤ) * b.1 + r - (b.2.val : ℤ) := by nlinarith
        linarith
      · rw [ite_eq_right haGt, ite_eq_right hbGt] at hab
        have hmul : (p : ℤ) * (a.1 - b.1) = (b.2.val : ℤ) - (a.2.val : ℤ) := by linarith
        have h1eq : a.1 = b.1 := by nlinarith
        rw [h1eq, sub_self, mul_zero] at hmul
        have h2eq : a.2 = b.2 := Fin.ext (by omega)
        exact Prod.ext h1eq h2eq
    have hcellLe : ∀ q ∈ s' ×ˢ (Finset.univ : Finset (Fin p)),
        f ((p : ℝ) * (q.1 : ℝ) + (r : ℝ)) ≤ f ((ψ q : ℤ) : ℝ) := by
      intro q hq
      have hqNe : q.1 ≠ k₀ := (Finset.mem_erase.mp (Finset.mem_product.mp hq).1).1
      have hjNn : (0 : ℝ) ≤ (q.2.val : ℝ) := Nat.cast_nonneg _
      have hjLe : (q.2.val : ℝ) ≤ (p : ℝ) - 1 := by
        have : q.2.val + 1 ≤ p := q.2.isLt
        exact_mod_cast (by omega : (q.2.val : ℤ) ≤ (p : ℤ) - 1)
      apply hfAnti
      dsimp only [ψ]
      by_cases hgt : k₀ < q.1
      · rw [ite_eq_left hgt]
        have hm1 : (1 : ℝ) ≤ (q.1 : ℝ) - (k₀ : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ q.1 - k₀)
        have hcurPos : 0 ≤ (p : ℝ) * (q.1 : ℝ) + (r : ℝ) - μ := by
          have : (p : ℝ) * (q.1 : ℝ) + (r : ℝ) - μ = (p : ℝ) * ((q.1 : ℝ) - (k₀ : ℝ)) + d₀ := by
            dsimp only [d₀]; ring
          nlinarith [hd₀Le.1]
        have hrew : (((p : ℤ) * q.1 + r - (q.2.val : ℤ) : ℤ) : ℝ) - μ =
            ((p : ℝ) * (q.1 : ℝ) + (r : ℝ) - μ) - (q.2.val : ℝ) := by push_cast; ring
        rw [hrew, abs_of_nonneg hcurPos, abs_le]
        have : (p : ℝ) * (q.1 : ℝ) + (r : ℝ) - μ = (p : ℝ) * ((q.1 : ℝ) - (k₀ : ℝ)) + d₀ := by
          dsimp only [d₀]; ring
        constructor <;> nlinarith [hd₀Le.1, hd₀Le.2]
      · rw [ite_eq_right hgt]
        have hlt : q.1 < k₀ := lt_of_le_of_ne (le_of_not_gt hgt) hqNe
        have hm1 : (1 : ℝ) ≤ (k₀ : ℝ) - (q.1 : ℝ) := by exact_mod_cast (by omega : (1 : ℤ) ≤ k₀ - q.1)
        have hcurNeg : (p : ℝ) * (q.1 : ℝ) + (r : ℝ) - μ ≤ 0 := by
          have : (p : ℝ) * (q.1 : ℝ) + (r : ℝ) - μ = d₀ - (p : ℝ) * ((k₀ : ℝ) - (q.1 : ℝ)) := by
            dsimp only [d₀]; ring
          nlinarith [hd₀Le.2]
        have hrew : (((p : ℤ) * q.1 + r + (q.2.val : ℤ) : ℤ) : ℝ) - μ =
            ((p : ℝ) * (q.1 : ℝ) + (r : ℝ) - μ) + (q.2.val : ℝ) := by push_cast; ring
        rw [hrew, abs_of_nonpos hcurNeg, abs_le]
        have : (p : ℝ) * (q.1 : ℝ) + (r : ℝ) - μ = d₀ - (p : ℝ) * ((k₀ : ℝ) - (q.1 : ℝ)) := by
          dsimp only [d₀]; ring
        constructor <;> nlinarith [hd₀Le.1, hd₀Le.2]
    have hblockSum :
        (p : ℝ) * ∑ k ∈ s', f ((p : ℝ) * (k : ℝ) + (r : ℝ)) ≤ Z := by
      calc (p : ℝ) * ∑ k ∈ s', f ((p : ℝ) * (k : ℝ) + (r : ℝ))
          = ∑ k ∈ s', ∑ _j ∈ (Finset.univ : Finset (Fin p)), f ((p : ℝ) * (k : ℝ) + (r : ℝ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = ∑ q ∈ prodSet, f ((p : ℝ) * (q.1 : ℝ) + (r : ℝ)) :=
            (Finset.sum_product s' (Finset.univ : Finset (Fin p))
              (fun q : ℤ × Fin p => f ((p : ℝ) * (q.1 : ℝ) + (r : ℝ)))).symm
        _ ≤ ∑ q ∈ prodSet, f ((ψ q : ℤ) : ℝ) :=
            Finset.sum_le_sum hcellLe
        _ = ∑ x ∈ prodSet.image ψ, f (x : ℝ) :=
            (Finset.sum_image (f := fun x : ℤ => f (x : ℝ)) hψInj).symm
        _ ≤ Z := hfSum.sum_le_tsum _ (fun _ _ => (hfPos _).le)
    have hdivLe : ∑ k ∈ s', f ((p : ℝ) * (k : ℝ) + (r : ℝ)) ≤ Z / (p : ℝ) :=
      (le_div_iff₀' hpPos).mpr hblockSum
    linarith
  have htsumLe :
      ∑' k : ℤ, f ((p : ℝ) * (k : ℝ) + (r : ℝ)) ≤
        f ((p : ℝ) * (k₀ : ℝ) + (r : ℝ)) + Z / (p : ℝ) :=
    Real.tsum_le_of_sum_le (fun _ => (hfPos _).le) hfinBound
  have hpeakK0 : f (((p : ℤ) * k₀ + r : ℤ) : ℝ) * (Real.sqrt (2 * Real.pi) * σ) ≤ Z :=
    hpeakBound ((p : ℤ) * k₀ + r)
  have hpeakK0' : f ((p : ℝ) * (k₀ : ℝ) + (r : ℝ)) / Z ≤ 1 / (Real.sqrt (2 * Real.pi) * σ) := by
    have hcast : (((p : ℤ) * k₀ + r : ℤ) : ℝ) = (p : ℝ) * (k₀ : ℝ) + (r : ℝ) := by push_cast; rfl
    rw [hcast] at hpeakK0
    rw [div_le_div_iff₀ hZPos (by positivity)]
    linarith
  calc (∑' k : ℤ, f ((p : ℝ) * (k : ℝ) + (r : ℝ))) / Z
      ≤ (f ((p : ℝ) * (k₀ : ℝ) + (r : ℝ)) + Z / (p : ℝ)) / Z :=
        div_le_div_of_nonneg_right htsumLe hZPos.le
    _ = f ((p : ℝ) * (k₀ : ℝ) + (r : ℝ)) / Z + 1 / (p : ℝ) := by
        rw [add_div, div_div_cancel_left₀ hZPos.ne', one_div]
    _ ≤ 1 / (p : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) := by linarith

/-- **Connection to `foldedModMinEntropyReal` for Centered Discrete Gaussians (`μ = 0`, `p ≥ 2`)**:
For centered `d = .discreteGaussian s 0` or `.discreteGaussianAlpha α q 0` with `σ = d.stddevReal n > 0`,
and EVERY modulus `p ≥ 2` and residue `0 ≤ r < p`, `d.foldedModMinEntropyReal n` soundly
lower-bounds the exact folded mod-`p` min-entropy `-log₂(Pr[D_{ℤ, σ} ≡ r (mod p)])`! -/
theorem discreteGaussian_foldedModMinEntropyReal_le {d : NoiseDist} {n p : ℕ} {r : ℤ}
    (hd : (∃ s, d = .discreteGaussian s 0) ∨ (∃ α q, d = .discreteGaussianAlpha α q 0))
    (hσ : 0 < d.stddevReal n) (hp : 2 ≤ p) (hr0 : 0 ≤ r) (hrp : r < p) :
    let σ := d.stddevReal n
    let P := (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)))
    d.foldedModMinEntropyReal n ≤ Real.log (1 / P) / Real.log 2 := by
  intro σ P
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP := discreteGaussian_folded_prob_pos_le_one hσ (by omega) hr0 hrp
  have hrhsNn : 0 ≤ Real.log (1 / P) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hP.1).mpr hP.2)) hln2.le
  have hdef : d.foldedModMinEntropyReal n =
      if Real.sqrt (2 * Real.pi) * σ ≤ 2 then 0
      else Real.log (1 / ((1 / 2 : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ))) / Real.log 2 := by
    rcases hd with ⟨s, rfl⟩ | ⟨α, q, rfl⟩ <;> rfl
  rw [hdef]
  split_ifs with hw
  · exact hrhsNn
  · push Not at hw
    have hpeak := discreteGaussian_folded_mod_peak_le hσ (by omega) hr0 hrp
    have hpLe : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
    have hPle : P ≤ (1 / 2 : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) := le_trans hpeak (by linarith)
    apply div_le_div_of_nonneg_right _ hln2.le
    exact Real.log_le_log (one_div_pos.mpr (by positivity)) (one_div_le_one_div_of_le hP.1 hPle)

/-- **Connection to `foldedModGe3MinEntropyReal` for Centered Discrete Gaussians (`μ = 0`, `p ≥ 3`)**:
For centered `d = .discreteGaussian s 0` or `.discreteGaussianAlpha α q 0` with `σ = d.stddevReal n > 0`,
and EVERY modulus `p ≥ 3` and residue `0 ≤ r < p`, `d.foldedModGe3MinEntropyReal n` soundly
lower-bounds `-log₂(Pr[D_{ℤ, σ} ≡ r (mod p)])`! -/
theorem discreteGaussian_foldedModGe3MinEntropyReal_le {d : NoiseDist} {n p : ℕ} {r : ℤ}
    (hd : (∃ s, d = .discreteGaussian s 0) ∨ (∃ α q, d = .discreteGaussianAlpha α q 0))
    (hσ : 0 < d.stddevReal n) (hp : 3 ≤ p) (hr0 : 0 ≤ r) (hrp : r < p) :
    let σ := d.stddevReal n
    let P := (∑' k : ℤ, Real.exp (-(((p : ℝ) * (k : ℝ) + (r : ℝ)) ^ 2) / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)))
    d.foldedModGe3MinEntropyReal n ≤ Real.log (1 / P) / Real.log 2 := by
  intro σ P
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hP := discreteGaussian_folded_prob_pos_le_one hσ (by omega) hr0 hrp
  have hrhsNn : 0 ≤ Real.log (1 / P) / Real.log 2 :=
    div_nonneg (Real.log_nonneg ((one_le_div hP.1).mpr hP.2)) hln2.le
  have hdef : d.foldedModGe3MinEntropyReal n =
      if Real.sqrt (2 * Real.pi) * σ ≤ 3 / 2 then 0
      else if (1 / 3 : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) ≤ 0 ∨
          1 ≤ (1 / 3 : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) then 0
      else Real.log (1 / ((1 / 3 : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ))) / Real.log 2 := by
    rcases hd with ⟨s, rfl⟩ | ⟨α, q, rfl⟩ <;> rfl
  rw [hdef]
  split_ifs with hw hbad
  · exact hrhsNn
  · exact hrhsNn
  · push Not at hw
    have hpeak := discreteGaussian_folded_mod_peak_le hσ (by omega) hr0 hrp
    have hpLe : (1 : ℝ) / (p : ℝ) ≤ 1 / 3 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
    have hPle : P ≤ (1 / 3 : ℝ) + 1 / (Real.sqrt (2 * Real.pi) * σ) := le_trans hpeak (by linarith)
    apply div_le_div_of_nonneg_right _ hln2.le
    exact Real.log_le_log (one_div_pos.mpr (by positivity)) (one_div_le_one_div_of_le hP.1 hPle)

/-- **Discrete Gaussian Variance Bound (`Var(D_{ℤ, σ}) ≤ σ²`, via Poisson Summation)**:
For EVERY `σ > 0`, the exact second moment of the centered discrete Gaussian `D_{ℤ, σ}` over `ℤ`
never exceeds the continuous variance `σ²`:
`(∑_{x ∈ ℤ} x² exp(-x² / (2σ²))) / (∑_{x ∈ ℤ} exp(-x² / (2σ²))) ≤ σ²`! -/
theorem discreteGaussian_variance_le_sigma_sq {σ : ℝ} (hσ : 0 < σ) :
    (∑' x : ℤ, (x : ℝ) ^ 2 * Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))) /
      (∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2))) ≤ σ ^ 2 := by
  have hsumQuad : ∀ c : ℝ, 0 < c → Summable (fun z : ℤ => Real.exp (-c * (z : ℝ) ^ 2)) := by
    intro c hc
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
    apply Summable.of_nat_of_neg hnat
    simpa only [Int.cast_neg, Int.cast_natCast, neg_sq] using hnat
  let g : ℝ → ℝ := fun t => ∑' k : ℤ, Real.exp (-Real.pi * t * (k : ℝ) ^ 2)
  let h : ℝ → ℝ := fun t => ∑' m : ℤ, Real.exp (-Real.pi / t * (m : ℝ) ^ 2)
  have hgSummable : ∀ t : ℝ, 0 < t → Summable (fun k : ℤ => Real.exp (-Real.pi * t * (k : ℝ) ^ 2)) := by
    intro t ht
    have heq : (fun k : ℤ => Real.exp (-Real.pi * t * (k : ℝ) ^ 2)) =
        (fun k : ℤ => Real.exp (-(Real.pi * t) * (k : ℝ) ^ 2)) := by ext k; congr 1; ring
    rw [heq]; exact hsumQuad (Real.pi * t) (mul_pos Real.pi_pos ht)
  have hhSummable : ∀ t : ℝ, 0 < t → Summable (fun m : ℤ => Real.exp (-Real.pi / t * (m : ℝ) ^ 2)) := by
    intro t ht
    have heq : (fun m : ℤ => Real.exp (-Real.pi / t * (m : ℝ) ^ 2)) =
        (fun m : ℤ => Real.exp (-(Real.pi / t) * (m : ℝ) ^ 2)) := by ext m; rw [neg_div]
    rw [heq]; exact hsumQuad (Real.pi / t) (div_pos Real.pi_pos ht)
  set a : ℝ := 1 / (2 * Real.pi * σ ^ 2)
  have haPos : 0 < a := by dsimp only [a]; positivity
  have hgEqZ : g a = ∑' x : ℤ, Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) := by
    dsimp only [g]; congr 1; ext x; congr 1; dsimp only [a]; field_simp [Real.pi_pos.ne', hσ.ne']
  have hgaPos : 0 < g a := by
    dsimp only [g]
    exact lt_of_lt_of_le (Real.exp_pos _) ((hgSummable a haPos).le_tsum (0 : ℤ) (fun _ _ => (Real.exp_pos _).le))
  -- For any `ε > 0`, Poisson summation + monotonicity of `h` gives `g a - g (a + ε) ≤ ε * g a / ((a + ε) * (1 + √(a / (a + ε))))`.
  have hdiffBound : ∀ ε : ℝ, 0 < ε →
      g a - g (a + ε) ≤ ε * g a / ((a + ε) * (1 + Real.sqrt (a / (a + ε)))) := by
    intro ε hε
    have haePos : 0 < a + ε := by linarith
    have hhMono : h a ≤ h (a + ε) := by
      refine Summable.tsum_le_tsum (fun m => ?_) (hhSummable a haPos) (hhSummable (a + ε) haePos)
      apply Real.exp_le_exp.mpr
      rw [neg_div, neg_div]
      have hdivLe : Real.pi / (a + ε) ≤ Real.pi / a :=
        div_le_div_of_nonneg_left Real.pi_pos.le haPos (by linarith)
      nlinarith [sq_nonneg (m : ℝ)]
    have hpa := Real.tsum_exp_neg_mul_int_sq haPos
    have hpae := Real.tsum_exp_neg_mul_int_sq haePos
    have hgGe : Real.sqrt (a / (a + ε)) * g a ≤ g (a + ε) := by
      change Real.sqrt (a / (a + ε)) * (∑' k : ℤ, Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) ≤
        ∑' k : ℤ, Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2)
      rw [hpa, hpae, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
      have hfac : Real.sqrt (a / (a + ε)) * (1 / Real.sqrt a) = 1 / Real.sqrt (a + ε) := by
        rw [Real.sqrt_div haPos.le]
        have hsA : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr haPos).ne'
        have hsAE : Real.sqrt (a + ε) ≠ 0 := (Real.sqrt_pos.mpr haePos).ne'
        field_simp [hsA, hsAE]
      rw [← mul_assoc, hfac]
      exact mul_le_mul_of_nonneg_left hhMono (by positivity)
    have h1m : 1 - Real.sqrt (a / (a + ε)) =
        ε / ((a + ε) * (1 + Real.sqrt (a / (a + ε)))) := by
      have hden1 : 1 + Real.sqrt (a / (a + ε)) ≠ 0 := by positivity
      have hsq : (Real.sqrt (a / (a + ε))) ^ 2 = a / (a + ε) := Real.sq_sqrt (by positivity)
      rw [eq_div_iff (mul_ne_zero haePos.ne' hden1)]
      have hmul : (1 - Real.sqrt (a / (a + ε))) * (1 + Real.sqrt (a / (a + ε))) =
          1 - a / (a + ε) := by nlinarith [hsq]
      calc (1 - Real.sqrt (a / (a + ε))) * ((a + ε) * (1 + Real.sqrt (a / (a + ε))))
          = (a + ε) * ((1 - Real.sqrt (a / (a + ε))) * (1 + Real.sqrt (a / (a + ε)))) := by ring
        _ = (a + ε) * (1 - a / (a + ε)) := by rw [hmul]
        _ = ε := by field_simp [haePos.ne']; ring
    calc g a - g (a + ε)
        ≤ (1 - Real.sqrt (a / (a + ε))) * g a := by linarith
      _ = ε * g a / ((a + ε) * (1 + Real.sqrt (a / (a + ε)))) := by rw [h1m]; ring
  -- Bound every finite sum via `ε → 0⁺` limit of difference quotients!
  have hfinSum : ∀ s : Finset ℤ,
      ∑ k ∈ s, Real.pi * (k : ℝ) ^ 2 * Real.exp (-Real.pi * a * (k : ℝ) ^ 2) ≤ g a / (2 * a) := by
    intro s
    have hLhsTendsto : Filter.Tendsto
        (fun ε : ℝ => ∑ k ∈ s, (Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
          Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2)) / ε)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∑ k ∈ s, Real.pi * (k : ℝ) ^ 2 * Real.exp (-Real.pi * a * (k : ℝ) ^ 2))) := by
      have htermT : ∀ k : ℤ, Filter.Tendsto
          (fun ε : ℝ => (Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
            Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2)) / ε)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Real.pi * (k : ℝ) ^ 2 * Real.exp (-Real.pi * a * (k : ℝ) ^ 2))) := by
        intro k
        have hd1 : HasDerivAt (fun t : ℝ => -Real.pi * t * (k : ℝ) ^ 2)
            (-Real.pi * (k : ℝ) ^ 2) a := by
          have hlin : (fun t : ℝ => -Real.pi * t * (k : ℝ) ^ 2) =
              (fun t : ℝ => (-Real.pi * (k : ℝ) ^ 2) * t) := by ext t; ring
          rw [hlin]
          simpa only [mul_one] using (hasDerivAt_id' a).const_mul (-Real.pi * (k : ℝ) ^ 2)
        have hd2 : HasDerivAt (fun t : ℝ => -Real.exp (-Real.pi * t * (k : ℝ) ^ 2))
            (Real.pi * (k : ℝ) ^ 2 * Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) a := by
          have := hd1.exp.neg
          convert this using 1; ring
        have ht := hd2.tendsto_slope_zero_right
        refine ht.congr fun ε => ?_
        simp only [smul_eq_mul, inv_mul_eq_div]
        ring
      induction s using Finset.induction_on with
      | empty => simp
      | @insert k t hkt ih =>
        simp_rw [Finset.sum_insert hkt]
        exact (htermT k).add ih
    have hRhsTendsto : Filter.Tendsto
        (fun ε : ℝ => g a / ((a + ε) * (1 + Real.sqrt (a / (a + ε)))))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (g a / (2 * a))) := by
      have hcont : ContinuousAt
          (fun ε : ℝ => g a / ((a + ε) * (1 + Real.sqrt (a / (a + ε))))) 0 := by
        have hadd : ContinuousAt (fun ε : ℝ => a + ε) 0 := continuousAt_const.add continuousAt_id
        have hdiv : ContinuousAt (fun ε : ℝ => a / (a + ε)) 0 :=
          continuousAt_const.div hadd (by simp [haPos.ne'])
        have hsq : ContinuousAt (fun ε : ℝ => 1 + Real.sqrt (a / (a + ε))) 0 :=
          continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp hdiv)
        have hden : ContinuousAt (fun ε : ℝ => (a + ε) * (1 + Real.sqrt (a / (a + ε)))) 0 :=
          hadd.mul hsq
        exact continuousAt_const.div hden (by simp [haPos.ne'])
      have hval : g a / ((a + 0) * (1 + Real.sqrt (a / (a + 0)))) = g a / (2 * a) := by
        rw [add_zero, div_self haPos.ne', Real.sqrt_one]; ring
      rw [← hval]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    have hEvLe : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        (∑ k ∈ s, (Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
          Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2)) / ε) ≤
        g a / ((a + ε) * (1 + Real.sqrt (a / (a + ε)))) := by
      refine eventually_nhdsWithin_of_forall fun ε hε => ?_
      have hεPos : 0 < ε := Set.mem_Ioi.mp hε
      have hsubSum : Summable (fun k : ℤ => Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
          Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2)) :=
        (hgSummable a haPos).sub (hgSummable (a + ε) (by linarith))
      have htermNn : ∀ k : ℤ, 0 ≤ Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
          Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2) := by
        intro k
        have hmulNn : 0 ≤ Real.pi * ε * (k : ℝ) ^ 2 := by positivity
        have hle : Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2) ≤ Real.exp (-Real.pi * a * (k : ℝ) ^ 2) :=
          Real.exp_le_exp.mpr (by linarith)
        linarith
      have hleTsum :
          ∑ k ∈ s, (Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
            Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2)) ≤ g a - g (a + ε) := by
        calc ∑ k ∈ s, (Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
              Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2))
            ≤ ∑' k : ℤ, (Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
              Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2)) :=
              hsubSum.sum_le_tsum s (fun k _ => htermNn k)
          _ = g a - g (a + ε) := (hgSummable a haPos).tsum_sub (hgSummable (a + ε) (by linarith))
      rw [← Finset.sum_div]
      calc (∑ k ∈ s, (Real.exp (-Real.pi * a * (k : ℝ) ^ 2) -
            Real.exp (-Real.pi * (a + ε) * (k : ℝ) ^ 2))) / ε
          ≤ (g a - g (a + ε)) / ε := div_le_div_of_nonneg_right hleTsum hεPos.le
        _ ≤ (ε * g a / ((a + ε) * (1 + Real.sqrt (a / (a + ε))))) / ε :=
            div_le_div_of_nonneg_right (hdiffBound ε hεPos) hεPos.le
        _ = g a / ((a + ε) * (1 + Real.sqrt (a / (a + ε)))) := by
            field_simp [hεPos.ne']
    exact le_of_tendsto_of_tendsto hLhsTendsto hRhsTendsto hEvLe
  have hfinVar : ∀ s : Finset ℤ,
      ∑ k ∈ s, (k : ℝ) ^ 2 * Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) ≤ σ ^ 2 * g a := by
    intro s
    have hrew : ∀ k : ℤ,
        (k : ℝ) ^ 2 * Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) =
        (1 / Real.pi) * (Real.pi * (k : ℝ) ^ 2 * Real.exp (-Real.pi * a * (k : ℝ) ^ 2)) := by
      intro k
      have hexpEq : -(k : ℝ) ^ 2 / (2 * σ ^ 2) = -Real.pi * a * (k : ℝ) ^ 2 := by
        dsimp only [a]; field_simp [Real.pi_pos.ne', hσ.ne']
      rw [hexpEq]
      field_simp [Real.pi_pos.ne']
    have hsumEq :
        ∑ k ∈ s, (k : ℝ) ^ 2 * Real.exp (-(k : ℝ) ^ 2 / (2 * σ ^ 2)) =
        (1 / Real.pi) * ∑ k ∈ s, Real.pi * (k : ℝ) ^ 2 * Real.exp (-Real.pi * a * (k : ℝ) ^ 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => hrew k
    rw [hsumEq]
    have hle := mul_le_mul_of_nonneg_left (hfinSum s) (by positivity : (0 : ℝ) ≤ 1 / Real.pi)
    have hrhsEq : (1 / Real.pi) * (g a / (2 * a)) = σ ^ 2 * g a := by
      dsimp only [a]; field_simp [Real.pi_pos.ne', hσ.ne']
    rwa [hrhsEq] at hle
  have htsumLe :
      ∑' x : ℤ, (x : ℝ) ^ 2 * Real.exp (-(x : ℝ) ^ 2 / (2 * σ ^ 2)) ≤ σ ^ 2 * g a :=
    Real.tsum_le_of_sum_le (fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) hfinVar
  rw [← hgEqZ]
  exact (div_le_iff₀ hgaPos).mpr htsumLe

/-- Exact per-coordinate PMF of `TUniform(b)` supported on `[-2^b, 2^b]` with boundary weights
`1 / 2^{b+2}` at `±2^b` and interior weights `1 / 2^{b+1}` on `(-2^b, 2^b)`. -/
noncomputable def tUniformPMF (b : ℕ) (x : ℤ) : ℝ :=
  if x = -((2 ^ b : ℕ) : ℤ) ∨ x = ((2 ^ b : ℕ) : ℤ) then
    1 / ((2 ^ (b + 2) : ℕ) : ℝ)
  else if -((2 ^ b : ℕ) : ℤ) < x ∧ x < ((2 ^ b : ℕ) : ℤ) then
    1 / ((2 ^ (b + 1) : ℕ) : ℝ)
  else 0

private theorem tUniformPMF_eq_avg_two_uniforms (b : ℕ) (x : ℤ) :
    let M : ℤ := ((2 ^ b : ℕ) : ℤ)
    tUniformPMF b x =
      (1 / 2 : ℝ) * (if x ∈ Finset.Icc (-M) (M - 1) then 1 / ((2 ^ (b + 1) : ℕ) : ℝ) else 0) +
      (1 / 2 : ℝ) * (if x ∈ Finset.Icc (-M + 1) M then 1 / ((2 ^ (b + 1) : ℕ) : ℝ) else 0) := by
  intro M
  have hMpos : (1 : ℤ) ≤ M := by dsimp only [M]; exact_mod_cast (Nat.one_le_two_pow (n := b))
  have hpow : ((2 ^ (b + 2) : ℕ) : ℝ) = 2 * ((2 ^ (b + 1) : ℕ) : ℝ) := by
    rw [pow_succ]; push_cast; ring
  unfold tUniformPMF
  simp only [Finset.mem_Icc]
  by_cases h1 : x = -M
  · subst h1
    rw [ite_eq_left (Or.inl rfl), ite_eq_left (by omega : -M ≤ -M ∧ -M ≤ M - 1),
        ite_eq_right (by omega : ¬ (-M + 1 ≤ -M ∧ -M ≤ M))]
    rw [hpow]; ring
  · by_cases h2 : x = M
    · subst h2
      rw [ite_eq_left (Or.inr rfl), ite_eq_right (by omega : ¬ (-M ≤ M ∧ M ≤ M - 1)),
          ite_eq_left (by omega : -M + 1 ≤ M ∧ M ≤ M)]
      rw [hpow]; ring
    · rw [ite_eq_right (by tauto : ¬ (x = -M ∨ x = M))]
      by_cases h3 : -M < x ∧ x < M
      · rw [ite_eq_left h3, ite_eq_left (by omega : -M ≤ x ∧ x ≤ M - 1),
            ite_eq_left (by omega : -M + 1 ≤ x ∧ x ≤ M)]
        ring
      · rw [ite_eq_right h3, ite_eq_right (by omega : ¬ (-M ≤ x ∧ x ≤ M - 1)),
            ite_eq_right (by omega : ¬ (-M + 1 ≤ x ∧ x ≤ M))]
        ring

/-- `tUniformPMF b` sums to `1` over its support `Finset.Icc (-2^b) (2^b)`. -/
theorem tUniformPMF_sum_eq_one (b : ℕ) :
    ∑ x ∈ Finset.Icc (-((2 ^ b : ℕ) : ℤ)) ((2 ^ b : ℕ) : ℤ), tUniformPMF b x = 1 := by
  set M : ℤ := ((2 ^ b : ℕ) : ℤ)
  have hMpos : (1 : ℤ) ≤ M := by dsimp only [M]; exact_mod_cast (Nat.one_le_two_pow (n := b))
  have hrew : ∀ x : ℤ, tUniformPMF b x =
      (1 / 2 : ℝ) * (if x ∈ Finset.Icc (-M) (M - 1) then 1 / ((2 ^ (b + 1) : ℕ) : ℝ) else 0) +
      (1 / 2 : ℝ) * (if x ∈ Finset.Icc (-M + 1) M then 1 / ((2 ^ (b + 1) : ℕ) : ℝ) else 0) :=
    fun x => tUniformPMF_eq_avg_two_uniforms b x
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hf1 : (Finset.Icc (-M) M).filter (· ∈ Finset.Icc (-M) (M - 1)) = Finset.Icc (-M) (M - 1) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hf2 : (Finset.Icc (-M) M).filter (· ∈ Finset.Icc (-M + 1) M) = Finset.Icc (-M + 1) M := by
    ext x; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : (Finset.Icc (-M) (M - 1)).card = 2 ^ (b + 1) := by
    rw [Int.card_Icc]; dsimp only [M]; rw [pow_succ]; omega
  have hc2 : (Finset.Icc (-M + 1) M).card = 2 ^ (b + 1) := by
    rw [Int.card_Icc]; dsimp only [M]; rw [pow_succ]; omega
  have h2ne : ((2 ^ (b + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hc1, hc2, mul_one_div_cancel h2ne]
  norm_num

private theorem int_Icc_even_len_zmod_filter_card_le (a : ℤ) {M p : ℕ} (hM : 1 ≤ M) (hp : 2 ≤ p)
    (r : ZMod p) :
    ((Finset.Icc a (a + ((2 * M : ℕ) : ℤ) - 1)).filter (fun x : ℤ => (x : ZMod p) = r)).card ≤ M := by
  let S := (Finset.Icc a (a + ((2 * M : ℕ) : ℤ) - 1)).filter (fun x : ℤ => (x : ZMod p) = r)
  let ψ : ℤ → ℕ := fun x => (x - a).toNat / p
  have hmaps : Set.MapsTo ψ S (Finset.range M) := by
    intro x hx
    obtain ⟨hmem, _⟩ := Finset.mem_filter.mp hx
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hmem
    rw [Finset.mem_coe, Finset.mem_range]
    dsimp only [ψ]
    apply Nat.div_lt_of_lt_mul
    have hlt : (x - a).toNat < 2 * M := by omega
    have h2 : 2 * M ≤ p * M := Nat.mul_le_mul_right M hp
    omega
  have hinj : Set.InjOn ψ S := by
    intro x hx y hy hxy
    obtain ⟨hxm, hxr⟩ := Finset.mem_filter.mp hx
    obtain ⟨hym, hyr⟩ := Finset.mem_filter.mp hy
    obtain ⟨hxlo, _⟩ := Finset.mem_Icc.mp hxm
    obtain ⟨hylo, _⟩ := Finset.mem_Icc.mp hym
    have hmod : (x - a).toNat % p = (y - a).toNat % p := by
      have hz : (((x - a).toNat : ℕ) : ZMod p) = (((y - a).toNat : ℕ) : ZMod p) := by
        have hxCast : (((x - a).toNat : ℕ) : ℤ) = x - a := Int.toNat_of_nonneg (by omega)
        have hyCast : (((y - a).toNat : ℕ) : ℤ) = y - a := Int.toNat_of_nonneg (by omega)
        rw [← Int.cast_natCast (R := ZMod p), ← Int.cast_natCast (R := ZMod p), hxCast, hyCast,
            Int.cast_sub, Int.cast_sub, hxr, hyr]
      exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp hz
    have htoNat : (x - a).toNat = (y - a).toNat := by
      have h1 := Nat.div_add_mod (x - a).toNat p
      have h2 := Nat.div_add_mod (y - a).toNat p
      dsimp only [ψ] at hxy
      rw [← h1, ← h2, hxy, hmod]
    have hxC : (((x - a).toNat : ℕ) : ℤ) = x - a := Int.toNat_of_nonneg (by omega)
    have hyC : (((y - a).toNat : ℕ) : ℤ) = y - a := Int.toNat_of_nonneg (by omega)
    have hxySub : x - a = y - a := by rw [← hxC, ← hyC, htoNat]
    linarith
  have hle := Finset.card_le_card_of_injOn ψ hmaps hinj
  simpa only [S, Finset.card_range] using hle

/-- **`.tUniform` Folded Mod-`p` Peak Probability Bound**:
For EVERY `b : ℕ`, EVERY modulus `p ≥ 2`, and EVERY residue `r : ZMod p`, the folded mod-`p`
probability mass of `TUniform(b)` at `r` is at most `1 / 2`! -/
theorem tUniform_folded_mod_peak_le {b p : ℕ} (hp : 2 ≤ p) (r : ZMod p) :
    ∑ x ∈ (Finset.Icc (-((2 ^ b : ℕ) : ℤ)) ((2 ^ b : ℕ) : ℤ)).filter (fun x : ℤ => (x : ZMod p) = r),
      tUniformPMF b x ≤ 1 / 2 := by
  set M : ℕ := 2 ^ b
  have hM1 : 1 ≤ M := Nat.one_le_two_pow
  set MZ : ℤ := (M : ℤ)
  have hrew : ∀ x : ℤ, tUniformPMF b x =
      (1 / 2 : ℝ) * (if x ∈ Finset.Icc (-MZ) (MZ - 1) then 1 / ((2 ^ (b + 1) : ℕ) : ℝ) else 0) +
      (1 / 2 : ℝ) * (if x ∈ Finset.Icc (-MZ + 1) MZ then 1 / ((2 ^ (b + 1) : ℕ) : ℝ) else 0) :=
    fun x => tUniformPMF_eq_avg_two_uniforms b x
  simp_rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter]
  have hM2 : ((2 * M : ℕ) : ℤ) = 2 * MZ := by dsimp only [MZ]; push_cast; ring
  have hf1 : ((Finset.Icc (-MZ) MZ).filter (fun x : ℤ => (x : ZMod p) = r)).filter
      (· ∈ Finset.Icc (-MZ) (MZ - 1)) =
      (Finset.Icc (-MZ) (-MZ + ((2 * M : ℕ) : ℤ) - 1)).filter (fun x : ℤ => (x : ZMod p) = r) := by
    rw [hM2]; ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨_, _⟩, hr⟩, ⟨h1, h2⟩⟩ => ⟨⟨by omega, by omega⟩, hr⟩,
           fun ⟨⟨h1, h2⟩, hr⟩ => ⟨⟨⟨by omega, by omega⟩, hr⟩, ⟨by omega, by omega⟩⟩⟩
  have hf2 : ((Finset.Icc (-MZ) MZ).filter (fun x : ℤ => (x : ZMod p) = r)).filter
      (· ∈ Finset.Icc (-MZ + 1) MZ) =
      (Finset.Icc (-MZ + 1) ((-MZ + 1) + ((2 * M : ℕ) : ℤ) - 1)).filter (fun x : ℤ => (x : ZMod p) = r) := by
    rw [hM2]; ext x; simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨fun ⟨⟨⟨_, _⟩, hr⟩, ⟨h1, h2⟩⟩ => ⟨⟨by omega, by omega⟩, hr⟩,
           fun ⟨⟨h1, h2⟩, hr⟩ => ⟨⟨⟨by omega, by omega⟩, hr⟩, ⟨by omega, by omega⟩⟩⟩
  rw [hf1, hf2, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have hc1 : (((Finset.Icc (-MZ) (-MZ + ((2 * M : ℕ) : ℤ) - 1)).filter
      (fun x : ℤ => (x : ZMod p) = r)).card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast int_Icc_even_len_zmod_filter_card_le (-MZ) hM1 hp r
  have hc2 : (((Finset.Icc (-MZ + 1) ((-MZ + 1) + ((2 * M : ℕ) : ℤ) - 1)).filter
      (fun x : ℤ => (x : ZMod p) = r)).card : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast int_Icc_even_len_zmod_filter_card_le (-MZ + 1) hM1 hp r
  have hpowEq : ((2 ^ (b + 1) : ℕ) : ℝ) = 2 * (M : ℝ) := by
    dsimp only [M]; rw [pow_succ]; push_cast; ring
  have hMposR : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have h1 : (((Finset.Icc (-MZ) (-MZ + ((2 * M : ℕ) : ℤ) - 1)).filter
      (fun x : ℤ => (x : ZMod p) = r)).card : ℝ) * (1 / ((2 ^ (b + 1) : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [hpowEq]
    calc _ ≤ (M : ℝ) * (1 / (2 * (M : ℝ))) := mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ = 1 / 2 := by field_simp [hMposR.ne']
  have h2 : (((Finset.Icc (-MZ + 1) ((-MZ + 1) + ((2 * M : ℕ) : ℤ) - 1)).filter
      (fun x : ℤ => (x : ZMod p) = r)).card : ℝ) * (1 / ((2 ^ (b + 1) : ℕ) : ℝ)) ≤ 1 / 2 := by
    rw [hpowEq]
    calc _ ≤ (M : ℝ) * (1 / (2 * (M : ℝ))) := mul_le_mul_of_nonneg_right hc2 (by positivity)
      _ = 1 / 2 := by field_simp [hMposR.ne']
  linarith

/-- **Connection to `foldedModMinEntropyReal (.tUniform b)`**:
For EVERY `b : ℕ`, `p ≥ 2`, and every residue `r : ZMod p` with positive folded probability `P > 0`,
`(NoiseDist.tUniform b).foldedModMinEntropyReal n = 1 ≤ -log₂ P`! -/
theorem tUniform_foldedModMinEntropyReal_le {b n p : ℕ} (hp : 2 ≤ p) (r : ZMod p)
    (hPpos : 0 < ∑ x ∈ (Finset.Icc (-((2 ^ b : ℕ) : ℤ)) ((2 ^ b : ℕ) : ℤ)).filter
      (fun x : ℤ => (x : ZMod p) = r), tUniformPMF b x) :
    (NoiseDist.tUniform b).foldedModMinEntropyReal n ≤
      Real.log (1 / (∑ x ∈ (Finset.Icc (-((2 ^ b : ℕ) : ℤ)) ((2 ^ b : ℕ) : ℤ)).filter
        (fun x : ℤ => (x : ZMod p) = r), tUniformPMF b x)) / Real.log 2 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpeak := tUniform_folded_mod_peak_le (b := b) hp r
  unfold NoiseDist.foldedModMinEntropyReal
  conv_lhs => rw [show (1 : ℝ) = Real.log 2 / Real.log 2 from (div_self hln2.ne').symm]
  apply div_le_div_of_nonneg_right _ hln2.le
  apply Real.log_le_log (by norm_num)
  rw [show (2 : ℝ) = 1 / (1 / 2 : ℝ) by norm_num]
  exact one_div_le_one_div_of_le hPpos hpeak

/-- Exact finite support of `sparseTernary hPos hNeg` on `Fin n`: all ternary vectors
`x : Fin n → ℤ` in `{-1, 0, 1}^n` with exactly `hPos` entries equal to `+1` and `hNeg` entries
equal to `-1`. -/
def sparseTernarySupport (n hPos hNeg : ℕ) : Finset (Fin n → ℤ) :=
  (Fintype.piFinset (fun _ : Fin n => ({-1, 0, 1} : Finset ℤ))).filter fun x =>
    (Finset.univ.filter (fun i : Fin n => x i = 1)).card = hPos ∧
    (Finset.univ.filter (fun i : Fin n => x i = -1)).card = hNeg

/-- Exact finite support of `sparseBinary hw` over `ZMod 2`: all binary vectors
`y : Fin n → ZMod 2` of Hamming weight `hw`. -/
def sparseBinarySupport (n hw : ℕ) : Finset (Fin n → ZMod 2) :=
  Finset.univ.filter fun y => (Finset.univ.filter (fun i : Fin n => y i = 1)).card = hw

private theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

/-- **Mod-2 Reduction of `sparseTernary` Equals `sparseBinary` (`hPos + hNeg`)**:
Reducing every vector `x ∈ {-1, 0, 1}^n` with `hPos` ones and `hNeg` minus-ones modulo `2`
yields the EXACT set of binary vectors in `(ZMod 2)^n` of Hamming weight `hPos + hNeg`! -/
theorem sparseTernary_mod2_eq_sparseBinary (n hPos hNeg : ℕ) :
    (sparseTernarySupport n hPos hNeg).image (fun x i => (x i : ZMod 2)) =
      sparseBinarySupport n (hPos + hNeg) := by
  ext y
  simp only [Finset.mem_image, sparseTernarySupport, sparseBinarySupport, Finset.mem_filter,
    Finset.mem_univ, true_and, Fintype.mem_piFinset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨x, ⟨hxT, hxP, hxN⟩, rfl⟩
    have hunion : Finset.univ.filter (fun i : Fin n => (x i : ZMod 2) = 1) =
        Finset.univ.filter (fun i : Fin n => x i = 1) ∪
        Finset.univ.filter (fun i : Fin n => x i = -1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      rcases hxT i with h1 | h0 | h2
      · rw [h1]; simp
      · rw [h0]; simp
      · rw [h2]; simp
    have hdisj : Disjoint (Finset.univ.filter (fun i : Fin n => x i = 1))
        (Finset.univ.filter (fun i : Fin n => x i = -1)) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      rw [Finset.mem_filter] at hi1 hi2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hxP, hxN]
  · intro hy
    set S := Finset.univ.filter (fun i : Fin n => y i = 1)
    have hScard : S.card = hPos + hNeg := hy
    obtain ⟨P, hPS, hPcard⟩ := Finset.exists_subset_card_eq (show hPos ≤ S.card by omega)
    let x : Fin n → ℤ := fun i => if i ∈ P then 1 else if i ∈ S then -1 else 0
    refine ⟨x, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i; dsimp only [x]; split_ifs <;> simp
    · have hEqP : Finset.univ.filter (fun i : Fin n => x i = 1) = P := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, x]
        by_cases hiP : i ∈ P
        · simp [hiP]
        · by_cases hiS : i ∈ S <;> simp [hiP, hiS]
      rw [hEqP, hPcard]
    · have hEqN : Finset.univ.filter (fun i : Fin n => x i = -1) = S \ P := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, x]
        by_cases hiP : i ∈ P
        · simp [hiP]
        · by_cases hiS : i ∈ S <;> simp [hiP, hiS]
      rw [hEqN, Finset.card_sdiff_of_subset hPS, hScard, hPcard]
      omega
    · ext i
      dsimp only [x]
      by_cases hiP : i ∈ P
      · have hiS : i ∈ S := hPS hiP
        rw [ite_eq_left hiP]
        have hyi : y i = 1 := (Finset.mem_filter.mp hiS).2
        rw [hyi]; simp
      · rw [ite_eq_right hiP]
        by_cases hiS : i ∈ S
        · rw [ite_eq_left hiS]
          have hyi : y i = 1 := (Finset.mem_filter.mp hiS).2
          rw [hyi]; decide
        · rw [ite_eq_right hiS]
          have hne1 : y i ≠ 1 := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          rcases zmod2_eq_zero_or_one (y i) with h0 | h1
          · rw [h0]; simp
          · exact absurd h1 hne1

/-- Exact cardinality of `sparseBinarySupport n hw`: `Nat.choose n hw`. -/
theorem sparseBinarySupport_card (n hw : ℕ) :
    (sparseBinarySupport n hw).card = Nat.choose n hw := by
  have hbij : (sparseBinarySupport n hw).card =
      ((Finset.univ : Finset (Fin n)).powersetCard hw).card := by
    refine Finset.card_nbij' (fun y => Finset.univ.filter (fun i : Fin n => y i = 1))
      (fun S i => if i ∈ S then (1 : ZMod 2) else 0) ?_ ?_ ?_ ?_
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, (Finset.mem_filter.mp hy).2⟩
    · intro S hS
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hS
      rw [Finset.mem_coe, sparseBinarySupport, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : Finset.univ.filter (fun i : Fin n => (if i ∈ S then (1 : ZMod 2) else 0) = 1) = S := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hi : i ∈ S <;> simp [hi]
      rw [heq, hS.2]
    · intro y _
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases zmod2_eq_zero_or_one (y i) with h0 | h1
      · simp [h0]
      · simp [h1]
    · intro S _
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hi : i ∈ S <;> simp [hi]
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- **Mod-2 Image Cardinality of `sparseTernary`**:
For `hPos + hNeg ≤ n`, the mod-2 image of `sparseTernarySupport n hPos hNeg` has cardinality
`Nat.choose n (hPos + hNeg)`. -/
theorem sparseTernary_mod2_support_card (n hPos hNeg : ℕ) :
    ((sparseTernarySupport n hPos hNeg).image (fun x i => (x i : ZMod 2))).card =
      Nat.choose n (hPos + hNeg) := by
  rw [sparseTernary_mod2_eq_sparseBinary n hPos hNeg, sparseBinarySupport_card]

/-- **Exact Uniform Fiber Cardinality & Peak Mass of `sparseTernary` Mod-2 Folding**:
For `hPos + hNeg ≤ n`:
1. Every residue `y ∈ sparseBinarySupport n (hPos + hNeg)` has exact fiber cardinality
   `Nat.choose (hPos + hNeg) hPos`.
2. `(sparseTernarySupport n hPos hNeg).card = Nat.choose n (hPos + hNeg) * Nat.choose (hPos + hNeg) hPos`.
3. Under a uniform draw over `sparseTernarySupport n hPos hNeg`, the probability of every mod-2
   residue `y : Fin n → ZMod 2` is at most `1 / Nat.choose n (hPos + hNeg)` (with exact equality
   on `sparseBinarySupport n (hPos + hNeg)`)! -/
theorem sparseTernary_mod2_peak_mass {n hPos hNeg : ℕ} (hsum : hPos + hNeg ≤ n) :
    (∀ y ∈ sparseBinarySupport n (hPos + hNeg),
      ((sparseTernarySupport n hPos hNeg).filter (fun x => (fun i => (x i : ZMod 2)) = y)).card =
        Nat.choose (hPos + hNeg) hPos) ∧
    (sparseTernarySupport n hPos hNeg).card =
      Nat.choose n (hPos + hNeg) * Nat.choose (hPos + hNeg) hPos ∧
    (∀ y : Fin n → ZMod 2,
      (((sparseTernarySupport n hPos hNeg).filter (fun x => (fun i => (x i : ZMod 2)) = y)).card : ℝ) /
        ((sparseTernarySupport n hPos hNeg).card : ℝ) ≤
        1 / (Nat.choose n (hPos + hNeg) : ℝ)) := by
  have hfiber : ∀ y ∈ sparseBinarySupport n (hPos + hNeg),
      ((sparseTernarySupport n hPos hNeg).filter (fun x => (fun i => (x i : ZMod 2)) = y)).card =
        Nat.choose (hPos + hNeg) hPos := by
    intro y hy
    set S := Finset.univ.filter (fun i : Fin n => y i = 1)
    have hScard : S.card = hPos + hNeg := (Finset.mem_filter.mp hy).2
    have hbij :
        ((sparseTernarySupport n hPos hNeg).filter (fun x => (fun i => (x i : ZMod 2)) = y)).card =
          (S.powersetCard hPos).card := by
      refine Finset.card_nbij' (fun x => Finset.univ.filter (fun i : Fin n => x i = 1))
        (fun P i => if i ∈ P then (1 : ℤ) else if i ∈ S then -1 else 0) ?_ ?_ ?_ ?_
      · intro x hx
        obtain ⟨hxT, hxy⟩ := Finset.mem_filter.mp hx
        obtain ⟨_, hxP, _⟩ := Finset.mem_filter.mp hxT
        rw [Finset.mem_coe, Finset.mem_powersetCard]
        refine ⟨fun i hi => ?_, hxP⟩
        have hxi : x i = 1 := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← hxy]; dsimp only; rw [hxi]; simp
      · intro P hP
        obtain ⟨hPS, hPcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_coe.mp hP)
        rw [Finset.mem_coe, Finset.mem_filter, sparseTernarySupport, Finset.mem_filter]
        refine ⟨⟨Fintype.mem_piFinset.mpr fun i => by dsimp only; split_ifs <;> simp, ?_, ?_⟩, ?_⟩
        · have heq : Finset.univ.filter (fun i : Fin n =>
              (if i ∈ P then (1 : ℤ) else if i ∈ S then -1 else 0) = 1) = P := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hiP : i ∈ P
            · simp [hiP]
            · by_cases hiS : i ∈ S <;> simp [hiP, hiS]
          rw [heq, hPcard]
        · have heq : Finset.univ.filter (fun i : Fin n =>
              (if i ∈ P then (1 : ℤ) else if i ∈ S then -1 else 0) = -1) = S \ P := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
            by_cases hiP : i ∈ P
            · simp [hiP]
            · by_cases hiS : i ∈ S <;> simp [hiP, hiS]
          rw [heq, Finset.card_sdiff_of_subset hPS, hScard, hPcard]; omega
        · ext i
          dsimp only
          by_cases hiP : i ∈ P
          · rw [ite_eq_left hiP]
            have hyi : y i = 1 := (Finset.mem_filter.mp (hPS hiP)).2
            rw [hyi]; simp
          · rw [ite_eq_right hiP]
            by_cases hiS : i ∈ S
            · rw [ite_eq_left hiS]
              have hyi : y i = 1 := (Finset.mem_filter.mp hiS).2
              rw [hyi]; decide
            · rw [ite_eq_right hiS]
              have hne1 : y i ≠ 1 := fun h => hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
              rcases zmod2_eq_zero_or_one (y i) with h0 | h1
              · rw [h0]; simp
              · exact absurd h1 hne1
      · intro x hx
        obtain ⟨hxT, hxy⟩ := Finset.mem_filter.mp hx
        obtain ⟨hxPi, _, _⟩ := Finset.mem_filter.mp hxT
        have hxSet := Fintype.mem_piFinset.mp hxPi
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hxi := hxSet i
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxi
        rcases hxi with hm1 | h0 | hp1
        · rw [hm1]
          have hyi : y i = 1 := by rw [← hxy]; dsimp only; rw [hm1]; decide
          simp [S, hyi]
        · rw [h0]
          have hyi : y i = 0 := by rw [← hxy]; dsimp only; rw [h0]; simp
          simp [S, hyi]
        · rw [hp1]; simp
      · intro P _
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hiP : i ∈ P
        · simp [hiP]
        · by_cases hiS : i ∈ S <;> simp [hiP, hiS]
    rw [hbij, Finset.card_powersetCard, hScard]
  have htotal : (sparseTernarySupport n hPos hNeg).card =
      Nat.choose n (hPos + hNeg) * Nat.choose (hPos + hNeg) hPos := by
    have hmaps : ∀ x ∈ sparseTernarySupport n hPos hNeg,
        (fun i => (x i : ZMod 2)) ∈ sparseBinarySupport n (hPos + hNeg) := by
      intro x hx
      rw [← sparseTernary_mod2_eq_sparseBinary n hPos hNeg]
      exact Finset.mem_image_of_mem _ hx
    have hsumFib := Finset.card_eq_sum_card_fiberwise hmaps
    rw [hsumFib, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul,
        sparseBinarySupport_card]
  refine ⟨hfiber, htotal, fun y => ?_⟩
  have hc1Pos : (0 : ℝ) < (Nat.choose n (hPos + hNeg) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hsum)
  have hc2Pos : (0 : ℝ) < (Nat.choose (hPos + hNeg) hPos : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  by_cases hy : y ∈ sparseBinarySupport n (hPos + hNeg)
  · rw [hfiber y hy, htotal, Nat.cast_mul]
    apply le_of_eq
    field_simp [hc1Pos.ne', hc2Pos.ne']
  · have hemp : (sparseTernarySupport n hPos hNeg).filter (fun x => (fun i => (x i : ZMod 2)) = y) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx heq
      apply hy
      rw [← sparseTernary_mod2_eq_sparseBinary n hPos hNeg]
      exact Finset.mem_image.mpr ⟨x, hx, heq⟩
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

end FormalProof4FHE.LWE.Estimator
