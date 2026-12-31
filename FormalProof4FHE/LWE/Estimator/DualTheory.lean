/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Dual
public import FormalProof4FHE.LWE.Estimator.ProbTheory
public import FormalProof4FHE.LWE.Estimator.ParametersTheory
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Formal Correctness of Dual and MATZOV Dual Hybrid Attacks

Proves the exact algebraic identities underlying `lwe-estimator`'s dual attacks
(`lwe_dual.py: dual, dual_hybrid, matzov`):
1. **Classic Dual Inner-Product Elimination (`dual_inner_product_elim`)**:
   If `(v, w)` lies in the scaled dual lattice `vᵀ A + wᵀ ≡ 0 (mod q)`, then for any
   LWE sample `b = sᵀ A + e (mod q)`, the inner product `⟨v, b⟩` eliminates the public
   matrix `A` and equals `⟨v, e⟩ - ⟨w, s⟩ (mod q)`.
2. **Dual Hybrid / MATZOV 3-Way Split Identity (`matzov_dual_split_identity`)**:
   Partitioning the secret into `(s_lat, s_enum, s_fft)` and the public matrix into
   `[A_lat; A_enum; A_fft]`, any dual vector `(v, w_lat)` satisfying
   `vᵀ A_latᵀ + w_latᵀ ≡ 0 (mod q)` satisfies:
   `⟨v, b⟩ - ⟨vᵀ A_enumᵀ, s_enum⟩ - ⟨vᵀ A_fftᵀ, s_fft⟩ = ⟨v, e⟩ - ⟨w_lat, s_lat⟩ (mod q)`!
   Thus, for the true `(s_enum, s_fft)`, the residual is small noise `⟨v, e⟩ - ⟨w_lat, s_lat⟩`,
   producing the Gaussian Fourier distinguishing bias `exp(-2 π² σ_dual²)` proved in
   `ProbTheory.dual_gaussian_fourier_bias`.
-/

namespace FormalProof4FHE.LWE.Estimator

open Matrix

/-- **Classic Dual Attack Inner-Product Elimination Theorem**:
Given `b = vecMul s A + e` over `ZMod q` (`A : Matrix (Fin n) (Fin m) (ZMod q)`),
for any dual vector `(v : Fin m → ZMod q, w : Fin n → ZMod q)` satisfying the modular
dual lattice relation `A *ᵥ v + w = 0`, we have:
`dotProduct b v = dotProduct e v - dotProduct s w`. -/
theorem dual_inner_product_elim {n m q : ℕ}
    (A : Matrix (Fin n) (Fin m) (ZMod q))
    (s : Fin n → ZMod q) (e : Fin m → ZMod q)
    (v : Fin m → ZMod q) (w : Fin n → ZMod q)
    (hdual : A *ᵥ v + w = 0) :
    let b := vecMul s A + e
    dotProduct b v = dotProduct e v - dotProduct s w := by
  intro b
  dsimp only [b]
  have hAv : A *ᵥ v = -w := eq_neg_of_add_eq_zero_left hdual
  rw [add_dotProduct, ← dotProduct_mulVec, hAv, dotProduct_neg]
  ring

/-- **MATZOV / Dual Hybrid 3-Way Secret-Split Identity**:
Split the LWE instance across `(k_lat, k_enum, k_fft)` coordinates:
`b = vecMul s_lat A_lat + vecMul s_enum A_enum + vecMul s_fft A_fft + e`.
For any short dual vector `(v, w_lat)` on the lattice part (`A_lat *ᵥ v + w_lat = 0`),
subtracting the guessed enumeration and FFT contributions isolates the exact small
dual noise `dotProduct e v - dotProduct s_lat w_lat`:
`dotProduct b v - dotProduct s_enum (A_enum *ᵥ v) - dotProduct s_fft (A_fft *ᵥ v)
   = dotProduct e v - dotProduct s_lat w_lat`. -/
theorem matzov_dual_split_identity {kLat kEnum kFft m q : ℕ}
    (A_lat : Matrix (Fin kLat) (Fin m) (ZMod q))
    (A_enum : Matrix (Fin kEnum) (Fin m) (ZMod q))
    (A_fft : Matrix (Fin kFft) (Fin m) (ZMod q))
    (s_lat : Fin kLat → ZMod q) (s_enum : Fin kEnum → ZMod q) (s_fft : Fin kFft → ZMod q)
    (e v : Fin m → ZMod q) (w_lat : Fin kLat → ZMod q)
    (hdual : A_lat *ᵥ v + w_lat = 0) :
    let b := vecMul s_lat A_lat + vecMul s_enum A_enum + vecMul s_fft A_fft + e
    dotProduct b v - dotProduct s_enum (A_enum *ᵥ v) - dotProduct s_fft (A_fft *ᵥ v) =
      dotProduct e v - dotProduct s_lat w_lat := by
  intro b
  dsimp only [b]
  have hAv : A_lat *ᵥ v = -w_lat := eq_neg_of_add_eq_zero_left hdual
  rw [add_dotProduct, add_dotProduct, add_dotProduct,
      ← dotProduct_mulVec, ← dotProduct_mulVec, ← dotProduct_mulVec,
      hAv, dotProduct_neg]
  ring

/-! ### Exact AM-GM Lower Bound & End-to-End Dual / Dual-Hybrid Security Theorems -/

noncomputable section

open FormalProof4FHE.LWE.Estimator.Interval

/-- Exact real `log(σ_dual)` for a dual attack on `n` lattice coordinates with `mUsed` samples
(`d = mUsed + n`), short-vector length factor `ρ ≥ 1`, secret stddev `σ_s`, and `c = σ_s q / σ_e`. -/
def dualLogSigmaReal (n mUsed : ℕ) (rho sigmaS c : ℝ) (beta : ℕ) : ℝ :=
  Real.log rho + Real.log sigmaS + ((mUsed + n : ℕ) : ℝ) * logDeltaReal beta -
    ((mUsed : ℝ) / ((mUsed + n : ℕ) : ℝ)) * Real.log c

/-- **Exact AM-GM Lower Bound for Dual Attacks**:
For EVERY sample count `mUsed ≥ 1`, short-vector factor `ρ ≥ 1`, and `log c > 0`,
`log σ_s + 2 √(n · log c · log δ(β)) - log c ≤ dualLogSigmaReal n mUsed ρ σ_s c β`! -/
theorem dual_amgm_lower_bound (n mUsed : ℕ) (hm : 1 ≤ mUsed) {rho sigmaS c : ℝ}
    (hrho : 1 ≤ rho) (hlogC : 0 < Real.log c) (beta : ℕ) :
    Real.log sigmaS + 2 * Real.sqrt ((n : ℝ) * Real.log c * logDeltaReal beta) - Real.log c ≤
      dualLogSigmaReal n mUsed rho sigmaS c beta := by
  unfold dualLogSigmaReal
  have hlogRho : 0 ≤ Real.log rho := Real.log_nonneg hrho
  have hdPos : (0 : ℝ) < ((mUsed + n : ℕ) : ℝ) := by exact_mod_cast (show 0 < mUsed + n by omega)
  have hlogD : 0 < logDeltaReal beta := logDeltaReal_pos beta
  have hsplit : ((mUsed : ℝ) / ((mUsed + n : ℕ) : ℝ)) = 1 - (n : ℝ) / ((mUsed + n : ℕ) : ℝ) := by
    rw [Nat.cast_add]; field_simp [hdPos.ne']; ring
  rw [hsplit]
  -- AM-GM: `d * log δ + (n / d) * log c ≥ 2 √(n * log c * log δ)`
  set dR : ℝ := ((mUsed + n : ℕ) : ℝ)
  have ha : 0 ≤ dR * logDeltaReal beta := by positivity
  have hb : 0 ≤ (n : ℝ) / dR * Real.log c := by positivity
  have hsq : 0 ≤ (Real.sqrt (dR * logDeltaReal beta) - Real.sqrt ((n : ℝ) / dR * Real.log c)) ^ 2 :=
    sq_nonneg _
  have hprod : Real.sqrt (dR * logDeltaReal beta) * Real.sqrt ((n : ℝ) / dR * Real.log c) =
      Real.sqrt ((n : ℝ) * Real.log c * logDeltaReal beta) := by
    rw [← Real.sqrt_mul ha]
    congr 1
    field_simp [hdPos.ne']
  have hexp : (Real.sqrt (dR * logDeltaReal beta) - Real.sqrt ((n : ℝ) / dR * Real.log c)) ^ 2 =
      dR * logDeltaReal beta + (n : ℝ) / dR * Real.log c -
        2 * Real.sqrt ((n : ℝ) * Real.log c * logDeltaReal beta) := by
    rw [sub_sq, Real.sq_sqrt ha, Real.sq_sqrt hb]
    linarith [hprod]
  nlinarith

/-- Soundness of `Dual.dualLogSigmaMin`. -/
theorem dualLogSigmaMin_contains {n beta prec : ℕ} {logSigSI logCI : Interval} {sigmaS c : ℝ}
    (hprec : 8 ≤ prec)
    (hSig : logSigSI.Contains (Real.log sigmaS))
    (hC : logCI.Contains (Real.log c))
    (hCpos : 0 < Real.log c) :
    (Dual.dualLogSigmaMin n logSigSI logCI (logDeltaInterval beta prec) prec).Contains
      (Real.log sigmaS + 2 * Real.sqrt ((n : ℝ) * Real.log c * logDeltaReal beta) - Real.log c) := by
  unfold Dual.dualLogSigmaMin
  have hD := logDeltaInterval_contains beta prec hprec
  have hprod := (hC.mulRound hD prec).scaleNonneg (Nat.cast_nonneg n)
  have hprodNN : 0 ≤ (n : ℝ) * (Real.log c * logDeltaReal beta) :=
    mul_nonneg (Nat.cast_nonneg n) (mul_nonneg hCpos.le (logDeltaReal_pos beta).le)
  set prodI := scaleNonneg (n : ℚ) (mulRound logCI (logDeltaInterval beta prec) prec)
  have hcl : (⟨max 0 prodI.lo, max 0 prodI.hi⟩ : Interval).Contains
      ((n : ℝ) * Real.log c * logDeltaReal beta) := by
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact max_le (by linarith [mul_assoc (n : ℝ) (Real.log c) (logDeltaReal beta)])
        (by simpa [mul_assoc] using hprod.1)
    · simp only [Rat.cast_max, Rat.cast_zero]
      exact le_max_of_le_right (by simpa [mul_assoc] using hprod.2)
  have h2rt := (hcl.sqrt (le_max_left 0 _) prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  have hres := ((hSig.add h2rt).sub hC).roundOut prec
  simpa [Rat.cast_ofNat] using hres

/-- Exact real decisional amplification sample count `M_req` for Gaussian Fourier bias
`adv = exp(-2 π² σ_dual²)` (from `ProbTheory.dual_gaussian_fourier_bias`). -/
def dualDecisionalSamplesReal (targetProb sigmaDual : ℝ) : ℝ :=
  2 * (-Real.log (2 - 2 * targetProb)) /
    (-Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * sigmaDual ^ 2)))

/-- **Exact Tightened Exponential Lower Bound on Decisional Amplification**:
For `targetProb ∈ (1/2, 1)`:
- If `1 ≤ x`: `((12 / 7 : ℝ) * (-Real.log (2 - 2 * targetProb))) * Real.exp (2 * x) ≤ ...`
- If `2 ≤ x`: `((15 / 8 : ℝ) * (-Real.log (2 - 2 * targetProb))) * Real.exp (2 * x) ≤ ...`
(using `-log(1 - u) ≤ u / (1 - u)` and `e² > 7`, `e⁴ > 49 > 16`, recovering `+0.91` bits!). -/
theorem dual_samples_exp_lower_bound_factor {targetProb x fac : ℝ}
    (htLo : 1 / 2 < targetProb) (htHi : targetProb < 1)
    (hx : 1 ≤ x) (hfac : fac ≤ 2 * (1 - Real.exp (-2 * x))) :
    (fac * (-Real.log (2 - 2 * targetProb))) * Real.exp (2 * x) ≤
      2 * (-Real.log (2 - 2 * targetProb)) / (-Real.log (1 - Real.exp (-2 * x))) := by
  set u := Real.exp (-2 * x)
  have huPos : 0 < u := Real.exp_pos _
  have huLt1 : u < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1u : 0 < 1 - u := by linarith
  have hlogPos : 0 < -Real.log (1 - u) := by
    have := Real.log_neg h1u (by linarith); linarith
  have hlogLe : -Real.log (1 - u) ≤ u / (1 - u) := by
    have h1 : -Real.log (1 - u) = Real.log ((1 - u)⁻¹) := (Real.log_inv (1 - u)).symm
    rw [h1]
    have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
    have h3 : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
    linarith
  have hnumPos : 0 < -Real.log (2 - 2 * targetProb) := by
    have := Real.log_neg (by linarith : 0 < 2 - 2 * targetProb) (by linarith : 2 - 2 * targetProb < 1)
    linarith
  have heq : Real.exp (2 * x) = u⁻¹ := by simp [u, Real.exp_neg]
  rw [le_div_iff₀ hlogPos, heq]
  by_cases hfn : 0 ≤ fac
  · have hstep1 : (fac * (-Real.log (2 - 2 * targetProb))) * u⁻¹ * (-Real.log (1 - u)) ≤
        (fac * (-Real.log (2 - 2 * targetProb))) * u⁻¹ * (u / (1 - u)) :=
      mul_le_mul_of_nonneg_left hlogLe (by positivity)
    have hstep2 : (fac * (-Real.log (2 - 2 * targetProb))) * u⁻¹ * (u / (1 - u)) =
        (fac / (1 - u)) * (-Real.log (2 - 2 * targetProb)) := by
      field_simp [huPos.ne', h1u.ne']
    have hstep3 : fac / (1 - u) ≤ 2 := (div_le_iff₀ h1u).mpr (by linarith)
    nlinarith
  · have hfp : fac < 0 := lt_of_not_ge hfn
    have hpos : 0 < (-Real.log (2 - 2 * targetProb)) * u⁻¹ * (-Real.log (1 - u)) := by positivity
    nlinarith

/-- **Exact Exponential Lower Bound on Decisional Amplification**:
For every `x ≥ 1` and `targetProb ∈ (1/2, 1)`:
`(-Real.log (2 - 2 * targetProb)) * Real.exp (2 * x) ≤
   2 * (-Real.log (2 - 2 * targetProb)) / (-Real.log (1 - Real.exp (-2 * x)))`! -/
theorem dual_samples_exp_lower_bound {targetProb x : ℝ}
    (htLo : 1 / 2 < targetProb) (htHi : targetProb < 1) (hx : 1 ≤ x) :
    (-Real.log (2 - 2 * targetProb)) * Real.exp (2 * x) ≤
      2 * (-Real.log (2 - 2 * targetProb)) / (-Real.log (1 - Real.exp (-2 * x))) := by
  have he2 : (2 : ℝ) ≤ Real.exp (2 * x) := by
    have := Real.add_one_le_exp (2 * x); linarith
  have huHalf : Real.exp (-2 * x) ≤ 1 / 2 := by
    rw [show -2 * x = -(2 * x) by ring, Real.exp_neg]
    exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; linarith)
  simpa using dual_samples_exp_lower_bound_factor htLo htHi hx (fac := 1) (by linarith)

/-- Exact real `log₂(max 1 M_req)` for decisional amplification with Gaussian Fourier bias
`adv = exp(-2 π² σ_dual²)`. -/
def dualLog2SamplesReal (targetProb sigmaDual : ℝ) : ℝ :=
  Real.log (max 1 (dualDecisionalSamplesReal targetProb sigmaDual)) / Real.log 2

theorem dualLog2SamplesReal_nonneg (targetProb sigmaDual : ℝ) :
    0 ≤ dualLog2SamplesReal targetProb sigmaDual := by
  unfold dualLog2SamplesReal
  exact div_nonneg (Real.log_nonneg (le_max_left 1 _)) (Real.log_nonneg (by norm_num))

/-- Soundness of `Dual.dualMinLog2Samples`:
Whenever `logSigMin.lo ≤ Real.log σ_dual` (with `0 < σ_dual`, `1/2 < targetProb < 1`),
`(dualMinLog2Samples targetProb logSigMin prec).lo ≤ dualLog2SamplesReal targetProb σ_dual`! -/
theorem dualMinLog2Samples_le {targetProb : ℚ} {logSigMin : Interval} {sigmaDual : ℝ} {prec : ℕ}
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hSigPos : 0 < sigmaDual)
    (hlogSig : (logSigMin.lo : ℝ) ≤ Real.log sigmaDual) :
    ((Dual.dualMinLog2Samples targetProb logSigMin prec).lo : ℝ) ≤
      dualLog2SamplesReal (targetProb : ℝ) sigmaDual := by
  have htLoR : (1 / 2 : ℝ) < (targetProb : ℝ) := by
    simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ).mpr htLo)
  have htHiR : (targetProb : ℝ) < 1 := by exact_mod_cast htHi
  have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ) sigmaDual
  unfold Dual.dualMinLog2Samples
  by_cases htiny : logSigMin.lo < -100
  · rw [ite_eq_left htiny]; simpa [point] using hnn
  rw [ite_eq_right htiny]
  set clampedLo : ℚ := min 20 logSigMin.lo
  have hcl_le : (clampedLo : ℝ) ≤ Real.log sigmaDual :=
    le_trans (by exact_mod_cast min_le_right 20 logSigMin.lo) hlogSig
  have hcl_abs : |((2 * clampedLo : ℚ) : ℝ)| ≤ 1000000 := by
    have hle20 : (clampedLo : ℝ) ≤ 20 := by exact_mod_cast min_le_left 20 logSigMin.lo
    have hge100 : -(100 : ℝ) ≤ (logSigMin.lo : ℝ) := by exact_mod_cast (not_lt.mp htiny)
    have hge : -(100 : ℝ) ≤ (clampedLo : ℝ) := by
      simp only [clampedLo, Rat.cast_min, Rat.cast_ofNat]
      exact le_min (by norm_num) hge100
    rw [Rat.cast_mul, Rat.cast_ofNat, abs_le]; constructor <;> linarith
  have hexpI := (point_contains (2 * clampedLo)).exp hcl_abs hcl_abs prec
  have h2pi2 := (pi_contains.mulRound pi_contains prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  have hxI := h2pi2.mulRound hexpI prec
  set xI := mulRound (scaleNonneg 2 (mulRound pi pi prec)) (exp (point (2 * clampedLo)) prec) prec
  set xReal : ℝ := 2 * Real.pi ^ 2 * Real.exp (2 * (clampedLo : ℝ))
  have hxI' : xI.Contains xReal := by
    simpa [xI, xReal, sq, Rat.cast_ofNat, Rat.cast_mul, mul_assoc] using hxI
  have hx_le_true : xReal ≤ 2 * Real.pi ^ 2 * sigmaDual ^ 2 := by
    have hexp_le : Real.exp (2 * (clampedLo : ℝ)) ≤ sigmaDual ^ 2 := by
      have h1 := Real.exp_le_exp.mpr (by linarith : 2 * (clampedLo : ℝ) ≤ 2 * Real.log sigmaDual)
      rw [show 2 * Real.log sigmaDual = Real.log (sigmaDual ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (by positivity)] at h1
      exact h1
    nlinarith [sq_pos_of_pos Real.pi_pos]
  dsimp only
  by_cases hx1 : xI.lo < 1
  · rw [ite_eq_left hx1]; simpa [point] using hnn
  rw [ite_eq_right hx1]
  set numI := neg (logRat (2 - 2 * targetProb) prec)
  by_cases hnum : numI.lo ≤ 0
  · rw [ite_eq_left hnum]; simpa [point] using hnn
  rw [ite_eq_right hnum]
  simp only [Rat.cast_max, Rat.cast_zero]
  apply max_le hnn
  have h2m2t : (0 : ℚ) < 2 - 2 * targetProb := by linarith
  have hnumC : numI.Contains (-Real.log (2 - 2 * (targetProb : ℝ))) := by
    have h := (logRat_contains (2 - 2 * targetProb) h2m2t prec).neg
    simpa [numI, Rat.cast_sub, Rat.cast_ofNat, Rat.cast_mul] using h
  set facQ : ℚ := if xI.lo ≥ 2 then 15 / 8 else 12 / 7
  have hfacPosQ : (0 : ℚ) < facQ := by dsimp only [facQ]; split_ifs <;> norm_num
  have hfacNumPos : 0 < (scaleNonneg facQ numI).lo := by
    simp only [scaleNonneg]
    exact mul_pos hfacPosQ (lt_of_not_ge hnum)
  have hfacNumC : (scaleNonneg facQ numI).Contains ((facQ : ℝ) * (-Real.log (2 - 2 * (targetProb : ℝ)))) :=
    hnumC.scaleNonneg hfacPosQ.le
  have hlog2Num := hfacNumC.log2 hfacNumPos prec
  have h2x := (hxI'.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)).divPos ln2_contains (by norm_num [ln2]) prec
  have hsum := hlog2Num.add h2x
  have hxRealGe1 : 1 ≤ xReal := le_trans (by exact_mod_cast (not_lt.mp hx1)) hxI'.1
  have hxTrueGe1 : 1 ≤ 2 * Real.pi ^ 2 * sigmaDual ^ 2 := le_trans hxRealGe1 hx_le_true
  have hfacLeTrue : (facQ : ℝ) ≤ 2 * (1 - Real.exp (-2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2))) := by
    have he1 : (27 / 10 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    have he2Val : (7 : ℝ) ≤ (Real.exp 1) ^ 2 := by nlinarith
    dsimp only [facQ]
    split_ifs with hx2
    · have hxRealGe2 : (2 : ℝ) ≤ xReal := le_trans (by exact_mod_cast hx2) hxI'.1
      have hxTrueGe2 : (2 : ℝ) ≤ 2 * Real.pi ^ 2 * sigmaDual ^ 2 := le_trans hxRealGe2 hx_le_true
      have he4 : (16 : ℝ) ≤ Real.exp (2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) := by
        have h1 : Real.exp 4 ≤ Real.exp (2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp 4 = ((Real.exp 1) ^ 2) ^ 2 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; norm_num
        have h3 : (16 : ℝ) ≤ ((Real.exp 1) ^ 2) ^ 2 := by nlinarith
        linarith
      have huLe : Real.exp (-2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) ≤ 1 / 16 := by
        rw [show -2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2) = -(2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) by ring,
            Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; linarith)
      push_cast; linarith
    · have he2 : (7 : ℝ) ≤ Real.exp (2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) := by
        have h1 : Real.exp 2 ≤ Real.exp (2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) :=
          Real.exp_le_exp.mpr (by linarith)
        have h2 : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
        linarith
      have huLe : Real.exp (-2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) ≤ 1 / 7 := by
        rw [show -2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2) = -(2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) by ring,
            Real.exp_neg]
        exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).mpr (by norm_num; linarith)
      push_cast; linarith
  have hdsBound := dual_samples_exp_lower_bound_factor htLoR htHiR hxTrueGe1 hfacLeTrue
  have hnumRealPos : 0 < -Real.log (2 - 2 * (targetProb : ℝ)) := by
    have := Real.log_neg (by linarith : 0 < 2 - 2 * (targetProb : ℝ)) (by linarith); linarith
  have hfacRealPos : (0 : ℝ) < (facQ : ℝ) := by exact_mod_cast hfacPosQ
  have hexpMono : ((facQ : ℝ) * (-Real.log (2 - 2 * (targetProb : ℝ)))) * Real.exp (2 * xReal) ≤
      dualDecisionalSamplesReal (targetProb : ℝ) sigmaDual := by
    unfold dualDecisionalSamplesReal
    have h1 : ((facQ : ℝ) * (-Real.log (2 - 2 * (targetProb : ℝ)))) * Real.exp (2 * xReal) ≤
        ((facQ : ℝ) * (-Real.log (2 - 2 * (targetProb : ℝ)))) * Real.exp (2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    have hEq : -2 * (2 * Real.pi ^ 2 * sigmaDual ^ 2) = -4 * Real.pi ^ 2 * sigmaDual ^ 2 := by ring
    rw [hEq] at hdsBound
    exact le_trans h1 hdsBound
  have hlogBound : Real.log ((facQ : ℝ) * (-Real.log (2 - 2 * (targetProb : ℝ)))) / Real.log 2 +
      2 * xReal / Real.log 2 ≤ dualLog2SamplesReal (targetProb : ℝ) sigmaDual := by
    unfold dualLog2SamplesReal
    have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ hln2Pos.le
    have hprodPos : 0 < ((facQ : ℝ) * (-Real.log (2 - 2 * (targetProb : ℝ)))) * Real.exp (2 * xReal) := by positivity
    rw [← Real.log_exp (2 * xReal), ← Real.log_mul (by positivity) (Real.exp_pos _).ne']
    exact Real.log_le_log hprodPos (le_trans hexpMono (le_max_right 1 _))
  exact le_trans (by simpa [Rat.cast_ofNat] using hsum.1) hlogBound

theorem log2Add_lo_eq_point_lo (a b : Interval) (prec : ℕ) :
    (RedCostModel.log2Add a b prec).lo = (RedCostModel.log2Add (point a.lo) b prec).lo := by
  simp only [RedCostModel.log2Add, Interval.roundOut, point]
  rfl

theorem log2Add_lo_eq_point_lo_both (a b : Interval) (prec : ℕ) :
    (RedCostModel.log2Add a b prec).lo = (RedCostModel.log2Add (point a.lo) (point b.lo) prec).lo := by
  simp only [RedCostModel.log2Add, Interval.roundOut, point]
  rfl

/-- Exact real lower bound on classic Dual attack cost at `(β, mUsed)`:
`log₂(max 1 M_req + cost_red(β, mUsed + n))`. -/
def dualLog2CostReal (model : RedCostModel) (n mUsed beta : ℕ)
    (targetProb rho sigmaS c : ℝ) : ℝ :=
  log2AddReal (dualLog2SamplesReal targetProb (Real.exp (dualLogSigmaReal n mUsed rho sigmaS c beta)))
    (log2CostReal model beta (mUsed + n))

/-- Decidable guard for automatic dual parameter soundness. -/
def dualGuard (rawParams : LWEParams) (prec : ℕ := defaultPrec) : Bool :=
  let p := rawParams.normalize prec
  let varS := p.xs.varianceInterval p.n prec
  let varE := p.xe.varianceInterval (p.m.getD p.n) prec
  let sigS := p.xs.stddevInterval p.n prec
  let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
  let c := divPos (mulRound sigS (ofNat p.q) prec) sigE prec
  let logC := log c prec
  decide (2 ≤ p.q) && decide (0 ≤ varS.lo) && decide (0 ≤ varE.lo) &&
  decide (0 < sigS.lo) && decide (0 < sigE.lo) && decide (0 < logC.lo)

/-- **Bounded Classic Dual Security Certificate Soundness Across ALL 31 `RedCostModel`s**:
Whenever `Dual.certifyDualLowerBound` returns `true` (`decide +kernel`), EVERY block size
`40 ≤ β ≤ maxBeta`, EVERY sample count `mUsed ≥ 1`, and EVERY short-vector length factor `ρ ≥ 1`
satisfies `(targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed β targetProb ρ σ_s c`! -/
theorem certifyDualLowerBound_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : Dual.certifyDualLowerBound rawParams model targetBits maxBeta targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c beta mUsed rho h40 hmb hm1 hrho
  have hg :
      2 ≤ p.q ∧
      0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  have hleRight : ∀ a b : ℝ, b ≤ log2AddReal a b := by
    intro a b; unfold log2AddReal
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hln2]
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b)
      (show (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a])
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  unfold Dual.certifyDualLowerBound at hcert
  rw [ite_eq_right (by omega : ¬ maxBeta < 40)] at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  rw [ite_eq_right hcond1, ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  have hloop : ∀ (rem k : ℕ), 40 ≤ k → k + rem ≤ maxBeta + 1 →
      Dual.certifyDualLowerBound.checkBeta model targetBits targetProb prec p logCI logSigSI k rem = true →
      ∀ b, k ≤ b → b < k + rem →
        (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed b (targetProb : ℝ) rho sigmaS c := by
    intro rem
    induction rem with
    | zero => intro k _ _ _ b h1 h2; omega
    | succ m ih =>
      intro k hk hlim hck b hkb hlt
      rw [Dual.certifyDualLowerBound.checkBeta] at hck
      by_cases heq : b = k
      · subst heq
        set bkzMinI : Interval :=
          if 0 < model.linearSlopeLower then model.log2Cost b (p.n + 1) prec
          else point (model.unboundedCostBlockLower b b (p.n + 1) prec)
        have hbkzLoLe : (bkzMinI.lo : ℝ) ≤ log2CostReal model b (mUsed + p.n) := by
          dsimp only [bkzMinI]
          by_cases hlin : 0 < model.linearSlopeLower
          · rw [ite_eq_left hlin]
            exact le_trans (log2Cost_contains model (by omega : 20 ≤ b) hprec hprog (d := p.n + 1)).1
              (log2CostReal_mono_d_of_linearSlope hlin b (show p.n + 1 ≤ mUsed + p.n by omega))
          · rw [ite_eq_right hlin]
            simpa [point] using unboundedCostBlockLower_sound model (prec := prec)
              (by omega : 40 ≤ b) le_rfl le_rfl (show p.n + 1 ≤ mUsed + p.n by omega)
        by_cases hbkz : targetBits ≤ bkzMinI.lo
        · have h1 : (targetBits : ℝ) ≤ (bkzMinI.lo : ℝ) := by exact_mod_cast hbkz
          unfold dualLog2CostReal
          exact le_trans (le_trans h1 hbkzLoLe) (hleRight _ _)
        · dsimp only at hck
          change (if (if targetBits ≤ bkzMinI.lo then true else
            decide (targetBits ≤ (RedCostModel.log2Add
              (Dual.dualMinLog2Samples targetProb
                (Dual.dualLogSigmaMin p.n logSigSI logCI (logDeltaInterval b prec) prec) prec)
              bkzMinI prec).lo)) = true then _ else false) = true at hck
          rw [ite_eq_right hbkz] at hck
          set mMinI := Dual.dualMinLog2Samples targetProb
            (Dual.dualLogSigmaMin p.n logSigSI logCI (logDeltaInterval b prec) prec) prec
          by_cases htot : targetBits ≤ (RedCostModel.log2Add mMinI bkzMinI prec).lo
          · have htb : (targetBits : ℝ) ≤ ((RedCostModel.log2Add mMinI bkzMinI prec).lo : ℝ) := by
              exact_mod_cast htot
            have hsigMinC := dualLogSigmaMin_contains (n := p.n) (beta := b) (prec := prec) (by omega) hlogSigS hlogC hlogCPos
            have hamgm := dual_amgm_lower_bound (sigmaS := sigmaS) p.n mUsed hm1 hrho hlogCPos b
            have hlogLe : ((Dual.dualLogSigmaMin p.n logSigSI logCI (logDeltaInterval b prec) prec).lo : ℝ) ≤
                Real.log (Real.exp (dualLogSigmaReal p.n mUsed rho sigmaS c b)) := by
              rw [Real.log_exp]; exact le_trans hsigMinC.1 hamgm
            have hmMinLe := dualMinLog2Samples_le (prec := prec) htLo htHi (Real.exp_pos _) hlogLe
            rw [log2Add_lo_eq_point_lo_both mMinI bkzMinI prec] at htb
            have haddC := log2Add_contains (point_contains mMinI.lo) (point_contains bkzMinI.lo) prec
            have haddMono := log2AddReal_mono hmMinLe hbkzLoLe
            unfold dualLog2CostReal
            exact le_trans htb (le_trans haddC.1 haddMono)
          · rw [decide_eq_false htot] at hck; simp at hck
      · dsimp only at hck
        split_ifs at hck
        all_goals exact ih (k + 1) (by omega) (by omega) hck b (by omega) (by omega)
  exact hloop (maxBeta + 1 - 40) 40 le_rfl (by omega) hcert beta h40 (by omega)

/-- **End-to-End Unconditional Classic Dual Security Certificate Theorem**:
For ALL 9 sieve/Core-SVP models (`ADPS16`, `ChaLoy21`, `BDGL16`, `LaaMosPol14`,
`Kyber`, `GJ21`, `MATZOV`), whenever `certifyDualLowerBound` returns `true`
(checked via `decide +kernel`), EVERY block size `40 ≤ β ≤ maxBeta`, EVERY sample count
`mUsed ≥ 1`, and EVERY short-vector length factor `ρ ≥ 1` satisfies
`targetBits ≤ dualLog2CostReal model p.n mUsed β targetProb ρ σ_s c`! -/
theorem certifyDualLowerBound_sieve_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hmodel : model = .ADPS16 .classical ∨ model = .ADPS16 .quantum ∨
      model = .ADPS16 .paranoid ∨ model = .ChaLoy21 ∨ model = .BDGL16 ∨
      model = .LaaMosPol14 ∨ model = .Kyber ∨ model = .GJ21 ∨ model = .MATZOV)
    {targetBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : Dual.certifyDualLowerBound rawParams model targetBits maxBeta targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c :=
  certifyDualLowerBound_allModels_sound hprec htLo htHi hguard hprog hcert

/-- Exact real lower bound on Dual Hybrid / MATZOV cost for `(kLat, mUsed, β)` with split
overhead `splitBits = (n - kLat) * perCoordSplitBits`:
`log₂(2^{log2Samples + splitBits} + 2^{log2Cost(β, mUsed + kLat)})`. -/
def dualHybridLog2CostReal (model : RedCostModel) (n kLat mUsed beta : ℕ)
    (perCoordSplitBits targetProb rho sigmaS c : ℝ) : ℝ :=
  log2AddReal
    (dualLog2SamplesReal targetProb (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) +
      ((n - kLat : ℕ) : ℝ) * perCoordSplitBits)
    (log2CostReal model beta (mUsed + kLat))

/-- **Bounded Dual Hybrid / MATZOV Security Certificate Soundness Across ALL 31 `RedCostModel`s**:
Whenever `Dual.certifyDualHybridLowerBound` returns `true` (`decide +kernel`), EVERY lattice split
`0 ≤ kLat ≤ n`, EVERY block size `40 ≤ β ≤ maxBeta`, EVERY sample count `mUsed ≥ 1`, and EVERY
`ρ ≥ 1` satisfies
`(targetBits : ℝ) ≤ dualHybridLog2CostReal model n kLat mUsed β perCoordSplitBits targetProb ρ σ_s c`! -/
theorem certifyDualHybridLowerBound_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits perCoordSplitBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : Dual.certifyDualHybridLowerBound rawParams model targetBits maxBeta
      perCoordSplitBits targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c kLat beta mUsed rho hkLat h40 hmb hm1 hrho
  have hg :
      2 ≤ p.q ∧
      0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  have hleLeft : ∀ a b : ℝ, a ≤ log2AddReal a b := by
    intro a b; unfold log2AddReal
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hln2]
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a)
      (show (2 : ℝ) ^ a ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b])
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hleRight : ∀ a b : ℝ, b ≤ log2AddReal a b := by
    intro a b; have : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
    rw [this]; exact hleLeft b a
  unfold Dual.certifyDualHybridLowerBound at hcert
  rw [ite_eq_right (by omega : ¬ maxBeta < 40)] at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  rw [ite_eq_right hcond1, ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  have hBetaLoop : ∀ (kl : ℕ) (rem b0 : ℕ), 40 ≤ b0 → b0 + rem ≤ maxBeta + 1 →
      Dual.certifyDualHybridLowerBound.checkBeta model targetBits targetProb prec logCI logSigSI
        kl b0 (((p.n - kl : ℕ) : ℚ) * perCoordSplitBits) rem = true →
      ∀ b, b0 ≤ b → b < b0 + rem →
        (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kl mUsed b
          (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro kl rem
    induction rem with
    | zero => intro b0 _ _ _ b h1 h2; omega
    | succ m ih =>
      intro b0 hb0 hlim hck b hle hlt
      rw [Dual.certifyDualHybridLowerBound.checkBeta] at hck
      by_cases heq : b = b0
      · subst heq
        set bkzMinI : Interval :=
          if 0 < model.linearSlopeLower then model.log2Cost b (kl + 1) prec
          else point (model.unboundedCostBlockLower b b (kl + 1) prec)
        have hbkzLoLe : (bkzMinI.lo : ℝ) ≤ log2CostReal model b (mUsed + kl) := by
          dsimp only [bkzMinI]
          by_cases hlin : 0 < model.linearSlopeLower
          · rw [ite_eq_left hlin]
            exact le_trans (log2Cost_contains model (by omega : 20 ≤ b) hprec hprog (d := kl + 1)).1
              (log2CostReal_mono_d_of_linearSlope hlin b (show kl + 1 ≤ mUsed + kl by omega))
          · rw [ite_eq_right hlin]
            simpa [point] using unboundedCostBlockLower_sound model (prec := prec)
              (by omega : 40 ≤ b) le_rfl le_rfl (show kl + 1 ≤ mUsed + kl by omega)
        by_cases hbkz : targetBits ≤ bkzMinI.lo
        · have h1 : (targetBits : ℝ) ≤ (bkzMinI.lo : ℝ) := by exact_mod_cast hbkz
          unfold dualHybridLog2CostReal
          exact le_trans (le_trans h1 hbkzLoLe) (hleRight _ _)
        · by_cases hsp : targetBits ≤ ((p.n - kl : ℕ) : ℚ) * perCoordSplitBits
          · have h1 : (targetBits : ℝ) ≤ ((p.n - kl : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by
              have : (targetBits : ℝ) ≤ ((((p.n - kl : ℕ) : ℚ) * perCoordSplitBits : ℚ) : ℝ) := by
                exact_mod_cast hsp
              simpa [Rat.cast_mul, Rat.cast_natCast] using this
            have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ)
              (Real.exp (dualLogSigmaReal kl mUsed rho sigmaS c b))
            unfold dualHybridLog2CostReal
            exact le_trans (by linarith) (hleLeft _ _)
          · dsimp only at hck
            set mMinI := Dual.dualMinLog2Samples targetProb
              (Dual.dualLogSigmaMin kl logSigSI logCI (logDeltaInterval b prec) prec) prec
            set spQ : ℚ := ((p.n - kl : ℕ) : ℚ) * perCoordSplitBits
            change (if (if targetBits ≤ bkzMinI.lo then true else if targetBits ≤ spQ then true
              else decide (targetBits ≤ (RedCostModel.log2Add (add mMinI (point spQ)) bkzMinI prec).lo)) = true
              then _ else false) = true at hck
            rw [ite_eq_right hbkz, ite_eq_right hsp] at hck
            by_cases htot : targetBits ≤ (RedCostModel.log2Add (add mMinI (point spQ)) bkzMinI prec).lo
            · have htb : (targetBits : ℝ) ≤
                  ((RedCostModel.log2Add (add mMinI (point spQ)) bkzMinI prec).lo : ℝ) := by
                exact_mod_cast htot
              have hsigMinC := dualLogSigmaMin_contains (n := kl) (beta := b) (prec := prec) (by omega) hlogSigS hlogC hlogCPos
              have hamgm := dual_amgm_lower_bound (sigmaS := sigmaS) kl mUsed hm1 hrho hlogCPos b
              have hlogLe : ((Dual.dualLogSigmaMin kl logSigSI logCI (logDeltaInterval b prec) prec).lo : ℝ) ≤
                  Real.log (Real.exp (dualLogSigmaReal kl mUsed rho sigmaS c b)) := by
                rw [Real.log_exp]; exact le_trans hsigMinC.1 hamgm
              have hmMinLe := dualMinLog2Samples_le (prec := prec) htLo htHi (Real.exp_pos _) hlogLe
              rw [log2Add_lo_eq_point_lo_both (add mMinI (point spQ)) bkzMinI prec] at htb
              change (targetBits : ℝ) ≤
                ((RedCostModel.log2Add (point (mMinI.lo + spQ)) (point bkzMinI.lo) prec).lo : ℝ) at htb
              have haddC := log2Add_contains (point_contains (mMinI.lo + spQ)) (point_contains bkzMinI.lo) prec
              have hleftLe : ((mMinI.lo + spQ : ℚ) : ℝ) ≤
                  dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kl mUsed rho sigmaS c b)) +
                    ((p.n - kl : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by
                simp only [spQ, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]; linarith
              unfold dualHybridLog2CostReal
              exact le_trans htb (le_trans haddC.1 (log2AddReal_mono hleftLe hbkzLoLe))
            · rw [decide_eq_false htot] at hck; simp at hck
      · dsimp only at hck
        split_ifs at hck
        all_goals exact ih (b0 + 1) (by omega) (by omega) hck b (by omega) (by omega)
  have hKLoop : ∀ (rem k0 : ℕ), k0 + rem ≤ p.n + 1 →
      Dual.certifyDualHybridLowerBound.checkKLat model targetBits maxBeta perCoordSplitBits
        targetProb prec p logCI logSigSI k0 rem = true →
      ∀ kl, k0 ≤ kl → kl < k0 + rem →
        (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kl mUsed beta
          (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro rem
    induction rem with
    | zero => intro k0 _ _ kl h1 h2; omega
    | succ m ih =>
      intro k0 hlim hck kl hle hlt
      rw [Dual.certifyDualHybridLowerBound.checkKLat] at hck
      by_cases heq : kl = k0
      · subst heq
        by_cases hsp : targetBits ≤ ((p.n - kl : ℕ) : ℚ) * perCoordSplitBits
        · have h1 : (targetBits : ℝ) ≤ ((p.n - kl : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by
            have : (targetBits : ℝ) ≤ ((((p.n - kl : ℕ) : ℚ) * perCoordSplitBits : ℚ) : ℝ) := by
              exact_mod_cast hsp
            simpa [Rat.cast_mul, Rat.cast_natCast] using this
          have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ)
            (Real.exp (dualLogSigmaReal kl mUsed rho sigmaS c beta))
          unfold dualHybridLog2CostReal
          exact le_trans (by linarith) (hleLeft _ _)
        · rw [ite_eq_right hsp] at hck
          by_cases hbeta : Dual.certifyDualHybridLowerBound.checkBeta model targetBits targetProb prec
              logCI logSigSI kl 40 (((p.n - kl : ℕ) : ℚ) * perCoordSplitBits) (maxBeta + 1 - 40) = true
          · exact hBetaLoop kl (maxBeta + 1 - 40) 40 le_rfl (by omega) hbeta beta h40 (by omega)
          · rw [ite_eq_right hbeta] at hck; simp at hck
      · split_ifs at hck
        all_goals exact ih (k0 + 1) (by omega) hck kl (by omega) (by omega)
  exact hKLoop (p.n + 1) 0 (by omega) hcert kLat (Nat.zero_le _) (by omega)

/-- **End-to-End Unconditional Dual Hybrid / MATZOV Security Certificate Theorem**:
For ALL 9 sieve/Core-SVP models (`ADPS16`, `ChaLoy21`, `BDGL16`, `LaaMosPol14`,
`Kyber`, `GJ21`, `MATZOV`), whenever `certifyDualHybridLowerBound` returns `true`
(checked via `decide +kernel`), EVERY lattice split `0 ≤ kLat ≤ n`, EVERY block size
`40 ≤ β ≤ maxBeta`, EVERY sample count `mUsed ≥ 1`, and EVERY `ρ ≥ 1` satisfies
`targetBits ≤ dualHybridLog2CostReal model n kLat mUsed β perCoordSplitBits targetProb ρ σ_s c`! -/
theorem certifyDualHybridLowerBound_sieve_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hmodel : model = .ADPS16 .classical ∨ model = .ADPS16 .quantum ∨
      model = .ADPS16 .paranoid ∨ model = .ChaLoy21 ∨ model = .BDGL16 ∨
      model = .LaaMosPol14 ∨ model = .Kyber ∨ model = .GJ21 ∨ model = .MATZOV)
    {targetBits perCoordSplitBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : Dual.certifyDualHybridLowerBound rawParams model targetBits maxBeta
      perCoordSplitBits targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridLowerBound_allModels_sound hprec htLo htHi hguard hprog hcert

/-! ### Ogilvie (`ePrint 2026/279`, CRYPTO 2026): Isometric Dual Hybrid (`RotDualHybrid`) -/

/-- **Isometric Code-Based Dual Hybrid Exact LWE Identity (`ePrint 2026/279` Lemma 19)**:
For any rotated MLWE instance `(A, b')` with `b' = A_lat *ᵥ s_lat + A_fft *ᵥ s_fft + A_enu *ᵥ s_enu + e'`,
short dual pair `(x, y)` satisfying `y = A_latᵀ *ᵥ x`, and linear-code decoding residual
`e_lsc = A_fftᵀ *ᵥ x - G *ᵥ u_lsc`, whenever the zero-pattern event `s_enu = 0` holds:
  `x ⬝ᵥ b' = u_lsc ⬝ᵥ (Gᵀ *ᵥ s_fft) + (x ⬝ᵥ e' + y ⬝ᵥ s_lat + e_lsc ⬝ᵥ s_fft)`
identically over `ZMod q`! -/
theorem isometric_dual_lwe_identity {m nLat nFft nEnu kFft q : ℕ}
    (A_lat : Matrix (Fin m) (Fin nLat) (ZMod q))
    (A_fft : Matrix (Fin m) (Fin nFft) (ZMod q))
    (A_enu : Matrix (Fin m) (Fin nEnu) (ZMod q))
    (G : Matrix (Fin nFft) (Fin kFft) (ZMod q))
    (s_lat : Fin nLat → ZMod q) (s_fft : Fin nFft → ZMod q) (s_enu : Fin nEnu → ZMod q)
    (e' b' x : Fin m → ZMod q) (y : Fin nLat → ZMod q)
    (u_lsc : Fin kFft → ZMod q) (e_lsc : Fin nFft → ZMod q)
    (hlwe : b' = A_lat *ᵥ s_lat + A_fft *ᵥ s_fft + A_enu *ᵥ s_enu + e')
    (hdual : y = A_lat.transpose *ᵥ x)
    (hcode : e_lsc = A_fft.transpose *ᵥ x - G *ᵥ u_lsc)
    (hzero : s_enu = 0) :
    x ⬝ᵥ b' = u_lsc ⬝ᵥ (G.transpose *ᵥ s_fft) + (x ⬝ᵥ e' + y ⬝ᵥ s_lat + e_lsc ⬝ᵥ s_fft) := by
  subst hzero hlwe hdual hcode
  simp only [Matrix.mulVec_zero, add_zero, dotProduct_add]
  have hlat : x ⬝ᵥ (A_lat *ᵥ s_lat) = (A_lat.transpose *ᵥ x) ⬝ᵥ s_lat := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hfft : x ⬝ᵥ (A_fft *ᵥ s_fft) = (A_fft.transpose *ᵥ x) ⬝ᵥ s_fft := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hG : (G *ᵥ u_lsc) ⬝ᵥ s_fft = u_lsc ⬝ᵥ (G.transpose *ᵥ s_fft) := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]
  rw [hlat, hfft, sub_dotProduct, hG]
  ring

/-- **Exponential Hit-Probability Lower Bound (`ePrint 2026/279` Lemma 25 / Remark 6)**:
For any per-trial zero-pattern probability `p ≤ 1` and `R : ℕ` independent trials,
`1 - (1 - p)^R ≥ 1 - exp(-R · p)`. -/
theorem rot_dual_hit_prob_exp_lower {p : ℝ} (hp1 : p ≤ 1) (R : ℕ) :
    1 - Real.exp (-(R : ℝ) * p) ≤ 1 - (1 - p) ^ R := by
  have h1 : 1 - p ≤ Real.exp (-p) := by
    have := Real.add_one_le_exp (-p)
    linarith
  have hpow : (1 - p) ^ R ≤ (Real.exp (-p)) ^ R :=
    pow_le_pow_left₀ (by linarith) h1 R
  have hexp : (Real.exp (-p)) ^ R = Real.exp (-(R : ℝ) * p) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  linarith

/-! ### Bi–Liu–Lu–Luo–Wang (`ePrint 2026/1060`) & Li–Zheng (`ePrint 2026/1400`) Formal Proofs -/

/-- **Bi et al. Sparse-Secret FHE Hybrid Dual LWE Reduction (`ePrint 2026/1060`, Eq. 10)**:
Given `b = A₁ *ᵥ s₁ + A₂ *ᵥ s₂ + e` and a scaled dual lattice vector `(w, v)` satisfying
`A₂ᵀ *ᵥ w = c • v` over `ZMod q`, the inner product `w ⬝ᵥ b` reduces to a lower-dimensional
LWE sample with secret `s₁` and noise `c • (v ⬝ᵥ s₂) + w ⬝ᵥ e`:
  `w ⬝ᵥ b = (A₁ᵀ *ᵥ w) ⬝ᵥ s₁ + (c * (v ⬝ᵥ s₂) + w ⬝ᵥ e)`! -/
theorem blllw_dual_lwe_reduction {m r nRem q : ℕ}
    (A₁ : Matrix (Fin m) (Fin r) (ZMod q))
    (A₂ : Matrix (Fin m) (Fin nRem) (ZMod q))
    (s₁ : Fin r → ZMod q) (s₂ : Fin nRem → ZMod q)
    (e b w : Fin m → ZMod q) (v : Fin nRem → ZMod q) (c : ZMod q)
    (hlwe : b = A₁ *ᵥ s₁ + A₂ *ᵥ s₂ + e)
    (hdual : A₂.transpose *ᵥ w = c • v) :
    w ⬝ᵥ b = (A₁.transpose *ᵥ w) ⬝ᵥ s₁ + (c * (v ⬝ᵥ s₂) + w ⬝ᵥ e) := by
  subst hlwe
  simp only [dotProduct_add]
  have h1 : w ⬝ᵥ (A₁ *ᵥ s₁) = (A₁.transpose *ᵥ w) ⬝ᵥ s₁ := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h2 : w ⬝ᵥ (A₂ *ᵥ s₂) = c * (v ⬝ᵥ s₂) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hdual, smul_dotProduct, smul_eq_mul]
  rw [h1, h2]
  ring

/-- **Bi et al. Simple-Decoder Sample Complexity Bound (`ePrint 2026/1060`, Eq. 14–15)**:
For candidate count `T > 0`, target error `δ > 0`, and bias `ε > 0`, taking
`M ≥ ln(T / (2 δ)) / ε²` short dual vectors guarantees `(T / 2) · exp(-M · ε²) ≤ δ`! -/
theorem blllw_simple_decoder_sample_bound {T δ ε M : ℝ}
    (hT : 0 < T) (hδ : 0 < δ) (hε : 0 < ε)
    (hM : Real.log (T / (2 * δ)) / ε ^ 2 ≤ M) :
    (T / 2) * Real.exp (-M * ε ^ 2) ≤ δ := by
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hmul : Real.log (T / (2 * δ)) ≤ M * ε ^ 2 := (div_le_iff₀ hε2).mp hM
  have hexp : Real.exp (-M * ε ^ 2) ≤ Real.exp (-Real.log (T / (2 * δ))) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsimp : Real.exp (-Real.log (T / (2 * δ))) = 2 * δ / T := by
    rw [Real.exp_neg, Real.exp_log (by positivity : 0 < T / (2 * δ)), inv_div]
  calc
    (T / 2) * Real.exp (-M * ε ^ 2) ≤ (T / 2) * (2 * δ / T) := by
      rw [← hsimp]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = δ := by field_simp [ne_of_gt hT]

/-- **MS-LSC 3-Term Phase Decomposition (`ePrint 2026/1400`, §3.1 p. 9)**:
Under the MS-LSC route (modulus switch `q → p`, then polar-code decode to `G u`),
splitting the real-valued scaled vector `(p / q) y_fft = round_y + r` and `round_y = Gu + e_tilde`
decomposes the score phase identically into LWE noise + MS rounding + LSC coding error:
  `(w_e + y_fft ⬝ᵥ s_fft) / q - (Gu ⬝ᵥ s_fft) / p = w_e / q + (r ⬝ᵥ s_fft) / p + (e_tilde ⬝ᵥ s_fft) / p`! -/
theorem ms_lsc_phase_decomposition {nFft : ℕ} {q p w_e : ℝ}
    (hq : q ≠ 0) (hp : p ≠ 0)
    (y_fft round_y Gu r e_tilde s_fft : Fin nFft → ℝ)
    (hround : (p / q) • y_fft = round_y + r)
    (hlsc : round_y = Gu + e_tilde) :
    (w_e + y_fft ⬝ᵥ s_fft) / q - (Gu ⬝ᵥ s_fft) / p =
      w_e / q + (r ⬝ᵥ s_fft) / p + (e_tilde ⬝ᵥ s_fft) / p := by
  have hy : (p / q) * (y_fft ⬝ᵥ s_fft) = Gu ⬝ᵥ s_fft + e_tilde ⬝ᵥ s_fft + r ⬝ᵥ s_fft := by
    have h1 : ((p / q) • y_fft) ⬝ᵥ s_fft = (round_y + r) ⬝ᵥ s_fft := by rw [hround]
    rw [smul_dotProduct, smul_eq_mul, hlsc, add_dotProduct, add_dotProduct] at h1
    linarith
  have hdiv : (y_fft ⬝ᵥ s_fft) / q = (Gu ⬝ᵥ s_fft + e_tilde ⬝ᵥ s_fft + r ⬝ᵥ s_fft) / p := by
    have hmul : p * (y_fft ⬝ᵥ s_fft) = q * (Gu ⬝ᵥ s_fft + e_tilde ⬝ᵥ s_fft + r ⬝ᵥ s_fft) := by
      field_simp [hq] at hy; linarith
    field_simp [hq, hp]
    linarith
  rw [add_div, hdiv]
  ring

/-- **MS-LSC Second-Moment Uncorrelatedness (`ePrint 2026/1400`, Remark 1 p. 11)**:
Whenever `E[A] = 0` or `E[B] = 0`, the product-error covariance expression
`E[A] · E[B] · (E[C²] - (E[C])²)` vanishes identically! -/
theorem ms_lsc_zero_mean_uncorrelated {eA eB eC2 eC : ℝ}
    (hzero : eA = 0 ∨ eB = 0) :
    eA * eB * (eC2 - eC ^ 2) = 0 := by
  rcases hzero with rfl | rfl <;> ring

/-- **Quantum Grover Dual Enumeration Speedup (`ChaLoy21` + Grover)**:
For any repetition / enumeration space size `R ≥ 1` and non-negative oracle cost
`T_oracle ≥ 0`, Grover amplitude amplification costs `√R · T_oracle ≤ R · T_oracle`! -/
theorem quantum_grover_dual_speedup_le {R T_oracle : ℝ} (hR : 1 ≤ R) (hT : 0 ≤ T_oracle) :
    Real.sqrt R * T_oracle ≤ R * T_oracle := by
  have hsqrtLe : Real.sqrt R ≤ R := by
    have hRnn : 0 ≤ R := by linarith
    have hsq : R ≤ R ^ 2 := by nlinarith
    calc Real.sqrt R
        ≤ Real.sqrt (R ^ 2) := Real.sqrt_le_sqrt hsq
      _ = R := Real.sqrt_sq hRnn
  exact mul_le_mul_of_nonneg_right hsqrtLe hT

/-- **Quantum MS-LSC Total Complexity Dominance (`ePrint 2026/1400` + `ChaLoy21` + Grover)**:
Under quantum sieving (`T_sample_q ≤ T_sample_c`) and Grover amplitude amplification over
`R ≥ 1` enumeration trials (`T_dec, T_fft ≥ 0`), quantum MS-LSC total cost is always `≤`
classical MS-LSC total cost! -/
theorem quantum_ms_lsc_total_le_classical {T_sample_q T_sample_c R T_dec T_fft : ℝ}
    (hsam : T_sample_q ≤ T_sample_c) (hR : 1 ≤ R) (hdec : 0 ≤ T_dec) (hfft : 0 ≤ T_fft) :
    T_sample_q + Real.sqrt R * (T_dec + T_fft) ≤ T_sample_c + R * (T_dec + T_fft) :=
  add_le_add hsam (quantum_grover_dual_speedup_le hR (add_nonneg hdec hfft))

/-- **GSA Dual Front-Block Prefix-Mean Identity**:
For ANY lattice rank `d`, blocksize `1 ≤ β`, average log-norm `avgVol`, and slope `logD`,
the front `β`-block average of the GSA dual profile `i ↦ avgVol + (d - 1 - 2i) * logD`
equals `avgVol + (d - β) * logD` identically — proving `Dual.simDualPrefixMeanFloat`
generalizes MATZOV's GSA formula (`Dual.estimateMatzov`) with zero discrepancy! -/
theorem gsa_dual_prefix_mean_identity {d beta : ℕ} (hb : 0 < beta) (avgVol logD : ℝ) :
    (∑ i ∈ Finset.range beta, (avgVol + ((d : ℝ) - 1 - 2 * (i : ℝ)) * logD)) / (beta : ℝ) =
      avgVol + ((d : ℝ) - (beta : ℝ)) * logD := by
  have hsum2i : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * (i : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  have hsumCoeff : ∑ i ∈ Finset.range beta, ((d : ℝ) - 1 - 2 * (i : ℝ)) =
      (beta : ℝ) * ((d : ℝ) - (beta : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hsum2i beta]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.sum_mul, hsumCoeff]
  have hbNe : (beta : ℝ) ≠ 0 := by exact_mod_cast (show beta ≠ 0 by omega)
  field_simp [hbNe]

/-! ### Unbounded Block-Interval Dual & Dual-Hybrid Certificate Soundness (`∀ β ≥ 40, ∀ mUsed ≥ 1`) -/

/-- Monotonicity of `dualLogSigmaReal` in `kLat`: for `k1 ≤ k2`, `1 ≤ mUsed`, `0 < log c`,
`dualLogSigmaMinReal k1 ≤ dualLogSigmaReal k2 mUsed` (in fact `dualLogSigmaReal` is bounded
below by `log(σ_s) + 2√(k1 · log(c) · log(δ(β))) - log(c)`!). -/
private theorem dualLogSigmaMin_le_of_le_kLat {k1 k2 mUsed beta : ℕ} {rho sigmaS c : ℝ}
    (hk : k1 ≤ k2) (hm : 1 ≤ mUsed) (hrho : 1 ≤ rho) (hlogC : 0 < Real.log c) :
    Real.log sigmaS + 2 * Real.sqrt ((k1 : ℝ) * Real.log c * logDeltaReal beta) - Real.log c ≤
      dualLogSigmaReal k2 mUsed rho sigmaS c beta := by
  have h1 := dual_amgm_lower_bound k2 mUsed hm (sigmaS := sigmaS) hrho hlogC beta
  have hkR : (k1 : ℝ) ≤ (k2 : ℝ) := by exact_mod_cast hk
  have hlogDPos : 0 < logDeltaReal beta := logDeltaReal_pos beta
  have hmul : (k1 : ℝ) * Real.log c * logDeltaReal beta ≤ (k2 : ℝ) * Real.log c * logDeltaReal beta := by
    have hcl : 0 ≤ Real.log c * logDeltaReal beta := mul_nonneg (le_of_lt hlogC) (le_of_lt hlogDPos)
    nlinarith
  have hsqrt := Real.sqrt_le_sqrt hmul
  linarith

/-- Soundness of `Dual.dualLogSigmaMin` with ANY interval `logDI` enclosing `logDeltaReal beta`
and ANY `kLo ≤ kLat`! -/
private theorem dualLogSigmaMin_block_le {kLo kLat mUsed beta prec : ℕ}
    {logSigSI logCI logDI : Interval} {rho sigmaS c : ℝ}
    (hk : kLo ≤ kLat) (hm : 1 ≤ mUsed) (hrho : 1 ≤ rho) (hlogCPos : 0 < Real.log c)
    (hlogSigS : logSigSI.Contains (Real.log sigmaS))
    (hlogC : logCI.Contains (Real.log c))
    (hlogD : logDI.Contains (logDeltaReal beta)) :
    ((Dual.dualLogSigmaMin kLo logSigSI logCI logDI prec).lo : ℝ) ≤
      dualLogSigmaReal kLat mUsed rho sigmaS c beta := by
  have hprod := (hlogC.mulRound hlogD prec).scaleNonneg (Nat.cast_nonneg kLo)
  have hprodNonneg : 0 ≤ (kLo : ℝ) * (Real.log c * logDeltaReal beta) :=
    mul_nonneg (Nat.cast_nonneg kLo) (mul_nonneg (le_of_lt hlogCPos) (le_of_lt (logDeltaReal_pos beta)))
  have hclamp : (⟨max 0 (scaleNonneg (kLo : ℚ) (mulRound logCI logDI prec)).lo,
      max 0 (scaleNonneg (kLo : ℚ) (mulRound logCI logDI prec)).hi⟩ : Interval).Contains
      ((kLo : ℝ) * (Real.log c * logDeltaReal beta)) := by
    constructor
    · simp only [Rat.cast_max, Rat.cast_zero]; exact max_le hprodNonneg hprod.1
    · simp only [Rat.cast_max, Rat.cast_zero]; exact le_trans hprod.2 (le_max_right _ _)
  have hsqrt := (hclamp.sqrt (le_max_left 0 _) prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  have hfull := ((hlogSigS.add hsqrt).sub hlogC).roundOut prec
  have hEq : Real.log sigmaS + ((2 : ℚ) : ℝ) * Real.sqrt ((kLo : ℝ) * (Real.log c * logDeltaReal beta)) - Real.log c =
      Real.log sigmaS + 2 * Real.sqrt ((kLo : ℝ) * Real.log c * logDeltaReal beta) - Real.log c := by
    push_cast; rw [mul_assoc]
  rw [hEq] at hfull
  exact le_trans hfull.1 (dualLogSigmaMin_le_of_le_kLat hk hm hrho hlogCPos)

/-- **Finite-Sample Convex AM-GM Endpoint Bound**:
For ANY `A ≥ 0`, `B ≥ 0`, `0 < x ≤ xMax`, whenever `B · xMax² ≤ A`:
`A / xMax + B · xMax ≤ A / x + B · x` (since `f(x) = A / x + B · x` is decreasing on `(0, √(A/B)]`). -/
theorem convex_amgm_bounded_min {A B x xMax : ℝ}
    (hx : 0 < x) (hxLe : x ≤ xMax) (hB : 0 ≤ B) (hcond : B * xMax ^ 2 ≤ A) :
    A / xMax + B * xMax ≤ A / x + B * x := by
  have hxMaxPos : 0 < xMax := lt_of_lt_of_le hx hxLe
  have hBxx : B * x * xMax ≤ A := by
    have h1 : B * x ≤ B * xMax := mul_le_mul_of_nonneg_left hxLe hB
    have h2 : B * x * xMax ≤ B * xMax ^ 2 := by nlinarith
    exact le_trans h2 hcond
  have hdiff : (A / x + B * x) - (A / xMax + B * xMax) =
      (xMax - x) * (A - B * x * xMax) / (x * xMax) := by
    field_simp [hx.ne', hxMaxPos.ne']
    ring
  have hnn : 0 ≤ (xMax - x) * (A - B * x * xMax) / (x * xMax) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hx hxMaxPos).le
  linarith

/-- Soundness of `Dual.dualLogSigmaMinBounded` for ANY `kLo ≤ kLat ≤ kHi`, ANY `1 ≤ mUsed`
with `∀ M, mMaxOpt = some M → mUsed ≤ M`, and ANY `logDI` enclosing `logDeltaReal beta`! -/
private theorem dualLogSigmaMinBounded_block_le {kLo kLat kHi mUsed beta prec : ℕ}
    {mMaxOpt : Option ℕ} {logSigSI logCI logDI : Interval} {rho sigmaS c : ℝ}
    (hkLo : kLo ≤ kLat) (hkHi : kLat ≤ kHi) (hm : 1 ≤ mUsed)
    (hmMax : ∀ M, mMaxOpt = some M → mUsed ≤ M)
    (hrho : 1 ≤ rho) (hlogCPos : 0 < Real.log c)
    (hlogSigS : logSigSI.Contains (Real.log sigmaS))
    (hlogC : logCI.Contains (Real.log c))
    (hlogD : logDI.Contains (logDeltaReal beta)) :
    ((Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logDI prec).lo : ℝ) ≤
      dualLogSigmaReal kLat mUsed rho sigmaS c beta := by
  have hbase := dualLogSigmaMin_block_le hkLo hm hrho hlogCPos hlogSigS hlogC hlogD (prec := prec)
  unfold Dual.dualLogSigmaMinBounded
  cases mMaxOpt with
  | none => exact hbase
  | some mMax =>
    dsimp only
    set xHi : ℕ := mMax + kHi
    by_cases hskip : (xHi == 0 || decide ((kLo : ℚ) * logCI.lo < logDI.hi * ((xHi * xHi : ℕ) : ℚ))) = true
    · rw [ite_eq_left hskip]; exact hbase
    · rw [ite_eq_right hskip]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at hskip
      rcases hskip with ⟨hxNe0, hcondQ⟩
      simp only [Rat.cast_max]
      apply max_le hbase
      have hmLe : mUsed ≤ mMax := hmMax mMax rfl
      have hxPos : (0 : ℝ) < ((mUsed + kLat : ℕ) : ℝ) := by exact_mod_cast (show 0 < mUsed + kLat by omega)
      have hxLe : ((mUsed + kLat : ℕ) : ℝ) ≤ (xHi : ℝ) := by exact_mod_cast (show mUsed + kLat ≤ xHi by omega)
      have hxHiPos : (0 : ℝ) < (xHi : ℝ) := lt_of_lt_of_le hxPos hxLe
      have hlogDPos : 0 < logDeltaReal beta := logDeltaReal_pos beta
      have hA : ((kLo : ℚ) : ℝ) * (logCI.lo : ℝ) ≤ (kLat : ℝ) * Real.log c := by
        have hkR : (kLo : ℝ) ≤ (kLat : ℝ) := by exact_mod_cast hkLo
        have hlc : (logCI.lo : ℝ) ≤ Real.log c := hlogC.1
        have h1 : (kLo : ℝ) * (logCI.lo : ℝ) ≤ (kLo : ℝ) * Real.log c :=
          mul_le_mul_of_nonneg_left hlc (Nat.cast_nonneg kLo)
        have h2 : (kLo : ℝ) * Real.log c ≤ (kLat : ℝ) * Real.log c :=
          mul_le_mul_of_nonneg_right hkR hlogCPos.le
        simpa using le_trans h1 h2
      have hcondR : logDeltaReal beta * (xHi : ℝ) ^ 2 ≤ (kLat : ℝ) * Real.log c := by
        have hqR : (logDI.hi : ℝ) * ((xHi * xHi : ℕ) : ℝ) ≤ ((kLo : ℚ) : ℝ) * (logCI.lo : ℝ) := by
          exact_mod_cast hcondQ
        have hsq : ((xHi * xHi : ℕ) : ℝ) = (xHi : ℝ) ^ 2 := by push_cast; ring
        rw [hsq] at hqR
        have hB : logDeltaReal beta * (xHi : ℝ) ^ 2 ≤ (logDI.hi : ℝ) * (xHi : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hlogD.2 (sq_nonneg _)
        exact le_trans (le_trans hB hqR) hA
      have hconv := convex_amgm_bounded_min hxPos hxLe hlogDPos.le hcondR
      have hrew : dualLogSigmaReal kLat mUsed rho sigmaS c beta =
          Real.log rho + Real.log sigmaS - Real.log c +
            ((kLat : ℝ) * Real.log c / ((mUsed + kLat : ℕ) : ℝ) +
              ((mUsed + kLat : ℕ) : ℝ) * logDeltaReal beta) := by
        unfold dualLogSigmaReal
        have hne : ((mUsed + kLat : ℕ) : ℝ) ≠ 0 := hxPos.ne'
        have hcast : ((mUsed + kLat : ℕ) : ℝ) = (mUsed : ℝ) + (kLat : ℝ) := by push_cast; ring
        field_simp [hne]
        rw [hcast]; ring
      rw [hrew]
      have hrhoNn : 0 ≤ Real.log rho := Real.log_nonneg hrho
      have hdivLe : (((kLo : ℚ) * logCI.lo / (xHi : ℚ) : ℚ) : ℝ) ≤ (kLat : ℝ) * Real.log c / (xHi : ℝ) := by
        push_cast
        exact div_le_div_of_nonneg_right (by simpa using hA) hxHiPos.le
      have hmulLe : (((xHi : ℚ) * logDI.lo : ℚ) : ℝ) ≤ (xHi : ℝ) * logDeltaReal beta := by
        push_cast
        exact mul_le_mul_of_nonneg_left hlogD.1 hxHiPos.le
      have hsub1 : (logSigSI.lo : ℝ) ≤ Real.log sigmaS := hlogSigS.1
      have hsub2 : Real.log c ≤ (logCI.hi : ℝ) := hlogC.2
      push_cast at hdivLe hmulLe hconv ⊢
      linarith

/-- Soundness of `Dual.dualCostBlockLower` across ALL 31 `RedCostModel`s (`40 ≤ bLo ≤ beta ≤ bHi`, `dMin ≤ d`). -/
theorem dualCostBlockLower_sound (model : RedCostModel)
    {bLo beta bHi dMin d prec : ℕ} {d4fHi : ℚ}
    (hbLo40 : 40 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi)
    (hd : dMin ≤ d) (hd4f : d4fReal beta ≤ (d4fHi : ℝ)) :
    ((Dual.dualCostBlockLower model (model.log2ProgressiveCLower prec) bLo bHi dMin d4fHi prec : ℚ) : ℝ) ≤
      log2CostReal model beta d := by
  unfold Dual.dualCostBlockLower
  by_cases hlin : 0 < model.linearSlopeLower
  · rw [ite_eq_left hlin]
    exact log2CostBlockLowerWith_sound hlin hbLo40 hlo hhi hd hd4f
  · rw [ite_eq_right hlin]
    exact unboundedCostBlockLower_sound model hbLo40 hlo hhi hd

/-- **GLOBALLY UNBOUNDED Classic Dual Security Certificate Soundness Across ALL 31 `RedCostModel`s
(`∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`)**: -/
theorem certifyDualLowerBoundUnbounded_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits targetProb : ℚ} {blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBoundUnbounded rawParams model targetBits targetProb blockStep prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c beta mUsed rho h40 hm1 hmMax hrho
  have hleRight : ∀ a b : ℝ, b ≤ log2AddReal a b := by
    intro a b; unfold log2AddReal
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hln2]
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b)
      (show (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a])
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hleLeft : ∀ a b : ℝ, a ≤ log2AddReal a b := by
    intro a b; have : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
    rw [this]; exact hleRight b a
  -- Analytic unbounded tail cutoff: ALL `beta ≥ unboundedBetaCutoff` hold immediately!
  by_cases hgeCut : model.unboundedBetaCutoff targetBits ≤ beta
  · exact le_trans (log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut (mUsed + p.n)) (hleRight _ _)
  have hltCut : beta < model.unboundedBetaCutoff targetBits := Nat.lt_of_not_ge hgeCut
  have hg :
      2 ≤ p.q ∧ 0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  set bCut := model.unboundedBetaCutoff targetBits
  set step := max 1 blockStep
  unfold Dual.certifyDualLowerBoundUnbounded at hcert
  dsimp only at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  rw [ite_eq_right hcond1] at hcert
  rw [ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  set log2CLo : ℚ := model.log2ProgressiveCLower prec
  set checkRangeAt : ℕ → ℕ → Interval → ℚ → ℕ → Option ℕ → Bool :=
    fun bLo bHi logD d4fHi mMin mMaxOpt =>
      let bkzMin := point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)
      if targetBits ≤ bkzMin.lo then true
      else
        let logSigMin := Dual.dualLogSigmaMinBounded p.n p.n mMaxOpt logSigSI logCI logD prec
        let mMinSamples := Dual.dualMinLog2Samples targetProb logSigMin prec
        if targetBits ≤ mMinSamples.lo then true
        else if max mMinSamples.lo bkzMin.lo + 1 < targetBits then false
        else
          let tot := RedCostModel.log2Add mMinSamples bkzMin prec
          decide (targetBits ≤ tot.lo)
  have hRangeAtSound : ∀ (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ) (mMin : ℕ) (mMaxOpt : Option ℕ),
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      mMin ≤ mUsed → (∀ M, mMaxOpt = some M → mUsed ≤ M) →
      checkRangeAt bLo bHi logD d4fHi mMin mMaxOpt = true →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi logD d4fHi mMin mMaxOpt hbLo40 hloB hhiB hlogD hd4fLe hmLo hmHi hok
    dsimp only [checkRangeAt] at hok
    have hbkzLe : ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec : ℚ) : ℝ) ≤
        log2CostReal model beta (mUsed + p.n) :=
      dualCostBlockLower_sound model hbLo40 hloB hhiB (by omega : p.n + mMin ≤ mUsed + p.n) hd4fLe
    by_cases hbig : targetBits ≤ (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)).lo
    · have hR : (targetBits : ℝ) ≤ ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec : ℚ) : ℝ) := by
        simpa [point] using (Rat.cast_le (K := ℝ).mpr hbig)
      exact le_trans (le_trans hR hbkzLe) (hleRight _ _)
    · rw [ite_eq_right hbig] at hok
      have hlsig := dualLogSigmaMinBounded_block_le (kLo := p.n) (kLat := p.n) (kHi := p.n) (prec := prec)
        le_rfl le_rfl hm1 hmHi hrho hlogCPos hlogSigS hlogC hlogD
      have hmMin := dualMinLog2Samples_le
        (sigmaDual := Real.exp (dualLogSigmaReal p.n mUsed rho sigmaS c beta)) (prec := prec)
        htLo htHi (Real.exp_pos _) (by rw [Real.log_exp]; exact hlsig)
      set mMinI := Dual.dualMinLog2Samples targetProb
        (Dual.dualLogSigmaMinBounded p.n p.n mMaxOpt logSigSI logCI logD prec) prec
      by_cases hmBig : targetBits ≤ mMinI.lo
      · exact le_trans (le_trans (by exact_mod_cast hmBig) hmMin) (hleLeft _ _)
      rw [ite_eq_right hmBig] at hok
      by_cases hImp : max mMinI.lo (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)).lo + 1 < targetBits
      · rw [ite_eq_left hImp] at hok; simp at hok
      rw [ite_eq_right hImp] at hok
      have htotQ : targetBits ≤ (RedCostModel.log2Add mMinI
          (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)) prec).lo := of_decide_eq_true hok
      have hptM : (point mMinI.lo).Contains (mMinI.lo : ℝ) := point_contains mMinI.lo
      have hptB : (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)).Contains
          ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec : ℚ) : ℝ) :=
        point_contains (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)
      have haddC := log2Add_contains hptM hptB prec
      have heqLo := log2Add_lo_eq_point_lo mMinI (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)) prec
      have htotR : (targetBits : ℝ) ≤
          log2AddReal (mMinI.lo : ℝ) ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec : ℚ) : ℝ) := by
        have h1 : (targetBits : ℝ) ≤ ((RedCostModel.log2Add mMinI (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)) prec).lo : ℝ) := by
          exact_mod_cast htotQ
        rw [heqLo] at h1
        exact le_trans h1 haddC.1
      exact le_trans htotR (log2AddReal_mono hmMin hbkzLe)
  set checkRange : ℕ → ℕ → Bool := fun bLo bHi =>
    let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
    let bkzMin0 := point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + 1) d4fHi prec)
    if targetBits ≤ bkzMin0.lo then true
    else
      let logD := logDeltaBlockInterval bLo bHi prec
      if checkRangeAt bLo bHi logD d4fHi 1 p.m then true
      else
        let mRef := p.m.getD p.n
        let m1 := max 1 (mRef / 2)
        let m2 := max (m1 + 1) ((3 * mRef) / 4)
        checkRangeAt bLo bHi logD d4fHi 1 (some m1) &&
          checkRangeAt bLo bHi logD d4fHi (m1 + 1) (some m2) &&
          checkRangeAt bLo bHi logD d4fHi (m2 + 1) p.m
  have hRangeSound : ∀ bLo bHi : ℕ, ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) → bLo ≤ beta → beta ≤ bHi →
      checkRange bLo bHi = true →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi hvalB hloB hhiB hok
    dsimp only [checkRange] at hok
    have hbLo40 : 40 ≤ bLo := by rcases hvalB with ⟨rfl, _⟩ | h41 <;> omega
    set d4fHi : ℚ := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
    have hd4fLe : d4fReal beta ≤ (d4fHi : ℝ) := d4fBlockUpper_ge_d4fReal hbLo40 hloB hhiB
    by_cases hbig0 : targetBits ≤ (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + 1) d4fHi prec)).lo
    · have hR : (targetBits : ℝ) ≤ ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + 1) d4fHi prec : ℚ) : ℝ) := by
        simpa [point] using (Rat.cast_le (K := ℝ).mpr hbig0)
      have hbkzLe : ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + 1) d4fHi prec : ℚ) : ℝ) ≤
          log2CostReal model beta (mUsed + p.n) :=
        dualCostBlockLower_sound model hbLo40 hloB hhiB (by omega : p.n + 1 ≤ mUsed + p.n) hd4fLe
      exact le_trans (le_trans hR hbkzLe) (hleRight _ _)
    · rw [ite_eq_right hbig0] at hok
      set logD := logDeltaBlockInterval bLo bHi prec
      have hlogD := logDeltaBlockInterval_contains hvalB hloB hhiB hprec
      by_cases hfull : checkRangeAt bLo bHi logD d4fHi 1 p.m = true
      · exact hRangeAtSound bLo bHi logD d4fHi 1 p.m hbLo40 hloB hhiB hlogD hd4fLe hm1 hmMax hfull
      · rw [ite_eq_right hfull] at hok
        set mRef := p.m.getD p.n
        set m1 := max 1 (mRef / 2)
        set m2 := max (m1 + 1) ((3 * mRef) / 4)
        have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hok
        have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
        by_cases hm_le1 : mUsed ≤ m1
        · exact hRangeAtSound bLo bHi logD d4fHi 1 (some m1) hbLo40 hloB hhiB hlogD hd4fLe hm1
            (fun M hM => by injection hM with hEq; omega) h1
        · by_cases hm_le2 : mUsed ≤ m2
          · exact hRangeAtSound bLo bHi logD d4fHi (m1 + 1) (some m2) hbLo40 hloB hhiB hlogD hd4fLe (by omega)
              (fun M hM => by injection hM with hEq; omega) h2
          · exact hRangeAtSound bLo bHi logD d4fHi (m2 + 1) p.m hbLo40 hloB hhiB hlogD hd4fLe (by omega) hmMax h3
  change (if (!checkRange 40 40) = true then false
    else if bCut ≤ 41 then true
    else Dual.certifyDualLowerBoundUnbounded.loopBlk bCut step checkRange 41
      ((bCut - 41 + step - 1) / step)) = true at hcert
  have hok40 : checkRange 40 40 = true := by
    by_contra h
    have hf : (!checkRange 40 40) = true := by simp [Bool.eq_false_iff.mpr h]
    rw [ite_eq_left hf] at hcert; simp at hcert
  by_cases h40eq : beta = 40
  · subst h40eq
    exact hRangeSound 40 40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl hok40
  · have h41 : 41 ≤ beta := by omega
    have hnot40 : ¬ (!checkRange 40 40) = true := by simp [hok40]
    rw [ite_eq_right hnot40, ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
    have hBisectSound : ∀ (fuel bLo bHi : ℕ), 41 ≤ bLo →
        Dual.certifyDualLowerBoundUnbounded.checkBisect checkRange bLo bHi fuel = true →
        bLo ≤ beta → beta ≤ bHi →
        (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c := by
      intro fuel
      induction fuel with
      | zero =>
        intro bLo bHi hb41 hck h1 h2
        rw [Dual.certifyDualLowerBoundUnbounded.checkBisect] at hck
        exact hRangeSound bLo bHi (Or.inr hb41) h1 h2 hck
      | succ f ih =>
        intro bLo bHi hb41 hck h1 h2
        rw [Dual.certifyDualLowerBoundUnbounded.checkBisect] at hck
        by_cases hok : checkRange bLo bHi = true
        · exact hRangeSound bLo bHi (Or.inr hb41) h1 h2 hok
        · rw [ite_eq_right hok] at hck
          by_cases hge : bLo ≥ bHi
          · rw [ite_eq_left hge] at hck; simp at hck
          · rw [ite_eq_right hge] at hck
            have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hck
            set mid := (bLo + bHi) / 2
            by_cases hle : beta ≤ mid
            · exact ih bLo mid hb41 hL h1 hle
            · exact ih (mid + 1) bHi (by omega) hR (by omega) h2
    have hBlkLoop : ∀ (rem bLo : ℕ), 41 ≤ bLo →
        Dual.certifyDualLowerBoundUnbounded.loopBlk bCut step checkRange bLo rem = true →
        bLo ≤ beta → beta < min bCut (bLo + rem * step) →
        (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c := by
      intro rem
      induction rem with
      | zero => intro bLo _ _ h1 h2; omega
      | succ m ih =>
        intro bLo hb41 hck h1 h2
        rw [Dual.certifyDualLowerBoundUnbounded.loopBlk] at hck
        by_cases hge : bLo ≥ bCut
        · omega
        rw [ite_eq_right hge] at hck
        set bHi := min (bCut - 1) (bLo + step - 1)
        by_cases hokBlk : Dual.certifyDualLowerBoundUnbounded.checkBisect checkRange bLo bHi 5 = true
        · rw [ite_eq_left hokBlk] at hck
          by_cases hin : beta ≤ bHi
          · exact hBisectSound 5 bLo bHi hb41 hokBlk h1 hin
          · have hnext : beta < min bCut (bHi + 1 + m * step) := by
              have : bHi = bLo + step - 1 := by omega
              have hmul : (m + 1) * step = step + m * step := by ring
              omega
            exact ih (bHi + 1) (by omega) hck (by omega) hnext
        · rw [ite_eq_right hokBlk] at hck; simp at hck
    have hcov : beta < min bCut (41 + ((bCut - 41 + step - 1) / step) * step) := by
      have hstPos : 0 < step := by omega
      have hdiv := Nat.div_add_mod (bCut - 41 + step - 1) step
      have hmod := Nat.mod_lt (bCut - 41 + step - 1) hstPos
      have hcomm : ((bCut - 41 + step - 1) / step) * step = step * ((bCut - 41 + step - 1) / step) := Nat.mul_comm _ _
      omega
    exact hBlkLoop ((bCut - 41 + step - 1) / step) 41 le_rfl hcert h41 hcov

/-- **GLOBALLY UNBOUNDED Classic Dual Security Certificate Soundness
(`∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`)**: -/
theorem certifyDualLowerBoundUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hlinPos : 0 < model.linearSlopeLower)
    {targetBits targetProb : ℚ} {blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBoundUnbounded rawParams model targetBits targetProb blockStep prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c :=
  certifyDualLowerBoundUnbounded_allModels_sound hprec htLo htHi hguard hcert

/-- **GLOBALLY UNBOUNDED Dual Hybrid Security Certificate Soundness Across ALL 31 `RedCostModel`s
(`∀ kLat ≤ n, ∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`)**: -/
theorem certifyDualHybridLowerBoundUnbounded_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits perCoordSplitBits targetProb : ℚ} {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hsplitPos : 0 < perCoordSplitBits)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBoundUnbounded rawParams model targetBits
      perCoordSplitBits targetProb kStep blockStep prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c kLat beta mUsed rho hkLat h40 hm1 hmMax hrho
  have hleLeft : ∀ a b : ℝ, a ≤ log2AddReal a b := by
    intro a b; unfold log2AddReal
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hln2]
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a)
      (show (2 : ℝ) ^ a ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b])
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hleRight : ∀ a b : ℝ, b ≤ log2AddReal a b := by
    intro a b; have : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
    rw [this]; exact hleLeft b a
  -- Analytic unbounded cutoff: ALL `beta ≥ unboundedBetaCutoff` hold immediately!
  by_cases hgeCut : model.unboundedBetaCutoff targetBits ≤ beta
  · exact le_trans (log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut (mUsed + kLat)) (hleRight _ _)
  have hltCut : beta < model.unboundedBetaCutoff targetBits := Nat.lt_of_not_ge hgeCut
  have hg :
      2 ≤ p.q ∧ 0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  unfold Dual.certifyDualHybridLowerBoundUnbounded at hcert
  rw [ite_eq_right (not_le.mpr hsplitPos)] at hcert
  dsimp only at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  rw [ite_eq_right hcond1] at hcert
  rw [ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  set maxSplitNat := (ratCeil (max 0 (targetBits / perCoordSplitBits))).toNat
  set kStart := if p.n > maxSplitNat then p.n - maxSplitNat else 0
  have hcutoffOk : ((kStart == 0) ||
      decide (targetBits ≤ ((p.n - (kStart - 1) : ℕ) : ℚ) * perCoordSplitBits)) = true := by
    by_contra h
    rw [Bool.eq_false_iff.mpr h] at hcert; simp at hcert
  by_cases hkLow : kLat < kStart
  · rcases Bool.or_eq_true_iff.mp hcutoffOk with hk0 | hsplitCut
    · have : kStart = 0 := beq_iff_eq.mp hk0; omega
    · have hq : targetBits ≤ ((p.n - (kStart - 1) : ℕ) : ℚ) * perCoordSplitBits := of_decide_eq_true hsplitCut
      have hR : (targetBits : ℝ) ≤ ((p.n - (kStart - 1) : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by exact_mod_cast hq
      have hsubLe : ((p.n - (kStart - 1) : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by
        exact_mod_cast (show p.n - (kStart - 1) ≤ p.n - kLat by omega)
      have hspPosR : (0 : ℝ) < (perCoordSplitBits : ℝ) := by exact_mod_cast hsplitPos
      have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
      unfold dualHybridLog2CostReal
      have hleft : (targetBits : ℝ) ≤
          dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) +
            ((p.n - kLat : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by nlinarith
      exact le_trans hleft (hleLeft _ _)
  have hkGe : kStart ≤ kLat := Nat.le_of_not_lt hkLow
  rw [hcutoffOk] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  set bCut := model.unboundedBetaCutoff targetBits
  set bStep := max 1 blockStep
  set kSt := max 1 kStep
  set log2CLo : ℚ := model.log2ProgressiveCLower prec
  set checkKBAt : ℕ → ℕ → ℚ → ℕ → ℕ → Interval → ℚ → ℕ → Option ℕ → Bool :=
    fun kLo kHi splitMin bLo bHi logD d4fHi mMin mMaxOpt =>
      let bkzMin := point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)
      if targetBits ≤ bkzMin.lo then true
      else
        let logSigMin := Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec
        let mMinSamples := Dual.dualMinLog2Samples targetProb logSigMin prec
        let lhsLo : ℚ := mMinSamples.lo + splitMin
        if targetBits ≤ lhsLo then true
        else if max lhsLo bkzMin.lo + 1 < targetBits then false
        else
          let tot := RedCostModel.log2Add (add mMinSamples (point splitMin)) bkzMin prec
          decide (targetBits ≤ tot.lo)
  set checkKB : ℕ → ℕ → ℚ → ℕ → ℕ → Interval → ℚ → Bool :=
    fun kLo kHi splitMin bLo bHi logD d4fHi =>
      if checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 p.m then true
      else
        let mRef := p.m.getD (max 2 kLo)
        let m1 := max 1 (mRef / 2)
        let m2 := max (m1 + 1) ((3 * mRef) / 4)
        checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 (some m1) &&
          checkKBAt kLo kHi splitMin bLo bHi logD d4fHi (m1 + 1) (some m2) &&
          checkKBAt kLo kHi splitMin bLo bHi logD d4fHi (m2 + 1) p.m
  have hKBAtSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ)
      (mMin : ℕ) (mMaxOpt : Option ℕ),
      kLo ≤ kLat → kLat ≤ kHi → (splitMin : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (perCoordSplitBits : ℝ) →
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      mMin ≤ mUsed → (∀ M, mMaxOpt = some M → mUsed ≤ M) →
      checkKBAt kLo kHi splitMin bLo bHi logD d4fHi mMin mMaxOpt = true →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro kLo kHi splitMin bLo bHi logD d4fHi mMin mMaxOpt hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hmLo hmHi hblk
    dsimp only [checkKBAt] at hblk
    have hbkzLe : ((Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec : ℚ) : ℝ) ≤
        log2CostReal model beta (mUsed + kLat) :=
      dualCostBlockLower_sound model hbLo40 hbLoLe hbHiGe (by omega : kLo + mMin ≤ mUsed + kLat) hd4fLe
    by_cases hbigB : targetBits ≤ (point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)).lo
    · have hR : (targetBits : ℝ) ≤ ((Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec : ℚ) : ℝ) := by
        simpa [point] using (Rat.cast_le (K := ℝ).mpr hbigB)
      unfold dualHybridLog2CostReal
      exact le_trans (le_trans hR hbkzLe) (hleRight _ _)
    · rw [ite_eq_right hbigB] at hblk
      have hlsig := dualLogSigmaMinBounded_block_le (prec := prec) hkLoLe hkHiGe hm1 hmHi hrho hlogCPos hlogSigS hlogC hlogDC
      have hmMin := dualMinLog2Samples_le
        (sigmaDual := Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) (prec := prec)
        htLo htHi (Real.exp_pos _) (by rw [Real.log_exp]; exact hlsig)
      set mMinI := Dual.dualMinLog2Samples targetProb
        (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec) prec
      set lhsI := add mMinI (point splitMin)
      have hlhsLe : (lhsI.lo : ℝ) ≤
          dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) +
            ((p.n - kLat : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by
        have hEq : (lhsI.lo : ℝ) = (mMinI.lo : ℝ) + (splitMin : ℝ) := by
          simp [lhsI, Interval.add, Interval.point]
        rw [hEq]; linarith
      by_cases hL : targetBits ≤ mMinI.lo + splitMin
      · have hLR : (targetBits : ℝ) ≤ (lhsI.lo : ℝ) := by
          simpa [lhsI, Interval.add, Interval.point, Rat.cast_add] using (show (targetBits : ℝ) ≤ ((mMinI.lo + splitMin : ℚ) : ℝ) by exact_mod_cast hL)
        unfold dualHybridLog2CostReal
        exact le_trans (le_trans hLR hlhsLe) (hleLeft _ _)
      rw [ite_eq_right hL] at hblk
      by_cases hImp : max (mMinI.lo + splitMin) (point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)).lo + 1 < targetBits
      · rw [ite_eq_left hImp] at hblk; simp at hblk
      rw [ite_eq_right hImp] at hblk
      have htotQ : targetBits ≤ (RedCostModel.log2Add lhsI
          (point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)) prec).lo := of_decide_eq_true hblk
      have hptL : (point lhsI.lo).Contains (lhsI.lo : ℝ) := point_contains lhsI.lo
      have hptB : (point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)).Contains
          ((Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec : ℚ) : ℝ) :=
        point_contains (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)
      have haddC := log2Add_contains hptL hptB prec
      have heqLo := log2Add_lo_eq_point_lo lhsI (point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)) prec
      have htotR : (targetBits : ℝ) ≤
          log2AddReal (lhsI.lo : ℝ) ((Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec : ℚ) : ℝ) := by
        have h1R : (targetBits : ℝ) ≤ ((RedCostModel.log2Add lhsI (point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)) prec).lo : ℝ) := by
          exact_mod_cast htotQ
        rw [heqLo] at h1R
        exact le_trans h1R haddC.1
      unfold dualHybridLog2CostReal
      exact le_trans htotR (log2AddReal_mono hlhsLe hbkzLe)
  have hKBSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ),
      kLo ≤ kLat → kLat ≤ kHi → (splitMin : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (perCoordSplitBits : ℝ) →
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      checkKB kLo kHi splitMin bLo bHi logD d4fHi = true →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro kLo kHi splitMin bLo bHi logD d4fHi hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hblk
    dsimp only [checkKB] at hblk
    by_cases hfull : checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 p.m = true
    · exact hKBAtSound kLo kHi splitMin bLo bHi logD d4fHi 1 p.m hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hm1 hmMax hfull
    · rw [ite_eq_right hfull] at hblk
      set mRef := p.m.getD (max 2 kLo)
      set m1 := max 1 (mRef / 2)
      set m2 := max (m1 + 1) ((3 * mRef) / 4)
      have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hblk
      have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h12
      by_cases hm_le1 : mUsed ≤ m1
      · exact hKBAtSound kLo kHi splitMin bLo bHi logD d4fHi 1 (some m1) hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hm1
          (fun M hM => by injection hM with hEq; omega) h1
      · by_cases hm_le2 : mUsed ≤ m2
        · exact hKBAtSound kLo kHi splitMin bLo bHi logD d4fHi (m1 + 1) (some m2) hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe (by omega)
            (fun M hM => by injection hM with hEq; omega) h2
        · exact hKBAtSound kLo kHi splitMin bLo bHi logD d4fHi (m2 + 1) p.m hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe (by omega) hmMax h3
  have hKBisectSound : ∀ (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      ∀ (fuel kLo kHi : ℕ),
        Dual.certifyDualHybridLowerBoundUnbounded.checkKBisect targetBits perCoordSplitBits p checkKB
          bLo bHi logD d4fHi kLo kHi fuel = true →
        kLo ≤ kLat → kLat ≤ kHi →
        (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
          (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi logD d4fHi hbVal hbLoLe hbHiGe hlogDC hd4fLe fuel
    have hbLo40 : 40 ≤ bLo := by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega
    induction fuel with
    | zero =>
      intro kLo kHi hck h1 h2
      rw [Dual.certifyDualHybridLowerBoundUnbounded.checkKBisect] at hck
      set splitMin : ℚ := ((p.n - kHi : ℕ) : ℚ) * perCoordSplitBits
      have hsplitLe : (splitMin : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by
        have hsub : ((p.n - kHi : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by
          exact_mod_cast (show p.n - kHi ≤ p.n - kLat by omega)
        have hspPosR : (0 : ℝ) < (perCoordSplitBits : ℝ) := by exact_mod_cast hsplitPos
        simpa [splitMin] using mul_le_mul_of_nonneg_right hsub hspPosR.le
      by_cases hspBig : targetBits ≤ splitMin
      · have hR : (targetBits : ℝ) ≤ (splitMin : ℝ) := by exact_mod_cast hspBig
        have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
        unfold dualHybridLog2CostReal
        exact le_trans (by linarith) (hleLeft _ _)
      · rw [ite_eq_right hspBig] at hck
        exact hKBSound kLo kHi splitMin bLo bHi logD d4fHi h1 h2 hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hck
    | succ f ih =>
      intro kLo kHi hck h1 h2
      rw [Dual.certifyDualHybridLowerBoundUnbounded.checkKBisect] at hck
      set splitMin : ℚ := ((p.n - kHi : ℕ) : ℚ) * perCoordSplitBits
      have hsplitLe : (splitMin : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by
        have hsub : ((p.n - kHi : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by
          exact_mod_cast (show p.n - kHi ≤ p.n - kLat by omega)
        have hspPosR : (0 : ℝ) < (perCoordSplitBits : ℝ) := by exact_mod_cast hsplitPos
        simpa [splitMin] using mul_le_mul_of_nonneg_right hsub hspPosR.le
      by_cases hspBig : targetBits ≤ splitMin
      · have hR : (targetBits : ℝ) ≤ (splitMin : ℝ) := by exact_mod_cast hspBig
        have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
        unfold dualHybridLog2CostReal
        exact le_trans (by linarith) (hleLeft _ _)
      · rw [ite_eq_right hspBig] at hck
        by_cases hkb : checkKB kLo kHi splitMin bLo bHi logD d4fHi = true
        · exact hKBSound kLo kHi splitMin bLo bHi logD d4fHi h1 h2 hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hkb
        · rw [ite_eq_right hkb] at hck
          by_cases hkEq : kLo ≥ kHi
          · rw [ite_eq_left hkEq] at hck; simp at hck
          · rw [ite_eq_right hkEq] at hck
            have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hck
            set midK := (kLo + kHi) / 2
            by_cases hleK : kLat ≤ midK
            · exact ih kLo midK hL h1 hleK
            · exact ih (midK + 1) kHi hR (by omega) h2
  have hKLoopSound : ∀ (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      ∀ (rem kLo : ℕ),
        Dual.certifyDualHybridLowerBoundUnbounded.loopK targetBits perCoordSplitBits p kSt checkKB
          bLo bHi logD d4fHi kLo rem = true →
        kLo ≤ kLat → kLat < min (p.n + 1) (kLo + rem * kSt) →
        (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
          (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi logD d4fHi hbVal hbLoLe hbHiGe hlogDC hd4fLe rem
    induction rem with
    | zero => intro kLo _ h1 h2; omega
    | succ m ih =>
      intro kLo hck h1 h2
      rw [Dual.certifyDualHybridLowerBoundUnbounded.loopK] at hck
      by_cases hgt : kLo > p.n
      · omega
      rw [ite_eq_right hgt] at hck
      set kHi := min p.n (kLo + kSt - 1)
      by_cases hokK : Dual.certifyDualHybridLowerBoundUnbounded.checkKBisect targetBits perCoordSplitBits p checkKB
          bLo bHi logD d4fHi kLo kHi 4 = true
      · rw [ite_eq_left hokK] at hck
        by_cases hin : kLat ≤ kHi
        · exact hKBisectSound bLo bHi logD d4fHi hbVal hbLoLe hbHiGe hlogDC hd4fLe 4 kLo kHi hokK h1 hin
        · have hnext : kLat < min (p.n + 1) (kHi + 1 + m * kSt) := by
            have : kHi = kLo + kSt - 1 := by omega
            have hmul : (m + 1) * kSt = kSt + m * kSt := by ring
            omega
          exact ih (kHi + 1) hck (by omega) hnext
      · rw [ite_eq_right hokK] at hck; simp at hck
  set numKBlocks := (p.n + 1 - kStart + kSt - 1) / kSt
  have hcovK : kLat < min (p.n + 1) (kStart + numKBlocks * kSt) := by
    have hstPos : 0 < kSt := by omega
    have hdiv : kSt * numKBlocks + (p.n + 1 - kStart + kSt - 1) % kSt = p.n + 1 - kStart + kSt - 1 :=
      Nat.div_add_mod (p.n + 1 - kStart + kSt - 1) kSt
    have hmod := Nat.mod_lt (p.n + 1 - kStart + kSt - 1) hstPos
    have hcomm : numKBlocks * kSt = kSt * numKBlocks := Nat.mul_comm _ _
    omega
  set checkBBlock : ℕ → ℕ → Bool := fun bLo bHi =>
    let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
    if targetBits ≤ Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec then true
    else
      let logD := if bLo == 40 && bHi == 40 then logDeltaInterval 40 prec else logDeltaBlockInterval bLo bHi prec
      if checkKB kStart p.n 0 bLo bHi logD d4fHi then true
      else if !checkKB p.n p.n 0 bLo bHi logD d4fHi then false
      else Dual.certifyDualHybridLowerBoundUnbounded.loopK targetBits perCoordSplitBits p kSt checkKB
        bLo bHi logD d4fHi kStart numKBlocks
  have hBBlockSound : ∀ (bLo bHi : ℕ), ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi → checkBBlock bLo bHi = true →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi hbVal hbLoLe hbHiGe hck
    dsimp only [checkBBlock] at hck
    have hbLo40 : 40 ≤ bLo := by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega
    set d4fHi : ℚ := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
    have hd4fLe : d4fReal beta ≤ (d4fHi : ℝ) := d4fBlockUpper_ge_d4fReal hbLo40 hbLoLe hbHiGe
    by_cases hsc1 : targetBits ≤ Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec
    · have hR : (targetBits : ℝ) ≤ ((Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec : ℚ) : ℝ) := by
        exact_mod_cast hsc1
      have hbkzLe : ((Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec : ℚ) : ℝ) ≤
          log2CostReal model beta (mUsed + kLat) :=
        dualCostBlockLower_sound model hbLo40 hbLoLe hbHiGe (by omega : kStart + 1 ≤ mUsed + kLat) hd4fLe
      unfold dualHybridLog2CostReal
      exact le_trans (le_trans hR hbkzLe) (hleRight _ _)
    · rw [ite_eq_right hsc1] at hck
      set logD : Interval := if bLo == 40 && bHi == 40 then logDeltaInterval 40 prec else logDeltaBlockInterval bLo bHi prec
      have hlogDC : logD.Contains (logDeltaReal beta) := by
        dsimp only [logD]
        split_ifs with h40b
        · simp only [Bool.and_eq_true, beq_iff_eq] at h40b
          rcases h40b with ⟨rfl, rfl⟩
          have : beta = 40 := by omega
          subst this; exact logDeltaInterval_contains 40 prec hprec
        · exact logDeltaBlockInterval_contains hbVal hbLoLe hbHiGe hprec
      by_cases hsc2 : checkKB kStart p.n 0 bLo bHi logD d4fHi = true
      · have hsp0 : ((0 : ℚ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (perCoordSplitBits : ℝ) := by
          have hspPosR : (0 : ℝ) < (perCoordSplitBits : ℝ) := by exact_mod_cast hsplitPos
          simp; positivity
        exact hKBSound kStart p.n 0 bLo bHi logD d4fHi hkGe hkLat hsp0 hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hsc2
      · rw [ite_eq_right hsc2] at hck
        by_cases hfailPn : (!checkKB p.n p.n 0 bLo bHi logD d4fHi) = true
        · rw [ite_eq_left hfailPn] at hck; simp at hck
        rw [ite_eq_right hfailPn] at hck
        exact hKLoopSound bLo bHi logD d4fHi hbVal hbLoLe hbHiGe hlogDC hd4fLe numKBlocks kStart hck hkGe hcovK
  change (if (!checkBBlock 40 40) = true then false
    else if bCut ≤ 41 then true
    else Dual.certifyDualHybridLowerBoundUnbounded.loopB bCut bStep checkBBlock 41
      ((bCut - 41 + bStep - 1) / bStep)) = true at hcert
  have hok40 : checkBBlock 40 40 = true := by
    by_contra h
    have hf : (!checkBBlock 40 40) = true := by simp [Bool.eq_false_iff.mpr h]
    rw [ite_eq_left hf] at hcert; simp at hcert
  by_cases h40eq : beta = 40
  · subst h40eq
    exact hBBlockSound 40 40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl hok40
  · have h41 : 41 ≤ beta := by omega
    have hnot40 : ¬ (!checkBBlock 40 40) = true := by simp [hok40]
    rw [ite_eq_right hnot40, ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
    have hBetaBisectSound : ∀ (fuel bLo bHi : ℕ), 41 ≤ bLo →
        Dual.certifyDualHybridLowerBoundUnbounded.checkBetaBisect checkBBlock bLo bHi fuel = true →
        bLo ≤ beta → beta ≤ bHi →
        (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
          (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro fuel
      induction fuel with
      | zero =>
        intro bLo bHi hb41 hck h1 h2
        rw [Dual.certifyDualHybridLowerBoundUnbounded.checkBetaBisect] at hck
        exact hBBlockSound bLo bHi (Or.inr hb41) h1 h2 hck
      | succ f ih =>
        intro bLo bHi hb41 hck h1 h2
        rw [Dual.certifyDualHybridLowerBoundUnbounded.checkBetaBisect] at hck
        by_cases hok : checkBBlock bLo bHi = true
        · exact hBBlockSound bLo bHi (Or.inr hb41) h1 h2 hok
        · rw [ite_eq_right hok] at hck
          by_cases hge : bLo ≥ bHi
          · rw [ite_eq_left hge] at hck; simp at hck
          · rw [ite_eq_right hge] at hck
            have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hck
            set mid := (bLo + bHi) / 2
            by_cases hle : beta ≤ mid
            · exact ih bLo mid hb41 hL h1 hle
            · exact ih (mid + 1) bHi (by omega) hR (by omega) h2
    have hBLoop : ∀ (rem bLo : ℕ), 41 ≤ bLo →
        Dual.certifyDualHybridLowerBoundUnbounded.loopB bCut bStep checkBBlock bLo rem = true →
        bLo ≤ beta → beta < min bCut (bLo + rem * bStep) →
        (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
          (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro rem
      induction rem with
      | zero => intro bLo _ _ h1 h2; omega
      | succ m ih =>
        intro bLo hb41 hck h1 h2
        rw [Dual.certifyDualHybridLowerBoundUnbounded.loopB] at hck
        by_cases hge : bLo ≥ bCut
        · omega
        rw [ite_eq_right hge] at hck
        set bHi := min (bCut - 1) (bLo + bStep - 1)
        by_cases hokB : Dual.certifyDualHybridLowerBoundUnbounded.checkBetaBisect checkBBlock bLo bHi 4 = true
        · rw [ite_eq_left hokB] at hck
          by_cases hin : beta ≤ bHi
          · exact hBetaBisectSound 4 bLo bHi hb41 hokB h1 hin
          · have hnext : beta < min bCut (bHi + 1 + m * bStep) := by
              have : bHi = bLo + bStep - 1 := by omega
              have hmul : (m + 1) * bStep = bStep + m * bStep := by ring
              omega
            exact ih (bHi + 1) (by omega) hck (by omega) hnext
        · rw [ite_eq_right hokB] at hck; simp at hck
    have hcovB : beta < min bCut (41 + ((bCut - 41 + bStep - 1) / bStep) * bStep) := by
      have hstPos : 0 < bStep := by omega
      have hdiv := Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
      have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) hstPos
      have hcomm : ((bCut - 41 + bStep - 1) / bStep) * bStep = bStep * ((bCut - 41 + bStep - 1) / bStep) := Nat.mul_comm _ _
      omega
    exact hBLoop ((bCut - 41 + bStep - 1) / bStep) 41 le_rfl hcert h41 hcovB

/-- **GLOBALLY UNBOUNDED Dual Hybrid Security Certificate Soundness
(`∀ kLat ≤ n, ∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`)**: -/
theorem certifyDualHybridLowerBoundUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hlinPos : 0 < model.linearSlopeLower)
    {targetBits perCoordSplitBits targetProb : ℚ} {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hsplitPos : 0 < perCoordSplitBits)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBoundUnbounded rawParams model targetBits
      perCoordSplitBits targetProb kStep blockStep prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridLowerBoundUnbounded_allModels_sound hprec hsplitPos htLo htHi hguard hcert

/-! ### RLWE/MLWE Algebraic Dual & Isometric Rotation Theorems (`2022/1661`, `2026/279`, `2026/366`) -/

/-- **Wu–Xu Negacyclic Rotation Norm Invariance (`ePrint 2022/1661`, §3)**:
Multiplying a polynomial `v ∈ ℤ[X]/(X^d + 1)` (`d ≥ 1`) by `X` sends coefficient vector
`(v_0, …, v_{d-1})` to `(-v_{d-1}, v_0, …, v_{d-2})`, preserving squared Euclidean norm
`∑_{i < d} (rot v)_i² = ∑_{i < d} v_i²` identically! Hence every short dual vector
automatically generates `d` rotated dual vectors of identical length. -/
theorem wuxu22_rot_dual_norm_invariant {d : ℕ} (hd : 0 < d) (v : ℕ → ℝ) :
    ∑ i ∈ Finset.range d, (if i = 0 then -v (d - 1) else v (i - 1)) ^ 2 =
      ∑ i ∈ Finset.range d, (v i) ^ 2 := by
  cases d with
  | zero => omega
  | succ m =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [↓reduceIte, Nat.add_sub_cancel, neg_sq, Nat.succ_ne_zero]

/-- **Wu–Xu Algebraic Dual Short-Vector Pool Amplification (`ePrint 2022/1661`, §3)**:
Harvesting `d ≥ 1` negacyclic rotations per sieved dual vector multiplies the available
distinguishing vector count `W₀ > 0` by `d`, weakly reducing the required bias threshold
`(C / (d · W₀)) ≤ (C / W₀)` (strictly `<` for `d ≥ 2`, `C > 0`). -/
theorem wuxu22_rot_dual_vector_count_gain {W0 C : ℝ} {d : ℕ}
    (hW : 0 < W0) (hC : 0 ≤ C) (hd : 1 ≤ d) :
    C / ((d : ℝ) * W0) ≤ C / W0 := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hle : W0 ≤ (d : ℝ) * W0 := by nlinarith
  exact div_le_div_of_nonneg_left hC hW hle

/-- **Isometric Ring-Rotation Amortized Complexity Bound (`ePrint 2026/279` & `2026/366`)**:
For any hybrid attack with offline lattice preprocessing `T_bkz > 0`, per-target online cost
`T_guess ≥ 0`, per-target hit probability `0 < p ≤ 1`, and `R ≥ 1` isometric rotations sharing
the same public matrix `A`:
whenever `R · T_guess ≤ T_bkz` (balanced online work) and `(R : ℝ) * p ≤ 1 / 2`, the rotated
expected cost `(T_bkz + R · T_guess) / (1 - (1 - p)^R)` is provably at most
`4 · T_bkz / (R · p)` — establishing linear-in-`R` complexity reduction! -/
theorem isometric_rot_amortized_cost_le {T_bkz T_guess p : ℝ} {R : ℕ}
    (hbkz : 0 < T_bkz) (hp0 : 0 < p) (_hp1 : p ≤ 1)
    (hR : 1 ≤ R) (hbal : (R : ℝ) * T_guess ≤ T_bkz) (hsmall : (R : ℝ) * p ≤ 1 / 2) :
    (T_bkz + (R : ℝ) * T_guess) / (1 - (1 - p) ^ R) ≤ 4 * T_bkz / ((R : ℝ) * p) := by
  have hRpPos : 0 < (R : ℝ) * p := mul_pos (by exact_mod_cast (show 0 < R by omega)) hp0
  -- Elementary bound: `1 - (1 - p)^R ≥ (R * p) / 2` when `R * p ≤ 1 / 2` (by induction via `1 - x ≤ ...`)
  -- Actually prove `(1 - p)^R ≤ 1 - R * p + (R * p)^2` by induction on `R`!
  have hbern : ∀ n : ℕ, (n : ℝ) * p ≤ 1 → (1 - p) ^ n ≤ 1 - (n : ℝ) * p + ((n : ℝ) * p) ^ 2 := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ k ih =>
      intro hkp
      have hk1 : (k : ℝ) * p ≤ 1 := by
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [this] at hkp; nlinarith
      have hprev := ih hk1
      have h1mp : 0 ≤ 1 - p := by linarith
      calc (1 - p) ^ (k + 1) = (1 - p) ^ k * (1 - p) := pow_succ _ _
        _ ≤ (1 - (k : ℝ) * p + ((k : ℝ) * p) ^ 2) * (1 - p) := mul_le_mul_of_nonneg_right hprev h1mp
        _ ≤ 1 - ((k + 1 : ℕ) : ℝ) * p + (((k + 1 : ℕ) : ℝ) * p) ^ 2 := by
          have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have hkpNn : 0 ≤ (k : ℝ) * p := mul_nonneg (Nat.cast_nonneg k) (le_of_lt hp0)
          nlinarith [sq_nonneg ((k : ℝ) * p), sq_nonneg p]
  have h1mpR : (1 - p) ^ R ≤ 1 - (R : ℝ) * p + ((R : ℝ) * p) ^ 2 := hbern R (by linarith)
  have hprobLo : (R : ℝ) * p / 2 ≤ 1 - (1 - p) ^ R := by nlinarith
  have hprobPos : 0 < 1 - (1 - p) ^ R := lt_of_lt_of_le (by linarith) hprobLo
  have hnumLe : T_bkz + (R : ℝ) * T_guess ≤ 2 * T_bkz := by linarith
  calc (T_bkz + (R : ℝ) * T_guess) / (1 - (1 - p) ^ R)
      ≤ (2 * T_bkz) / (1 - (1 - p) ^ R) := div_le_div_of_nonneg_right hnumLe (le_of_lt hprobPos)
    _ ≤ (2 * T_bkz) / ((R : ℝ) * p / 2) := div_le_div_of_nonneg_left (by linarith) (by linarith) hprobLo
    _ = 4 * T_bkz / ((R : ℝ) * p) := by ring

/-- **"Cool + Cruel = Dual" Z-Shape Residual Identity (`ePrint 2025/1002`, Eq. 21)**:
For any sparse LWE instance `b = A_u s_u + A_r s_r + e` over `ZMod q` partitioned into
`nU` cruel coordinates (`s_u`) and `nR` cool coordinates (`s_r`), left-multiplying by the
dual reduction transform `U₁` yields the exact residual identity:
  `U₁ b - (U₁ A_u) s_u = (U₁ A_r) s_r + U₁ e`! -/
theorem cool_cruel_zshape_residual_identity {m nU nR mRed q : ℕ}
    (U1 : Matrix (Fin mRed) (Fin m) (ZMod q))
    (A_u : Matrix (Fin m) (Fin nU) (ZMod q))
    (A_r : Matrix (Fin m) (Fin nR) (ZMod q))
    (s_u : Fin nU → ZMod q) (s_r : Fin nR → ZMod q) (e : Fin m → ZMod q) :
    let b : Fin m → ZMod q := A_u *ᵥ s_u + A_r *ᵥ s_r + e
    U1 *ᵥ b - (U1 * A_u) *ᵥ s_u = (U1 * A_r) *ᵥ s_r + U1 *ᵥ e := by
  intro b
  simp only [b, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  abel

/-- **Espitau–Joux–Kharchenko Projected-Sublattice Dual-Enumeration Identity
(`ePrint 2020/515`, §4 Alg. 5)**:
Splitting an LWE instance `b = vecMul s₁ A₁ + vecMul s₂ A₂ + e` across `(n₁, n₂)` coordinates,
any dual vector `v` with `A₁ *ᵥ v = x₁` reduces `(A, b)` into an `n₂`-dimensional LWE sample
`(A₂ *ᵥ v, dotProduct b v)` whose exact residual after subtracting `s₂` is
`dotProduct s₁ x₁ + dotProduct e v`! -/
theorem ejk20_projected_dual_lwe_identity {n1 n2 m q : ℕ}
    (A1 : Matrix (Fin n1) (Fin m) (ZMod q))
    (A2 : Matrix (Fin n2) (Fin m) (ZMod q))
    (s1 : Fin n1 → ZMod q) (s2 : Fin n2 → ZMod q)
    (e v : Fin m → ZMod q) (x1 : Fin n1 → ZMod q)
    (hproj : A1 *ᵥ v = x1) :
    let b := vecMul s1 A1 + vecMul s2 A2 + e
    dotProduct b v - dotProduct s2 (A2 *ᵥ v) = dotProduct s1 x1 + dotProduct e v := by
  intro b
  dsimp only [b]
  rw [add_dotProduct, add_dotProduct, ← dotProduct_mulVec, ← dotProduct_mulVec, hproj]
  ring

/-- **Espitau–Joux–Kharchenko Sieving Pool Amortization (`ePrint 2020/515`, Cor. 4.4 Eq. 21)**:
When BKZ with sieving returns `S ≥ 1` short dual vectors per run instead of `1`, the required
BKZ call count drops from `R` to `⌈R / S⌉ ≤ R` (strictly `< R` whenever `R ≥ 2, S ≥ 2`), while
recursive enumeration memory `R · n₂` stays strictly below FFT table memory whenever `R · n₂ < B^{n₂}`! -/
theorem ejk20_sieving_pool_reduces_bkz_calls {R S : ℕ} (hS : 1 ≤ S) :
    (R + S - 1) / S ≤ R := by
  have hSpos : 0 < S := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hSpos]
  have : 1 * R ≤ S * R := Nat.mul_le_mul_right R hS
  omega

/-- **Bi–Lu–Luo–Wang–Zhang Pruned Hybrid Dual Repetition Boost (`ePrint 2021/152`, §5.1)**:
For any single-block tail capture probability `p_c ∈ (0, 1]` and `t ≥ 1` independent
coordinate blocks (`t = ⌊n / r⌋`), repeating the pruned hybrid dual attack across `t`
disjoint blocks boosts success probability to `1 - (1 - p_c)^t ∈ [p_c, 1]` while the
expected cost `(T_bkz + T_guess) / p_c ≥ T_bkz + T_guess`! -/
theorem bllwz21_pruned_guess_repetition_boost {pc cost : ℝ} {t : ℕ}
    (hpc0 : 0 < pc) (hpc1 : pc ≤ 1) (ht : 1 ≤ t) (hcost : 0 ≤ cost) :
    pc ≤ 1 - (1 - pc) ^ t ∧ 1 - (1 - pc) ^ t ≤ 1 ∧ cost ≤ cost / pc := by
  have h1m0 : 0 ≤ 1 - pc := by linarith
  have h1m1 : 1 - pc ≤ 1 := by linarith
  have hpowLe : (1 - pc) ^ t ≤ 1 - pc := by
    have h := pow_le_pow_of_le_one h1m0 h1m1 ht
    simpa using h
  have hpowNn : 0 ≤ (1 - pc) ^ t := pow_nonneg h1m0 t
  refine ⟨by linarith, by linarith, ?_⟩
  rw [le_div_iff₀ hpc0]
  nlinarith

/-- **Bi–Lu–Luo–Wang Hybrid Dual + Meet-LWE Reduction Identity (`ePrint 2022/1330`, Eq. 2)**:
Splitting `b = vecMul s₁ A₁ + vecMul s₂ A₂ + e` across `(r, n - r)` coordinates, any scaled
dual lattice vector `(w, v)` with `A₂ *ᵥ w = c • v` reduces `(A, b)` to an `r`-dimensional
LWE sample `(A₁ *ᵥ w, dotProduct b w)` satisfying:
  `dotProduct b w = dotProduct s₁ (A₁ *ᵥ w) + c * dotProduct s₂ v + dotProduct e w`! -/
theorem bllw22_dual_meet_lwe_reduction_identity {r nLat m q : ℕ}
    (A1 : Matrix (Fin r) (Fin m) (ZMod q))
    (A2 : Matrix (Fin nLat) (Fin m) (ZMod q))
    (s1 : Fin r → ZMod q) (s2 : Fin nLat → ZMod q)
    (e w : Fin m → ZMod q) (v : Fin nLat → ZMod q) (c : ZMod q)
    (hdual : A2 *ᵥ w = c • v) :
    let b := vecMul s1 A1 + vecMul s2 A2 + e
    dotProduct b w = dotProduct s1 (A1 *ᵥ w) + c * dotProduct s2 v + dotProduct e w := by
  intro b
  dsimp only [b]
  rw [add_dotProduct, add_dotProduct, ← dotProduct_mulVec, ← dotProduct_mulVec, hdual,
      dotProduct_smul, smul_eq_mul]

/-- **Bi–Lu–Luo–Wang Baby-Step/Giant-Step 1D Error Split Cover (`ePrint 2022/1330`, §5.2)**:
For any Gaussian error bound `B : ℕ`, setting `c = Nat.sqrt (2 * B + 1) + 1`, EVERY integer
error `e ∈ [-B, B]` decomposes as `e = e₁ + (c · i - B)` with `0 ≤ e₁ < c` and `0 ≤ i < c`,
reducing 1-coordinate error enumeration from `2 B + 1` to `c = O(√(2 B + 1))`! -/
theorem bllw22_baby_step_giant_step_error_cover (B : ℕ) (e : ℤ)
    (heLo : -(B : ℤ) ≤ e) (heHi : e ≤ (B : ℤ)) :
    let c : ℕ := Nat.sqrt (2 * B + 1) + 1
    ∃ (e1 i : ℕ), e1 < c ∧ i < c ∧ e = (e1 : ℤ) + ((c * i : ℕ) : ℤ) - (B : ℤ) := by
  intro c
  have hcPos : 0 < c := Nat.succ_pos _
  have hcSq : 2 * B + 1 < c * c := Nat.lt_succ_sqrt (2 * B + 1)
  set n : ℕ := (e + (B : ℤ)).toNat
  have hnEq : (n : ℤ) = e + (B : ℤ) := Int.toNat_of_nonneg (by omega)
  have hnLe : n < 2 * B + 1 := by omega
  have hnLt : n < c * c := lt_trans hnLe hcSq
  refine ⟨n % c, n / c, Nat.mod_lt n hcPos, ?_, ?_⟩
  · exact (Nat.div_lt_iff_lt_mul hcPos).mpr hnLt
  · have hdiv := Nat.div_add_mod n c
    have hZ : ((c * (n / c) + n % c : ℕ) : ℤ) = (n : ℤ) := by exact_mod_cast hdiv
    push_cast at hZ ⊢
    linarith

/-! ### Exact Multinomial Key Enumeration (`Budroni–Mårtensson`, `ePrint 2023/139`),
Massey Guessing-Entropy Bound (`1994`), Quantum Augmented Dual (`Albrecht–Shen`, `ePrint 2022/656`),
& Sieve-Pool-Amortized Unbounded Dual Certificates -/

/-- **Budroni–Mårtensson Quantum Enumeration Super-Quadratic Bound (`ePrint 2023/139`, Eq. 10)**:
For ANY finite discrete probability distribution `(p_i)_{i ∈ s}` (`p_i ≥ 0`, `∑ p_i = 1`) and
non-negative rank weights `w_i ≥ 0`, the quantum expected guessing rank `G^{qc} = ∑ p_i √(w_i)`
satisfies `G^{qc} ≤ √(∑ p_i w_i) = √G` via Cauchy–Schwarz! -/
theorem bm23_quantum_enum_le_sqrt_classical {ι : Type*} (s : Finset ι) (p w : ι → ℝ)
    (hp0 : ∀ i ∈ s, 0 ≤ p i) (hpSum : ∑ i ∈ s, p i = 1) (hw0 : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, p i * Real.sqrt (w i)) ≤ Real.sqrt (∑ i ∈ s, p i * w i) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s
    (fun i => Real.sqrt (p i)) (fun i => Real.sqrt (p i * w i))
  have hlhs : ∑ i ∈ s, Real.sqrt (p i) * Real.sqrt (p i * w i) =
      ∑ i ∈ s, p i * Real.sqrt (w i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Real.sqrt_mul (hp0 i hi), ← mul_assoc, Real.mul_self_sqrt (hp0 i hi)]
  have hrhs1 : ∑ i ∈ s, (Real.sqrt (p i)) ^ 2 = 1 := by
    rw [← hpSum]
    exact Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hp0 i hi)
  have hrhs2 : ∑ i ∈ s, (Real.sqrt (p i * w i)) ^ 2 = ∑ i ∈ s, p i * w i :=
    Finset.sum_congr rfl fun i hi => Real.sq_sqrt (mul_nonneg (hp0 i hi) (hw0 i hi))
  rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
  have hsumNn : 0 ≤ ∑ i ∈ s, p i * w i :=
    Finset.sum_nonneg fun i hi => mul_nonneg (hp0 i hi) (hw0 i hi)
  exact (Real.le_sqrt_of_sq_le hcs)

/-- **Budroni–Mårtensson Optimality of Probability-Descending Enumeration (`ePrint 2023/139`, §III)**:
For ANY non-increasing probability vector `p : Fin N → ℝ` (`∑ p_i = 1`), enumerating in
descending probability order gives expected rank `G(p) = ∑_{i=0}^{N-1} (i + 1) · p_i ≤ (N + 1) / 2`
(always at most uniform random search, and strictly smaller whenever `p` is non-uniform)! -/
theorem bm23_descending_enum_le_uniform {N : ℕ} (p : Fin N → ℝ)
    (hpAnti : ∀ i j : Fin N, i.val ≤ j.val → p j ≤ p i)
    (hpSum : ∑ i : Fin N, p i = 1) :
    ∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * p i ≤ ((N + 1 : ℕ) : ℝ) / 2 := by
  have hrev1 : ∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * p i =
      ∑ i : Fin N, (((Fin.rev i).val + 1 : ℕ) : ℝ) * p (Fin.rev i) :=
    (Equiv.sum_comp Fin.revPerm (fun i : Fin N => ((i.val + 1 : ℕ) : ℝ) * p i)).symm
  have hrev2 : ∑ i : Fin N, p (Fin.rev i) = 1 := by
    rw [← hpSum]; exact Equiv.sum_comp Fin.revPerm p
  have hpair : ∀ i : Fin N,
      ((i.val + 1 : ℕ) : ℝ) * p i + (((Fin.rev i).val + 1 : ℕ) : ℝ) * p (Fin.rev i) ≤
        (((N + 1 : ℕ) : ℝ) / 2) * (p i + p (Fin.rev i)) := by
    intro i
    have hrevVal : (Fin.rev i).val = N - (i.val + 1) := Fin.val_rev i
    have hsumIdx : ((i.val + 1 : ℕ) : ℝ) + (((Fin.rev i).val + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) := by
      have : i.val + 1 + ((Fin.rev i).val + 1) = N + 1 := by omega
      exact_mod_cast this
    have hdiff : ((i.val + 1 : ℕ) : ℝ) * p i + (((Fin.rev i).val + 1 : ℕ) : ℝ) * p (Fin.rev i) -
        (((N + 1 : ℕ) : ℝ) / 2) * (p i + p (Fin.rev i)) =
        ((((i.val + 1 : ℕ) : ℝ) - (((Fin.rev i).val + 1 : ℕ) : ℝ)) / 2) * (p i - p (Fin.rev i)) := by
      rw [← hsumIdx]; ring
    have hprodLe : ((((i.val + 1 : ℕ) : ℝ) - (((Fin.rev i).val + 1 : ℕ) : ℝ)) / 2) *
        (p i - p (Fin.rev i)) ≤ 0 := by
      by_cases hle : i.val ≤ (Fin.rev i).val
      · have h1 : ((i.val + 1 : ℕ) : ℝ) ≤ (((Fin.rev i).val + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show i.val + 1 ≤ (Fin.rev i).val + 1 by omega)
        have h2 : p (Fin.rev i) ≤ p i := hpAnti i (Fin.rev i) hle
        nlinarith
      · have h1 : (((Fin.rev i).val + 1 : ℕ) : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show (Fin.rev i).val + 1 ≤ i.val + 1 by omega)
        have h2 : p i ≤ p (Fin.rev i) := hpAnti (Fin.rev i) i (by omega)
        nlinarith
    linarith
  have hsumLe := Finset.sum_le_sum (s := Finset.univ) fun i _ => hpair i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, hpSum, hrev2] at hsumLe
  rw [← hrev1] at hsumLe
  linarith

/-- **Massey's Guessing-Entropy Lower Bound (Sharpened `1 / ln 2 < 3/2` Constant, `1994` / `2023/139` §III)**:
For ANY discrete probability distribution `p : Fin N → ℝ` (`p_i ≥ 0`, `∑ p_i = 1`) with expected
guessing rank `μ = ∑_{i=0}^{N-1} (i + 1) · p_i ≥ 1`, its Shannon entropy satisfies:
  `H_nat(p) = -∑ p_i ln(p_i) ≤ ln(μ) + 1`,
and in bits (`H_bits(p) = H_nat(p) / ln 2`):
  `H_bits(p) - 3/2 ≤ log₂(μ)` (sharper than Massey's classic `-2`!) -/
theorem massey_guessing_entropy_lower_bound {N : ℕ} (p : Fin N → ℝ)
    (hp0 : ∀ i : Fin N, 0 ≤ p i) (hpSum : ∑ i : Fin N, p i = 1) :
    let mu : ℝ := ∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * p i
    let hNat : ℝ := ∑ i : Fin N, -(p i * Real.log (p i))
    1 ≤ mu ∧ hNat ≤ Real.log mu + 1 ∧ hNat / Real.log 2 - 3 / 2 ≤ Real.log mu / Real.log 2 := by
  intro mu hNat
  have hmuGe1 : 1 ≤ mu := by
    have h1 : ∑ i : Fin N, p i ≤ ∑ i : Fin N, ((i.val + 1 : ℕ) : ℝ) * p i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos i.val
      nlinarith [hp0 i]
    linarith
  have hnatBound : hNat ≤ Real.log mu + 1 := by
    by_cases hmuEq : mu = 1
    · -- Every `p_i = 0` for `i ≥ 1`, so `p_i ∈ {0, 1}` and `p_i * log(p_i) = 0` for all `i`!
      have hzero : ∀ i : Fin N, 0 < i.val → p i = 0 := by
        intro i hi
        by_contra hne
        have hpos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hne)
        have hgt : ∑ j : Fin N, p j < ∑ j : Fin N, ((j.val + 1 : ℕ) : ℝ) * p j := by
          refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
          · have hj1 : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
            nlinarith [hp0 j]
          · have hi2 : (2 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ i.val + 1 by omega)
            nlinarith
        linarith
      have hH0 : hNat = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi0 : i.val = 0
        · have hpi1 : p i = 1 := by
            have hrest : ∑ j ∈ Finset.univ.erase i, p j = 0 := by
              refine Finset.sum_eq_zero fun j hj => hzero j ?_
              have hne : j ≠ i := (Finset.mem_erase.mp hj).1
              have : j.val ≠ i.val := fun h => hne (Fin.ext h)
              omega
            have hsplit := Finset.add_sum_erase Finset.univ p (Finset.mem_univ i)
            linarith
          simp [hpi1]
        · simp [hzero i (by omega)]
      rw [hH0, hmuEq, Real.log_one]; norm_num
    · have hmuGt1 : 1 < mu := lt_of_le_of_ne hmuGe1 (Ne.symm hmuEq)
      have hmuPos : 0 < mu := by linarith
      set r : ℝ := 1 - 1 / mu
      have hrPos : 0 < r := by
        have : 1 / mu < 1 := (div_lt_one hmuPos).mpr hmuGt1
        linarith
      have hrLt1 : r < 1 := by
        have : 0 < 1 / mu := div_pos one_pos hmuPos
        linarith
      let q : Fin N → ℝ := fun i => (1 / mu) * r ^ i.val
      have hqPos : ∀ i : Fin N, 0 < q i := fun i => mul_pos (div_pos one_pos hmuPos) (pow_pos hrPos i.val)
      -- Geometric partial sum `∑_{i < N} q_i = 1 - r^N ≤ 1`
      have hqSumLe : ∑ i : Fin N, q i ≤ 1 := by
        have hgeom : ∑ i ∈ Finset.range N, r ^ i = (1 - r ^ N) / (1 - r) := by
          rw [geom_sum_eq hrLt1.ne]; ring
        have hsumEq : ∑ i : Fin N, q i = (1 / mu) * ∑ i ∈ Finset.range N, r ^ i := by
          rw [Finset.mul_sum]; simpa [q] using (Fin.sum_univ_eq_sum_range (fun k => (1 / mu) * r ^ k) N)
        rw [hsumEq, hgeom]
        have h1r : 1 - r = 1 / mu := by simp [r]
        rw [h1r, mul_div_cancel₀ _ (div_pos one_pos hmuPos).ne']
        have : 0 ≤ r ^ N := pow_nonneg hrPos.le N
        linarith
      -- Gibbs' inequality: `-(p_i log p_i) ≤ -(p_i log q_i) + (q_i - p_i)`
      have hgibbs : ∀ i : Fin N, -(p i * Real.log (p i)) ≤ -(p i * Real.log (q i)) + (q i - p i) := by
        intro i
        by_cases hpz : p i = 0
        · simp [hpz]; exact (hqPos i).le
        · have hpiPos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpz)
          have hlog := Real.log_le_sub_one_of_pos (div_pos (hqPos i) hpiPos)
          rw [Real.log_div (hqPos i).ne' hpiPos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hpiPos.le
          have hcancel : p i * (q i / p i - 1) = q i - p i := by field_simp [hpiPos.ne']
          linarith
      have hsumGibbs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hgibbs i
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpSum] at hsumGibbs
      -- Evaluate `∑ -(p_i * log q_i) = log mu + (mu - 1) * (-log r)`
      have hcross : ∑ i : Fin N, -(p i * Real.log (q i)) =
          Real.log mu + (mu - 1) * Real.log (1 + 1 / (mu - 1)) := by
        have hterm : ∀ i : Fin N, -(p i * Real.log (q i)) =
            p i * Real.log mu + ((i.val : ℝ) * p i) * (-Real.log r) := by
          intro i
          dsimp only [q]
          rw [Real.log_mul (div_pos one_pos hmuPos).ne' (pow_pos hrPos i.val).ne',
              Real.log_div one_ne_zero hmuPos.ne', Real.log_one, Real.log_pow]
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hpSum, one_mul]
        have hidxSum : ∑ i : Fin N, (i.val : ℝ) * p i = mu - 1 := by
          have h1 : mu = ∑ i : Fin N, ((i.val : ℝ) * p i + p i) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            push_cast; ring
          rw [Finset.sum_add_distrib, hpSum] at h1
          linarith
        rw [hidxSum]
        have hinvR : r⁻¹ = 1 + 1 / (mu - 1) := by
          have hmu1 : mu - 1 ≠ 0 := by linarith
          dsimp only [r]; field_simp [hmuPos.ne', hmu1]; ring
        rw [← Real.log_inv, hinvR]
      -- Bound `(mu - 1) * log(1 + 1/(mu - 1)) ≤ 1` via `log(1 + t) ≤ t`!
      have hmu1Pos : 0 < mu - 1 := by linarith
      have hlog1t : Real.log (1 + 1 / (mu - 1)) ≤ 1 / (mu - 1) := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (mu - 1) by positivity)
        linarith
      have hmul1 : (mu - 1) * Real.log (1 + 1 / (mu - 1)) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog1t hmu1Pos.le
        rwa [mul_one_div_cancel hmu1Pos.ne'] at this
      linarith
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2Gt : (2 / 3 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hinvLn2 : 1 / Real.log 2 ≤ 3 / 2 := by
    rw [div_le_iff₀ hln2Pos]; linarith
  have hdiv : hNat / Real.log 2 ≤ (Real.log mu + 1) / Real.log 2 :=
    div_le_div_of_nonneg_right hnatBound hln2Pos.le
  rw [add_div] at hdiv
  exact ⟨hmuGe1, hnatBound, by linarith⟩

/-- **Albrecht–Shen Quantum Augmented Dual Speedup Bound (`ePrint 2022/656`, Thm. 7 Eq. 4)**:
Under QRACM, combining Quantum Amplitude Estimation (`√D`), Grover over FFT (`√P`), and
quantum key enumeration (`G^{qc} ≤ √G`) yields total distinguishing cost
`√D · √P · G^{qc} ≤ √(D · P · G) ≤ D · P · G` (strictly beating classical distinguishing
whenever `D · P · G > 1`)! -/
theorem as22_qaug_dual_beats_classical_dist {D P G Gqc : ℝ}
    (hD : 1 ≤ D) (hP : 1 ≤ P) (hG : 1 ≤ G) (hGqc : Gqc ≤ Real.sqrt G) :
    Real.sqrt D * Real.sqrt P * Gqc ≤ Real.sqrt (D * P * G) ∧
      Real.sqrt (D * P * G) ≤ D * P * G ∧
      (1 < D * P * G → Real.sqrt D * Real.sqrt P * Gqc < D * P * G) := by
  have hDP0 : 0 ≤ D * P := by nlinarith
  have hDPG1 : 1 ≤ D * P * G := by nlinarith
  have h1 : Real.sqrt D * Real.sqrt P * Gqc ≤ Real.sqrt (D * P * G) := by
    calc Real.sqrt D * Real.sqrt P * Gqc
        ≤ Real.sqrt D * Real.sqrt P * Real.sqrt G :=
          mul_le_mul_of_nonneg_left hGqc (mul_nonneg (Real.sqrt_nonneg D) (Real.sqrt_nonneg P))
      _ = Real.sqrt (D * P) * Real.sqrt G := by rw [Real.sqrt_mul (by linarith)]
      _ = Real.sqrt (D * P * G) := (Real.sqrt_mul hDP0 G).symm
  have h2 : Real.sqrt (D * P * G) ≤ D * P * G := by
    have hsq : D * P * G ≤ (D * P * G) ^ 2 := by nlinarith
    calc Real.sqrt (D * P * G) ≤ Real.sqrt ((D * P * G) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = D * P * G := Real.sqrt_sq (by linarith)
  refine ⟨h1, h2, fun hgt => lt_of_le_of_lt h1 ?_⟩
  have hsqLt : D * P * G < (D * P * G) ^ 2 := by nlinarith
  calc Real.sqrt (D * P * G) < Real.sqrt ((D * P * G) ^ 2) := Real.sqrt_lt_sqrt (by linarith) hsqLt
    _ = D * P * G := Real.sqrt_sq (by linarith)

/-- Exact real **sieve-pool-amortized** Classic Dual lower bound (`∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`):
if a `β`-sieve returns at most `2^{poolExp · β}` short vectors per run, generating `M_req` dual
vectors requires `max(0, log₂ M_req - poolExp · β)` extra reduction calls. -/
def dualLog2CostAmortizedReal (model : RedCostModel) (n mUsed beta : ℕ)
    (poolExp targetProb rho sigmaS c : ℝ) : ℝ :=
  let mReq := dualLog2SamplesReal targetProb (Real.exp (dualLogSigmaReal n mUsed rho sigmaS c beta))
  log2AddReal mReq (log2CostReal model beta (mUsed + n) + max 0 (mReq - poolExp * (beta : ℝ)))

/-- Exact real **sieve-pool-amortized & Massey-entropy** Dual Hybrid lower bound
(`∀ kLat ≤ n, ∀ β ≥ 40, ∀ mUsed ∈ [1, p.m]`): combines `max(k_split · hMin, k_split · hShannon - masseyPenalty)`
with sieve-pool amortization `max(0, log₂ M_req - poolExp · β)`. -/
def dualHybridLog2CostAmortizedReal (model : RedCostModel) (n kLat mUsed beta : ℕ)
    (hMin hShannon masseyPenalty poolExp targetProb rho sigmaS c : ℝ) : ℝ :=
  let mReq := dualLog2SamplesReal targetProb (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
  let splitB := max (((n - kLat : ℕ) : ℝ) * hMin) (((n - kLat : ℕ) : ℝ) * hShannon - masseyPenalty)
  log2AddReal (mReq + splitB)
    (log2CostReal model beta (mUsed + kLat) + max 0 (mReq - poolExp * (beta : ℝ)))

/-- **Exact 2-Sieve Radius Rational Lower Bound (`√(4/3) > 1.1547`)**:
Used by globally unbounded `MATZOV`/`GJ21`/`Kyber`/`G6K`/`BDGL16` dual certificates to
incorporate the provable 2-sieve short-vector radius factor `ρ ≥ √(4/3)` cleanly over `ℝ`! -/
theorem sqrt_four_thirds_ge_11547 :
    ((11547 / 10000 : ℚ) : ℝ) ≤ Real.sqrt (4 / 3) := by
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

/-- Adding `logRhoMin = if rhoMin ≤ 1 then 0 else logRat rhoMin prec` to `dualLogSigmaMinBounded`
soundly lower-bounds `dualLogSigmaReal` for EVERY `rho ≥ (rhoMin : ℝ)` (`1 ≤ rhoMin`)! -/
theorem dualLogSigmaMinBounded_rho_le {kLo kLat kHi mUsed prec : ℕ} {mMaxOpt : Option ℕ}
    {rhoMin : ℚ} {rho sigmaS c : ℝ} {beta : ℕ} {logSigS logC logD : Interval}
    (hkLo : kLo ≤ kLat) (hkHi : kLat ≤ kHi) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, mMaxOpt = some M → mUsed ≤ M)
    (hrhoMin : 1 ≤ rhoMin) (hrho : (rhoMin : ℝ) ≤ rho)
    (hlogCPos : 0 < Real.log c)
    (hSigS : logSigS.Contains (Real.log sigmaS))
    (hC : logC.Contains (Real.log c))
    (hD : logD.Contains (logDeltaReal beta)) :
    let logRhoMin := if rhoMin ≤ 1 then point 0 else logRat rhoMin prec
    ((add logRhoMin (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigS logC logD prec)).lo : ℝ) ≤
      dualLogSigmaReal kLat mUsed rho sigmaS c beta := by
  intro logRhoMin
  have hrhoMinPos : (0 : ℚ) < rhoMin := by linarith
  have hrhoMinPosR : (0 : ℝ) < (rhoMin : ℝ) := by exact_mod_cast hrhoMinPos
  have hlogRhoLe : (logRhoMin.lo : ℝ) ≤ Real.log rho := by
    dsimp only [logRhoMin]
    split_ifs with h1
    · have hrho1 : (1 : ℝ) ≤ rho := le_trans (by exact_mod_cast hrhoMin) hrho
      simpa [point] using Real.log_nonneg hrho1
    · have hc := logRat_contains rhoMin hrhoMinPos prec
      exact le_trans hc.1 (Real.log_le_log hrhoMinPosR hrho)
  have hbase := dualLogSigmaMinBounded_block_le (prec := prec) (rho := 1) hkLo hkHi hm1 hmMax le_rfl hlogCPos hSigS hC hD
  have hsplit : dualLogSigmaReal kLat mUsed rho sigmaS c beta =
      Real.log rho + dualLogSigmaReal kLat mUsed 1 sigmaS c beta := by
    unfold dualLogSigmaReal
    simp [Real.log_one]; ring
  rw [hsplit]
  simp only [Interval.add, Rat.cast_add]
  linarith

/-- **Globally Unbounded Soundness of `certifyDualLowerBoundAmortizedUnbounded` Across ALL 31 `RedCostModel`s**: -/
theorem certifyDualLowerBoundAmortizedUnbounded_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits poolExp targetProb rhoMin : ℚ}
    {blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBoundAmortizedUnbounded rawParams model targetBits poolExp targetProb blockStep prec rhoMin = true)
    {beta mUsed : ℕ} (h40 : 40 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
      (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  have hleLeft : ∀ a b : ℝ, a ≤ log2AddReal a b := by
    intro a b; unfold log2AddReal
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hln2]
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a)
      (show (2 : ℝ) ^ a ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b])
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hleRight : ∀ a b : ℝ, b ≤ log2AddReal a b := by
    intro a b; have : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
    rw [this]; exact hleLeft b a
  have hpoolR : (0 : ℝ) ≤ (poolExp : ℝ) := by exact_mod_cast hpoolNn
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  set bCut := model.unboundedBetaCutoff targetBits
  by_cases htail : bCut ≤ beta
  · unfold dualLog2CostAmortizedReal
    exact le_trans (log2CostReal_ge_of_ge_unboundedBetaCutoff model htail (mUsed + p.n))
      (le_trans (le_add_of_nonneg_right (le_max_left _ _)) (hleRight _ _))
  have hltCut : beta < bCut := Nat.lt_of_not_ge htail
  unfold Dual.certifyDualLowerBoundAmortizedUnbounded at hcert
  have hcond0 : ¬ (poolExp < 0 || rhoMin < 1) = true := by
    simp [not_lt.mpr hpoolNn, not_lt.mpr hrhoMin]
  rw [ite_eq_right hcond0] at hcert
  dsimp only at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  rw [ite_eq_right hcond1] at hcert
  rw [ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  set step := max 1 blockStep
  set log2CLo : ℚ := model.log2ProgressiveCLower prec
  set logRhoMinI : Interval := if rhoMin ≤ 1 then point 0 else logRat rhoMin prec
  set checkRangeAt : ℕ → ℕ → Interval → ℚ → ℕ → Option ℕ → Bool :=
    fun bLo bHi logD d4fHi mMin mMaxOpt =>
      let bkzMin := point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)
      if targetBits ≤ bkzMin.lo then true
      else
        let logSigMin := add logRhoMinI (Dual.dualLogSigmaMinBounded p.n p.n mMaxOpt logSigSI logCI logD prec)
        let mMinSamples := Dual.dualMinLog2Samples targetProb logSigMin prec
        let extraCalls : ℚ := max 0 (mMinSamples.lo - poolExp * (bHi : ℚ))
        let rhsLo : ℚ := bkzMin.lo + extraCalls
        if targetBits ≤ mMinSamples.lo then true
        else if targetBits ≤ rhsLo then true
        else if max mMinSamples.lo rhsLo + 1 < targetBits then false
        else
          let redAmort := point rhsLo
          let tot := RedCostModel.log2Add mMinSamples redAmort prec
          decide (targetBits ≤ tot.lo)
  set checkRange : ℕ → ℕ → Bool :=
    fun bLo bHi =>
      let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
      let bkzMin0 := point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + 1) d4fHi prec)
      if targetBits ≤ bkzMin0.lo then true
      else
        let logD := logDeltaBlockInterval bLo bHi prec
        if checkRangeAt bLo bHi logD d4fHi 1 p.m then true
        else
          let mRef := p.m.getD p.n
          let m1 := max 1 (mRef / 2)
          let m2 := max (m1 + 1) ((3 * mRef) / 4)
          checkRangeAt bLo bHi logD d4fHi 1 (some m1) &&
            checkRangeAt bLo bHi logD d4fHi (m1 + 1) (some m2) &&
            checkRangeAt bLo bHi logD d4fHi (m2 + 1) p.m
  have hAtSound : ∀ (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ) (mMin : ℕ) (mMaxOpt : Option ℕ),
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      mMin ≤ mUsed → (∀ M, mMaxOpt = some M → mUsed ≤ M) →
      checkRangeAt bLo bHi logD d4fHi mMin mMaxOpt = true →
      (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
        (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi logD d4fHi mMin mMaxOpt hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hmLo hmHi hblk
    dsimp only [checkRangeAt] at hblk
    have hbkzLe : ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec : ℚ) : ℝ) ≤
        log2CostReal model beta (mUsed + p.n) :=
      dualCostBlockLower_sound model hbLo40 hbLoLe hbHiGe (by omega : p.n + mMin ≤ mUsed + p.n) hd4fLe
    by_cases hbigB : targetBits ≤ (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec)).lo
    · have hR : (targetBits : ℝ) ≤ ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec : ℚ) : ℝ) := by
        simpa [point] using (Rat.cast_le (K := ℝ).mpr hbigB)
      unfold dualLog2CostAmortizedReal
      exact le_trans (le_trans hR hbkzLe) (le_trans (le_add_of_nonneg_right (le_max_left _ _)) (hleRight _ _))
    · rw [ite_eq_right hbigB] at hblk
      set bkzQ : ℚ := Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + mMin) d4fHi prec
      set mMinI := Dual.dualMinLog2Samples targetProb
        (add logRhoMinI (Dual.dualLogSigmaMinBounded p.n p.n mMaxOpt logSigSI logCI logD prec)) prec
      set extraQ : ℚ := max 0 (mMinI.lo - poolExp * (bHi : ℚ))
      have hlsig := dualLogSigmaMinBounded_rho_le (kLo := p.n) (kHi := p.n) (kLat := p.n) (prec := prec)
        le_rfl le_rfl hm1 hmHi hrhoMin hrho hlogCPos hlogSigS hlogC hlogDC
      have hmMin := dualMinLog2Samples_le
        (sigmaDual := Real.exp (dualLogSigmaReal p.n mUsed rho sigmaS c beta)) (prec := prec)
        htLo htHi (Real.exp_pos _) (by rw [Real.log_exp]; exact hlsig)
      have hextraLe : (extraQ : ℝ) ≤
          max 0 (dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal p.n mUsed rho sigmaS c beta)) -
            (poolExp : ℝ) * (beta : ℝ)) := by
        have hbLeR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hbHiGe
        have hmulLe : (poolExp : ℝ) * (beta : ℝ) ≤ (poolExp : ℝ) * (bHi : ℝ) :=
          mul_le_mul_of_nonneg_left hbLeR hpoolR
        simp only [extraQ, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
        exact max_le_max_left 0 (by linarith)
      by_cases hmBig : targetBits ≤ mMinI.lo
      · unfold dualLog2CostAmortizedReal
        exact le_trans (le_trans (by exact_mod_cast hmBig) hmMin) (hleLeft _ _)
      rw [ite_eq_right hmBig] at hblk
      by_cases hrBig : targetBits ≤ (point bkzQ).lo + extraQ
      · have hrR : (targetBits : ℝ) ≤ ((bkzQ + extraQ : ℚ) : ℝ) := by
          simpa [point] using (show (targetBits : ℝ) ≤ (((point bkzQ).lo + extraQ : ℚ) : ℝ) by exact_mod_cast hrBig)
        unfold dualLog2CostAmortizedReal
        exact le_trans (le_trans hrR (by rw [Rat.cast_add]; linarith)) (hleRight _ _)
      rw [ite_eq_right hrBig] at hblk
      by_cases hImp : max mMinI.lo ((point bkzQ).lo + extraQ) + 1 < targetBits
      · rw [ite_eq_left hImp] at hblk; simp at hblk
      rw [ite_eq_right hImp] at hblk
      have htotQ : targetBits ≤ (RedCostModel.log2Add mMinI (point (bkzQ + extraQ)) prec).lo := of_decide_eq_true hblk
      have hptL : (point mMinI.lo).Contains (mMinI.lo : ℝ) := point_contains mMinI.lo
      have hptR : (point (bkzQ + extraQ)).Contains ((bkzQ + extraQ : ℚ) : ℝ) := point_contains (bkzQ + extraQ)
      have haddC := log2Add_contains hptL hptR prec
      have heqLo := log2Add_lo_eq_point_lo mMinI (point (bkzQ + extraQ)) prec
      have htotR : (targetBits : ℝ) ≤ log2AddReal (mMinI.lo : ℝ) ((bkzQ + extraQ : ℚ) : ℝ) := by
        have h1R : (targetBits : ℝ) ≤ ((RedCostModel.log2Add mMinI (point (bkzQ + extraQ)) prec).lo : ℝ) := by
          exact_mod_cast htotQ
        rw [heqLo] at h1R
        exact le_trans h1R haddC.1
      unfold dualLog2CostAmortizedReal
      exact le_trans htotR (log2AddReal_mono hmMin (by rw [Rat.cast_add]; linarith))
  have hRangeSound : ∀ bLo bHi, ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) → bLo ≤ beta → beta ≤ bHi →
      checkRange bLo bHi = true →
      (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
        (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi hbVal h1 h2 hblk
    have hbLo40 : 40 ≤ bLo := by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega
    dsimp only [checkRange] at hblk
    have hd4fLe : d4fReal beta ≤ ((RedCostModel.d4fBlockUpper bLo bHi prec).hi : ℝ) :=
      d4fBlockUpper_ge_d4fReal (by omega) h1 h2
    have hlogDC := logDeltaBlockInterval_contains hbVal h1 h2 hprec
    by_cases hbigB : targetBits ≤ (point (Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + 1)
        (RedCostModel.d4fBlockUpper bLo bHi prec).hi prec)).lo
    · have hbkzLe := dualCostBlockLower_sound model (prec := prec) hbLo40 h1 h2 (by omega : p.n + 1 ≤ mUsed + p.n) hd4fLe
      have hR : (targetBits : ℝ) ≤ ((Dual.dualCostBlockLower model log2CLo bLo bHi (p.n + 1)
          (RedCostModel.d4fBlockUpper bLo bHi prec).hi prec : ℚ) : ℝ) := by
        simpa [point] using (Rat.cast_le (K := ℝ).mpr hbigB)
      unfold dualLog2CostAmortizedReal
      exact le_trans (le_trans hR hbkzLe) (le_trans (le_add_of_nonneg_right (le_max_left _ _)) (hleRight _ _))
    · rw [ite_eq_right hbigB] at hblk
      by_cases hall : checkRangeAt bLo bHi (logDeltaBlockInterval bLo bHi prec)
          (RedCostModel.d4fBlockUpper bLo bHi prec).hi 1 p.m = true
      · exact hAtSound bLo bHi _ _ 1 p.m hbLo40 h1 h2 hlogDC hd4fLe hm1 hmMax hall
      · rw [ite_eq_right hall] at hblk
        set mRef := p.m.getD p.n
        set m1 := max 1 (mRef / 2)
        set m2 := max (m1 + 1) ((3 * mRef) / 4)
        have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hblk
        have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h12
        by_cases hm_le1 : mUsed ≤ m1
        · exact hAtSound bLo bHi _ _ 1 (some m1) hbLo40 h1 h2 hlogDC hd4fLe hm1
            (fun M hM => by injection hM with hEq; omega) ha
        · by_cases hm_le2 : mUsed ≤ m2
          · exact hAtSound bLo bHi _ _ (m1 + 1) (some m2) hbLo40 h1 h2 hlogDC hd4fLe (by omega)
              (fun M hM => by injection hM with hEq; omega) hb
          · exact hAtSound bLo bHi _ _ (m2 + 1) p.m hbLo40 h1 h2 hlogDC hd4fLe (by omega) hmMax h3
  have hBisectSound : ∀ (fuel bLo bHi : ℕ), 41 ≤ bLo →
      Dual.certifyDualLowerBoundAmortizedUnbounded.checkBisect checkRange bLo bHi fuel = true →
      bLo ≤ beta → beta ≤ bHi →
      (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
        (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro fuel
    induction fuel with
    | zero =>
      intro bLo bHi hb41 hck h1 h2
      rw [Dual.certifyDualLowerBoundAmortizedUnbounded.checkBisect] at hck
      exact hRangeSound bLo bHi (Or.inr hb41) h1 h2 hck
    | succ f ih =>
      intro bLo bHi hb41 hck h1 h2
      rw [Dual.certifyDualLowerBoundAmortizedUnbounded.checkBisect] at hck
      by_cases hok : checkRange bLo bHi = true
      · exact hRangeSound bLo bHi (Or.inr hb41) h1 h2 hok
      · rw [ite_eq_right hok] at hck
        by_cases hge : bLo ≥ bHi
        · rw [ite_eq_left hge] at hck; simp at hck
        · rw [ite_eq_right hge] at hck
          have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hck
          set mid := (bLo + bHi) / 2
          by_cases hle : beta ≤ mid
          · exact ih bLo mid hb41 hL h1 hle
          · exact ih (mid + 1) bHi (by omega) hR (by omega) h2
  have h40ok : checkRange 40 40 = true := by
    by_contra h
    have hf : (!checkRange 40 40) = true := by simp [Bool.eq_false_iff.mpr h]
    rw [ite_eq_left hf] at hcert; simp at hcert
  by_cases hb40 : beta = 40
  · subst hb40; exact hRangeSound 40 40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl h40ok
  have hb41 : 41 ≤ beta := by omega
  have hcutGt : ¬ bCut ≤ 41 := by omega
  have hnot40 : ¬ (!checkRange 40 40) = true := by simp [h40ok]
  rw [ite_eq_right hnot40, ite_eq_right hcutGt] at hcert
  have hLoop : ∀ (rem b0 : ℕ), 41 ≤ b0 →
      Dual.certifyDualLowerBoundAmortizedUnbounded.loopBlk bCut step checkRange b0 rem = true →
      b0 ≤ beta → beta < b0 + rem * step →
      (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
        (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro rem
    induction rem with
    | zero => intro b0 _ _ h1 h2; omega
    | succ k ih =>
      intro b0 hb0 hck h1 h2
      rw [Dual.certifyDualLowerBoundAmortizedUnbounded.loopBlk] at hck
      have hb0Lt : ¬ b0 ≥ bCut := by omega
      rw [ite_eq_right hb0Lt] at hck
      set bHi := min (bCut - 1) (b0 + step - 1)
      by_cases hok : Dual.certifyDualLowerBoundAmortizedUnbounded.checkBisect checkRange b0 bHi 5 = true
      · rw [ite_eq_left hok] at hck
        by_cases hle : beta ≤ bHi
        · exact hBisectSound 5 b0 bHi hb0 hok h1 hle
        · exact ih (bHi + 1) (by omega) hck (by omega) (by
            have hstep1 : 1 ≤ step := le_max_left 1 blockStep
            have : bHi = b0 + step - 1 := by omega
            have : (k + 1) * step = k * step + step := by ring
            omega)
      · rw [ite_eq_right hok] at hck; simp at hck
  have hcov : beta < 41 + ((bCut - 41 + step - 1) / step) * step := by
    have hstepPos : 0 < step := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 blockStep)
    have hdiv := Nat.div_add_mod (bCut - 41 + step - 1) step
    have hmod := Nat.mod_lt (bCut - 41 + step - 1) hstepPos
    have hmulComm : step * ((bCut - 41 + step - 1) / step) = ((bCut - 41 + step - 1) / step) * step :=
      Nat.mul_comm _ _
    omega
  exact hLoop ((bCut - 41 + step - 1) / step) 41 le_rfl hcert hb41 hcov

/-- **Globally Unbounded Soundness of `certifyDualLowerBoundAmortizedUnbounded`**: -/
theorem certifyDualLowerBoundAmortizedUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits poolExp targetProb rhoMin : ℚ}
    {blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBoundAmortizedUnbounded rawParams model targetBits poolExp targetProb blockStep prec rhoMin = true)
    {beta mUsed : ℕ} (h40 : 40 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
      (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualLowerBoundAmortizedUnbounded_allModels_sound hprec hpoolNn htLo htHi hrhoMin hguard hcert h40 hm1 hmMax hrho

/-- **Globally Unbounded Soundness of `certifyDualHybridLowerBoundAmortizedUnbounded` Across ALL 31 `RedCostModel`s**: -/
theorem certifyDualHybridLowerBoundAmortizedUnbounded_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMinBits hShannonBits masseyPenalty poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hhMinPos : 0 < hMinBits) (hhShanPos : 0 < hShannonBits)
    (hmasNn : 0 ≤ masseyPenalty) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBoundAmortizedUnbounded rawParams model targetBits
      hMinBits hShannonBits masseyPenalty poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (h40 : 40 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
      (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
      (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  have hleLeft : ∀ a b : ℝ, a ≤ log2AddReal a b := by
    intro a b; unfold log2AddReal
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hln2]
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a)
      (show (2 : ℝ) ^ a ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b])
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hleRight : ∀ a b : ℝ, b ≤ log2AddReal a b := by
    intro a b; have : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
    rw [this]; exact hleLeft b a
  have hpoolR : (0 : ℝ) ≤ (poolExp : ℝ) := by exact_mod_cast hpoolNn
  have hhMinR : (0 : ℝ) < (hMinBits : ℝ) := by exact_mod_cast hhMinPos
  have hhShanR : (0 : ℝ) < (hShannonBits : ℝ) := by exact_mod_cast hhShanPos
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  let splitBoundQ : ℕ → ℚ := fun kSplit =>
    max ((kSplit : ℚ) * hMinBits) ((kSplit : ℚ) * hShannonBits - masseyPenalty)
  have hsplitMono : ∀ a b : ℕ, a ≤ b →
      (splitBoundQ a : ℝ) ≤ max ((b : ℝ) * (hMinBits : ℝ)) ((b : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
    intro a b hab
    have habR : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
    simp only [splitBoundQ, Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    exact max_le_max (mul_le_mul_of_nonneg_right habR hhMinR.le)
      (sub_le_sub_right (mul_le_mul_of_nonneg_right habR hhShanR.le) _)
  unfold Dual.certifyDualHybridLowerBoundAmortizedUnbounded at hcert
  have hcond0 : ¬ (hMinBits ≤ 0 || hShannonBits ≤ 0 ||
      masseyPenalty < 0 || poolExp < 0 || rhoMin < 1) = true := by
    simp [not_le.mpr hhMinPos, not_le.mpr hhShanPos,
          not_lt.mpr hmasNn, not_lt.mpr hpoolNn, not_lt.mpr hrhoMin]
  rw [ite_eq_right hcond0] at hcert
  dsimp only at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  rw [ite_eq_right hcond1] at hcert
  rw [ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  set maxSplitNat :=
    min (ratCeil (max 0 (targetBits / hMinBits))).toNat
        (ratCeil (max 0 ((targetBits + masseyPenalty) / hShannonBits))).toNat
  set kStart := if p.n > maxSplitNat then p.n - maxSplitNat else 0
  have hcutoffOk : ((kStart == 0) || decide (targetBits ≤ splitBoundQ (p.n - (kStart - 1)))) = true := by
    by_contra h
    rw [Bool.eq_false_iff.mpr h] at hcert; simp at hcert
  by_cases hkLow : kLat < kStart
  · rcases Bool.or_eq_true_iff.mp hcutoffOk with hk0 | hsplitCut
    · have : kStart = 0 := beq_iff_eq.mp hk0; omega
    · have hq : targetBits ≤ splitBoundQ (p.n - (kStart - 1)) := of_decide_eq_true hsplitCut
      have hR : (targetBits : ℝ) ≤ (splitBoundQ (p.n - (kStart - 1)) : ℝ) := by exact_mod_cast hq
      have hmono := hsplitMono (p.n - (kStart - 1)) (p.n - kLat) (by omega)
      have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
      unfold dualHybridLog2CostAmortizedReal
      exact le_trans (by linarith) (hleLeft _ _)
  have hkGe : kStart ≤ kLat := Nat.le_of_not_lt hkLow
  rw [hcutoffOk] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  set bCut := model.unboundedBetaCutoff targetBits
  set bStep := max 1 blockStep
  set kSt := max 1 kStep
  set log2CLo : ℚ := model.log2ProgressiveCLower prec
  set logRhoMinI : Interval := if rhoMin ≤ 1 then point 0 else logRat rhoMin prec
  by_cases htail : bCut ≤ beta
  · unfold dualHybridLog2CostAmortizedReal
    exact le_trans (log2CostReal_ge_of_ge_unboundedBetaCutoff model htail (mUsed + kLat))
      (le_trans (le_add_of_nonneg_right (le_max_left _ _)) (hleRight _ _))
  have hltCut : beta < bCut := Nat.lt_of_not_ge htail
  set checkKBAt : ℕ → ℕ → ℚ → ℕ → ℕ → Interval → ℚ → ℕ → Option ℕ → Bool :=
    fun kLo kHi splitMin bLo bHi logD d4fHi mMin mMaxOpt =>
      let bkzMin := point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)
      if targetBits ≤ bkzMin.lo then true
      else
        let logSigMin := add logRhoMinI (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec)
        let mMinSamples := Dual.dualMinLog2Samples targetProb logSigMin prec
        let extraCalls : ℚ := max 0 (mMinSamples.lo - poolExp * (bHi : ℚ))
        let lhsLo : ℚ := mMinSamples.lo + splitMin
        let rhsLo : ℚ := bkzMin.lo + extraCalls
        if targetBits ≤ lhsLo then true
        else if targetBits ≤ rhsLo then true
        else if max lhsLo rhsLo + 1 < targetBits then false
        else
          let redAmort := point rhsLo
          let tot := RedCostModel.log2Add (add mMinSamples (point splitMin)) redAmort prec
          decide (targetBits ≤ tot.lo)
  set checkKB : ℕ → ℕ → ℚ → ℕ → ℕ → Interval → ℚ → Bool :=
    fun kLo kHi splitMin bLo bHi logD d4fHi =>
      if checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 p.m then true
      else
        let mRef := p.m.getD (max 2 kLo)
        let m1 := max 1 (mRef / 2)
        let m2 := max (m1 + 1) ((3 * mRef) / 4)
        checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 (some m1) &&
          checkKBAt kLo kHi splitMin bLo bHi logD d4fHi (m1 + 1) (some m2) &&
          checkKBAt kLo kHi splitMin bLo bHi logD d4fHi (m2 + 1) p.m
  have hKBAtSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ)
      (mMin : ℕ) (mMaxOpt : Option ℕ),
      kLo ≤ kLat → kLat ≤ kHi →
      (splitMin : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
        (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) →
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      mMin ≤ mUsed → (∀ M, mMaxOpt = some M → mUsed ≤ M) →
      checkKBAt kLo kHi splitMin bLo bHi logD d4fHi mMin mMaxOpt = true →
      (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
        (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
        (targetProb : ℝ) rho sigmaS c := by
    intro kLo kHi splitMin bLo bHi logD d4fHi mMin mMaxOpt hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hmLo hmHi hblk
    dsimp only [checkKBAt] at hblk
    have hbkzLe : ((Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec : ℚ) : ℝ) ≤
        log2CostReal model beta (mUsed + kLat) :=
      dualCostBlockLower_sound model hbLo40 hbLoLe hbHiGe (by omega : kLo + mMin ≤ mUsed + kLat) hd4fLe
    by_cases hbigB : targetBits ≤ (point (Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec)).lo
    · have hR : (targetBits : ℝ) ≤ ((Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec : ℚ) : ℝ) := by
        simpa [point] using (Rat.cast_le (K := ℝ).mpr hbigB)
      unfold dualHybridLog2CostAmortizedReal
      exact le_trans (le_trans hR hbkzLe) (le_trans (le_add_of_nonneg_right (le_max_left _ _)) (hleRight _ _))
    · rw [ite_eq_right hbigB] at hblk
      set bkzQ : ℚ := Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec
      set mMinI := Dual.dualMinLog2Samples targetProb
        (add logRhoMinI (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec)) prec
      set extraQ : ℚ := max 0 (mMinI.lo - poolExp * (bHi : ℚ))
      set lhsI := add mMinI (point splitMin)
      have hlsig := dualLogSigmaMinBounded_rho_le (prec := prec) hkLoLe hkHiGe hm1 hmHi hrhoMin hrho hlogCPos hlogSigS hlogC hlogDC
      have hmMin := dualMinLog2Samples_le
        (sigmaDual := Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) (prec := prec)
        htLo htHi (Real.exp_pos _) (by rw [Real.log_exp]; exact hlsig)
      have hextraLe : (extraQ : ℝ) ≤
          max 0 (dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
            (poolExp : ℝ) * (beta : ℝ)) := by
        have hbLeR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hbHiGe
        have hmulLe : (poolExp : ℝ) * (beta : ℝ) ≤ (poolExp : ℝ) * (bHi : ℝ) :=
          mul_le_mul_of_nonneg_left hbLeR hpoolR
        simp only [extraQ, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
        exact max_le_max_left 0 (by linarith)
      have hleftLe : (lhsI.lo : ℝ) ≤
          dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) +
            max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
              (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
        simp only [lhsI, Interval.add, Interval.point, Rat.cast_add]; linarith
      by_cases hL : targetBits ≤ mMinI.lo + splitMin
      · have hLR : (targetBits : ℝ) ≤ (lhsI.lo : ℝ) := by
          simpa [lhsI, Interval.add, Interval.point, Rat.cast_add] using (show (targetBits : ℝ) ≤ ((mMinI.lo + splitMin : ℚ) : ℝ) by exact_mod_cast hL)
        unfold dualHybridLog2CostAmortizedReal
        exact le_trans (le_trans hLR hleftLe) (hleLeft _ _)
      rw [ite_eq_right hL] at hblk
      by_cases hR2 : targetBits ≤ (point bkzQ).lo + extraQ
      · have hrR : (targetBits : ℝ) ≤ ((bkzQ + extraQ : ℚ) : ℝ) := by
          simpa [point] using (show (targetBits : ℝ) ≤ (((point bkzQ).lo + extraQ : ℚ) : ℝ) by exact_mod_cast hR2)
        unfold dualHybridLog2CostAmortizedReal
        exact le_trans (le_trans hrR (by rw [Rat.cast_add]; linarith)) (hleRight _ _)
      rw [ite_eq_right hR2] at hblk
      by_cases hImp : max (mMinI.lo + splitMin) ((point bkzQ).lo + extraQ) + 1 < targetBits
      · rw [ite_eq_left hImp] at hblk; simp at hblk
      rw [ite_eq_right hImp] at hblk
      have htotQ : targetBits ≤ (RedCostModel.log2Add lhsI (point (bkzQ + extraQ)) prec).lo := of_decide_eq_true hblk
      have hptL : (point lhsI.lo).Contains (lhsI.lo : ℝ) := point_contains lhsI.lo
      have hptR : (point (bkzQ + extraQ)).Contains ((bkzQ + extraQ : ℚ) : ℝ) := point_contains (bkzQ + extraQ)
      have haddC := log2Add_contains hptL hptR prec
      have heqLo := log2Add_lo_eq_point_lo lhsI (point (bkzQ + extraQ)) prec
      have htotR : (targetBits : ℝ) ≤ log2AddReal (lhsI.lo : ℝ) ((bkzQ + extraQ : ℚ) : ℝ) := by
        have h1R : (targetBits : ℝ) ≤ ((RedCostModel.log2Add lhsI (point (bkzQ + extraQ)) prec).lo : ℝ) := by
          exact_mod_cast htotQ
        rw [heqLo] at h1R
        exact le_trans h1R haddC.1
      unfold dualHybridLog2CostAmortizedReal
      exact le_trans htotR (log2AddReal_mono hleftLe (by rw [Rat.cast_add]; linarith))
  have hKBSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ),
      kLo ≤ kLat → kLat ≤ kHi →
      (splitMin : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
        (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) →
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      checkKB kLo kHi splitMin bLo bHi logD d4fHi = true →
      (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
        (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
        (targetProb : ℝ) rho sigmaS c := by
    intro kLo kHi splitMin bLo bHi logD d4fHi hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hblk
    dsimp only [checkKB] at hblk
    by_cases hall : checkKBAt kLo kHi splitMin bLo bHi logD d4fHi 1 p.m = true
    · exact hKBAtSound kLo kHi splitMin bLo bHi logD d4fHi 1 p.m hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hm1 hmMax hall
    · rw [ite_eq_right hall] at hblk
      set mRef := p.m.getD (max 2 kLo)
      set m1 := max 1 (mRef / 2)
      set m2 := max (m1 + 1) ((3 * mRef) / 4)
      have ⟨h12, h3⟩ := Bool.and_eq_true_iff.mp hblk
      have ⟨ha, hb⟩ := Bool.and_eq_true_iff.mp h12
      by_cases hm_le1 : mUsed ≤ m1
      · exact hKBAtSound kLo kHi splitMin bLo bHi logD d4fHi 1 (some m1) hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hm1
          (fun M hM => by injection hM with hEq; omega) ha
      · by_cases hm_le2 : mUsed ≤ m2
        · exact hKBAtSound kLo kHi splitMin bLo bHi logD d4fHi (m1 + 1) (some m2) hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe (by omega)
            (fun M hM => by injection hM with hEq; omega) hb
        · exact hKBAtSound kLo kHi splitMin bLo bHi logD d4fHi (m2 + 1) p.m hkLoLe hkHiGe hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe (by omega) hmMax h3
  have hKBisectSound : ∀ (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      ∀ (fuel kLo kHi : ℕ),
        Dual.certifyDualHybridLowerBoundAmortizedUnbounded.checkKBisect targetBits p
          splitBoundQ checkKB bLo bHi logD d4fHi kLo kHi fuel = true →
        kLo ≤ kLat → kLat ≤ kHi →
        (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
          (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
          (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi logD d4fHi hbVal hbLoLe hbHiGe hlogDC hd4fLe fuel
    have hbLo40 : 40 ≤ bLo := by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega
    induction fuel with
    | zero =>
      intro kLo kHi hck h1 h2
      rw [Dual.certifyDualHybridLowerBoundAmortizedUnbounded.checkKBisect] at hck
      set splitMin := splitBoundQ (p.n - kHi)
      have hsplitLe := hsplitMono (p.n - kHi) (p.n - kLat) (by omega)
      by_cases hspBig : targetBits ≤ splitMin
      · have hR : (targetBits : ℝ) ≤ (splitMin : ℝ) := by exact_mod_cast hspBig
        have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
        unfold dualHybridLog2CostAmortizedReal
        exact le_trans (by linarith) (hleLeft _ _)
      · rw [ite_eq_right hspBig] at hck
        exact hKBSound kLo kHi splitMin bLo bHi logD d4fHi h1 h2 hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hck
    | succ f ih =>
      intro kLo kHi hck h1 h2
      rw [Dual.certifyDualHybridLowerBoundAmortizedUnbounded.checkKBisect] at hck
      set splitMin := splitBoundQ (p.n - kHi)
      have hsplitLe := hsplitMono (p.n - kHi) (p.n - kLat) (by omega)
      by_cases hspBig : targetBits ≤ splitMin
      · have hR : (targetBits : ℝ) ≤ (splitMin : ℝ) := by exact_mod_cast hspBig
        have hnn := dualLog2SamplesReal_nonneg (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
        unfold dualHybridLog2CostAmortizedReal
        exact le_trans (by linarith) (hleLeft _ _)
      · rw [ite_eq_right hspBig] at hck
        by_cases hkb : checkKB kLo kHi splitMin bLo bHi logD d4fHi = true
        · exact hKBSound kLo kHi splitMin bLo bHi logD d4fHi h1 h2 hsplitLe hbLo40 hbLoLe hbHiGe hlogDC hd4fLe hkb
        · rw [ite_eq_right hkb] at hck
          by_cases hkeq : kLo ≥ kHi
          · rw [ite_eq_left hkeq] at hck; simp at hck
          · rw [ite_eq_right hkeq] at hck
            have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hck
            set mid := (kLo + kHi) / 2
            by_cases hle : kLat ≤ mid
            · exact ih kLo mid hL h1 hle
            · exact ih (mid + 1) kHi hR (by omega) h2
  set checkOneBetaBlock : ℕ → ℕ → Bool := fun bLo bHi =>
    let d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
    let bkzMin0 := point (Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec)
    if targetBits ≤ bkzMin0.lo then true
    else
      let logD := logDeltaBlockInterval bLo bHi prec
      if checkKB kStart p.n 0 bLo bHi logD d4fHi then true
      else if !checkKB p.n p.n 0 bLo bHi logD d4fHi then false
      else
        let numK := (p.n + 1 - kStart + kSt - 1) / kSt
        Dual.certifyDualHybridLowerBoundAmortizedUnbounded.loopK targetBits p
          splitBoundQ kSt checkKB bLo bHi d4fHi logD kStart numK
  have hOneBlockSound : ∀ bLo bHi, ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) → bLo ≤ beta → beta ≤ bHi →
      checkOneBetaBlock bLo bHi = true →
      (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
        (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
        (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi hbVal hb1 hb2 hblk
    have hbLo40 : 40 ≤ bLo := by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega
    dsimp only [checkOneBetaBlock] at hblk
    have hd4fLe : d4fReal beta ≤ ((RedCostModel.d4fBlockUpper bLo bHi prec).hi : ℝ) :=
      d4fBlockUpper_ge_d4fReal (by omega) hb1 hb2
    by_cases hbigB : targetBits ≤ (point (Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1)
        (RedCostModel.d4fBlockUpper bLo bHi prec).hi prec)).lo
    · have hbkzLe := dualCostBlockLower_sound model (prec := prec) hbLo40 hb1 hb2 (by omega : kStart + 1 ≤ mUsed + kLat) hd4fLe
      have hR : (targetBits : ℝ) ≤ ((Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1)
          (RedCostModel.d4fBlockUpper bLo bHi prec).hi prec : ℚ) : ℝ) := by
        simpa [point] using (Rat.cast_le (K := ℝ).mpr hbigB)
      unfold dualHybridLog2CostAmortizedReal
      exact le_trans (le_trans hR hbkzLe) (le_trans (le_add_of_nonneg_right (le_max_left _ _)) (hleRight _ _))
    · rw [ite_eq_right hbigB] at hblk
      have hlogDC := logDeltaBlockInterval_contains hbVal hb1 hb2 hprec
      by_cases hall : checkKB kStart p.n 0 bLo bHi (logDeltaBlockInterval bLo bHi prec)
          (RedCostModel.d4fBlockUpper bLo bHi prec).hi = true
      · have h0Le : ((0 : ℚ) : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
          simp only [Rat.cast_zero]
          exact le_trans (mul_nonneg (Nat.cast_nonneg _) hhMinR.le) (le_max_left _ _)
        exact hKBSound kStart p.n 0 bLo bHi _ _ hkGe hkLat h0Le hbLo40 hb1 hb2 hlogDC hd4fLe hall
      · rw [ite_eq_right hall] at hblk
        by_cases hfailPn : (!checkKB p.n p.n 0 bLo bHi (logDeltaBlockInterval bLo bHi prec)
            (RedCostModel.d4fBlockUpper bLo bHi prec).hi) = true
        · rw [ite_eq_left hfailPn] at hblk; simp at hblk
        rw [ite_eq_right hfailPn] at hblk
        have hKLoop : ∀ (rem k0 : ℕ),
            Dual.certifyDualHybridLowerBoundAmortizedUnbounded.loopK targetBits p
              splitBoundQ kSt checkKB bLo bHi (RedCostModel.d4fBlockUpper bLo bHi prec).hi
              (logDeltaBlockInterval bLo bHi prec) k0 rem = true →
            k0 ≤ kLat → kLat < k0 + rem * kSt →
            (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
              (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
              (targetProb : ℝ) rho sigmaS c := by
          intro rem
          induction rem with
          | zero => intro k0 _ h1 h2; omega
          | succ k ih =>
            intro k0 hck h1 h2
            rw [Dual.certifyDualHybridLowerBoundAmortizedUnbounded.loopK] at hck
            have hkLePn : kLat ≤ p.n := hkLat
            have hk0Le : ¬ k0 > p.n := by omega
            rw [ite_eq_right hk0Le] at hck
            set kHi := min p.n (k0 + kSt - 1)
            by_cases hok : Dual.certifyDualHybridLowerBoundAmortizedUnbounded.checkKBisect targetBits p
                splitBoundQ checkKB bLo bHi (logDeltaBlockInterval bLo bHi prec)
                (RedCostModel.d4fBlockUpper bLo bHi prec).hi k0 kHi 4 = true
            · rw [ite_eq_left hok] at hck
              by_cases hle : kLat ≤ kHi
              · exact hKBisectSound bLo bHi _ _ hbVal hb1 hb2 hlogDC hd4fLe 4 k0 kHi hok h1 hle
              · exact ih (kHi + 1) hck (by omega) (by
                  have hkSt1 : 1 ≤ kSt := le_max_left 1 kStep
                  have hltPn : kHi < p.n := lt_of_lt_of_le (Nat.lt_of_not_ge hle) hkLat
                  have : kHi = k0 + kSt - 1 := by omega
                  have : (k + 1) * kSt = k * kSt + kSt := by ring
                  omega)
            · rw [ite_eq_right hok] at hck; simp at hck
        have hKcov : kLat < kStart + ((p.n + 1 - kStart + kSt - 1) / kSt) * kSt := by
          have hkStPos : 0 < kSt := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kStep)
          have hdiv := Nat.div_add_mod (p.n + 1 - kStart + kSt - 1) kSt
          have hmod := Nat.mod_lt (p.n + 1 - kStart + kSt - 1) hkStPos
          have hmulComm : kSt * ((p.n + 1 - kStart + kSt - 1) / kSt) =
              ((p.n + 1 - kStart + kSt - 1) / kSt) * kSt := Nat.mul_comm _ _
          have hkLePn : kLat ≤ p.n := hkLat
          omega
        exact hKLoop ((p.n + 1 - kStart + kSt - 1) / kSt) kStart hblk hkGe hKcov
  change (if (!checkOneBetaBlock 40 40) = true then false
    else if bCut ≤ 41 then true
    else Dual.certifyDualHybridLowerBoundAmortizedUnbounded.loopB bCut bStep checkOneBetaBlock 41
      ((bCut - 41 + bStep - 1) / bStep)) = true at hcert
  have h40ok : checkOneBetaBlock 40 40 = true := by
    by_contra h
    have hf : (!checkOneBetaBlock 40 40) = true := by simp [Bool.eq_false_iff.mpr h]
    rw [ite_eq_left hf] at hcert; simp at hcert
  by_cases hb40 : beta = 40
  · subst hb40; exact hOneBlockSound 40 40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl h40ok
  have hb41 : 41 ≤ beta := by omega
  have hcutGt : ¬ bCut ≤ 41 := by omega
  have hnot40 : ¬ (!checkOneBetaBlock 40 40) = true := by simp [h40ok]
  rw [ite_eq_right hnot40, ite_eq_right hcutGt] at hcert
  have hBetaBisectSound : ∀ (fuel bLo bHi : ℕ), 41 ≤ bLo →
      Dual.certifyDualHybridLowerBoundAmortizedUnbounded.checkBetaBisect checkOneBetaBlock bLo bHi fuel = true →
      bLo ≤ beta → beta ≤ bHi →
      (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
        (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
        (targetProb : ℝ) rho sigmaS c := by
    intro fuel
    induction fuel with
    | zero =>
      intro bLo bHi hb41 hck h1 h2
      rw [Dual.certifyDualHybridLowerBoundAmortizedUnbounded.checkBetaBisect] at hck
      exact hOneBlockSound bLo bHi (Or.inr hb41) h1 h2 hck
    | succ f ih =>
      intro bLo bHi hb41 hck h1 h2
      rw [Dual.certifyDualHybridLowerBoundAmortizedUnbounded.checkBetaBisect] at hck
      by_cases hok : checkOneBetaBlock bLo bHi = true
      · exact hOneBlockSound bLo bHi (Or.inr hb41) h1 h2 hok
      · rw [ite_eq_right hok] at hck
        by_cases hge : bLo ≥ bHi
        · rw [ite_eq_left hge] at hck; simp at hck
        · rw [ite_eq_right hge] at hck
          have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hck
          set mid := (bLo + bHi) / 2
          by_cases hle : beta ≤ mid
          · exact ih bLo mid hb41 hL h1 hle
          · exact ih (mid + 1) bHi (by omega) hR (by omega) h2
  have hBLoop : ∀ (rem b0 : ℕ), 41 ≤ b0 →
      Dual.certifyDualHybridLowerBoundAmortizedUnbounded.loopB bCut bStep checkOneBetaBlock b0 rem = true →
      b0 ≤ beta → beta < b0 + rem * bStep →
      (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
        (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
        (targetProb : ℝ) rho sigmaS c := by
    intro rem
    induction rem with
    | zero => intro b0 _ _ h1 h2; omega
    | succ k ih =>
      intro b0 hb0 hck h1 h2
      rw [Dual.certifyDualHybridLowerBoundAmortizedUnbounded.loopB] at hck
      have hb0Lt : ¬ b0 ≥ bCut := by omega
      rw [ite_eq_right hb0Lt] at hck
      set bHi := min (bCut - 1) (b0 + bStep - 1)
      by_cases hok : Dual.certifyDualHybridLowerBoundAmortizedUnbounded.checkBetaBisect checkOneBetaBlock b0 bHi 4 = true
      · rw [ite_eq_left hok] at hck
        by_cases hle : beta ≤ bHi
        · exact hBetaBisectSound 4 b0 bHi hb0 hok h1 hle
        · exact ih (bHi + 1) (by omega) hck (by omega) (by
            have hbStep1 : 1 ≤ bStep := le_max_left 1 blockStep
            have : bHi = b0 + bStep - 1 := by omega
            have : (k + 1) * bStep = k * bStep + bStep := by ring
            omega)
      · rw [ite_eq_right hok] at hck; simp at hck
  have hBcov : beta < 41 + ((bCut - 41 + bStep - 1) / bStep) * bStep := by
    have hbStepPos : 0 < bStep := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 blockStep)
    have hdiv := Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
    have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) hbStepPos
    have hmulComm : bStep * ((bCut - 41 + bStep - 1) / bStep) = ((bCut - 41 + bStep - 1) / bStep) * bStep :=
      Nat.mul_comm _ _
    omega
  exact hBLoop ((bCut - 41 + bStep - 1) / bStep) 41 le_rfl hcert hb41 hBcov

/-- **Globally Unbounded Soundness of `certifyDualHybridLowerBoundAmortizedUnbounded`**: -/
theorem certifyDualHybridLowerBoundAmortizedUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMinBits hShannonBits masseyPenalty poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower)
    (hhMinPos : 0 < hMinBits) (hhShanPos : 0 < hShannonBits)
    (hmasNn : 0 ≤ masseyPenalty) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBoundAmortizedUnbounded rawParams model targetBits
      hMinBits hShannonBits masseyPenalty poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (h40 : 40 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
      (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
      (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridLowerBoundAmortizedUnbounded_allModels_sound hprec hhMinPos hhShanPos hmasNn hpoolNn
    htLo htHi hrhoMin hguard hcert hkLat h40 hm1 hmMax hrho

/-! ### Wave 9 — CMST25 Coding-Theoretic Dual Attack Theorems (`ePrint 2022/1750` / `CRYPTO 2025`) -/

/-- **CMST25 Coding-Theoretic Dual LWE Reduction Identity (`ePrint 2022/1750` / `CRYPTO 2025`,
Eqs. 1.15 & 3.3)**:
Let an LWE sample over `ZMod q` be partitioned into `(A_lat, A_fft, A_enu)` with secret
`(s_lat, s_fft, s_enu)` so `b = A_lat s_lat + A_fft s_fft + A_enu s_enu + e`.
For any dual short vector `(x, y)` satisfying `A_latᵀ x = y` and any polar-code decoding
`c_lsc = G u_lsc` with quantization error `e_lsc = A_fftᵀ x - G u_lsc`, the reduced FFT sample
satisfies the EXACT identity
  `⟨x, b - A_enu s_enu⟩ - ⟨u_lsc, Gᵀ s_fft⟩ = ⟨x, e⟩ + ⟨y, s_lat⟩ + ⟨e_lsc, s_fft⟩`! -/
theorem cmst25_coding_dual_lwe_identity {q m nLat nFft nEnu kFft : ℕ}
    (ALat : Matrix (Fin m) (Fin nLat) (ZMod q))
    (AFft : Matrix (Fin m) (Fin nFft) (ZMod q))
    (AEnu : Matrix (Fin m) (Fin nEnu) (ZMod q))
    (G : Matrix (Fin nFft) (Fin kFft) (ZMod q))
    (sLat : Fin nLat → ZMod q) (sFft : Fin nFft → ZMod q) (sEnu : Fin nEnu → ZMod q)
    (e x : Fin m → ZMod q) (uLsc : Fin kFft → ZMod q) :
    let b := ALat.mulVec sLat + AFft.mulVec sFft + AEnu.mulVec sEnu + e
    let y := ALatᵀ.mulVec x
    let eLsc := AFftᵀ.mulVec x - G.mulVec uLsc
    dotProduct x (b - AEnu.mulVec sEnu) - dotProduct uLsc (Gᵀ.mulVec sFft) =
      dotProduct x e + dotProduct y sLat + dotProduct eLsc sFft := by
  intro b y eLsc
  have hbSub : b - AEnu.mulVec sEnu = ALat.mulVec sLat + AFft.mulVec sFft + e := by
    dsimp only [b]; abel
  rw [hbSub, dotProduct_add, dotProduct_add]
  have hLat : dotProduct x (ALat.mulVec sLat) = dotProduct y sLat := by
    dsimp only [y]
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hFft : dotProduct x (AFft.mulVec sFft) = dotProduct (AFftᵀ.mulVec x) sFft := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  have hCode : dotProduct uLsc (Gᵀ.mulVec sFft) = dotProduct (G.mulVec uLsc) sFft := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]
  have hElsc : dotProduct eLsc sFft =
      dotProduct (AFftᵀ.mulVec x) sFft - dotProduct (G.mulVec uLsc) sFft := by
    dsimp only [eLsc]; exact sub_dotProduct _ _ _
  rw [hLat, hFft, hCode, hElsc]
  abel

/-- **CMST25 Polar / Lossy-Source Quantization Strictly Beats Modulus Switching
(`ePrint 2022/1750` / `CRYPTO 2025`, Eqs. 1.22–1.24)**:
For any positive FFT block length `n_fft > 0` and matched FFT table size `q^{k_fft} = p^{n_fft}`
(`q > 0, p > 0`), the Construction-A spherical/polar quantization distance
`d_lsc = (q / p) · √(n_fft / (2 π e))` is STRICTLY smaller than the modulus-switching distance
`d_ms = (q / p) · √(n_fft / 12)`, with exact distortion-reduction factor `< 84 / 100`! -/
theorem cmst25_lsc_beats_modulus_switching_distortion {nFft q p : ℝ}
    (hn : 0 < nFft) (hq : 0 < q) (hp : 0 < p) :
    (q / p) * Real.sqrt (nFft / (2 * Real.pi * Real.exp 1)) <
      (84 / 100) * ((q / p) * Real.sqrt (nFft / 12)) ∧
    (q / p) * Real.sqrt (nFft / (2 * Real.pi * Real.exp 1)) <
      (q / p) * Real.sqrt (nFft / 12) := by
  have hqpPos : 0 < q / p := div_pos hq hp
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6; linarith
  have he : (27182 / 10000 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have h2pie : (1707 : ℝ) / 100 < 2 * Real.pi * Real.exp 1 := by nlinarith
  have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by linarith
  have hsq : nFft / (2 * Real.pi * Real.exp 1) < (84 / 100 : ℝ) ^ 2 * (nFft / 12) := by
    have hcoeff : 1 / (2 * Real.pi * Real.exp 1) < (84 / 100 : ℝ) ^ 2 / 12 := by
      rw [div_lt_div_iff₀ h2piePos (by norm_num)]
      nlinarith
    have hmul := mul_lt_mul_of_pos_left hcoeff hn
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmul
  have hrt : Real.sqrt (nFft / (2 * Real.pi * Real.exp 1)) <
      (84 / 100 : ℝ) * Real.sqrt (nFft / 12) := by
    calc Real.sqrt (nFft / (2 * Real.pi * Real.exp 1))
        < Real.sqrt ((84 / 100 : ℝ) ^ 2 * (nFft / 12)) :=
          Real.sqrt_lt_sqrt (by positivity) hsq
      _ = Real.sqrt ((84 / 100 : ℝ) ^ 2) * Real.sqrt (nFft / 12) :=
          Real.sqrt_mul (by positivity) _
      _ = (84 / 100 : ℝ) * Real.sqrt (nFft / 12) := by
          rw [Real.sqrt_sq (by norm_num)]
  have h1 : (q / p) * Real.sqrt (nFft / (2 * Real.pi * Real.exp 1)) <
      (84 / 100) * ((q / p) * Real.sqrt (nFft / 12)) := by
    nlinarith
  have hrtPos : 0 < (q / p) * Real.sqrt (nFft / 12) :=
    mul_pos hqpPos (Real.sqrt_pos.mpr (by positivity))
  exact ⟨h1, by linarith⟩

/-- **Quantum Grover Split-Secret Entropy Halving Identity (Unbounded Quantum Dual Hybrid)**:
For any split-secret dimension `k : ℝ`, per-coordinate min-entropy `H_min`, Massey Shannon
entropy `H_shan`, and Massey penalty `P`, applying Grover's square-root speedup
`(1/2) · max(k · H_min, k · H_shan - P)` equals `max(k · (H_min / 2), k · (H_shan / 2) - P / 2)`
exactly — justifying passing halved `(H_min / 2, H_shan / 2, P / 2)` directly into
`certifyDualHybridLowerBoundAmortizedUnbounded_sound` for quantum unbounded certificates! -/
theorem quantum_grover_split_entropy_halving (k H_min H_shan P : ℝ) :
    (1 / 2 : ℝ) * max (k * H_min) (k * H_shan - P) =
      max (k * (H_min / 2)) (k * (H_shan / 2) - P / 2) := by
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  congr 1 <;> ring

/-! ### Wave 18: Globally Unbounded `MS-LSC` (`p ≥ 2`) + `N`-fold Ring-Rotational Dual Hybrid Soundness -/

/-- Exact real cost model for **Modulus-Switching / Lossy-Source-Coding (`MS-LSC`, `p ≥ 2`) +
`N`-fold Ring-Rotational Dual Hybrid** (`CMST25` / `LaMS 2026/1326` + `Wu–Xu 2022/1661` / `2026/279`):
- Every non-lattice coordinate `(n - kLat)` pays at least `hQuantMin = min(hMin, log₂ p)`
  (`p ≥ 2` ⇒ `min(hMin, 1)` classically, or `min(hMin, 1/2)` under Grover quantum search),
- `N`-fold negacyclic ring rotations (`N = max 1 ringDeg`) supply up to `N` dual inner products per
  reduced vector (`mReqRot = max 0 (mReq - log₂ N)`), reducing BOTH FFT/evaluation work and
  extra sieve-pool repetitions while preserving the mandatory single-BKZ floor `T_BKZ`! -/
noncomputable def dualMSLSCRotLog2CostReal (model : RedCostModel)
    (n kLat mUsed beta ringDeg : ℕ)
    (hQuantMin poolExp targetProb rho sigmaS c : ℝ) : ℝ :=
  let log2Rot : ℝ := Real.log ((max 1 ringDeg : ℕ) : ℝ) / Real.log 2
  let mReq := dualLog2SamplesReal targetProb (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
  let mReqRot := max 0 (mReq - log2Rot)
  let splitCost := ((n - kLat : ℕ) : ℝ) * hQuantMin
  log2AddReal (mReqRot + splitCost)
    (log2CostReal model beta (kLat + mUsed) + max 0 (mReqRot - poolExp * (beta : ℝ)))

/-- **Globally Unbounded Soundness of `Dual.certifyDualMSLSCRotUnbounded` Across ALL 31 `RedCostModel`s**: -/
theorem certifyDualMSLSCRotUnbounded_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hQuantMin poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hhQuantPos : 0 < hQuantMin) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotUnbounded rawParams model targetBits
      hQuantMin poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (h40 : 40 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
      (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  have hkLatP : kLat ≤ p.n := hkLat
  have hleLeft : ∀ a b : ℝ, a ≤ log2AddReal a b := by
    intro a b; unfold log2AddReal
    have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [le_div_iff₀ hln2]
    have h := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a)
      (show (2 : ℝ) ^ a ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) b])
    rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h
  have hleRight : ∀ a b : ℝ, b ≤ log2AddReal a b := by
    intro a b; have : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
    rw [this]; exact hleLeft b a
  have hpoolR : (0 : ℝ) ≤ (poolExp : ℝ) := by exact_mod_cast hpoolNn
  have hhQuantR : (0 : ℝ) < (hQuantMin : ℝ) := by exact_mod_cast hhQuantPos
  by_cases hgeCut : model.unboundedBetaCutoff targetBits ≤ beta
  · unfold dualMSLSCRotLog2CostReal
    dsimp only
    have hbkz := log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut (kLat + mUsed)
    have hnn : 0 ≤ max 0 (max 0 (dualLog2SamplesReal (targetProb : ℝ)
        (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
        Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2) - (poolExp : ℝ) * (beta : ℝ)) :=
      le_max_left _ _
    exact le_trans (by linarith) (hleRight _ _)
  have hltCut : beta < model.unboundedBetaCutoff targetBits := not_le.mp hgeCut
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  set logRhoMin := if rhoMin ≤ 1 then point 0 else logRat rhoMin prec
  set rotDeg : ℕ := max 1 p.ringDegree
  set rotBitsHi : ℚ := if rotDeg ≤ 1 then 0 else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
  have hrotGe : Real.log (rotDeg : ℝ) / Real.log 2 ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsHi]
    split_ifs with h1
    · have heq1 : rotDeg = 1 := by omega
      rw [heq1]; simp
    · have hposQ : (0 : ℚ) < (Interval.ofNat rotDeg).lo := by
        simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < rotDeg by omega)
      have hc := (ofNat_contains rotDeg).log2 hposQ prec
      simp only [Rat.cast_max, Rat.cast_zero]
      exact le_trans hc.2 (le_max_right _ _)
  unfold Dual.certifyDualMSLSCRotUnbounded at hcert
  have hcond0 : ¬ (hQuantMin ≤ 0 || poolExp < 0 || rhoMin < 1) = true := by
    simp [not_le.mpr hhQuantPos, not_lt.mpr hpoolNn, not_lt.mpr hrhoMin]
  change (if (hQuantMin ≤ 0 || poolExp < 0 || rhoMin < 1) = true then false else _) = true at hcert
  rw [ite_eq_right hcond0] at hcert
  dsimp only at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  change (if (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true then false else _) = true at hcert
  rw [ite_eq_right hcond1] at hcert
  rw [ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  set maxSplitNat : ℕ := (Interval.ratCeil (max 0 (targetBits / hQuantMin))).toNat
  set kStart : ℕ := if p.n > maxSplitNat then p.n - maxSplitNat else 0
  set cutoffOk : Bool := kStart == 0 || decide (targetBits ≤ ((p.n - (kStart - 1) : ℕ) : ℚ) * hQuantMin)
  cases hcut : cutoffOk with
  | false => change (if (!cutoffOk) = true then false else _) = true at hcert; rw [hcut] at hcert; simp at hcert
  | true =>
    change (if (!cutoffOk) = true then false else _) = true at hcert
    rw [hcut] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hkSmall : kLat < kStart
    · have hkStartPos : 0 < kStart := by omega
      have hcutOr := Bool.or_eq_true_iff.mp hcut
      rcases hcutOr with h0 | hdec
      · simp only [beq_iff_eq] at h0; omega
      · have hleQ : targetBits ≤ ((p.n - (kStart - 1) : ℕ) : ℚ) * hQuantMin := of_decide_eq_true hdec
        have hleR : (targetBits : ℝ) ≤ ((p.n - (kStart - 1) : ℕ) : ℝ) * (hQuantMin : ℝ) := by exact_mod_cast hleQ
        have hsub : ((p.n - (kStart - 1) : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by
          exact_mod_cast (show p.n - (kStart - 1) ≤ p.n - kLat by omega)
        have hsplitGe : (targetBits : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ) :=
          le_trans hleR (mul_le_mul_of_nonneg_right hsub hhQuantR.le)
        unfold dualMSLSCRotLog2CostReal
        dsimp only
        have hmRotNn : 0 ≤ max 0 (dualLog2SamplesReal (targetProb : ℝ)
            (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
            Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2) := le_max_left _ _
        exact le_trans (by linarith) (hleLeft _ _)
    have hkGeStart : kStart ≤ kLat := not_lt.mp hkSmall
    set bCut := model.unboundedBetaCutoff targetBits
    set bStep := max 1 blockStep
    set kSt := max 1 kStep
    set log2CLo := model.log2ProgressiveCLower prec
    have hKBAtSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (bLo bHi mMin : ℕ) (mMaxOpt : Option ℕ)
        (logD : Interval) (d4fHi : ℚ),
        40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
        logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
        kLo ≤ kLat → kLat ≤ kHi →
        (splitMin : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ) →
        mMin ≤ mUsed → (∀ M, mMaxOpt = some M → mUsed ≤ M) →
        Dual.checkMSLSCRotKBAt model targetBits rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI logD d4fHi kLo kHi splitMin bLo bHi mMin mMaxOpt prec = true →
        (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
          (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro kLo kHi splitMin bLo bHi mMin mMaxOpt logD d4fHi
        hb40 hblo hbhi hlogDC hd4f hkLo hkHi hsplitLe hmLo hmHiOpt hok
      unfold Dual.checkMSLSCRotKBAt at hok
      dsimp only at hok
      set bkzLo := Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec
      have hbkzLe : (bkzLo : ℝ) ≤ log2CostReal model beta (kLat + mUsed) :=
        dualCostBlockLower_sound model hb40 hblo hbhi (by omega) hd4f
      by_cases hbkz : targetBits ≤ bkzLo
      · unfold dualMSLSCRotLog2CostReal
        dsimp only
        have h1 : (targetBits : ℝ) ≤ log2CostReal model beta (kLat + mUsed) :=
          le_trans (by exact_mod_cast hbkz) hbkzLe
        have h2 : 0 ≤ max 0 (max 0 (dualLog2SamplesReal (targetProb : ℝ)
            (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
            Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2) - (poolExp : ℝ) * (beta : ℝ)) :=
          le_max_left _ _
        exact le_trans (by linarith) (hleRight _ _)
      rw [ite_eq_right hbkz] at hok
      have htotQ : targetBits ≤ (RedCostModel.log2Add
          (Interval.point (max 0 ((Dual.dualMinLog2Samples targetProb
            (Interval.add logRhoMin (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec)) prec).lo - rotBitsHi) + splitMin))
          (Interval.point (bkzLo + max 0 (max 0 ((Dual.dualMinLog2Samples targetProb
            (Interval.add logRhoMin (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec)) prec).lo - rotBitsHi) - poolExp * (bHi : ℚ)))) prec).lo :=
        of_decide_eq_true hok
      have hsigBound := dualLogSigmaMinBounded_rho_le (prec := prec) hkLo hkHi hm1 hmHiOpt
        hrhoMin hrho hlogCPos hlogSigS hlogC hlogDC
      set mReq := dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
      have hmSamplesLe : ((Dual.dualMinLog2Samples targetProb
          (Interval.add logRhoMin (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec)) prec).lo : ℝ) ≤ mReq := by
        refine dualMinLog2Samples_le htLo htHi (Real.exp_pos _) ?_
        rwa [Real.log_exp]
      set mRotQ : ℚ := max 0 ((Dual.dualMinLog2Samples targetProb
        (Interval.add logRhoMin (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec)) prec).lo - rotBitsHi)
      set mReqRot : ℝ := max 0 (mReq - Real.log (rotDeg : ℝ) / Real.log 2)
      have hmRotLe : (mRotQ : ℝ) ≤ mReqRot := by
        simp only [mRotQ, mReqRot, Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
        exact max_le_max le_rfl (by linarith)
      have hextraLe : ((max 0 (mRotQ - poolExp * (bHi : ℚ)) : ℚ) : ℝ) ≤
          max 0 (mReqRot - (poolExp : ℝ) * (beta : ℝ)) := by
        have hbR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hbhi
        have hmul : (poolExp : ℝ) * (beta : ℝ) ≤ (poolExp : ℝ) * (bHi : ℝ) :=
          mul_le_mul_of_nonneg_left hbR hpoolR
        simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
        exact max_le_max le_rfl (by linarith)
      set aQ : ℚ := mRotQ + splitMin
      set bQ : ℚ := bkzLo + max 0 (mRotQ - poolExp * (bHi : ℚ))
      have haddC := log2Add_contains (point_contains aQ) (point_contains bQ) prec
      have hmono := log2AddReal_mono
        (a₁ := (aQ : ℝ)) (a₂ := mReqRot + ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ))
        (b₁ := (bQ : ℝ)) (b₂ := log2CostReal model beta (kLat + mUsed) + max 0 (mReqRot - (poolExp : ℝ) * (beta : ℝ)))
        (by simp only [aQ, Rat.cast_add]; linarith)
        (by simp only [bQ, Rat.cast_add]; linarith)
      unfold dualMSLSCRotLog2CostReal
      exact le_trans (le_trans (by exact_mod_cast htotQ) haddC.1) hmono
    have hKBSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ),
        40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
        logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
        kLo ≤ kLat → kLat ≤ kHi →
        (splitMin : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ) →
        Dual.checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI logD d4fHi p.m kLo kHi splitMin bLo bHi prec = true →
        (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
          (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro kLo kHi splitMin bLo bHi logD d4fHi hb40 hblo hbhi hlogDC hd4f hkLo hkHi hsp hok
      unfold Dual.checkMSLSCRotKB at hok
      by_cases hfull : Dual.checkMSLSCRotKBAt model targetBits rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI logD d4fHi kLo kHi splitMin bLo bHi 1 p.m prec = true
      · exact hKBAtSound kLo kHi splitMin bLo bHi 1 p.m logD d4fHi hb40 hblo hbhi hlogDC hd4f hkLo hkHi hsp hm1 hmMax hfull
      · rw [ite_eq_right hfull] at hok
        dsimp only at hok
        set mRef := p.m.getD (max 2 kLo)
        set m1 := max 1 (mRef / 2)
        set m2 := max (m1 + 1) ((3 * mRef) / 4)
        simp only [Bool.and_eq_true] at hok
        by_cases hm_1 : mUsed ≤ m1
        · exact hKBAtSound kLo kHi splitMin bLo bHi 1 (some m1) logD d4fHi hb40 hblo hbhi hlogDC hd4f
            hkLo hkHi hsp hm1 (fun M hM => by injection hM with hEq; omega) hok.1.1
        · by_cases hm_2 : mUsed ≤ m2
          · exact hKBAtSound kLo kHi splitMin bLo bHi (m1 + 1) (some m2) logD d4fHi hb40 hblo hbhi hlogDC hd4f
              hkLo hkHi hsp (by omega) (fun M hM => by injection hM with hEq; omega) hok.1.2
          · exact hKBAtSound kLo kHi splitMin bLo bHi (m2 + 1) p.m logD d4fHi hb40 hblo hbhi hlogDC hd4f
              hkLo hkHi hsp (by omega) hmMax hok.2
    have hKBisectSound : ∀ (fuel bLo bHi kLo kHi : ℕ) (logD : Interval) (d4fHi : ℚ),
        40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
        logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
        kLo ≤ kLat → kLat ≤ kHi →
        Dual.checkMSLSCRotKBisect model p.n targetBits hQuantMin rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI logD d4fHi p.m bLo bHi kLo kHi prec fuel = true →
        (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
          (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro fuel
      induction fuel with
      | zero =>
        intro bLo bHi kLo kHi logD d4fHi hb40 hblo hbhi hlogDC hd4f hkLo hkHi hok
        unfold Dual.checkMSLSCRotKBisect at hok
        dsimp only at hok
        set splitMin : ℚ := ((p.n - kHi : ℕ) : ℚ) * hQuantMin
        have hsp : (splitMin : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ) := by
          simp only [splitMin, Rat.cast_mul, Rat.cast_natCast]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show p.n - kHi ≤ p.n - kLat by omega)) hhQuantR.le
        by_cases hts : targetBits ≤ splitMin
        · unfold dualMSLSCRotLog2CostReal
          dsimp only
          have h1 : (targetBits : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ) :=
            le_trans (by exact_mod_cast hts) hsp
          have h2 : 0 ≤ max 0 (dualLog2SamplesReal (targetProb : ℝ)
              (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
              Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2) := le_max_left _ _
          exact le_trans (by linarith) (hleLeft _ _)
        · rw [ite_eq_right hts] at hok
          exact hKBSound kLo kHi splitMin bLo bHi logD d4fHi hb40 hblo hbhi hlogDC hd4f hkLo hkHi hsp hok
      | succ f ih =>
        intro bLo bHi kLo kHi logD d4fHi hb40 hblo hbhi hlogDC hd4f hkLo hkHi hok
        unfold Dual.checkMSLSCRotKBisect at hok
        dsimp only at hok
        set splitMin : ℚ := ((p.n - kHi : ℕ) : ℚ) * hQuantMin
        have hsp : (splitMin : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ) := by
          simp only [splitMin, Rat.cast_mul, Rat.cast_natCast]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show p.n - kHi ≤ p.n - kLat by omega)) hhQuantR.le
        by_cases hts : targetBits ≤ splitMin
        · unfold dualMSLSCRotLog2CostReal
          dsimp only
          have h1 : (targetBits : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ) :=
            le_trans (by exact_mod_cast hts) hsp
          have h2 : 0 ≤ max 0 (dualLog2SamplesReal (targetProb : ℝ)
              (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
              Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2) := le_max_left _ _
          exact le_trans (by linarith) (hleLeft _ _)
        rw [ite_eq_right hts] at hok
        by_cases hkb : Dual.checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
            log2CLo logRhoMin logSigSI logCI logD d4fHi p.m kLo kHi splitMin bLo bHi prec = true
        · exact hKBSound kLo kHi splitMin bLo bHi logD d4fHi hb40 hblo hbhi hlogDC hd4f hkLo hkHi hsp hkb
        rw [ite_eq_right hkb] at hok
        by_cases hge : kLo ≥ kHi
        · rw [ite_eq_left hge] at hok; simp at hok
        rw [ite_eq_right hge] at hok
        have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
        by_cases hmid : kLat ≤ (kLo + kHi) / 2
        · exact ih bLo bHi kLo ((kLo + kHi) / 2) logD d4fHi hb40 hblo hbhi hlogDC hd4f hkLo hmid hL
        · exact ih bLo bHi ((kLo + kHi) / 2 + 1) kHi logD d4fHi hb40 hblo hbhi hlogDC hd4f (by omega) hkHi hR
    have hBetaBlockSound : ∀ (bLo bHi : ℕ),
        ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) → bLo ≤ beta → beta ≤ bHi →
        Dual.checkMSLSCRotBetaBlock model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI p.m kSt prec bLo bHi = true →
        (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
          (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro bLo bHi hbVal hblo hbhi hok
      have hb40 : 40 ≤ bLo := by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega
      unfold Dual.checkMSLSCRotBetaBlock at hok
      dsimp only at hok
      set d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
      have hd4f := d4fBlockUpper_ge_d4fReal hb40 hblo hbhi (prec := prec)
      by_cases hbkz0 : targetBits ≤ Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec
      · have hbkzLe := dualCostBlockLower_sound model hb40 hblo hbhi (prec := prec) (dMin := kStart + 1) (d := kLat + mUsed) (by omega) hd4f
        unfold dualMSLSCRotLog2CostReal
        dsimp only
        have h1 : (targetBits : ℝ) ≤ log2CostReal model beta (kLat + mUsed) :=
          le_trans (by exact_mod_cast hbkz0) hbkzLe
        have h2 : 0 ≤ max 0 (max 0 (dualLog2SamplesReal (targetProb : ℝ)
            (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
            Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2) - (poolExp : ℝ) * (beta : ℝ)) :=
          le_max_left _ _
        exact le_trans (by linarith) (hleRight _ _)
      rw [ite_eq_right hbkz0] at hok
      set logD := logDeltaBlockInterval bLo bHi prec
      have hlogDC := logDeltaBlockInterval_contains hbVal hblo hbhi hprec
      by_cases hwide : Dual.checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI logD d4fHi p.m kStart p.n 0 bLo bHi prec = true
      · exact hKBSound kStart p.n 0 bLo bHi logD d4fHi hb40 hblo hbhi hlogDC hd4f hkGeStart hkLat
          (by simp; exact mul_nonneg (Nat.cast_nonneg _) hhQuantR.le) hwide
      rw [ite_eq_right hwide] at hok
      have hLoopK : ∀ (rem kLo : ℕ),
          Dual.checkMSLSCRotLoopK model p.n targetBits hQuantMin rotBitsHi poolExp targetProb
            log2CLo logRhoMin logSigSI logCI logD d4fHi p.m bLo bHi kSt prec kLo rem = true →
          kLo ≤ kLat → kLat < kLo + rem * kSt →
          (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
            (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
        intro rem
        induction rem with
        | zero => intro kLo _ h1 h2; omega
        | succ m ih =>
          intro kLo hlk hk1 hk2
          unfold Dual.checkMSLSCRotLoopK at hlk
          rw [ite_eq_right (by omega : ¬ kLo > p.n)] at hlk
          dsimp only at hlk
          set kHi := min p.n (kLo + kSt - 1)
          cases hbi : Dual.checkMSLSCRotKBisect model p.n targetBits hQuantMin rotBitsHi poolExp targetProb
              log2CLo logRhoMin logSigSI logCI logD d4fHi p.m bLo bHi kLo kHi prec 3 with
          | false => rw [hbi] at hlk; simp at hlk
          | true =>
            rw [hbi] at hlk
            simp only [↓reduceIte] at hlk
            by_cases hleHi : kLat ≤ kHi
            · exact hKBisectSound 3 bLo bHi kLo kHi logD d4fHi hb40 hblo hbhi hlogDC hd4f hk1 hleHi hbi
            · have hkHiEq : kHi = kLo + kSt - 1 := Nat.min_eq_right (by omega)
              exact ih (kHi + 1) hlk (by omega) (by
                have hkSt1 : 1 ≤ kSt := le_max_left 1 kStep
                have : (m + 1) * kSt = m * kSt + kSt := by ring
                omega)
      have hcovK : kLat < kStart + ((p.n + 1 - kStart + kSt - 1) / kSt) * kSt := by
        have hkStPos : 0 < kSt := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kStep)
        have hdiv := Nat.div_add_mod (p.n + 1 - kStart + kSt - 1) kSt
        have hmod := Nat.mod_lt (p.n + 1 - kStart + kSt - 1) hkStPos
        have hcomm : kSt * ((p.n + 1 - kStart + kSt - 1) / kSt) = ((p.n + 1 - kStart + kSt - 1) / kSt) * kSt :=
          Nat.mul_comm _ _
        omega
      exact hLoopK _ kStart hok hkGeStart hcovK
    have hBetaBisectSound : ∀ (fuel bLo bHi : ℕ),
        41 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
        Dual.checkMSLSCRotBetaBisect model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI p.m kSt prec bLo bHi fuel = true →
        (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
          (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro fuel
      induction fuel with
      | zero =>
        intro bLo bHi hb41 hblo hbhi hok
        unfold Dual.checkMSLSCRotBetaBisect at hok
        exact hBetaBlockSound bLo bHi (Or.inr hb41) hblo hbhi hok
      | succ f ih =>
        intro bLo bHi hb41 hblo hbhi hok
        unfold Dual.checkMSLSCRotBetaBisect at hok
        by_cases hblk : Dual.checkMSLSCRotBetaBlock model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
            log2CLo logRhoMin logSigSI logCI p.m kSt prec bLo bHi = true
        · exact hBetaBlockSound bLo bHi (Or.inr hb41) hblo hbhi hblk
        rw [ite_eq_right hblk] at hok
        by_cases hge : bLo ≥ bHi
        · rw [ite_eq_left hge] at hok; simp at hok
        rw [ite_eq_right hge] at hok
        have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
        by_cases hmid : beta ≤ (bLo + bHi) / 2
        · exact ih bLo ((bLo + bHi) / 2) hb41 hblo hmid hL
        · exact ih ((bLo + bHi) / 2 + 1) bHi (by omega) (by omega) hbhi hR
    cases h40ok : Dual.checkMSLSCRotBetaBlock model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI p.m kSt prec 40 40 with
    | false =>
      change (if (!Dual.checkMSLSCRotBetaBlock model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI p.m kSt prec 40 40) = true then false else _) = true at hcert
      rw [h40ok] at hcert; simp at hcert
    | true =>
      change (if (!Dual.checkMSLSCRotBetaBlock model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI p.m kSt prec 40 40) = true then false else _) = true at hcert
      rw [h40ok] at hcert
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
      by_cases hbeq40 : beta = 40
      · subst hbeq40
        exact hBetaBlockSound 40 40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl h40ok
      have hb41 : 41 ≤ beta := by omega
      rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
      have hLoopB : ∀ (rem b0 : ℕ), 41 ≤ b0 →
          Dual.checkMSLSCRotLoopB model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
            log2CLo logRhoMin logSigSI logCI p.m bCut bStep kSt prec b0 rem = true →
          b0 ≤ beta → beta < b0 + rem * bStep →
          (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
            (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
        intro rem
        induction rem with
        | zero => intro b0 _ _ h1 h2; omega
        | succ m ih =>
          intro b0 hb041 hlb hb1 hb2
          unfold Dual.checkMSLSCRotLoopB at hlb
          rw [ite_eq_right (by omega : ¬ b0 ≥ bCut)] at hlb
          dsimp only at hlb
          set bHi := min (bCut - 1) (b0 + bStep - 1)
          cases hbi : Dual.checkMSLSCRotBetaBisect model p.n kStart targetBits hQuantMin rotBitsHi poolExp targetProb
              log2CLo logRhoMin logSigSI logCI p.m kSt prec b0 bHi 4 with
          | false => rw [hbi] at hlb; simp at hlb
          | true =>
            rw [hbi] at hlb
            simp only [↓reduceIte] at hlb
            by_cases hleHi : beta ≤ bHi
            · exact hBetaBisectSound 4 b0 bHi hb041 hb1 hleHi hbi
            · have hbHiEq : bHi = b0 + bStep - 1 := Nat.min_eq_right (by omega)
              exact ih (bHi + 1) (by omega) hlb (by omega) (by
                have hbStep1 : 1 ≤ bStep := le_max_left 1 blockStep
                have : (m + 1) * bStep = m * bStep + bStep := by ring
                omega)
      have hcovB : beta < 41 + ((bCut - 41 + bStep - 1) / bStep) * bStep := by
        have hbStPos : 0 < bStep := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 blockStep)
        have hdiv := Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
        have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) hbStPos
        have hcomm : bStep * ((bCut - 41 + bStep - 1) / bStep) = ((bCut - 41 + bStep - 1) / bStep) * bStep :=
          Nat.mul_comm _ _
        omega
      exact hLoopB _ 41 le_rfl hcert hb41 hcovB

/-- **Globally Unbounded Soundness of `Dual.certifyDualMSLSCRotUnbounded`**: -/
theorem certifyDualMSLSCRotUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hQuantMin poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower)
    (hhQuantPos : 0 < hQuantMin) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotUnbounded rawParams model targetBits
      hQuantMin poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (h40 : 40 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
      (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualMSLSCRotUnbounded_allModels_sound hprec hhQuantPos hpoolNn htLo htHi hrhoMin hguard hcert hkLat h40 hm1 hmMax hrho

/-! ### Wave 19: `∀ β ≥ 2` (Zero `40 ≤ β` Floor) Soundness Theorems Across All 5 Dual Checkers -/

theorem dualLogSigmaReal_40_le_of_le40 {n mUsed beta : ℕ} (rho sigmaS c : ℝ) (h40 : beta ≤ 40) :
    dualLogSigmaReal n mUsed rho sigmaS c 40 ≤ dualLogSigmaReal n mUsed rho sigmaS c beta := by
  unfold dualLogSigmaReal
  have hld := logDeltaReal_40_le_of_le40 h40
  have hdNn : (0 : ℝ) ≤ ((mUsed + n : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hld hdNn
  linarith

/-- Soundness of `Dual.certifyDualClassicSmallBeta` for ALL `beta ≤ 40`:
proves `(targetBits : ℝ) ≤ dualLog2SamplesReal targetProb (exp (dualLogSigmaReal p.n mUsed rho sigmaS c beta))`. -/
theorem certifyDualClassicSmallBeta_sound
    {rawParams : LWEParams} {targetBits targetProb rhoMin : ℚ} {prec : ℕ}
    (hprec : 8 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualClassicSmallBeta rawParams targetBits targetProb prec rhoMin = true)
    {beta mUsed : ℕ} (hbetaLe40 : beta ≤ 40) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤
      dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal p.n mUsed rho sigmaS c beta)) := by
  intro p sigmaS sigmaE c
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  have hlogD40 := logDeltaInterval_contains 40 prec hprec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  set logRhoMinI := if rhoMin ≤ 1 then point 0 else logRat rhoMin prec
  unfold Dual.certifyDualClassicSmallBeta at hcert
  rw [ite_eq_right (not_lt.mpr hrhoMin)] at hcert
  dsimp only at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  change (if (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true then false else _) = true at hcert
  rw [ite_eq_right hcond1, ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  have hAt : ∀ (mMaxOpt : Option ℕ),
      (∀ M, mMaxOpt = some M → mUsed ≤ M) →
      Dual.checkSmallBetaKAt targetBits 0 targetProb logRhoMinI logSigSI logCI
        (logDeltaInterval 40 prec) p.n p.n 0 mMaxOpt prec = true →
      (targetBits : ℝ) ≤
        dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal p.n mUsed rho sigmaS c beta)) := by
    intro mMaxOpt hmOpt hok
    unfold Dual.checkSmallBetaKAt at hok
    have hdec := of_decide_eq_true hok
    have hlsig40 := dualLogSigmaMinBounded_rho_le (kLo := p.n) (kHi := p.n) (kLat := p.n)
      (beta := 40) (prec := prec) le_rfl le_rfl hm1 hmOpt hrhoMin hrho hlogCPos hlogSigS hlogC hlogD40
    have hlsigBeta := le_trans hlsig40 (dualLogSigmaReal_40_le_of_le40 rho sigmaS c hbetaLe40)
    have hmLe := dualMinLog2Samples_le (prec := prec) htLo htHi
      (Real.exp_pos (dualLogSigmaReal p.n mUsed rho sigmaS c beta))
      ((Real.log_exp (dualLogSigmaReal p.n mUsed rho sigmaS c beta)).symm ▸ hlsigBeta)
    have hdecR : (targetBits : ℝ) ≤ ((max 0 ((Dual.dualMinLog2Samples targetProb
        (add logRhoMinI (Dual.dualLogSigmaMinBounded p.n p.n mMaxOpt logSigSI logCI
          (logDeltaInterval 40 prec) prec)) prec).lo - 0) + 0 : ℚ) : ℝ) := by
      exact_mod_cast hdec
    have hmNn := dualLog2SamplesReal_nonneg (targetProb : ℝ)
      (Real.exp (dualLogSigmaReal p.n mUsed rho sigmaS c beta))
    simp only [sub_zero, add_zero, Rat.cast_max, Rat.cast_zero] at hdecR
    exact le_trans hdecR (max_le hmNn hmLe)
  unfold Dual.checkSmallBetaKB at hcert
  by_cases hfull : Dual.checkSmallBetaKAt targetBits 0 targetProb logRhoMinI logSigSI logCI
      (logDeltaInterval 40 prec) p.n p.n 0 p.m prec = true
  · exact hAt p.m hmMax hfull
  · rw [ite_eq_right hfull] at hcert
    dsimp only at hcert
    set mRef := p.m.getD (max 2 p.n)
    set m1 := max 1 (mRef / 2)
    set m2 := max (m1 + 1) ((3 * mRef) / 4)
    simp only [Bool.and_eq_true] at hcert
    by_cases hm_1 : mUsed ≤ m1
    · exact hAt (some m1) (fun M hM => by injection hM with hEq; omega) hcert.1.1
    · by_cases hm_2 : mUsed ≤ m2
      · exact hAt (some m2) (fun M hM => by injection hM with hEq; omega) hcert.1.2
      · exact hAt p.m hmMax hcert.2

/-- Soundness of `Dual.certifyDualHybridSmallBeta` for ALL `beta ≤ 40` and ALL `kLat ≤ p.n`. -/
theorem certifyDualHybridSmallBeta_sound
    {rawParams : LWEParams}
    {targetBits hMinBits hShannonBits masseyPenalty targetProb rhoMin : ℚ}
    {kStep prec : ℕ} {useRingRot : Bool}
    (hprec : 8 ≤ prec)
    (hhMinPos : 0 < hMinBits) (hhShanPos : 0 < hShannonBits) (hmasNn : 0 ≤ masseyPenalty)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridSmallBeta rawParams targetBits
      hMinBits hShannonBits masseyPenalty targetProb kStep prec rhoMin useRingRot = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hbetaLe40 : beta ≤ 40) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    let log2Rot : ℝ := if useRingRot then Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2 else 0
    let mReq := dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
    (targetBits : ℝ) ≤ max 0 (mReq - log2Rot) +
      max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
        (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
  intro p sigmaS sigmaE c log2Rot mReq
  have hkLatP : kLat ≤ p.n := hkLat
  have hhMinR : (0 : ℝ) < (hMinBits : ℝ) := by exact_mod_cast hhMinPos
  have hhShanR : (0 : ℝ) < (hShannonBits : ℝ) := by exact_mod_cast hhShanPos
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcI := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  have hcLoPos : 0 < (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
      (p.xe.stddevInterval (p.m.getD p.n) prec) prec).lo := by
    by_contra hle
    have h0 : (log (divPos (mulRound (p.xs.stddevInterval p.n prec) (ofNat p.q) prec)
        (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith [hg.2.2.2.2.2]
  have hlogC := hcI.log hcLoPos prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2) hlogC.1
  have hlogSigS := hsigS.log hg.2.2.2.1 prec
  have hlogD40 := logDeltaInterval_contains 40 prec hprec
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  set cI := divPos (mulRound sigSI (ofNat p.q) prec) sigEI prec
  set logCI := log cI prec
  set logSigSI := log sigSI prec
  set logRhoMinI := if rhoMin ≤ 1 then point 0 else logRat rhoMin prec
  unfold Dual.certifyDualHybridSmallBeta at hcert
  have hcond0 : ¬ (hMinBits ≤ 0 || hShannonBits ≤ 0 || masseyPenalty < 0 || rhoMin < 1) = true := by
    simp [not_le.mpr hhMinPos, not_le.mpr hhShanPos, not_lt.mpr hmasNn, not_lt.mpr hrhoMin]
  change (if (hMinBits ≤ 0 || hShannonBits ≤ 0 || masseyPenalty < 0 || rhoMin < 1) = true then false else _) = true at hcert
  rw [ite_eq_right hcond0] at hcert
  dsimp only at hcert
  have hcond1 : ¬ (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  change (if (sigSI.lo ≤ 0 || sigEI.lo ≤ 0) = true then false else _) = true at hcert
  rw [ite_eq_right hcond1, ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  set rotDeg : ℕ := max 1 p.ringDegree
  set rotBitsHi : ℚ := if !useRingRot || decide (rotDeg ≤ 1) then 0 else max 0 (Interval.log2 (Interval.ofNat rotDeg) prec).hi
  have hrotGe : log2Rot ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsHi, log2Rot]
    cases useRingRot with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or, ↓reduceIte]
      split_ifs with h1
      · have hle1 : max 1 p.ringDegree ≤ 1 := by dsimp only [rotDeg] at h1; exact of_decide_eq_true h1
        have heq1 : max 1 p.ringDegree = 1 := by omega
        rw [heq1]; simp
      · have hposQ : (0 : ℚ) < (Interval.ofNat rotDeg).lo := by
          simp only [Interval.ofNat, Interval.point]; exact_mod_cast (show 0 < rotDeg by omega)
        have hc := (ofNat_contains rotDeg).log2 hposQ prec
        simp only [Rat.cast_max, Rat.cast_zero]
        exact le_trans hc.2 (le_max_right _ _)
  set maxSplitNat : ℕ := (Interval.ratCeil (max 0 (targetBits / hMinBits))).toNat
  set kStart : ℕ := if p.n > maxSplitNat then p.n - maxSplitNat else 0
  set cutoffOk : Bool := kStart == 0 || decide (targetBits ≤ ((p.n - (kStart - 1) : ℕ) : ℚ) * hMinBits)
  cases hcut : cutoffOk with
  | false => change (if (!cutoffOk) = true then false else _) = true at hcert; rw [hcut] at hcert; simp at hcert
  | true =>
    change (if (!cutoffOk) = true then false else _) = true at hcert
    rw [hcut] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hkSmall : kLat < kStart
    · have hcutOr := Bool.or_eq_true_iff.mp hcut
      rcases hcutOr with h0 | hdec
      · simp only [beq_iff_eq] at h0; omega
      · have hleQ : targetBits ≤ ((p.n - (kStart - 1) : ℕ) : ℚ) * hMinBits := of_decide_eq_true hdec
        have hleR : (targetBits : ℝ) ≤ ((p.n - (kStart - 1) : ℕ) : ℝ) * (hMinBits : ℝ) := by exact_mod_cast hleQ
        have hsub : ((p.n - (kStart - 1) : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by
          exact_mod_cast (show p.n - (kStart - 1) ≤ p.n - kLat by omega)
        have hspGe : (targetBits : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ) :=
          le_trans hleR (mul_le_mul_of_nonneg_right hsub hhMinR.le)
        have h1 : (targetBits : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) :=
          le_trans hspGe (le_max_left _ _)
        have h2 : (0 : ℝ) ≤ max 0 (mReq - log2Rot) := le_max_left _ _
        linarith
    have hkGeStart : kStart ≤ kLat := not_lt.mp hkSmall
    have hKAtSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (mMaxOpt : Option ℕ),
        kLo ≤ kLat → kLat ≤ kHi →
        (splitMin : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
          (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) →
        (∀ M, mMaxOpt = some M → mUsed ≤ M) →
        Dual.checkSmallBetaKAt targetBits rotBitsHi targetProb logRhoMinI logSigSI logCI
          (logDeltaInterval 40 prec) kLo kHi splitMin mMaxOpt prec = true →
        (targetBits : ℝ) ≤ max 0 (mReq - log2Rot) +
          max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
      intro kLo kHi splitMin mMaxOpt hkLo hkHi hsp hmOpt hok
      unfold Dual.checkSmallBetaKAt at hok
      have hdec := of_decide_eq_true hok
      have hlsig40 := dualLogSigmaMinBounded_rho_le (beta := 40) (prec := prec)
        hkLo hkHi hm1 hmOpt hrhoMin hrho hlogCPos hlogSigS hlogC hlogD40
      have hlsigBeta := le_trans hlsig40 (dualLogSigmaReal_40_le_of_le40 rho sigmaS c hbetaLe40)
      have hmLe : ((Dual.dualMinLog2Samples targetProb
          (add logRhoMinI (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI
            (logDeltaInterval 40 prec) prec)) prec).lo : ℝ) ≤ mReq :=
        dualMinLog2Samples_le (prec := prec) htLo htHi
          (Real.exp_pos (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
          ((Real.log_exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)).symm ▸ hlsigBeta)
      have hmRotLe : ((max 0 ((Dual.dualMinLog2Samples targetProb
          (add logRhoMinI (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI
            (logDeltaInterval 40 prec) prec)) prec).lo - rotBitsHi) : ℚ) : ℝ) ≤
          max 0 (mReq - log2Rot) := by
        simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
        exact max_le_max le_rfl (by linarith)
      have hdecR : (targetBits : ℝ) ≤ ((max 0 ((Dual.dualMinLog2Samples targetProb
          (add logRhoMinI (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI
            (logDeltaInterval 40 prec) prec)) prec).lo - rotBitsHi) + splitMin : ℚ) : ℝ) := by
        exact_mod_cast hdec
      rw [Rat.cast_add] at hdecR
      linarith
    have hKBSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ),
        kLo ≤ kLat → kLat ≤ kHi →
        (splitMin : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
          (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) →
        Dual.checkSmallBetaKB targetBits rotBitsHi targetProb logRhoMinI logSigSI logCI
          (logDeltaInterval 40 prec) p.m kLo kHi splitMin prec = true →
        (targetBits : ℝ) ≤ max 0 (mReq - log2Rot) +
          max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
      intro kLo kHi splitMin hkLo hkHi hsp hok
      unfold Dual.checkSmallBetaKB at hok
      by_cases hfull : Dual.checkSmallBetaKAt targetBits rotBitsHi targetProb logRhoMinI logSigSI logCI
          (logDeltaInterval 40 prec) kLo kHi splitMin p.m prec = true
      · exact hKAtSound kLo kHi splitMin p.m hkLo hkHi hsp hmMax hfull
      · rw [ite_eq_right hfull] at hok
        dsimp only at hok
        set mRef := p.m.getD (max 2 kLo)
        set m1 := max 1 (mRef / 2)
        set m2 := max (m1 + 1) ((3 * mRef) / 4)
        simp only [Bool.and_eq_true] at hok
        by_cases hm_1 : mUsed ≤ m1
        · exact hKAtSound kLo kHi splitMin (some m1) hkLo hkHi hsp
            (fun M hM => by injection hM with hEq; omega) hok.1.1
        · by_cases hm_2 : mUsed ≤ m2
          · exact hKAtSound kLo kHi splitMin (some m2) hkLo hkHi hsp
              (fun M hM => by injection hM with hEq; omega) hok.1.2
          · exact hKAtSound kLo kHi splitMin p.m hkLo hkHi hsp hmMax hok.2
    by_cases hwide : Dual.checkSmallBetaKB targetBits rotBitsHi targetProb logRhoMinI logSigSI logCI
        (logDeltaInterval 40 prec) p.m kStart p.n 0 prec = true
    · have h0Le : ((0 : ℚ) : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
          (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) :=
        le_trans (by simp; exact mul_nonneg (Nat.cast_nonneg _) hhMinR.le) (le_max_left _ _)
      exact hKBSound kStart p.n 0 hkGeStart hkLatP h0Le hwide
    rw [ite_eq_right hwide] at hcert
    have hBisect : ∀ (fuel kLo kHi : ℕ),
        kLo ≤ kLat → kLat ≤ kHi →
        Dual.checkSmallBetaKBisect p.n targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb
          logRhoMinI logSigSI logCI (logDeltaInterval 40 prec) p.m kLo kHi prec fuel = true →
        (targetBits : ℝ) ≤ max 0 (mReq - log2Rot) +
          max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
      intro fuel
      induction fuel with
      | zero =>
        intro kLo kHi hkLo hkHi hok
        unfold Dual.checkSmallBetaKBisect at hok
        dsimp only at hok
        set splitMin : ℚ := max (((p.n - kHi : ℕ) : ℚ) * hMinBits) (((p.n - kHi : ℕ) : ℚ) * hShannonBits - masseyPenalty)
        have hsp : (splitMin : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
          have hsub : ((p.n - kHi : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by
            exact_mod_cast (show p.n - kHi ≤ p.n - kLat by omega)
          simp only [splitMin, Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
          exact max_le_max (mul_le_mul_of_nonneg_right hsub hhMinR.le)
            (sub_le_sub_right (mul_le_mul_of_nonneg_right hsub hhShanR.le) _)
        by_cases hts : targetBits ≤ splitMin
        · have h1 : (targetBits : ℝ) ≤ (splitMin : ℝ) := by exact_mod_cast hts
          have h2 : (0 : ℝ) ≤ max 0 (mReq - log2Rot) := le_max_left _ _
          linarith
        · rw [ite_eq_right hts] at hok
          exact hKBSound kLo kHi splitMin hkLo hkHi hsp hok
      | succ f ih =>
        intro kLo kHi hkLo hkHi hok
        unfold Dual.checkSmallBetaKBisect at hok
        dsimp only at hok
        set splitMin : ℚ := max (((p.n - kHi : ℕ) : ℚ) * hMinBits) (((p.n - kHi : ℕ) : ℚ) * hShannonBits - masseyPenalty)
        have hsp : (splitMin : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
          have hsub : ((p.n - kHi : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by
            exact_mod_cast (show p.n - kHi ≤ p.n - kLat by omega)
          simp only [splitMin, Rat.cast_max, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
          exact max_le_max (mul_le_mul_of_nonneg_right hsub hhMinR.le)
            (sub_le_sub_right (mul_le_mul_of_nonneg_right hsub hhShanR.le) _)
        by_cases hts : targetBits ≤ splitMin
        · have h1 : (targetBits : ℝ) ≤ (splitMin : ℝ) := by exact_mod_cast hts
          have h2 : (0 : ℝ) ≤ max 0 (mReq - log2Rot) := le_max_left _ _
          linarith
        rw [ite_eq_right hts] at hok
        by_cases hkb : Dual.checkSmallBetaKB targetBits rotBitsHi targetProb logRhoMinI logSigSI logCI
            (logDeltaInterval 40 prec) p.m kLo kHi splitMin prec = true
        · exact hKBSound kLo kHi splitMin hkLo hkHi hsp hkb
        rw [ite_eq_right hkb] at hok
        by_cases hge : kLo ≥ kHi
        · rw [ite_eq_left hge] at hok; simp at hok
        rw [ite_eq_right hge] at hok
        have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
        by_cases hmid : kLat ≤ (kLo + kHi) / 2
        · exact ih kLo ((kLo + kHi) / 2) hkLo hmid hL
        · exact ih ((kLo + kHi) / 2 + 1) kHi (by omega) hkHi hR
    set kSt := max 1 kStep
    have hLoop : ∀ (rem kLo : ℕ),
        Dual.checkSmallBetaLoopK p.n targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb
          logRhoMinI logSigSI logCI (logDeltaInterval 40 prec) p.m kSt prec kLo rem = true →
        kLo ≤ kLat → kLat < kLo + rem * kSt →
        (targetBits : ℝ) ≤ max 0 (mReq - log2Rot) +
          max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) := by
      intro rem
      induction rem with
      | zero => intro kLo _ h1 h2; omega
      | succ m ih =>
        intro kLo hlk hk1 hk2
        unfold Dual.checkSmallBetaLoopK at hlk
        rw [ite_eq_right (by omega : ¬ kLo > p.n)] at hlk
        dsimp only at hlk
        set kHi := min p.n (kLo + kSt - 1)
        cases hbi : Dual.checkSmallBetaKBisect p.n targetBits hMinBits hShannonBits masseyPenalty rotBitsHi targetProb
            logRhoMinI logSigSI logCI (logDeltaInterval 40 prec) p.m kLo kHi prec 4 with
        | false => rw [hbi] at hlk; simp at hlk
        | true =>
          rw [hbi] at hlk; simp only [↓reduceIte] at hlk
          by_cases hleHi : kLat ≤ kHi
          · exact hBisect 4 kLo kHi hk1 hleHi hbi
          · have hkHiEq : kHi = kLo + kSt - 1 := Nat.min_eq_right (by omega)
            exact ih (kHi + 1) hlk (by omega) (by
              have hkSt1 : 1 ≤ kSt := le_max_left 1 kStep
              have : (m + 1) * kSt = m * kSt + kSt := by ring
              omega)
    have hcovK : kLat < kStart + ((p.n + 1 - kStart + kSt - 1) / kSt) * kSt := by
      have hkStPos : 0 < kSt := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kStep)
      have hdiv := Nat.div_add_mod (p.n + 1 - kStart + kSt - 1) kSt
      have hmod := Nat.mod_lt (p.n + 1 - kStart + kSt - 1) hkStPos
      have hcomm : kSt * ((p.n + 1 - kStart + kSt - 1) / kSt) = ((p.n + 1 - kStart + kSt - 1) / kSt) * kSt :=
        Nat.mul_comm _ _
      omega
    exact hLoop _ kStart hcert hkGeStart hcovK

/-- **Truly Unbounded (`∀ β ≥ 2, ∀ mUsed ≥ 1`) Classic Dual Certificate Soundness Across ALL 31 `RedCostModel`s**: -/
theorem certifyDualAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits targetProb : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualAllModelsTrulyUnbounded rawParams model targetBits targetProb blockStep prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c beta mUsed rho _hb2 hm1 hmMax hrho
  have ⟨h40c, hsmc⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases h40 : 40 ≤ beta
  · exact certifyDualLowerBoundUnbounded_allModels_sound hprec htLo htHi hguard h40c beta mUsed rho h40 hm1 hmMax hrho
  · have hsm := certifyDualClassicSmallBeta_sound (beta := beta) hprec htLo htHi le_rfl hguard hsmc (by omega) hm1 hmMax (by simpa using hrho)
    unfold dualLog2CostReal
    exact le_trans hsm (le_log2AddReal_fst _ _)

/-- **Truly Unbounded (`∀ β ≥ 2, ∀ mUsed ≥ 1`) Classic Dual Certificate Soundness**: -/
theorem certifyDualLowerBoundTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hlinPos : 0 < model.linearSlopeLower)
    {targetBits targetProb : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBoundTrulyUnbounded rawParams model targetBits targetProb blockStep prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c :=
  certifyDualAllModelsTrulyUnbounded_sound hprec htLo htHi hguard hcert

/-- **Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Dual Hybrid Certificate Soundness Across ALL 31 `RedCostModel`s**: -/
theorem certifyDualHybridAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits perCoordSplitBits targetProb : ℚ} {kStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hsplitPos : 0 < perCoordSplitBits)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridAllModelsTrulyUnbounded rawParams model targetBits
      perCoordSplitBits targetProb kStep blockStep prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c kLat beta mUsed rho hkLat _hb2 hm1 hmMax hrho
  have ⟨h40c, hsmc⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases h40 : 40 ≤ beta
  · exact certifyDualHybridLowerBoundUnbounded_allModels_sound hprec hsplitPos htLo htHi hguard h40c kLat beta mUsed rho hkLat h40 hm1 hmMax hrho
  · have hsm := certifyDualHybridSmallBeta_sound (beta := beta) hprec hsplitPos hsplitPos (by norm_num) htLo htHi le_rfl
      hguard hsmc hkLat (by omega) hm1 hmMax (by simpa using hrho)
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, Rat.cast_zero, max_self] at hsm
    change (targetBits : ℝ) ≤
      max 0 (dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))) +
        ((p.n - kLat : ℕ) : ℝ) * (perCoordSplitBits : ℝ) at hsm
    have hmNn := dualLog2SamplesReal_nonneg (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
    rw [max_eq_right hmNn] at hsm
    unfold dualHybridLog2CostReal
    exact le_trans hsm (le_log2AddReal_fst _ _)

/-- **Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Dual Hybrid Certificate Soundness**: -/
theorem certifyDualHybridLowerBoundTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hlinPos : 0 < model.linearSlopeLower)
    {targetBits perCoordSplitBits targetProb : ℚ} {kStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hsplitPos : 0 < perCoordSplitBits)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBoundTrulyUnbounded rawParams model targetBits
      perCoordSplitBits targetProb kStep blockStep prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 2 ≤ beta → 1 ≤ mUsed → (∀ M, p.m = some M → mUsed ≤ M) → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridAllModelsTrulyUnbounded_sound hprec hsplitPos htLo htHi hguard hcert

/-- **Truly Unbounded (`∀ β ≥ 2, ∀ mUsed ≥ 1`) Amortized Classic Dual Certificate Soundness Across ALL 31 `RedCostModel`s**: -/
theorem certifyDualLowerBoundAmortizedAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits poolExp targetProb rhoMin : ℚ}
    {blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBoundAmortizedTrulyUnbounded rawParams model targetBits
      poolExp targetProb blockStep prec rhoMin = true)
    {beta mUsed : ℕ} (_hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
      (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  have ⟨h40c, hsmc⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases h40 : 40 ≤ beta
  · exact certifyDualLowerBoundAmortizedUnbounded_allModels_sound hprec hpoolNn htLo htHi hrhoMin hguard h40c h40 hm1 hmMax hrho
  · have hsm := certifyDualClassicSmallBeta_sound (beta := beta) hprec htLo htHi hrhoMin hguard hsmc (by omega) hm1 hmMax hrho
    unfold dualLog2CostAmortizedReal
    exact le_trans hsm (le_log2AddReal_fst _ _)

/-- **Truly Unbounded (`∀ β ≥ 2, ∀ mUsed ≥ 1`) Amortized Classic Dual Certificate Soundness**: -/
theorem certifyDualLowerBoundAmortizedTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel} {targetBits poolExp targetProb rhoMin : ℚ}
    {blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBoundAmortizedTrulyUnbounded rawParams model targetBits
      poolExp targetProb blockStep prec rhoMin = true)
    {beta mUsed : ℕ} (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
      (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualLowerBoundAmortizedAllModelsTrulyUnbounded_sound hprec hpoolNn htLo htHi hrhoMin hguard hcert hb2 hm1 hmMax hrho

/-- **Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Massey + Amortized Dual Hybrid Certificate Soundness Across ALL 31 `RedCostModel`s**: -/
theorem certifyDualHybridLowerBoundAmortizedAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMinBits hShannonBits masseyPenalty poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hhMinPos : 0 < hMinBits) (hhShanPos : 0 < hShannonBits)
    (hmasNn : 0 ≤ masseyPenalty) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBoundAmortizedTrulyUnbounded rawParams model targetBits
      hMinBits hShannonBits masseyPenalty poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (_hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
      (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
      (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  have ⟨h40c, hsmc⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases h40 : 40 ≤ beta
  · exact certifyDualHybridLowerBoundAmortizedUnbounded_allModels_sound hprec hhMinPos hhShanPos hmasNn hpoolNn
      htLo htHi hrhoMin hguard h40c hkLat h40 hm1 hmMax hrho
  · have hsm := certifyDualHybridSmallBeta_sound (beta := beta) hprec hhMinPos hhShanPos hmasNn htLo htHi hrhoMin
      hguard hsmc hkLat (by omega) hm1 hmMax hrho
    simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hsm
    change (targetBits : ℝ) ≤
      max 0 (dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))) +
        max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
          (((p.n - kLat : ℕ) : ℝ) * (hShannonBits : ℝ) - (masseyPenalty : ℝ)) at hsm
    have hmNn := dualLog2SamplesReal_nonneg (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
    rw [max_eq_right hmNn] at hsm
    unfold dualHybridLog2CostAmortizedReal
    exact le_trans hsm (le_log2AddReal_fst _ _)

/-- **Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Massey + Amortized Dual Hybrid Certificate Soundness**: -/
theorem certifyDualHybridLowerBoundAmortizedTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMinBits hShannonBits masseyPenalty poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower)
    (hhMinPos : 0 < hMinBits) (hhShanPos : 0 < hShannonBits)
    (hmasNn : 0 ≤ masseyPenalty) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBoundAmortizedTrulyUnbounded rawParams model targetBits
      hMinBits hShannonBits masseyPenalty poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
      (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ) (poolExp : ℝ)
      (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridLowerBoundAmortizedAllModelsTrulyUnbounded_sound hprec hhMinPos hhShanPos hmasNn hpoolNn
    htLo htHi hrhoMin hguard hcert hkLat hb2 hm1 hmMax hrho

/-- **Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) `MS-LSC` + Ring-Rotational Dual Hybrid Soundness Across ALL 31 `RedCostModel`s**: -/
theorem certifyDualMSLSCRotAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hQuantMin poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hhQuantPos : 0 < hQuantMin) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotTrulyUnbounded rawParams model targetBits
      hQuantMin poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (_hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
      (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  have ⟨h40c, hsmc⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases h40 : 40 ≤ beta
  · exact certifyDualMSLSCRotUnbounded_allModels_sound hprec hhQuantPos hpoolNn htLo htHi hrhoMin hguard h40c hkLat h40 hm1 hmMax hrho
  · have hsm := certifyDualHybridSmallBeta_sound (beta := beta) hprec hhQuantPos hhQuantPos (by norm_num) htLo htHi hrhoMin
      hguard hsmc hkLat (by omega) hm1 hmMax hrho
    simp only [↓reduceIte, Rat.cast_zero, sub_zero, max_self] at hsm
    change (targetBits : ℝ) ≤
      max 0 (dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
        Real.log ((max 1 p.ringDegree : ℕ) : ℝ) / Real.log 2) +
        ((p.n - kLat : ℕ) : ℝ) * (hQuantMin : ℝ) at hsm
    unfold dualMSLSCRotLog2CostReal
    exact le_trans hsm (le_log2AddReal_fst _ _)

/-- **Truly Unbounded (`∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) `MS-LSC` + Ring-Rotational Dual Hybrid Soundness**: -/
theorem certifyDualMSLSCRotTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hQuantMin poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower)
    (hhQuantPos : 0 < hQuantMin) (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotTrulyUnbounded rawParams model targetBits
      hQuantMin poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
      (hQuantMin : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualMSLSCRotAllModelsTrulyUnbounded_sound hprec hhQuantPos hpoolNn htLo htHi hrhoMin hguard hcert hkLat hb2 hm1 hmMax hrho

/-- Monotonicity of `dualHybridLog2CostReal` in the per-coordinate split entropy lower bound. -/
theorem dualHybridLog2CostReal_mono_entropy
    {model : RedCostModel} {n kLat mUsed beta : ℕ}
    {h1 h2 targetProb rho sigmaS c : ℝ} (hle : h1 ≤ h2) :
    dualHybridLog2CostReal model n kLat mUsed beta h1 targetProb rho sigmaS c ≤
      dualHybridLog2CostReal model n kLat mUsed beta h2 targetProb rho sigmaS c := by
  unfold dualHybridLog2CostReal
  apply log2AddReal_mono _ le_rfl
  have hmul : ((n - kLat : ℕ) : ℝ) * h1 ≤ ((n - kLat : ℕ) : ℝ) * h2 :=
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  linarith

/-- Monotonicity of `dualHybridLog2CostAmortizedReal` in both min-entropy and Shannon per-coordinate
entropy lower bounds (for direct composition with `jointMinEntropyBits_le_jointMinEntropyReal`
and `jointShannonLowerBits_le_jointShannonLowerReal` in emitted `.lean` certificates). -/
theorem dualHybridLog2CostAmortizedReal_mono_entropy
    {model : RedCostModel} {n kLat mUsed beta : ℕ}
    {hMin1 hMin2 hShan1 hShan2 masseyPenalty poolExp targetProb rho sigmaS c : ℝ}
    (hMinLe : hMin1 ≤ hMin2) (hShanLe : hShan1 ≤ hShan2) :
    dualHybridLog2CostAmortizedReal model n kLat mUsed beta
        hMin1 hShan1 masseyPenalty poolExp targetProb rho sigmaS c ≤
      dualHybridLog2CostAmortizedReal model n kLat mUsed beta
        hMin2 hShan2 masseyPenalty poolExp targetProb rho sigmaS c := by
  unfold dualHybridLog2CostAmortizedReal
  apply log2AddReal_mono _ le_rfl
  have hm1 : ((n - kLat : ℕ) : ℝ) * hMin1 ≤ ((n - kLat : ℕ) : ℝ) * hMin2 :=
    mul_le_mul_of_nonneg_left hMinLe (Nat.cast_nonneg _)
  have hm2 : ((n - kLat : ℕ) : ℝ) * hShan1 - masseyPenalty ≤
      ((n - kLat : ℕ) : ℝ) * hShan2 - masseyPenalty := by
    have := mul_le_mul_of_nonneg_left hShanLe (Nat.cast_nonneg (n - kLat))
    linarith
  exact add_le_add_right (max_le_max hm1 hm2) _

/-! ### Wave 22 — All-27-Model Bounded Dual Certificates, Optimal Non-Uniform Quantum Massey Lower Bound,
    `dualMSLSCRotLog2CostReal` Entropy Monotonicity, & Continuous `∀ rho ≥ 1` Radius-Coupled Dual Soundness -/

/-- **Bounded Classic Dual Certificate Soundness Across ALL 27 `d`-Monotone Models
(`0 < model.linearSlopeLower`)**: -/
theorem certifyDualLowerBound_linearSlope_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hlin : 0 < model.linearSlopeLower)
    {targetBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : Dual.certifyDualLowerBound rawParams model targetBits maxBeta targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c :=
  certifyDualLowerBound_allModels_sound hprec htLo htHi hguard hprog hcert

/-- **Bounded Dual Hybrid Certificate Soundness Across ALL 27 `d`-Monotone Models
(`0 < model.linearSlopeLower`)**: -/
theorem certifyDualHybridLowerBound_linearSlope_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hlin : 0 < model.linearSlopeLower)
    {targetBits perCoordSplitBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : Dual.certifyDualHybridLowerBound rawParams model targetBits maxBeta
      perCoordSplitBits targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridLowerBound_allModels_sound hprec htLo htHi hguard hprog hcert

/-- **Optimal Non-Uniform Quantum Massey Guessing-Entropy Lower Bound
(`Montanaro 2011` / `Albrecht–Shen ePrint 2022/656` Theorem 5)**:
For ANY finite probability distribution `p : Fin N → ℝ` (`0 < N`, `∀ i, 0 ≤ p i`, `∑ i, p i = 1`),
letting `Gqc := ∑ i : Fin N, p i * Real.sqrt ((i.val + 1 : ℕ) : ℝ)` be the quantum Grover
variable-time guessing complexity and `hNat := - ∑ i : Fin N, p i * Real.log (p i)` be the
Shannon entropy in nats (`hBits = hNat / Real.log 2` in bits):
1. `1 ≤ Gqc`,
2. `hNat ≤ 2 * Real.log Gqc + (2 - Real.log 2)`, AND
3. `(1 / 2 : ℝ) * (hNat / Real.log 2) - 1 ≤ Real.log Gqc / Real.log 2`
   (proving the sharp non-uniform quantum Massey penalty `(2 - ln 2) / (2 ln 2) ≈ 0.9427 ≤ 1`,
   closing the gap where `3 / 4 = 0.75` only applied to uniform/flat distributions)! -/
theorem quantum_massey_guessing_entropy_lower_bound {N : ℕ} (_hN : 0 < N)
    (p : Fin N → ℝ) (hp0 : ∀ i : Fin N, 0 ≤ p i) (hpSum : ∑ i : Fin N, p i = 1) :
    let Gqc : ℝ := ∑ i : Fin N, p i * Real.sqrt ((i.val + 1 : ℕ) : ℝ)
    let hNat : ℝ := - ∑ i : Fin N, p i * Real.log (p i)
    1 ≤ Gqc ∧
    hNat ≤ 2 * Real.log Gqc + (2 - Real.log 2) ∧
    (1 / 2 : ℝ) * (hNat / Real.log 2) - 1 ≤ Real.log Gqc / Real.log 2 := by
  intro Gqc hNat
  -- 1. `1 ≤ Gqc` since `√(i + 1) ≥ 1` for every `i : Fin N`
  have hGqcGe1 : 1 ≤ Gqc := by
    rw [← hpSum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (1 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ i.val + 1 by omega)
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((i.val + 1 : ℕ) : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
    simpa using mul_le_mul_of_nonneg_left hsq1 (hp0 i)
  have hGqcPos : 0 < Gqc := lt_of_lt_of_le one_pos hGqcGe1
  -- 2. Construct Gibbs reference sub-probability distribution `q_i = (λ² / 2) exp(-λ √(i + 1))`
  --    with `λ = 2 / Gqc > 0`, and prove `∑_{i : Fin N} q_i ≤ 1` via exact telescoping!
  set lam : ℝ := 2 / Gqc
  have hlamPos : 0 < lam := div_pos two_pos hGqcPos
  let f (k : ℕ) : ℝ :=
    (2 / lam ^ 2) * (1 + lam * Real.sqrt (k : ℝ)) * Real.exp (-lam * Real.sqrt (k : ℝ))
  have hstep : ∀ k : ℕ, Real.exp (-lam * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤ f k - f (k + 1) := by
    intro k
    set a : ℝ := Real.sqrt (k : ℝ)
    set b : ℝ := Real.sqrt ((k + 1 : ℕ) : ℝ)
    have haNn : 0 ≤ a := Real.sqrt_nonneg _
    have hab : a ≤ b := Real.sqrt_le_sqrt (by exact_mod_cast (Nat.le_succ k))
    have hdiffSq : (b - a) * (b + a) = 1 := by
      have hb2 : b ^ 2 = (k : ℝ) + 1 := by
        dsimp only [b]; rw [Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
      have ha2 : a ^ 2 = (k : ℝ) := by
        dsimp only [a]; exact Real.sq_sqrt (Nat.cast_nonneg _)
      calc (b - a) * (b + a) = b ^ 2 - a ^ 2 := by ring
        _ = 1 := by linarith
    set x : ℝ := lam * (b - a)
    have hxNn : 0 ≤ x := mul_nonneg hlamPos.le (sub_nonneg.mpr hab)
    have hexpSplit : Real.exp (-lam * a) = Real.exp (-lam * b) * Real.exp x := by
      rw [← Real.exp_add]
      congr 1; dsimp only [x]; ring
    have hfDiff : f k - f (k + 1) =
        (2 / lam ^ 2) * Real.exp (-lam * b) * ((1 + lam * a) * Real.exp x - (1 + lam * b)) := by
      dsimp only [f, a, b]
      rw [hexpSplit]
      ring
    have hquad : 1 + x + x ^ 2 / 2 ≤ Real.exp x := Real.quadratic_le_exp_of_nonneg hxNn
    have h1laPos : 0 ≤ 1 + lam * a := by positivity
    have hmulQuad : (1 + lam * a) * (1 + x + x ^ 2 / 2) - (1 + lam * b) ≤
        (1 + lam * a) * Real.exp x - (1 + lam * b) := by
      have := mul_le_mul_of_nonneg_left hquad h1laPos
      linarith
    have hpoly : lam ^ 2 / 2 ≤ (1 + lam * a) * (1 + x + x ^ 2 / 2) - (1 + lam * b) := by
      have hid : (1 + lam * a) * (1 + x + x ^ 2 / 2) - (1 + lam * b) =
          (lam ^ 2 / 2) * ((b - a) * (b + a)) + (lam ^ 3 / 2) * a * (b - a) ^ 2 := by
        dsimp only [x]; ring
      rw [hid, hdiffSq, mul_one]
      have hextra : 0 ≤ (lam ^ 3 / 2) * a * (b - a) ^ 2 := by positivity
      linarith
    have hinner : lam ^ 2 / 2 ≤ (1 + lam * a) * Real.exp x - (1 + lam * b) :=
      le_trans hpoly hmulQuad
    rw [hfDiff]
    have hprefPos : 0 ≤ (2 / lam ^ 2) * Real.exp (-lam * b) := by positivity
    calc Real.exp (-lam * b)
        = (2 / lam ^ 2) * Real.exp (-lam * b) * (lam ^ 2 / 2) := by
          field_simp [hlamPos.ne']
      _ ≤ (2 / lam ^ 2) * Real.exp (-lam * b) * ((1 + lam * a) * Real.exp x - (1 + lam * b)) :=
          mul_le_mul_of_nonneg_left hinner hprefPos
  have htele : ∀ m : ℕ, ∑ k ∈ Finset.range m, (f k - f (k + 1)) = f 0 - f m := by
    intro m
    induction m with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; ring
  let q (i : Fin N) : ℝ := (lam ^ 2 / 2) * Real.exp (-lam * Real.sqrt ((i.val + 1 : ℕ) : ℝ))
  have hqPos : ∀ i : Fin N, 0 < q i := fun i => by dsimp only [q]; positivity
  have hqSumLe1 : ∑ i : Fin N, q i ≤ 1 := by
    have hsumRange : ∑ i : Fin N, q i =
        (lam ^ 2 / 2) * ∑ k ∈ Finset.range N, Real.exp (-lam * Real.sqrt ((k + 1 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      simpa [q] using (Fin.sum_univ_eq_sum_range
        (fun k => (lam ^ 2 / 2) * Real.exp (-lam * Real.sqrt ((k + 1 : ℕ) : ℝ))) N)
    have hsumExpLe : ∑ k ∈ Finset.range N, Real.exp (-lam * Real.sqrt ((k + 1 : ℕ) : ℝ)) ≤
        2 / lam ^ 2 := by
      calc ∑ k ∈ Finset.range N, Real.exp (-lam * Real.sqrt ((k + 1 : ℕ) : ℝ))
          ≤ ∑ k ∈ Finset.range N, (f k - f (k + 1)) := Finset.sum_le_sum fun k _ => hstep k
        _ = f 0 - f N := htele N
        _ ≤ f 0 := by
          have hfN : 0 ≤ f N := by
            dsimp only [f]
            have : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
            positivity
          linarith
        _ = 2 / lam ^ 2 := by simp [f]
    rw [hsumRange]
    calc (lam ^ 2 / 2) * ∑ k ∈ Finset.range N, Real.exp (-lam * Real.sqrt ((k + 1 : ℕ) : ℝ))
        ≤ (lam ^ 2 / 2) * (2 / lam ^ 2) := mul_le_mul_of_nonneg_left hsumExpLe (by positivity)
      _ = 1 := by field_simp [hlamPos.ne']
  -- 3. Gibbs' inequality: `-(p_i log p_i) ≤ -(p_i log q_i) + (q_i - p_i)`
  have hgibbs : ∀ i : Fin N, -(p i * Real.log (p i)) ≤ -(p i * Real.log (q i)) + (q i - p i) := by
    intro i
    by_cases hpz : p i = 0
    · simp [hpz]; exact (hqPos i).le
    · have hpiPos : 0 < p i := lt_of_le_of_ne (hp0 i) (Ne.symm hpz)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hqPos i) hpiPos)
      rw [Real.log_div (hqPos i).ne' hpiPos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpiPos.le
      have hcancel : p i * (q i / p i - 1) = q i - p i := by field_simp [hpiPos.ne']
      linarith
  have hsumGibbs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hgibbs i
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hpSum] at hsumGibbs
  have hhNatEq : hNat = ∑ i : Fin N, -(p i * Real.log (p i)) := by
    dsimp only [hNat]; rw [Finset.sum_neg_distrib]
  have hcross : ∑ i : Fin N, -(p i * Real.log (q i)) =
      2 * Real.log Gqc + (2 - Real.log 2) := by
    have hlam2Div2 : lam ^ 2 / 2 = 2 / Gqc ^ 2 := by
      dsimp only [lam]; field_simp [hGqcPos.ne']
    have hlogCoeff : -Real.log (lam ^ 2 / 2) = 2 * Real.log Gqc - Real.log 2 := by
      rw [hlam2Div2, Real.log_div two_ne_zero (pow_pos hGqcPos 2).ne', Real.log_pow]
      push_cast; ring
    have hterm : ∀ i : Fin N, -(p i * Real.log (q i)) =
        p i * (-Real.log (lam ^ 2 / 2)) + lam * (p i * Real.sqrt ((i.val + 1 : ℕ) : ℝ)) := by
      intro i
      dsimp only [q]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hlamMulG : lam * Gqc = 2 := by dsimp only [lam]; exact div_mul_cancel₀ 2 hGqcPos.ne'
    change (∑ i : Fin N, p i) * (-Real.log (lam ^ 2 / 2)) + lam * Gqc = _
    rw [hpSum, one_mul, hlogCoeff, hlamMulG]
    ring
  have hnatBound : hNat ≤ 2 * Real.log Gqc + (2 - Real.log 2) := by linarith
  -- 4. Convert to bits: `(2 - ln 2) / (2 ln 2) ≤ 1` since `ln 2 > 2 / 3` (`3 ln 2 > 2`)!
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2Gt : (2 / 3 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hpenLe1 : (2 - Real.log 2) / (2 * Real.log 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hbitsBound : (1 / 2 : ℝ) * (hNat / Real.log 2) ≤
      Real.log Gqc / Real.log 2 + (2 - Real.log 2) / (2 * Real.log 2) := by
    have hdiv := div_le_div_of_nonneg_right hnatBound (show 0 ≤ 2 * Real.log 2 by positivity)
    have hlhs : hNat / (2 * Real.log 2) = (1 / 2 : ℝ) * (hNat / Real.log 2) := by ring
    have hrhs : (2 * Real.log Gqc + (2 - Real.log 2)) / (2 * Real.log 2) =
        Real.log Gqc / Real.log 2 + (2 - Real.log 2) / (2 * Real.log 2) := by
      rw [add_div, mul_div_mul_left _ _ two_ne_zero]
    rwa [hlhs, hrhs] at hdiv
  exact ⟨hGqcGe1, hnatBound, by linarith⟩

/-- Monotonicity of `dualMSLSCRotLog2CostReal` in the per-coordinate quantized/split entropy
lower bound `hQuantMin` (for direct composition with `jointMinEntropyBits_le_jointMinEntropyReal`). -/
theorem dualMSLSCRotLog2CostReal_mono_entropy
    {model : RedCostModel} {n kLat mUsed beta ringDeg : ℕ}
    {h1 h2 poolExp targetProb rho sigmaS c : ℝ} (hle : h1 ≤ h2) :
    dualMSLSCRotLog2CostReal model n kLat mUsed beta ringDeg h1 poolExp targetProb rho sigmaS c ≤
      dualMSLSCRotLog2CostReal model n kLat mUsed beta ringDeg h2 poolExp targetProb rho sigmaS c := by
  unfold dualMSLSCRotLog2CostReal
  apply log2AddReal_mono _ le_rfl
  have hmul : ((n - kLat : ℕ) : ℝ) * h1 ≤ ((n - kLat : ℕ) : ℝ) * h2 :=
    mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _)
  linarith

/-! #### Continuous Radius-Coupled Sieve-Pool Dual Soundness (`∀ rho ≥ 1`) -/

/-- Continuous radius-coupled sieve-pool exponent `min(maxPoolExp, poolScale · log₂(max 1 ρ))`:
captures the geometric ball-packing constraint that a `β`-dimensional sieve at output radius
`ρ · GH(β)` (`ρ ≥ 1`) yields at most `min(2^{maxPoolExp · β}, ρ^{poolScale · β})` short vectors
(reaching full `0.2075` at `ρ ≥ √(4/3)` for classical `2`-sieve with `poolScale = 1`, and `0` at `ρ = 1`). -/
def dualEffectivePoolExpReal (maxPoolExp poolScale rho : ℝ) : ℝ :=
  min maxPoolExp (poolScale * (Real.log (max 1 rho) / Real.log 2))

theorem dualLog2CostAmortizedReal_anti_poolExp
    {model : RedCostModel} {n mUsed beta : ℕ}
    {p1 p2 targetProb rho sigmaS c : ℝ} (hle : p1 ≤ p2) :
    dualLog2CostAmortizedReal model n mUsed beta p2 targetProb rho sigmaS c ≤
      dualLog2CostAmortizedReal model n mUsed beta p1 targetProb rho sigmaS c := by
  unfold dualLog2CostAmortizedReal
  apply log2AddReal_mono le_rfl
  apply add_le_add le_rfl
  apply max_le_max_left 0
  have := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg beta)
  linarith

theorem dualHybridLog2CostAmortizedReal_anti_poolExp
    {model : RedCostModel} {n kLat mUsed beta : ℕ}
    {hMin hShan massey p1 p2 targetProb rho sigmaS c : ℝ} (hle : p1 ≤ p2) :
    dualHybridLog2CostAmortizedReal model n kLat mUsed beta hMin hShan massey p2 targetProb rho sigmaS c ≤
      dualHybridLog2CostAmortizedReal model n kLat mUsed beta hMin hShan massey p1 targetProb rho sigmaS c := by
  unfold dualHybridLog2CostAmortizedReal
  apply log2AddReal_mono le_rfl
  apply add_le_add le_rfl
  apply max_le_max_left 0
  have := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg beta)
  linarith

theorem dualMSLSCRotLog2CostReal_anti_poolExp
    {model : RedCostModel} {n kLat mUsed beta ringDeg : ℕ}
    {hQuant p1 p2 targetProb rho sigmaS c : ℝ} (hle : p1 ≤ p2) :
    dualMSLSCRotLog2CostReal model n kLat mUsed beta ringDeg hQuant p2 targetProb rho sigmaS c ≤
      dualMSLSCRotLog2CostReal model n kLat mUsed beta ringDeg hQuant p1 targetProb rho sigmaS c := by
  unfold dualMSLSCRotLog2CostReal
  apply log2AddReal_mono le_rfl
  apply add_le_add le_rfl
  apply max_le_max_left 0
  have := mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg beta)
  linarith

private theorem dualSubPoolExpHi_nonneg_and_ge
    {maxPoolExp poolScale rhoHi : ℚ} {rho : ℝ} {prec : ℕ}
    (hmaxNn : 0 ≤ maxPoolExp) (hscaleNn : 0 ≤ poolScale)
    (hrho1 : 1 ≤ rho) (hrhoHi : rho ≤ (rhoHi : ℝ)) :
    0 ≤ Dual.dualSubPoolExpHi maxPoolExp poolScale rhoHi prec ∧
      dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho ≤
        (Dual.dualSubPoolExpHi maxPoolExp poolScale rhoHi prec : ℝ) := by
  unfold Dual.dualSubPoolExpHi dualEffectivePoolExpReal
  rw [max_eq_right hrho1]
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hskip : (decide (maxPoolExp ≤ 0) || decide (poolScale ≤ 0) || decide (rhoHi ≤ 1)) = true
  · rw [ite_eq_left hskip]
    refine ⟨le_rfl, ?_⟩
    rw [Rat.cast_zero]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hskip
    rcases hskip with (hm0 | hs0) | hr1
    · have hmEq : maxPoolExp = 0 := le_antisymm hm0 hmaxNn
      rw [hmEq, Rat.cast_zero]; exact min_le_left _ _
    · have hsEq : poolScale = 0 := le_antisymm hs0 hscaleNn
      rw [hsEq, Rat.cast_zero, zero_mul]; exact min_le_right _ _
    · have hrHiR : (rhoHi : ℝ) ≤ 1 := by exact_mod_cast hr1
      have hrhoEq1 : rho = 1 := le_antisymm (le_trans hrhoHi hrHiR) hrho1
      rw [hrhoEq1, Real.log_one, zero_div, mul_zero]; exact min_le_right _ _
  · rw [ite_eq_right hskip]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hskip
    have hrhoHiPos : (0 : ℚ) < rhoHi := lt_trans zero_lt_one hskip.2
    have hnnQ : 0 ≤ min maxPoolExp (poolScale * max 0 ((point rhoHi).log2 prec).hi) :=
      le_min hmaxNn (mul_nonneg hscaleNn (le_max_left 0 _))
    refine ⟨hnnQ, ?_⟩
    have hc := (point_contains rhoHi).log2 (by simpa [point] using hrhoHiPos) prec
    have hlogLe : Real.log rho / Real.log 2 ≤ ((max 0 ((point rhoHi).log2 prec).hi : ℚ) : ℝ) := by
      have h1 : Real.log rho / Real.log 2 ≤ Real.log (rhoHi : ℝ) / Real.log 2 :=
        div_le_div_of_nonneg_right (Real.log_le_log (lt_of_lt_of_le one_pos hrho1) hrhoHi) hln2Pos.le
      rw [Rat.cast_max, Rat.cast_zero]
      exact le_trans (le_trans h1 hc.2) (le_max_right _ _)
    simp only [Rat.cast_min, Rat.cast_mul]
    exact min_le_min_left (maxPoolExp : ℝ)
      (mul_le_mul_of_nonneg_left hlogLe (by exact_mod_cast hscaleNn))

private theorem rho_mem_dualRhoSubIntervals {rho : ℝ}
    (h1 : 1 ≤ rho) (hlt : rho < ((11547 / 10000 : ℚ) : ℝ)) :
    ∃ p ∈ Dual.dualRhoSubIntervals, 1 ≤ p.1 ∧ (p.1 : ℝ) ≤ rho ∧ rho ≤ (p.2 : ℝ) := by
  unfold Dual.dualRhoSubIntervals
  by_cases c1 : rho ≤ ((105 / 100 : ℚ) : ℝ)
  · exact ⟨(1, 105 / 100), by simp, le_rfl, by simpa using h1, c1⟩
  by_cases c2 : rho ≤ ((109 / 100 : ℚ) : ℝ)
  · exact ⟨(105 / 100, 109 / 100), by simp, by norm_num, le_of_lt (not_le.mp c1), c2⟩
  by_cases c3 : rho ≤ ((112 / 100 : ℚ) : ℝ)
  · exact ⟨(109 / 100, 112 / 100), by simp, by norm_num, le_of_lt (not_le.mp c2), c3⟩
  by_cases c4 : rho ≤ ((1135 / 1000 : ℚ) : ℝ)
  · exact ⟨(112 / 100, 1135 / 1000), by simp, by norm_num, le_of_lt (not_le.mp c3), c4⟩
  by_cases c5 : rho ≤ ((1145 / 1000 : ℚ) : ℝ)
  · exact ⟨(1135 / 1000, 1145 / 1000), by simp, by norm_num, le_of_lt (not_le.mp c4), c5⟩
  by_cases c6 : rho ≤ ((1151 / 1000 : ℚ) : ℝ)
  · exact ⟨(1145 / 1000, 1151 / 1000), by simp, by norm_num, le_of_lt (not_le.mp c5), c6⟩
  exact ⟨(1151 / 1000, 11547 / 10000), by simp, by norm_num, le_of_lt (not_le.mp c6), le_of_lt hlt⟩

/-- **Unconditional All-`ρ`, All-31-Model (`∀ rho ≥ 1, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Soundness of
`Dual.certifyDualAllRhoAllModelsTrulyUnbounded`**: -/
theorem certifyDualAllRhoAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits maxPoolExp poolScale targetProb : ℚ}
    {blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualAllRhoAllModelsTrulyUnbounded rawParams model targetBits
      maxPoolExp poolScale targetProb blockStep prec = true)
    {beta mUsed : ℕ} (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : 1 ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
      (dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho)
      (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  unfold Dual.certifyDualAllRhoAllModelsTrulyUnbounded Dual.certifyDualAllRhoTrulyUnbounded at hcert
  by_cases hbad : (decide (maxPoolExp < 0) || decide (poolScale < 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
  obtain ⟨hmaxNn, hscaleNn⟩ := hbad
  obtain ⟨htailOk, hsubsOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hge : ((11547 / 10000 : ℚ) : ℝ) ≤ rho
  · have h1 := certifyDualLowerBoundAmortizedAllModelsTrulyUnbounded_sound hprec hmaxNn htLo htHi
      (by norm_num) hguard htailOk hb2 hm1 hmMax hge
    exact le_trans h1 (dualLog2CostAmortizedReal_anti_poolExp (min_le_left _ _))
  · obtain ⟨⟨rhoLo, rhoHi⟩, hmem, hlo1, hloRho, hrhoHi⟩ := rho_mem_dualRhoSubIntervals hrho (not_le.mp hge)
    have hsubOk := (List.all_eq_true.mp hsubsOk) (rhoLo, rhoHi) hmem
    dsimp only at hsubOk
    obtain ⟨hsubNn, hsubGe⟩ := dualSubPoolExpHi_nonneg_and_ge (prec := prec) hmaxNn hscaleNn hrho hrhoHi
    have h1 := certifyDualLowerBoundAmortizedAllModelsTrulyUnbounded_sound hprec hsubNn htLo htHi
      hlo1 hguard hsubOk hb2 hm1 hmMax hloRho
    exact le_trans h1 (dualLog2CostAmortizedReal_anti_poolExp hsubGe)

/-- **Unconditional All-`ρ` (`∀ rho ≥ 1, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Soundness of
`Dual.certifyDualAllRhoTrulyUnbounded`**: -/
theorem certifyDualAllRhoTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits maxPoolExp poolScale targetProb : ℚ}
    {blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualAllRhoTrulyUnbounded rawParams model targetBits
      maxPoolExp poolScale targetProb blockStep prec = true)
    {beta mUsed : ℕ} (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : 1 ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualLog2CostAmortizedReal model p.n mUsed beta
      (dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho)
      (targetProb : ℝ) rho sigmaS c :=
  certifyDualAllRhoAllModelsTrulyUnbounded_sound hprec htLo htHi hguard hcert hb2 hm1 hmMax hrho

/-- **Unconditional All-`ρ`, All-31-Model (`∀ rho ≥ 1, ∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Soundness of
`Dual.certifyDualHybridAllRhoAllModelsTrulyUnbounded`**: -/
theorem certifyDualHybridAllRhoAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMinBits hShannonBits masseyPenalty maxPoolExp poolScale targetProb : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hhMinPos : 0 < hMinBits) (hhShanPos : 0 < hShannonBits) (hmasNn : 0 ≤ masseyPenalty)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridAllRhoAllModelsTrulyUnbounded rawParams model targetBits
      hMinBits hShannonBits masseyPenalty maxPoolExp poolScale targetProb kStep blockStep prec = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : 1 ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
      (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ)
      (dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho)
      (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  unfold Dual.certifyDualHybridAllRhoAllModelsTrulyUnbounded Dual.certifyDualHybridAllRhoTrulyUnbounded at hcert
  by_cases hbad : (decide (maxPoolExp < 0) || decide (poolScale < 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
  obtain ⟨hmaxNn, hscaleNn⟩ := hbad
  obtain ⟨htailOk, hsubsOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hge : ((11547 / 10000 : ℚ) : ℝ) ≤ rho
  · have h1 := certifyDualHybridLowerBoundAmortizedAllModelsTrulyUnbounded_sound hprec
      hhMinPos hhShanPos hmasNn hmaxNn htLo htHi (by norm_num) hguard htailOk hkLat hb2 hm1 hmMax hge
    exact le_trans h1 (dualHybridLog2CostAmortizedReal_anti_poolExp (min_le_left _ _))
  · obtain ⟨⟨rhoLo, rhoHi⟩, hmem, hlo1, hloRho, hrhoHi⟩ := rho_mem_dualRhoSubIntervals hrho (not_le.mp hge)
    have hsubOk := (List.all_eq_true.mp hsubsOk) (rhoLo, rhoHi) hmem
    dsimp only at hsubOk
    obtain ⟨hsubNn, hsubGe⟩ := dualSubPoolExpHi_nonneg_and_ge (prec := prec) hmaxNn hscaleNn hrho hrhoHi
    have h1 := certifyDualHybridLowerBoundAmortizedAllModelsTrulyUnbounded_sound hprec
      hhMinPos hhShanPos hmasNn hsubNn htLo htHi hlo1 hguard hsubOk hkLat hb2 hm1 hmMax hloRho
    exact le_trans h1 (dualHybridLog2CostAmortizedReal_anti_poolExp hsubGe)

/-- **Unconditional All-`ρ` (`∀ rho ≥ 1, ∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Soundness of
`Dual.certifyDualHybridAllRhoTrulyUnbounded`**: -/
theorem certifyDualHybridAllRhoTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMinBits hShannonBits masseyPenalty maxPoolExp poolScale targetProb : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower)
    (hhMinPos : 0 < hMinBits) (hhShanPos : 0 < hShannonBits) (hmasNn : 0 ≤ masseyPenalty)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridAllRhoTrulyUnbounded rawParams model targetBits
      hMinBits hShannonBits masseyPenalty maxPoolExp poolScale targetProb kStep blockStep prec = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : 1 ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualHybridLog2CostAmortizedReal model p.n kLat mUsed beta
      (hMinBits : ℝ) (hShannonBits : ℝ) (masseyPenalty : ℝ)
      (dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho)
      (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridAllRhoAllModelsTrulyUnbounded_sound hprec hhMinPos hhShanPos hmasNn htLo htHi hguard hcert hkLat hb2 hm1 hmMax hrho

/-- **Unconditional All-`ρ`, All-31-Model (`∀ rho ≥ 1, ∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Soundness of
`Dual.certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded`**: -/
theorem certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hQuantMin maxPoolExp poolScale targetProb : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hhQuantPos : 0 < hQuantMin)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded rawParams model targetBits
      hQuantMin maxPoolExp poolScale targetProb kStep blockStep prec = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : 1 ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
      (hQuantMin : ℝ) (dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho)
      (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  unfold Dual.certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded Dual.certifyDualMSLSCRotAllRhoTrulyUnbounded at hcert
  by_cases hbad : (decide (maxPoolExp < 0) || decide (poolScale < 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
  obtain ⟨hmaxNn, hscaleNn⟩ := hbad
  obtain ⟨htailOk, hsubsOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hge : ((11547 / 10000 : ℚ) : ℝ) ≤ rho
  · have h1 := certifyDualMSLSCRotAllModelsTrulyUnbounded_sound hprec hhQuantPos hmaxNn
      htLo htHi (by norm_num) hguard htailOk hkLat hb2 hm1 hmMax hge
    exact le_trans h1 (dualMSLSCRotLog2CostReal_anti_poolExp (min_le_left _ _))
  · obtain ⟨⟨rhoLo, rhoHi⟩, hmem, hlo1, hloRho, hrhoHi⟩ := rho_mem_dualRhoSubIntervals hrho (not_le.mp hge)
    have hsubOk := (List.all_eq_true.mp hsubsOk) (rhoLo, rhoHi) hmem
    dsimp only at hsubOk
    obtain ⟨hsubNn, hsubGe⟩ := dualSubPoolExpHi_nonneg_and_ge (prec := prec) hmaxNn hscaleNn hrho hrhoHi
    have h1 := certifyDualMSLSCRotAllModelsTrulyUnbounded_sound hprec hhQuantPos hsubNn
      htLo htHi hlo1 hguard hsubOk hkLat hb2 hm1 hmMax hloRho
    exact le_trans h1 (dualMSLSCRotLog2CostReal_anti_poolExp hsubGe)

/-- **Unconditional All-`ρ` (`∀ rho ≥ 1, ∀ kLat ≤ n, ∀ β ≥ 2, ∀ mUsed ≥ 1`) Soundness of
`Dual.certifyDualMSLSCRotAllRhoTrulyUnbounded`**: -/
theorem certifyDualMSLSCRotAllRhoTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hQuantMin maxPoolExp poolScale targetProb : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec) (_hlinPos : 0 < model.linearSlopeLower)
    (hhQuantPos : 0 < hQuantMin)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotAllRhoTrulyUnbounded rawParams model targetBits
      hQuantMin maxPoolExp poolScale targetProb kStep blockStep prec = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : 1 ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotLog2CostReal model p.n kLat mUsed beta p.ringDegree
      (hQuantMin : ℝ) (dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho)
      (targetProb : ℝ) rho sigmaS c :=
  certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded_sound hprec hhQuantPos htLo htHi hguard hcert hkLat hb2 hm1 hmMax hrho

/-! ### Wave 23 — Geometric Sieve-Pool Ball-Packing, Sequential Guessing, LSC Rate-Distortion,
    and `c = σ_s q / σ_e` Monotonicity Theorems -/

/-- **Euclidean Ball-Packing `log₂` Volume Scaling Identity (`dualEffectivePoolExpReal` Foundation)**:
In dimension `β ≥ 1`, scaling the ball radius from `R > 0` to `ρ · R` (`ρ ≥ 1`) increases the
`log₂` ball volume by `β · log₂ ρ` identically! -/
theorem ball_volume_radius_scaling_log2 {beta : ℕ} {R rho : ℝ}
    (_hbeta : 1 ≤ beta) (hR : 0 < R) (hrho : 1 ≤ rho) :
    ((ballLogVolReal beta + (beta : ℝ) * Real.log (rho * R)) -
        (ballLogVolReal beta + (beta : ℝ) * Real.log R)) / Real.log 2 =
      (beta : ℝ) * (Real.log rho / Real.log 2) ∧
    ((beta : ℝ) * Real.log (rho * R) - (beta : ℝ) * Real.log R) / Real.log 2 =
      (beta : ℝ) * (Real.log rho / Real.log 2) := by
  have hrhoPos : 0 < rho := lt_of_lt_of_le one_pos hrho
  have h2 : ((beta : ℝ) * Real.log (rho * R) - (beta : ℝ) * Real.log R) / Real.log 2 =
      (beta : ℝ) * (Real.log rho / Real.log 2) := by
    rw [Real.log_mul hrhoPos.ne' hR.ne']
    ring
  exact ⟨by simpa only [add_sub_add_left_eq_sub] using h2, h2⟩

/-- **Exact 2-Sieve Pool-Size Exponent Upper Bound (`(1 / 2) log₂(4 / 3) < 0.2076`)**:
Certifies that the BDGL16 / MATZOV / G6K / ChaLoy21 / BCSS23 2-sieve list-size exponent
`log₂ √(4 / 3) = (1 / 2) log₂(4 / 3) ≈ 0.2075187` is strictly below `2076 / 10000 = 0.2076`
(via `(4 / 3)^53 < 2^22`, i.e. `2^84 < 3^53`, giving `(1 / 2) log₂(4 / 3) < 11 / 53 < 2076 / 10000`)! -/
theorem two_sieve_max_pool_exp_le_2076 :
    (1 / 2 : ℝ) * (Real.log (4 / 3 : ℝ) / Real.log 2) < (2076 / 10000 : ℝ) := by
  have hpow : ((4 / 3 : ℝ) ^ (53 : ℕ)) < (2 : ℝ) ^ (22 : ℕ) := by norm_num
  have hlog : 53 * Real.log (4 / 3 : ℝ) < 22 * Real.log 2 := by
    have h1 := Real.log_lt_log (by positivity) hpow
    simpa [Real.log_pow] using h1
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : Real.log (4 / 3 : ℝ) / Real.log 2 < (22 / 53 : ℝ) := by
    rw [div_lt_div_iff₀ hln2 (by norm_num : (0 : ℝ) < 53)]
    linarith
  linarith

/-- **Uniform Sequential Key-Guessing Expected Rank Lower Bound (`(M + 1) / 2 ≥ M / 2`)**:
For any candidate space of cardinality `M ≥ 1` under uniform probability `1 / M`, sequential
testing incurs expected guessing work `∑_{i=0}^{M-1} (i + 1) · (1 / M) = (M + 1) / 2 ≥ M / 2`! -/
theorem uniform_sequential_guessing_entropy_ge {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) / 2 ≤ ∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ) * (1 / (M : ℝ)) := by
  have hsum : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, ((i + 1 : ℕ) : ℝ) = (m : ℝ) * ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [← Finset.sum_mul]
  have hval : (∑ i ∈ Finset.range M, ((i + 1 : ℕ) : ℝ)) * (1 / (M : ℝ)) = ((M : ℝ) + 1) / 2 := by
    rw [mul_one_div, div_eq_div_iff hMPos.ne' two_ne_zero]
    linarith [hsum M]
  rw [hval]
  linarith

/-- **Lossy-Source-Coding (`LSC`) Sub-Codebook Amortized Min-Entropy Lower Bound**:
For ANY discrete distribution `P : α → ℝ` bounded above by `pMax > 0` (`∀ a, P a ≤ pMax`, i.e.
min-entropy `H_∞(P) ≥ log₂(1 / pMax)`), any non-empty sub-codebook `C : Finset α` with capture
probability `P(C) = ∑_{c ∈ C} P(c) > 0` incurs success-amortized table/enumeration work
`|C| / P(C) ≥ 1 / pMax` — proving no pruned sub-codebook can beat the min-entropy lower bound! -/
theorem lsc_subcodebook_amortized_work_ge {α : Type*} (P : α → ℝ) {pMax : ℝ}
    (hpMax : 0 < pMax) (hP : ∀ a : α, P a ≤ pMax)
    (C : Finset α) (hsumPos : 0 < ∑ c ∈ C, P c) :
    1 / pMax ≤ (C.card : ℝ) / (∑ c ∈ C, P c) := by
  have hsumLe : ∑ c ∈ C, P c ≤ (C.card : ℝ) * pMax := by
    calc ∑ c ∈ C, P c
        ≤ ∑ _c ∈ C, pMax := Finset.sum_le_sum (fun c _ => hP c)
      _ = (C.card : ℝ) * pMax := by simp
  rw [div_le_div_iff₀ hpMax hsumPos]
  linarith

/-- **Antitonicity of `dualLog2CostAmortizedReal` in `c = σ_s q / σ_e` (`0 < c' ≤ c`)**:
Increasing the scaled modulus-to-noise ratio `c = σ_s q / σ_e` weakly decreases dual Gaussian
noise `σ_dual` and therefore weakly decreases the required distinguishing sample complexity and
pool-amortized Dual attack cost! -/
theorem dualLog2CostAmortizedReal_antitone_c
    {model : RedCostModel} {n mUsed beta : ℕ}
    {poolExp targetProb rho sigmaS c c' : ℝ}
    (hc'Pos : 0 < c') (hcLe : c' ≤ c) (_hSigS : 0 < sigmaS)
    (_hm1 : 1 ≤ mUsed) (_hb2 : 2 ≤ beta) (_hrho : 1 ≤ rho)
    (_ht0 : 0 < targetProb) (ht1 : targetProb < 1) :
    dualLog2CostAmortizedReal model n mUsed beta poolExp targetProb rho sigmaS c ≤
      dualLog2CostAmortizedReal model n mUsed beta poolExp targetProb rho sigmaS c' := by
  have hlogSigLe : dualLogSigmaReal n mUsed rho sigmaS c beta ≤
      dualLogSigmaReal n mUsed rho sigmaS c' beta := by
    unfold dualLogSigmaReal
    have hlogCLe : Real.log c' ≤ Real.log c := Real.log_le_log hc'Pos hcLe
    have hratioNn : 0 ≤ (mUsed : ℝ) / ((mUsed + n : ℕ) : ℝ) := by positivity
    have hmulLe := mul_le_mul_of_nonneg_left hlogCLe hratioNn
    linarith
  set s : ℝ := Real.exp (dualLogSigmaReal n mUsed rho sigmaS c beta)
  set s' : ℝ := Real.exp (dualLogSigmaReal n mUsed rho sigmaS c' beta)
  have hsPos : 0 < s := Real.exp_pos _
  have hsLe : s ≤ s' := Real.exp_le_exp.mpr hlogSigLe
  have hs'Pos : 0 < s' := lt_of_lt_of_le hsPos hsLe
  have hmaxSamplesLe : max 1 (dualDecisionalSamplesReal targetProb s) ≤
      max 1 (dualDecisionalSamplesReal targetProb s') := by
    by_cases htHalf : targetProb ≤ 1 / 2
    · have hnumNp : 2 * (-Real.log (2 - 2 * targetProb)) ≤ 0 := by
        have hge1 : 1 ≤ 2 - 2 * targetProb := by linarith
        have hlogNn : 0 ≤ Real.log (2 - 2 * targetProb) := Real.log_nonneg hge1
        linarith
      have hdenPos : 0 < -Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * s ^ 2)) := by
        have hnegExp : -4 * Real.pi ^ 2 * s ^ 2 < 0 := by
          have : 0 < 4 * Real.pi ^ 2 * s ^ 2 := by have := Real.pi_pos; positivity
          linarith
        have huPos : 0 < Real.exp (-4 * Real.pi ^ 2 * s ^ 2) := Real.exp_pos _
        have huLt1 : Real.exp (-4 * Real.pi ^ 2 * s ^ 2) < 1 := Real.exp_lt_one_iff.mpr hnegExp
        have hlogNeg : Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * s ^ 2)) < 0 :=
          Real.log_neg (by linarith) (by linarith)
        linarith
      have hdsNp : dualDecisionalSamplesReal targetProb s ≤ 0 := by
        unfold dualDecisionalSamplesReal
        exact div_nonpos_of_nonpos_of_nonneg hnumNp hdenPos.le
      rw [max_eq_left (by linarith : dualDecisionalSamplesReal targetProb s ≤ 1)]
      exact le_max_left 1 _
    · have htGtHalf : 1 / 2 < targetProb := not_le.mp htHalf
      have hnumNn : 0 ≤ 2 * (-Real.log (2 - 2 * targetProb)) := by
        have hlogNeg : Real.log (2 - 2 * targetProb) < 0 :=
          Real.log_neg (by linarith) (by linarith)
        linarith
      have hsSqLe : s ^ 2 ≤ s' ^ 2 := by nlinarith
      have hpi2Pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
      have hexpArgLe : -4 * Real.pi ^ 2 * s' ^ 2 ≤ -4 * Real.pi ^ 2 * s ^ 2 := by nlinarith
      have hexpArgNeg : -4 * Real.pi ^ 2 * s ^ 2 < 0 := by
        have hpos4 : 0 < 4 * Real.pi ^ 2 * s ^ 2 := by positivity
        linarith
      set u : ℝ := Real.exp (-4 * Real.pi ^ 2 * s ^ 2)
      set u' : ℝ := Real.exp (-4 * Real.pi ^ 2 * s' ^ 2)
      have hu'Pos : 0 < u' := Real.exp_pos _
      have hu'Le : u' ≤ u := Real.exp_le_exp.mpr hexpArgLe
      have huLt1 : u < 1 := Real.exp_lt_one_iff.mpr hexpArgNeg
      have hlog1Le : Real.log (1 - u) ≤ Real.log (1 - u') :=
        Real.log_le_log (by linarith) (by linarith)
      have hlog1'Neg : Real.log (1 - u') < 0 :=
        Real.log_neg (by linarith) (by linarith)
      have hdsLe : dualDecisionalSamplesReal targetProb s ≤
          dualDecisionalSamplesReal targetProb s' := by
        unfold dualDecisionalSamplesReal
        exact div_le_div_of_nonneg_left hnumNn (by linarith) (by linarith)
      exact max_le_max_left 1 hdsLe
  have hmReqLe : dualLog2SamplesReal targetProb s ≤ dualLog2SamplesReal targetProb s' := by
    unfold dualLog2SamplesReal
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) hmaxSamplesLe)
      (Real.log_pos (by norm_num)).le
  unfold dualLog2CostAmortizedReal
  exact log2AddReal_mono hmReqLe
    (add_le_add le_rfl (max_le_max_left 0 (sub_le_sub_right hmReqLe _)))

/-! ### Wave 24 — Modulus-Coupled (`∀ pMod ≥ 2`, `∀ rho ≥ 1`, All 31 Models) `DualMSLSCRot` Soundness -/

/-- Exact `log₂` cost model for `MS-LSC` + Ring-Rotational Dual Hybrid with a split-cost envelope
`max (kSplit · hMin) (kSplit · hEff - penalty)`. -/
def dualMSLSCRotPenLog2CostReal (model : RedCostModel)
    (n kLat mUsed beta ringDegree : ℕ)
    (hMin hEff penalty poolExp targetProb rho sigmaS c : ℝ) : ℝ :=
  let mReq : ℝ := dualLog2SamplesReal targetProb
    (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
  let rotBits : ℝ := Real.log ((max 1 ringDegree : ℕ) : ℝ) / Real.log 2
  let mRot : ℝ := max 0 (mReq - rotBits)
  let splitCost : ℝ := max (((n - kLat : ℕ) : ℝ) * hMin) (((n - kLat : ℕ) : ℝ) * hEff - penalty)
  let bkz : ℝ := log2CostReal model beta (kLat + mUsed)
  log2AddReal (mRot + splitCost) (bkz + max 0 (mRot - poolExp * (beta : ℝ)))

theorem dualMSLSCRotPenLog2CostReal_anti_poolExp
    {model : RedCostModel} {n kLat mUsed beta ringDegree : ℕ}
    {hMin hEff penalty p1 p2 targetProb rho sigmaS c : ℝ}
    (hple : p1 ≤ p2) :
    dualMSLSCRotPenLog2CostReal model n kLat mUsed beta ringDegree
        hMin hEff penalty p2 targetProb rho sigmaS c ≤
      dualMSLSCRotPenLog2CostReal model n kLat mUsed beta ringDegree
        hMin hEff penalty p1 targetProb rho sigmaS c := by
  unfold dualMSLSCRotPenLog2CostReal
  apply log2AddReal_mono le_rfl
  apply add_le_add le_rfl
  apply max_le_max le_rfl
  have hmul : p1 * (beta : ℝ) ≤ p2 * (beta : ℝ) :=
    mul_le_mul_of_nonneg_right hple (Nat.cast_nonneg _)
  linarith

/-- **Exact `log₂ 3 ≥ 1.584` Bound** (`2^198 < 3^125`). -/
theorem log2_three_ge_1584 : (1584 / 1000 : ℝ) ≤ Real.log 3 / Real.log 2 := by
  have hpow : ((2 : ℝ) ^ (198 : ℕ)) < ((3 : ℝ) ^ (125 : ℕ)) := by norm_num
  have hlog : 198 * Real.log 2 < 125 * Real.log 3 := by
    have h1 := Real.log_lt_log (by positivity) hpow
    simpa [Real.log_pow] using h1
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hln2]
  linarith

/-- **Modulus-Switching Rounding-Noise Additive Sample Complexity Lower Bound**:
Adding independent modulus-switching rounding variance `varRound ≥ 0` to `sigBase²` (`sigBase > 0`)
raises `dualLog2SamplesReal targetProb (√(sigBase² + varRound))` by at least
`(4 π² / ln 2) · varRound - 3 / 2` (and never decreases it) for all `targetProb ∈ [9/10, 1)`! -/
theorem dualLog2SamplesReal_add_varRound_lower
    {targetProb sigBase varRound : ℝ}
    (htLo : (9 / 10 : ℝ) ≤ targetProb) (htHi : targetProb < 1)
    (hsigPos : 0 < sigBase) (hvarNn : 0 ≤ varRound) :
    let sigEff := Real.sqrt (sigBase ^ 2 + varRound)
    dualLog2SamplesReal targetProb sigBase ≤ dualLog2SamplesReal targetProb sigEff ∧
    dualLog2SamplesReal targetProb sigBase + (4 * Real.pi ^ 2 / Real.log 2) * varRound - 3 / 2 ≤
      dualLog2SamplesReal targetProb sigEff := by
  intro sigEff
  have hpiPos : 0 < Real.pi := Real.pi_pos
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsigEffSq : sigEff ^ 2 = sigBase ^ 2 + varRound :=
    Real.sq_sqrt (by positivity)
  have hsigLeEff : sigBase ≤ sigEff := by
    rw [← Real.sqrt_sq hsigPos.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsigEffPos : 0 < sigEff := lt_of_lt_of_le hsigPos hsigLeEff
  set u : ℝ := Real.exp (-4 * Real.pi ^ 2 * sigBase ^ 2)
  set x : ℝ := 4 * Real.pi ^ 2 * varRound
  set v : ℝ := Real.exp (-x)
  have huPos : 0 < u := Real.exp_pos _
  have huLt1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hpiPos, sq_pos_of_pos hsigPos])
  have hxNn : 0 ≤ x := by positivity
  have hvPos : 0 < v := Real.exp_pos _
  have hvLe1 : v ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have huvEq : Real.exp (-4 * Real.pi ^ 2 * sigEff ^ 2) = u * v := by
    rw [hsigEffSq, ← Real.exp_add]
    congr 1; dsimp only [x]; ring
  have huvPos : 0 < u * v := mul_pos huPos hvPos
  have huvLt1 : u * v < 1 := by nlinarith
  have hnumPos : 0 < 2 * (-Real.log (2 - 2 * targetProb)) := by
    have hlt1 : 2 - 2 * targetProb < 1 := by linarith
    have hpos : 0 < 2 - 2 * targetProb := by linarith
    have hlogNeg : Real.log (2 - 2 * targetProb) < 0 := Real.log_neg hpos hlt1
    linarith
  have hlog1uNeg : Real.log (1 - u) < 0 := Real.log_neg (by linarith) (by linarith)
  have hlog1uvNeg : Real.log (1 - u * v) < 0 := Real.log_neg (by linarith) (by linarith)
  -- Weighted AM-GM at `1` and `1 - u`: `(1 - u)^v ≤ (1 - v) * 1 + v * (1 - u) = 1 - u * v`!
  have hconc : -Real.log (1 - u * v) ≤ v * (-Real.log (1 - u)) := by
    have hgm := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 - v by linarith) hvPos.le zero_le_one (show 0 ≤ 1 - u by linarith) (by ring : (1 - v) + v = 1)
    have hcomb : (1 - v) * 1 + v * (1 - u) = 1 - u * v := by ring
    rw [Real.one_rpow, one_mul, hcomb] at hgm
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) v) hgm
    rw [Real.log_rpow (by linarith)] at hlog
    linarith
  have hDge : (1 / v) * dualDecisionalSamplesReal targetProb sigBase ≤
      dualDecisionalSamplesReal targetProb sigEff := by
    unfold dualDecisionalSamplesReal
    rw [huvEq]
    have hden1 : 0 < -Real.log (1 - u) := by linarith
    have hden2 : 0 < -Real.log (1 - u * v) := by linarith
    have hstep1 :
        (1 / v) * (2 * (-Real.log (2 - 2 * targetProb)) / (-Real.log (1 - u))) =
          2 * (-Real.log (2 - 2 * targetProb)) / (v * (-Real.log (1 - u))) := by
      field_simp [hvPos.ne', hden1.ne']
    rw [hstep1]
    exact div_le_div_of_nonneg_left hnumPos.le hden2 hconc
  have hDmono : dualDecisionalSamplesReal targetProb sigBase ≤
      dualDecisionalSamplesReal targetProb sigEff := by
    have h1v : 1 ≤ 1 / v := (one_le_div hvPos).mpr hvLe1
    have hDbaseNn : 0 ≤ dualDecisionalSamplesReal targetProb sigBase := by
      unfold dualDecisionalSamplesReal
      exact div_nonneg hnumPos.le (by linarith)
    calc dualDecisionalSamplesReal targetProb sigBase
        = 1 * dualDecisionalSamplesReal targetProb sigBase := (one_mul _).symm
      _ ≤ (1 / v) * dualDecisionalSamplesReal targetProb sigBase :=
          mul_le_mul_of_nonneg_right h1v hDbaseNn
      _ ≤ dualDecisionalSamplesReal targetProb sigEff := hDge
  have hmonoLog : dualLog2SamplesReal targetProb sigBase ≤ dualLog2SamplesReal targetProb sigEff := by
    unfold dualLog2SamplesReal
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) (max_le_max_left 1 hDmono))
      hln2Pos.le
  refine ⟨hmonoLog, ?_⟩
  have hxDivEq : (4 * Real.pi ^ 2 / Real.log 2) * varRound = x / Real.log 2 := by
    dsimp only [x]; ring
  rw [hxDivEq]
  by_cases hD1 : 1 ≤ dualDecisionalSamplesReal targetProb sigBase
  · have hD1Eff : 1 ≤ dualDecisionalSamplesReal targetProb sigEff := le_trans hD1 hDmono
    have hmaxB : max 1 (dualDecisionalSamplesReal targetProb sigBase) =
        dualDecisionalSamplesReal targetProb sigBase := max_eq_right hD1
    have hmaxE : max 1 (dualDecisionalSamplesReal targetProb sigEff) =
        dualDecisionalSamplesReal targetProb sigEff := max_eq_right hD1Eff
    have hlogStep : Real.log (dualDecisionalSamplesReal targetProb sigBase) + x ≤
        Real.log (dualDecisionalSamplesReal targetProb sigEff) := by
      have h1vEq : 1 / v = Real.exp x := by
        dsimp only [v]; rw [one_div, ← Real.exp_neg, neg_neg]
      have hprodPos : 0 < (1 / v) * dualDecisionalSamplesReal targetProb sigBase :=
        mul_pos (one_div_pos.mpr hvPos) (lt_of_lt_of_le one_pos hD1)
      have hl := Real.log_le_log hprodPos hDge
      rw [h1vEq, Real.log_mul (Real.exp_pos x).ne' (lt_of_lt_of_le one_pos hD1).ne',
          Real.log_exp] at hl
      linarith
    have hdivStep :
        Real.log (dualDecisionalSamplesReal targetProb sigBase) / Real.log 2 + x / Real.log 2 ≤
          Real.log (dualDecisionalSamplesReal targetProb sigEff) / Real.log 2 := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right hlogStep hln2Pos.le
    unfold dualLog2SamplesReal
    rw [hmaxB, hmaxE]
    linarith
  · have hDlt1 : dualDecisionalSamplesReal targetProb sigBase ≤ 1 := (not_le.mp hD1).le
    have hbaseZero : dualLog2SamplesReal targetProb sigBase = 0 := by
      unfold dualLog2SamplesReal
      rw [max_eq_left hDlt1, Real.log_one, zero_div]
    rw [hbaseZero, zero_add]
    by_cases hx1 : x ≤ 1
    · have hln2Gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hleHalf : x / Real.log 2 - 3 / 2 ≤ 0 := by
        have h1 : x / Real.log 2 ≤ 1 / 0.693 := by
          rw [div_le_div_iff₀ hln2Pos (by norm_num : (0 : ℝ) < 0.693)]
          nlinarith
        linarith
      exact le_trans hleHalf (dualLog2SamplesReal_nonneg targetProb sigEff)
    · have hxGt1 : 1 < x := not_le.mp hx1
      have hvHalf : v ≤ 1 / 2 := by
        have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hexpX : (2 : ℝ) ≤ Real.exp x := le_trans hexp1 (Real.exp_le_exp.mpr hxGt1.le)
        dsimp only [v]
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le two_pos hexpX
      -- Weighted AM-GM at `1` and `1/2`: `(1/2)^(2v) ≤ (1 - 2v) * 1 + (2v) * (1/2) = 1 - v`!
      have hlogV : -Real.log (1 - v) ≤ (2 * Real.log 2) * v := by
        have hgm := Real.geom_mean_le_arith_mean2_weighted
          (show 0 ≤ 1 - 2 * v by linarith) (show 0 ≤ 2 * v by positivity) zero_le_one
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by ring : (1 - 2 * v) + 2 * v = 1)
        have hcomb : (1 - 2 * v) * 1 + 2 * v * (1 / 2 : ℝ) = 1 - v := by ring
        rw [Real.one_rpow, one_mul, hcomb] at hgm
        have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) (2 * v)) hgm
        rw [Real.log_rpow (by norm_num), one_div, Real.log_inv] at hlog
        linarith
      have hlogUVLe : -Real.log (1 - u * v) ≤ (2 * Real.log 2) * v := by
        have h1 : Real.log (1 - v) ≤ Real.log (1 - u * v) :=
          Real.log_le_log (by linarith) (by nlinarith)
        linarith
      have hnumGe : 2 * Real.log 2 ≤ 2 * (-Real.log (2 - 2 * targetProb)) := by
        have hle : 2 - 2 * targetProb ≤ 1 / 2 := by linarith
        have hlogLe : Real.log (2 - 2 * targetProb) ≤ Real.log (1 / 2 : ℝ) :=
          Real.log_le_log (by linarith) hle
        rw [one_div, Real.log_inv] at hlogLe
        linarith
      have hDeffGeExp : Real.exp x ≤ dualDecisionalSamplesReal targetProb sigEff := by
        unfold dualDecisionalSamplesReal
        rw [huvEq]
        have hdenPos : 0 < -Real.log (1 - u * v) := by linarith
        have h1vEq : Real.exp x = 1 / v := by
          dsimp only [v]; rw [one_div, ← Real.exp_neg, neg_neg]
        rw [h1vEq, le_div_iff₀ hdenPos]
        calc (1 / v) * (-Real.log (1 - u * v))
            ≤ (1 / v) * ((2 * Real.log 2) * v) :=
              mul_le_mul_of_nonneg_left hlogUVLe (one_div_nonneg.mpr hvPos.le)
          _ = 2 * Real.log 2 := by field_simp [hvPos.ne']
          _ ≤ 2 * (-Real.log (2 - 2 * targetProb)) := hnumGe
      have hmaxGe : Real.exp x ≤ max 1 (dualDecisionalSamplesReal targetProb sigEff) :=
        le_trans hDeffGeExp (le_max_right 1 _)
      have hlogGe : x / Real.log 2 ≤ dualLog2SamplesReal targetProb sigEff := by
        unfold dualLog2SamplesReal
        have hl := Real.log_le_log (Real.exp_pos x) hmaxGe
        rw [Real.log_exp] at hl
        exact div_le_div_of_nonneg_right hl hln2Pos.le
      linarith

/-- **Modulus-Coupled (`∀ pMod ≥ 2`, `∀ rho ≥ 1`) `MS-LSC` + Ring-Rotational Dual Hybrid Cost Model**:
Couples the quantization modulus `pMod ≥ 2` directly to BOTH:
1. Per-coordinate folded min-entropy: `min hMod2Real 1` at `pMod = 2` vs
   `min hModGe3Real (log₂ pMod)` for `pMod ≥ 3` (avoiding artificial `-1 ≡ +1 (mod 2)` folding
   on ternary / `B_η` secrets at `pMod ≥ 3`!), AND
2. Exact modulus-switching rounding-noise variance `kSplit · σ_s² / (12 · pMod²)` added to `σ_dual²`! -/
def dualMSLSCRotCoupledLog2CostReal (model : RedCostModel)
    (n kLat mUsed beta ringDegree pMod : ℕ)
    (hScale hMod2Real hModGe3Real poolExp targetProb rho sigmaS c : ℝ) : ℝ :=
  let kSplit : ℕ := n - kLat
  let hQuant : ℝ :=
    hScale * (if pMod = 2 then min hMod2Real 1 else min hModGe3Real (Real.log (pMod : ℝ) / Real.log 2))
  let sigBase : ℝ := Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)
  let varRound : ℝ := ((kSplit : ℝ) * sigmaS ^ 2) / (12 * ((pMod : ℝ) ^ 2))
  let sigEff : ℝ := Real.sqrt (sigBase ^ 2 + varRound)
  let mReq : ℝ := dualLog2SamplesReal targetProb sigEff
  let rotBits : ℝ := Real.log ((max 1 ringDegree : ℕ) : ℝ) / Real.log 2
  let mRot : ℝ := max 0 (mReq - rotBits)
  let bkz : ℝ := log2CostReal model beta (kLat + mUsed)
  log2AddReal (mRot + (kSplit : ℝ) * hQuant) (bkz + max 0 (mRot - poolExp * (beta : ℝ)))

theorem dualMSLSCRotCoupledLog2CostReal_mono_entropy
    {model : RedCostModel} {n kLat mUsed beta ringDegree pMod : ℕ}
    {hScale hMod2A hMod2B hModGe3A hModGe3B poolExp targetProb rho sigmaS c : ℝ}
    (hhScaleNn : 0 ≤ hScale) (h2 : hMod2A ≤ hMod2B) (h3 : hModGe3A ≤ hModGe3B) :
    dualMSLSCRotCoupledLog2CostReal model n kLat mUsed beta ringDegree pMod
        hScale hMod2A hModGe3A poolExp targetProb rho sigmaS c ≤
      dualMSLSCRotCoupledLog2CostReal model n kLat mUsed beta ringDegree pMod
        hScale hMod2B hModGe3B poolExp targetProb rho sigmaS c := by
  unfold dualMSLSCRotCoupledLog2CostReal
  apply log2AddReal_mono _ le_rfl
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hhScaleNn
  split_ifs
  · exact min_le_min h2 le_rfl
  · exact min_le_min h3 le_rfl

/-- Globally unbounded (`∀ β ≥ 40`, All 31 Models) soundness of `Dual.certifyDualMSLSCRotPenUnbounded`. -/
theorem certifyDualMSLSCRotPenAllModelsUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMinBits hEffBits penalty poolExp targetProb rhoMin : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hhMinPos : 0 < hMinBits) (hhEffPos : 0 < hEffBits) (hpenNn : 0 ≤ penalty)
    (hpoolNn : 0 ≤ poolExp)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1) (hrhoMin : 1 ≤ rhoMin)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotPenUnbounded rawParams model targetBits
      hMinBits hEffBits penalty poolExp targetProb kStep blockStep prec rhoMin = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hb40 : 40 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : (rhoMin : ℝ) ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
      (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  have hleLeft : ∀ a b : ℝ, a ≤ log2AddReal a b := fun a b => le_log2AddReal_fst a b
  have hleRight : ∀ a b : ℝ, b ≤ log2AddReal a b := fun a b => by
    have hcomm : log2AddReal a b = log2AddReal b a := by unfold log2AddReal; rw [add_comm]
    rw [hcomm]; exact le_log2AddReal_fst b a
  unfold Dual.certifyDualMSLSCRotPenUnbounded at hcert
  have hbadF : (decide (hMinBits ≤ 0) || decide (hEffBits ≤ 0) || decide (penalty < 0) ||
      decide (poolExp < 0) || decide (rhoMin < 1)) = false := by
    simp [not_le.mpr hhMinPos, not_le.mpr hhEffPos, not_lt.mpr hpenNn, not_lt.mpr hpoolNn, not_lt.mpr hrhoMin]
  rw [ite_eq_right (by simp [hbadF])] at hcert
  have hg : 2 ≤ p.q ∧ 0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 ≤ (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xs.stddevInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (Interval.log (Interval.divPos (Interval.mulRound (p.xs.stddevInterval p.n prec)
        (Interval.ofNat p.q) prec) (p.xe.stddevInterval (p.m.getD p.n) prec) prec) prec).lo := by
    unfold dualGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  set sigSI := p.xs.stddevInterval p.n prec
  set sigEI := p.xe.stddevInterval (p.m.getD p.n) prec
  have hsigBadF : (decide (sigSI.lo ≤ 0) || decide (sigEI.lo ≤ 0)) = false := by
    simp [not_le.mpr hg.2.2.2.1, not_le.mpr hg.2.2.2.2.1]
  change (if (decide (sigSI.lo ≤ 0) || decide (sigEI.lo ≤ 0)) = true then false else _) = true at hcert
  rw [ite_eq_right (by simp [hsigBadF])] at hcert
  have hsigS := stddevInterval_contains p.xs p.n prec hg.2.1
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.2.1
  have hcInt := (hsigS.mulRound (ofNat_contains p.q) prec).divPos hsigE hg.2.2.2.2.1 prec
  set cI := (sigSI.mulRound (ofNat p.q) prec).divPos sigEI prec
  set logCI := cI.log prec
  set logSigSI := sigSI.log prec
  set logRhoMin := if rhoMin ≤ 1 then point 0 else logRat rhoMin prec
  rw [ite_eq_right (not_le.mpr hg.2.2.2.2.2)] at hcert
  have hlogCLoPos : (0 : ℚ) < logCI.lo := hg.2.2.2.2.2
  have hcLoPos' : (0 : ℚ) < cI.lo := by
    by_contra hle
    have h0 : logCI = Interval.point 0 := by
      unfold logCI Interval.log
      rw [ite_eq_left (not_lt.mp hle)]
    rw [h0] at hlogCLoPos
    simp [Interval.point] at hlogCLoPos
  have hlogC : logCI.Contains (Real.log c) := by
    simpa [c, logCI, cI] using hcInt.log hcLoPos' prec
  have hlogCPos : 0 < Real.log c := lt_of_lt_of_le (by exact_mod_cast hlogCLoPos) hlogC.1
  have hlogSigS : logSigSI.Contains (Real.log sigmaS) := hsigS.log hg.2.2.2.1 prec
  have hhMinR : (0 : ℝ) < (hMinBits : ℝ) := by exact_mod_cast hhMinPos
  have hhEffR : (0 : ℝ) < (hEffBits : ℝ) := by exact_mod_cast hhEffPos
  have hpoolR : (0 : ℝ) ≤ (poolExp : ℝ) := by exact_mod_cast hpoolNn
  set rotDeg : ℕ := max 1 p.ringDegree
  set rotBitsHi : ℚ := if rotDeg ≤ 1 then 0 else max 0 ((ofNat rotDeg).log2 prec).hi
  have hrotLe : Real.log (rotDeg : ℝ) / Real.log 2 ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsHi]
    split_ifs with h1
    · have hEq : rotDeg = 1 := by omega
      rw [hEq]; simp
    · have hposQ : (0 : ℚ) < (rotDeg : ℚ) := by exact_mod_cast (show 0 < rotDeg by omega)
      have hlogR := (ofNat_contains rotDeg).log2 (by simpa [ofNat, point] using hposQ) prec
      exact le_trans hlogR.2 (by rw [Rat.cast_max]; exact le_max_right _ _)
  set maxSplitMin : ℕ := (ratCeil (max 0 (targetBits / hMinBits))).toNat
  set maxSplitEff : ℕ := (ratCeil (max 0 ((targetBits + penalty) / hEffBits))).toNat
  set maxSplitNat : ℕ := min maxSplitMin maxSplitEff
  set kStart : ℕ := if p.n > maxSplitNat then p.n - maxSplitNat else 0
  set kSpPrev : ℚ := ((p.n - (kStart - 1) : ℕ) : ℚ)
  set cutoffOk : Bool :=
    (kStart == 0) || decide (targetBits ≤ max (kSpPrev * hMinBits) (kSpPrev * hEffBits - penalty))
  by_cases hcutF : (!cutoffOk) = true
  · rw [ite_eq_left hcutF] at hcert; simp at hcert
  rw [ite_eq_right hcutF] at hcert
  have hcutT : cutoffOk = true := by simpa using hcutF
  -- Step 1: Handle `beta ≥ bCut` directly via `log2CostReal_ge_of_ge_unboundedBetaCutoff`!
  by_cases hbCut : model.unboundedBetaCutoff targetBits ≤ beta
  · have hbkz := log2CostReal_ge_of_ge_unboundedBetaCutoff model hbCut (kLat + mUsed)
    unfold dualMSLSCRotPenLog2CostReal
    have h2 : 0 ≤ max 0 (max 0 (dualLog2SamplesReal (targetProb : ℝ)
        (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
        Real.log (rotDeg : ℝ) / Real.log 2) - (poolExp : ℝ) * (beta : ℝ)) := le_max_left _ _
    exact le_trans (by linarith) (hleRight _ _)
  have hbLtCut : beta < model.unboundedBetaCutoff targetBits := not_le.mp hbCut
  -- Step 2: Handle `kLat < kStart` via `cutoffOk`!
  by_cases hkSmall : kLat < kStart
  · simp only [cutoffOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutT
    rcases hcutT with hks0 | htbSp
    · omega
    · have hspMono : (max (kSpPrev * hMinBits) (kSpPrev * hEffBits - penalty) : ℝ) ≤
          max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
              (((p.n - kLat : ℕ) : ℝ) * (hEffBits : ℝ) - (penalty : ℝ)) := by
        have hkLe : p.n - (kStart - 1) ≤ p.n - kLat := by omega
        have hkLeR : ((p.n - (kStart - 1) : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by exact_mod_cast hkLe
        simp only [kSpPrev, Rat.cast_natCast]
        exact max_le_max
          (mul_le_mul_of_nonneg_right hkLeR hhMinR.le)
          (by have := mul_le_mul_of_nonneg_right hkLeR hhEffR.le; linarith)
      unfold dualMSLSCRotPenLog2CostReal
      have h1 : (targetBits : ℝ) ≤ max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
          (((p.n - kLat : ℕ) : ℝ) * (hEffBits : ℝ) - (penalty : ℝ)) :=
        le_trans (by exact_mod_cast htbSp) hspMono
      have h2 : 0 ≤ max 0 (dualLog2SamplesReal (targetProb : ℝ)
          (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
          Real.log (rotDeg : ℝ) / Real.log 2) := le_max_left _ _
      exact le_trans (by linarith) (hleLeft _ _)
  have hkGeStart : kStart ≤ kLat := not_lt.mp hkSmall
  set bCut := model.unboundedBetaCutoff targetBits
  set bStep := max 1 blockStep
  set kSt := max 1 kStep
  set log2CLo := model.log2ProgressiveCLower prec
  set splitReal : ℝ := max (((p.n - kLat : ℕ) : ℝ) * (hMinBits : ℝ))
      (((p.n - kLat : ℕ) : ℝ) * (hEffBits : ℝ) - (penalty : ℝ))
  have hKBAtSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (bLo bHi mMin : ℕ) (mMaxOpt : Option ℕ)
      (logD : Interval) (d4fHi : ℚ),
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      kLo ≤ kLat → kLat ≤ kHi →
      (splitMin : ℝ) ≤ splitReal →
      mMin ≤ mUsed → (∀ M, mMaxOpt = some M → mUsed ≤ M) →
      Dual.checkMSLSCRotKBAt model targetBits rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI logD d4fHi kLo kHi splitMin bLo bHi mMin mMaxOpt prec = true →
      (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
        (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro kLo kHi splitMin bLo bHi mMin mMaxOpt logD d4fHi
      hb40' hblo hbhi hlogDC hd4f hkLo hkHi hsplitLe hmLo hmHiOpt hok
    unfold Dual.checkMSLSCRotKBAt at hok
    dsimp only at hok
    set bkzLo := Dual.dualCostBlockLower model log2CLo bLo bHi (kLo + mMin) d4fHi prec
    have hbkzLe : (bkzLo : ℝ) ≤ log2CostReal model beta (kLat + mUsed) :=
      dualCostBlockLower_sound model hb40' hblo hbhi (by omega) hd4f
    by_cases hbkz : targetBits ≤ bkzLo
    · unfold dualMSLSCRotPenLog2CostReal
      have h1 : (targetBits : ℝ) ≤ log2CostReal model beta (kLat + mUsed) :=
        le_trans (by exact_mod_cast hbkz) hbkzLe
      have h2 : 0 ≤ max 0 (max 0 (dualLog2SamplesReal (targetProb : ℝ)
          (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
          Real.log (rotDeg : ℝ) / Real.log 2) - (poolExp : ℝ) * (beta : ℝ)) := le_max_left _ _
      exact le_trans (by linarith) (hleRight _ _)
    rw [ite_eq_right hbkz] at hok
    have htotQ := of_decide_eq_true hok
    have hsigBound := dualLogSigmaMinBounded_rho_le (prec := prec) hkLo hkHi hm1 hmHiOpt
      hrhoMin hrho hlogCPos hlogSigS hlogC hlogDC
    set mReq := dualLog2SamplesReal (targetProb : ℝ) (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta))
    have hmSamplesLe : ((Dual.dualMinLog2Samples targetProb
        (Interval.add logRhoMin (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec)) prec).lo : ℝ) ≤ mReq := by
      refine dualMinLog2Samples_le htLo htHi (Real.exp_pos _) ?_
      rwa [Real.log_exp]
    set mRotQ : ℚ := max 0 ((Dual.dualMinLog2Samples targetProb
      (Interval.add logRhoMin (Dual.dualLogSigmaMinBounded kLo kHi mMaxOpt logSigSI logCI logD prec)) prec).lo - rotBitsHi)
    set mReqRot : ℝ := max 0 (mReq - Real.log (rotDeg : ℝ) / Real.log 2)
    have hmRotLe : (mRotQ : ℝ) ≤ mReqRot := by
      simp only [mRotQ, mReqRot, Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
      exact max_le_max le_rfl (by linarith)
    have hextraLe : ((max 0 (mRotQ - poolExp * (bHi : ℚ)) : ℚ) : ℝ) ≤
        max 0 (mReqRot - (poolExp : ℝ) * (beta : ℝ)) := by
      have hbR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hbhi
      have hmul : (poolExp : ℝ) * (beta : ℝ) ≤ (poolExp : ℝ) * (bHi : ℝ) :=
        mul_le_mul_of_nonneg_left hbR hpoolR
      simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
      exact max_le_max le_rfl (by linarith)
    set aQ : ℚ := mRotQ + splitMin
    set bQ : ℚ := bkzLo + max 0 (mRotQ - poolExp * (bHi : ℚ))
    have haddC := log2Add_contains (point_contains aQ) (point_contains bQ) prec
    have hmono := log2AddReal_mono
      (a₁ := (aQ : ℝ)) (a₂ := mReqRot + splitReal)
      (b₁ := (bQ : ℝ)) (b₂ := log2CostReal model beta (kLat + mUsed) + max 0 (mReqRot - (poolExp : ℝ) * (beta : ℝ)))
      (by simp only [aQ, Rat.cast_add]; linarith)
      (by simp only [bQ, Rat.cast_add]; linarith)
    unfold dualMSLSCRotPenLog2CostReal
    exact le_trans (le_trans (by exact_mod_cast htotQ) haddC.1) hmono
  have hKBSound : ∀ (kLo kHi : ℕ) (splitMin : ℚ) (bLo bHi : ℕ) (logD : Interval) (d4fHi : ℚ),
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      kLo ≤ kLat → kLat ≤ kHi →
      (splitMin : ℝ) ≤ splitReal →
      Dual.checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI logD d4fHi p.m kLo kHi splitMin bLo bHi prec = true →
      (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
        (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro kLo kHi splitMin bLo bHi logD d4fHi hb40' hblo hbhi hlogDC hd4f hkLo hkHi hsp hok
    unfold Dual.checkMSLSCRotKB at hok
    by_cases hfull : Dual.checkMSLSCRotKBAt model targetBits rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI logD d4fHi kLo kHi splitMin bLo bHi 1 p.m prec = true
    · exact hKBAtSound kLo kHi splitMin bLo bHi 1 p.m logD d4fHi hb40' hblo hbhi hlogDC hd4f hkLo hkHi hsp hm1 hmMax hfull
    · rw [ite_eq_right hfull] at hok
      dsimp only at hok
      set mRef := p.m.getD (max 2 kLo)
      set m1 := max 1 (mRef / 2)
      set m2 := max (m1 + 1) ((3 * mRef) / 4)
      simp only [Bool.and_eq_true] at hok
      by_cases hm_1 : mUsed ≤ m1
      · exact hKBAtSound kLo kHi splitMin bLo bHi 1 (some m1) logD d4fHi hb40' hblo hbhi hlogDC hd4f
          hkLo hkHi hsp hm1 (fun M hM => by injection hM with hEq; omega) hok.1.1
      · by_cases hm_2 : mUsed ≤ m2
        · exact hKBAtSound kLo kHi splitMin bLo bHi (m1 + 1) (some m2) logD d4fHi hb40' hblo hbhi hlogDC hd4f
            hkLo hkHi hsp (by omega) (fun M hM => by injection hM with hEq; omega) hok.1.2
        · exact hKBAtSound kLo kHi splitMin bLo bHi (m2 + 1) p.m logD d4fHi hb40' hblo hbhi hlogDC hd4f
            hkLo hkHi hsp (by omega) hmMax hok.2
  have hKBisectSound : ∀ (fuel bLo bHi kLo kHi : ℕ) (logD : Interval) (d4fHi : ℚ),
      40 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) → d4fReal beta ≤ (d4fHi : ℝ) →
      kLo ≤ kLat → kLat ≤ kHi →
      Dual.checkMSLSCRotPenKBisect model p.n targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI logD d4fHi p.m bLo bHi kLo kHi prec fuel = true →
      (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
        (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro fuel
    induction fuel with
    | zero =>
      intro bLo bHi kLo kHi logD d4fHi hb40' hblo hbhi hlogDC hd4f hkLo hkHi hok
      unfold Dual.checkMSLSCRotPenKBisect at hok
      dsimp only at hok
      set splitMin : ℚ := max (((p.n - kHi : ℕ) : ℚ) * hMinBits) (((p.n - kHi : ℕ) : ℚ) * hEffBits - penalty)
      have hsp : (splitMin : ℝ) ≤ splitReal := by
        have hkLeR : ((p.n - kHi : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by exact_mod_cast (show p.n - kHi ≤ p.n - kLat by omega)
        simp only [splitMin, splitReal, Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
        exact max_le_max (mul_le_mul_of_nonneg_right hkLeR hhMinR.le)
          (by have := mul_le_mul_of_nonneg_right hkLeR hhEffR.le; linarith)
      by_cases hts : targetBits ≤ splitMin
      · unfold dualMSLSCRotPenLog2CostReal
        have h1 : (targetBits : ℝ) ≤ splitReal := le_trans (by exact_mod_cast hts) hsp
        have h2 : 0 ≤ max 0 (dualLog2SamplesReal (targetProb : ℝ)
            (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
            Real.log (rotDeg : ℝ) / Real.log 2) := le_max_left _ _
        exact le_trans (by linarith) (hleLeft _ _)
      · rw [ite_eq_right hts] at hok
        exact hKBSound kLo kHi splitMin bLo bHi logD d4fHi hb40' hblo hbhi hlogDC hd4f hkLo hkHi hsp hok
    | succ f ih =>
      intro bLo bHi kLo kHi logD d4fHi hb40' hblo hbhi hlogDC hd4f hkLo hkHi hok
      unfold Dual.checkMSLSCRotPenKBisect at hok
      dsimp only at hok
      set splitMin : ℚ := max (((p.n - kHi : ℕ) : ℚ) * hMinBits) (((p.n - kHi : ℕ) : ℚ) * hEffBits - penalty)
      have hsp : (splitMin : ℝ) ≤ splitReal := by
        have hkLeR : ((p.n - kHi : ℕ) : ℝ) ≤ ((p.n - kLat : ℕ) : ℝ) := by exact_mod_cast (show p.n - kHi ≤ p.n - kLat by omega)
        simp only [splitMin, splitReal, Rat.cast_max, Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast]
        exact max_le_max (mul_le_mul_of_nonneg_right hkLeR hhMinR.le)
          (by have := mul_le_mul_of_nonneg_right hkLeR hhEffR.le; linarith)
      by_cases hts : targetBits ≤ splitMin
      · unfold dualMSLSCRotPenLog2CostReal
        have h1 : (targetBits : ℝ) ≤ splitReal := le_trans (by exact_mod_cast hts) hsp
        have h2 : 0 ≤ max 0 (dualLog2SamplesReal (targetProb : ℝ)
            (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
            Real.log (rotDeg : ℝ) / Real.log 2) := le_max_left _ _
        exact le_trans (by linarith) (hleLeft _ _)
      rw [ite_eq_right hts] at hok
      by_cases hkb : Dual.checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI logD d4fHi p.m kLo kHi splitMin bLo bHi prec = true
      · exact hKBSound kLo kHi splitMin bLo bHi logD d4fHi hb40' hblo hbhi hlogDC hd4f hkLo hkHi hsp hkb
      rw [ite_eq_right hkb] at hok
      by_cases hge : kLo ≥ kHi
      · rw [ite_eq_left hge] at hok; simp at hok
      rw [ite_eq_right hge] at hok
      have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
      by_cases hmid : kLat ≤ (kLo + kHi) / 2
      · exact ih bLo bHi kLo ((kLo + kHi) / 2) logD d4fHi hb40' hblo hbhi hlogDC hd4f hkLo hmid hL
      · exact ih bLo bHi ((kLo + kHi) / 2 + 1) kHi logD d4fHi hb40' hblo hbhi hlogDC hd4f (by omega) hkHi hR
  have hBetaBlockSound : ∀ (bLo bHi : ℕ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) → bLo ≤ beta → beta ≤ bHi →
      Dual.checkMSLSCRotPenBetaBlock model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI p.m kSt prec bLo bHi = true →
      (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
        (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro bLo bHi hbVal hblo hbhi hok
    have hb40' : 40 ≤ bLo := by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega
    unfold Dual.checkMSLSCRotPenBetaBlock at hok
    dsimp only at hok
    set d4fHi := (RedCostModel.d4fBlockUpper bLo bHi prec).hi
    have hd4f := d4fBlockUpper_ge_d4fReal hb40' hblo hbhi (prec := prec)
    by_cases hbkz0 : targetBits ≤ Dual.dualCostBlockLower model log2CLo bLo bHi (kStart + 1) d4fHi prec
    · have hbkzLe := dualCostBlockLower_sound model hb40' hblo hbhi (prec := prec) (dMin := kStart + 1) (d := kLat + mUsed) (by omega) hd4f
      unfold dualMSLSCRotPenLog2CostReal
      have h1 : (targetBits : ℝ) ≤ log2CostReal model beta (kLat + mUsed) :=
        le_trans (by exact_mod_cast hbkz0) hbkzLe
      have h2 : 0 ≤ max 0 (max 0 (dualLog2SamplesReal (targetProb : ℝ)
          (Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)) -
          Real.log (rotDeg : ℝ) / Real.log 2) - (poolExp : ℝ) * (beta : ℝ)) := le_max_left _ _
      exact le_trans (by linarith) (hleRight _ _)
    rw [ite_eq_right hbkz0] at hok
    set logD := logDeltaBlockInterval bLo bHi prec
    have hlogDC := logDeltaBlockInterval_contains hbVal hblo hbhi hprec
    by_cases hwide : Dual.checkMSLSCRotKB model targetBits rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI logD d4fHi p.m kStart p.n 0 bLo bHi prec = true
    · exact hKBSound kStart p.n 0 bLo bHi logD d4fHi hb40' hblo hbhi hlogDC hd4f hkGeStart hkLat
        (by
          simp only [Rat.cast_zero]
          exact le_trans (mul_nonneg (Nat.cast_nonneg (p.n - kLat)) hhMinR.le) (le_max_left _ _)) hwide
    rw [ite_eq_right hwide] at hok
    have hkLatPn : kLat ≤ p.n := hkLat
    have hLoopK : ∀ (rem kLo : ℕ),
        Dual.checkMSLSCRotPenLoopK model p.n targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI logD d4fHi p.m bLo bHi kSt prec kLo rem = true →
        kLo ≤ kLat → kLat < kLo + rem * kSt →
        (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
          (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro rem
      induction rem with
      | zero => intro kLo _ h1 h2; omega
      | succ m ih =>
        intro kLo hlk hk1 hk2
        unfold Dual.checkMSLSCRotPenLoopK at hlk
        rw [ite_eq_right (by omega : ¬ kLo > p.n)] at hlk
        dsimp only at hlk
        set kHi := min p.n (kLo + kSt - 1)
        cases hbi : Dual.checkMSLSCRotPenKBisect model p.n targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
            log2CLo logRhoMin logSigSI logCI logD d4fHi p.m bLo bHi kLo kHi prec 3 with
        | false => rw [hbi] at hlk; simp at hlk
        | true =>
          rw [hbi] at hlk
          simp only [↓reduceIte] at hlk
          by_cases hleHi : kLat ≤ kHi
          · exact hKBisectSound 3 bLo bHi kLo kHi logD d4fHi hb40' hblo hbhi hlogDC hd4f hk1 hleHi hbi
          · have hkHiEq : kHi = kLo + kSt - 1 := Nat.min_eq_right (by omega)
            exact ih (kHi + 1) hlk (by omega) (by
              have hkSt1 : 1 ≤ kSt := le_max_left 1 kStep
              have : (m + 1) * kSt = m * kSt + kSt := by ring
              omega)
    have hcovK : kLat < kStart + ((p.n + 1 - kStart + kSt - 1) / kSt) * kSt := by
      have hkStPos : 0 < kSt := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 kStep)
      have hdiv := Nat.div_add_mod (p.n + 1 - kStart + kSt - 1) kSt
      have hmod := Nat.mod_lt (p.n + 1 - kStart + kSt - 1) hkStPos
      have hcomm : kSt * ((p.n + 1 - kStart + kSt - 1) / kSt) = ((p.n + 1 - kStart + kSt - 1) / kSt) * kSt :=
        Nat.mul_comm _ _
      omega
    exact hLoopK _ kStart hok hkGeStart hcovK
  have hBetaBisectSound : ∀ (fuel bLo bHi : ℕ),
      41 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      Dual.checkMSLSCRotPenBetaBisect model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
        log2CLo logRhoMin logSigSI logCI p.m kSt prec bLo bHi fuel = true →
      (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
        (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro fuel
    induction fuel with
    | zero =>
      intro bLo bHi hb41 hblo hbhi hok
      unfold Dual.checkMSLSCRotPenBetaBisect at hok
      exact hBetaBlockSound bLo bHi (Or.inr hb41) hblo hbhi hok
    | succ f ih =>
      intro bLo bHi hb41 hblo hbhi hok
      unfold Dual.checkMSLSCRotPenBetaBisect at hok
      by_cases hblk : Dual.checkMSLSCRotPenBetaBlock model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI p.m kSt prec bLo bHi = true
      · exact hBetaBlockSound bLo bHi (Or.inr hb41) hblo hbhi hblk
      rw [ite_eq_right hblk] at hok
      by_cases hge : bLo ≥ bHi
      · rw [ite_eq_left hge] at hok; simp at hok
      rw [ite_eq_right hge] at hok
      have ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
      by_cases hmid : beta ≤ (bLo + bHi) / 2
      · exact ih bLo ((bLo + bHi) / 2) hb41 hblo hmid hL
      · exact ih ((bLo + bHi) / 2 + 1) bHi (by omega) (by omega) hbhi hR
  cases h40ok : Dual.checkMSLSCRotPenBetaBlock model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigSI logCI p.m kSt prec 40 40 with
  | false =>
    change (if (!Dual.checkMSLSCRotPenBetaBlock model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigSI logCI p.m kSt prec 40 40) = true then false else _) = true at hcert
    rw [h40ok] at hcert; simp at hcert
  | true =>
    change (if (!Dual.checkMSLSCRotPenBetaBlock model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
      log2CLo logRhoMin logSigSI logCI p.m kSt prec 40 40) = true then false else _) = true at hcert
    rw [h40ok] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hbeq40 : beta = 40
    · subst hbeq40
      exact hBetaBlockSound 40 40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl h40ok
    have hb41 : 41 ≤ beta := by omega
    rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
    have hLoopB : ∀ (rem b0 : ℕ), 41 ≤ b0 →
        Dual.checkMSLSCRotPenLoopB model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
          log2CLo logRhoMin logSigSI logCI p.m bCut bStep kSt prec b0 rem = true →
        b0 ≤ beta → beta < b0 + rem * bStep →
        (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
          (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
      intro rem
      induction rem with
      | zero => intro b0 _ _ h1 h2; omega
      | succ m ih =>
        intro b0 hb041 hlb hb1 hb2
        unfold Dual.checkMSLSCRotPenLoopB at hlb
        rw [ite_eq_right (by omega : ¬ b0 ≥ bCut)] at hlb
        dsimp only at hlb
        set bHi := min (bCut - 1) (b0 + bStep - 1)
        cases hbi : Dual.checkMSLSCRotPenBetaBisect model p.n kStart targetBits hMinBits hEffBits penalty rotBitsHi poolExp targetProb
            log2CLo logRhoMin logSigSI logCI p.m kSt prec b0 bHi 4 with
        | false => rw [hbi] at hlb; simp at hlb
        | true =>
          rw [hbi] at hlb
          simp only [↓reduceIte] at hlb
          by_cases hleHi : beta ≤ bHi
          · exact hBetaBisectSound 4 b0 bHi hb041 hb1 hleHi hbi
          · have hbHiEq : bHi = b0 + bStep - 1 := Nat.min_eq_right (by omega)
            exact ih (bHi + 1) (by omega) hlb (by omega) (by
              have hbStep1 : 1 ≤ bStep := le_max_left 1 blockStep
              have : (m + 1) * bStep = m * bStep + bStep := by ring
              omega)
    have hcovB : beta < 41 + ((bCut - 41 + bStep - 1) / bStep) * bStep := by
      have hbStPos : 0 < bStep := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 blockStep)
      have hdiv := Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
      have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) hbStPos
      have hcomm : bStep * ((bCut - 41 + bStep - 1) / bStep) = ((bCut - 41 + bStep - 1) / bStep) * bStep :=
        Nat.mul_comm _ _
      omega
    exact hLoopB _ 41 le_rfl hcert hb41 hcovB

/-- Truly unbounded (`∀ β ≥ 2`, `∀ rho ≥ 1`, ALL 31 Models) soundness of
`Dual.certifyDualMSLSCRotPenAllRhoTrulyUnbounded`. -/
theorem certifyDualMSLSCRotPenAllRhoAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMinBits hEffBits penalty maxPoolExp poolScale targetProb : ℚ}
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (hhMinPos : 0 < hMinBits) (hhEffPos : 0 < hEffBits) (hpenNn : 0 ≤ penalty)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotPenAllRhoTrulyUnbounded rawParams model targetBits
      hMinBits hEffBits penalty maxPoolExp poolScale targetProb kStep blockStep prec = true)
    {kLat beta mUsed : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (_hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : 1 ≤ rho) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
      (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ)
      (dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho)
      (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  have htruly : ∀ {poolExp rhoMin : ℚ}, 0 ≤ poolExp → 1 ≤ rhoMin → (rhoMin : ℝ) ≤ rho →
      Dual.certifyDualMSLSCRotPenTrulyUnbounded rawParams model targetBits
        hMinBits hEffBits penalty poolExp targetProb kStep blockStep prec rhoMin = true →
      (targetBits : ℝ) ≤ dualMSLSCRotPenLog2CostReal model p.n kLat mUsed beta p.ringDegree
        (hMinBits : ℝ) (hEffBits : ℝ) (penalty : ℝ) (poolExp : ℝ) (targetProb : ℝ) rho sigmaS c := by
    intro poolExp rhoMin hpoolNn hrhoMin hrhoGe htc
    obtain ⟨h40c, hsmc⟩ := Bool.and_eq_true_iff.mp htc
    by_cases h40 : 40 ≤ beta
    · exact certifyDualMSLSCRotPenAllModelsUnbounded_sound hprec hhMinPos hhEffPos hpenNn hpoolNn
        htLo htHi hrhoMin hguard h40c hkLat h40 hm1 hmMax hrhoGe
    · have hsm := certifyDualHybridSmallBeta_sound (beta := beta) hprec hhMinPos hhEffPos hpenNn
        htLo htHi hrhoMin hguard hsmc hkLat (by omega) hm1 hmMax hrhoGe
      simp only [↓reduceIte] at hsm
      unfold dualMSLSCRotPenLog2CostReal
      exact le_trans hsm (le_log2AddReal_fst _ _)
  unfold Dual.certifyDualMSLSCRotPenAllRhoTrulyUnbounded at hcert
  by_cases hbad : (decide (maxPoolExp < 0) || decide (poolScale < 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
  obtain ⟨hmaxNn, hscaleNn⟩ := hbad
  obtain ⟨htailOk, hsubsOk⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases hge : ((11547 / 10000 : ℚ) : ℝ) ≤ rho
  · have h1 := htruly hmaxNn (by norm_num) hge htailOk
    exact le_trans h1 (dualMSLSCRotPenLog2CostReal_anti_poolExp (min_le_left _ _))
  · obtain ⟨⟨rhoLo, rhoHi⟩, hmem, hlo1, hloRho, hrhoHi⟩ := rho_mem_dualRhoSubIntervals hrho (not_le.mp hge)
    have hsubOk := (List.all_eq_true.mp hsubsOk) (rhoLo, rhoHi) hmem
    dsimp only at hsubOk
    obtain ⟨hsubNn, hsubGe⟩ := dualSubPoolExpHi_nonneg_and_ge (prec := prec) hmaxNn hscaleNn hrho hrhoHi
    have h1 := htruly hsubNn hlo1 hloRho hsubOk
    exact le_trans h1 (dualMSLSCRotPenLog2CostReal_anti_poolExp hsubGe)

/-- **Unconditional Modulus-Coupled (`∀ pMod ≥ 2`, `∀ rho ≥ 1`, ALL 31 Models) Soundness of
`Dual.certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded`**:
Certifies across EVERY secret-split `kLat ≤ p.n`, EVERY blocksize `β ≥ 2`, EVERY sample count
`1 ≤ mUsed ≤ p.m`, EVERY short-vector factor `rho ≥ 1`, and **EVERY quantization modulus
`pMod ≥ 2`** (`pMod = 2` with its exact `kSplit · σ_s² / 48` rounding noise AND `∀ pMod ≥ 3`
preserving full `min H_∞(mod ≥ 3) (log₂ pMod)` entropy without artificial `-1 ≡ +1 (mod 2)`
collapse!) that `(targetBits : ℝ) ≤ dualMSLSCRotCoupledLog2CostReal ...`! -/
theorem certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits hMod2Bits hModGe3Bits hScale maxPoolExp poolScale targetProb : ℚ}
    {hMod2Real hModGe3Real : ℝ}
    (hh2Le : (hMod2Bits : ℝ) ≤ hMod2Real) (hhGe3Le : (hModGe3Bits : ℝ) ≤ hModGe3Real)
    {kStep blockStep prec : ℕ}
    (hprec : 8 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded rawParams model targetBits
      hMod2Bits hModGe3Bits hScale maxPoolExp poolScale targetProb kStep blockStep prec = true)
    {kLat beta mUsed pMod : ℕ} (hkLat : kLat ≤ (rawParams.normalize prec).n)
    (hb2 : 2 ≤ beta) (hm1 : 1 ≤ mUsed)
    (hmMax : ∀ M, (rawParams.normalize prec).m = some M → mUsed ≤ M)
    {rho : ℝ} (hrho : 1 ≤ rho) (hpMod : 2 ≤ pMod) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    (targetBits : ℝ) ≤ dualMSLSCRotCoupledLog2CostReal model p.n kLat mUsed beta p.ringDegree pMod
      (hScale : ℝ) hMod2Real hModGe3Real
      (dualEffectivePoolExpReal (maxPoolExp : ℝ) (poolScale : ℝ) rho)
      (targetProb : ℝ) rho sigmaS c := by
  intro p sigmaS sigmaE c
  unfold Dual.certifyDualMSLSCRotCoupledAllRhoAllModelsTrulyUnbounded at hcert
  by_cases hbad : (decide (hScale ≤ 0) || decide (hMod2Bits ≤ 0) || decide (hModGe3Bits ≤ 0) ||
      decide (maxPoolExp < 0) || decide (poolScale < 0)) = true
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad
  have hhScalePos : 0 < hScale := hbad.1.1.1.1
  have hh2Pos : 0 < hMod2Bits := hbad.1.1.1.2
  have hhGe3Pos : 0 < hModGe3Bits := hbad.1.1.2
  have hhScalePosR : (0 : ℝ) < (hScale : ℝ) := by exact_mod_cast hhScalePos
  dsimp only at hcert
  obtain ⟨hcert2, hcertGe3⟩ := Bool.and_eq_true_iff.mp hcert
  set rotDeg : ℕ := max 1 p.ringDegree
  set rotBitsHi : ℚ := if rotDeg ≤ 1 then 0 else max 0 ((ofNat rotDeg).log2 prec).hi
  set rotBits : ℝ := Real.log (rotDeg : ℝ) / Real.log 2
  have hrotNn : 0 ≤ rotBits := div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_left 1 p.ringDegree)))
    (Real.log_pos (by norm_num)).le
  have hrotLe : rotBits ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsHi, rotBits]
    split_ifs with h1
    · have hEq : rotDeg = 1 := by omega
      rw [hEq]; simp
    · have hposQ : (0 : ℚ) < (rotDeg : ℚ) := by exact_mod_cast (show 0 < rotDeg by omega)
      have hlogR := (ofNat_contains rotDeg).log2 (by simpa [ofNat, point] using hposQ) prec
      exact le_trans hlogR.2 (by rw [Rat.cast_max]; exact le_max_right _ _)
  set sigBase : ℝ := Real.exp (dualLogSigmaReal kLat mUsed rho sigmaS c beta)
  have hsigBasePos : 0 < sigBase := Real.exp_pos _
  set varRound : ℝ := (((p.n - kLat : ℕ) : ℝ) * sigmaS ^ 2) / (12 * ((pMod : ℝ) ^ 2))
  have hvarRoundNn : 0 ≤ varRound := by positivity
  set sigEff : ℝ := Real.sqrt (sigBase ^ 2 + varRound)
  have hsigLeEff : sigBase ≤ sigEff := by
    rw [← Real.sqrt_sq hsigBasePos.le]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmReqBaseLeEff : dualLog2SamplesReal (targetProb : ℝ) sigBase ≤
      dualLog2SamplesReal (targetProb : ℝ) sigEff := by
    unfold dualLog2SamplesReal dualDecisionalSamplesReal
    have htLoR : (1 / 2 : ℝ) < (targetProb : ℝ) := by
      have h : ((1 / 2 : ℚ) : ℝ) < (targetProb : ℝ) := by exact_mod_cast htLo
      norm_num at h; exact h
    have htHiR : (targetProb : ℝ) < 1 := by exact_mod_cast htHi
    have hnumNn : 0 ≤ 2 * (-Real.log (2 - 2 * (targetProb : ℝ))) := by
      have : Real.log (2 - 2 * (targetProb : ℝ)) < 0 := Real.log_neg (by linarith) (by linarith)
      linarith
    have hpi2Pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    have hsqLe : sigBase ^ 2 ≤ sigEff ^ 2 := by
      dsimp only [sigEff]; rw [Real.sq_sqrt (by positivity)]; linarith
    have hexpLe : Real.exp (-4 * Real.pi ^ 2 * sigEff ^ 2) ≤ Real.exp (-4 * Real.pi ^ 2 * sigBase ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hexpLt1 : Real.exp (-4 * Real.pi ^ 2 * sigBase ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_pos hsigBasePos])
    have hexpEffPos : 0 < Real.exp (-4 * Real.pi ^ 2 * sigEff ^ 2) := Real.exp_pos _
    have hlog1Le : Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * sigBase ^ 2)) ≤
        Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * sigEff ^ 2)) :=
      Real.log_le_log (by linarith) (by linarith)
    have hlog1Neg : Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * sigEff ^ 2)) < 0 :=
      Real.log_neg (by linarith) (by linarith)
    have hdsLe := div_le_div_of_nonneg_left hnumNn (by linarith : 0 < -Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * sigEff ^ 2)))
      (by linarith : -Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * sigEff ^ 2)) ≤
        -Real.log (1 - Real.exp (-4 * Real.pi ^ 2 * sigBase ^ 2)))
    exact div_le_div_of_nonneg_right
      (Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left 1 _)) (max_le_max_left 1 hdsLe))
      (Real.log_pos (by norm_num)).le
  refine le_trans ?_ (dualMSLSCRotCoupledLog2CostReal_mono_entropy hhScalePosR.le hh2Le hhGe3Le)
  by_cases hp2 : pMod = 2
  · -- Branch 1: `pMod = 2` (using `hcert2` + exact `p = 2` rounding variance `kSplit · σ_s² / 48`!)
    set h2Min : ℚ := hScale * min hMod2Bits 1
    have hh2MinPos : 0 < h2Min := mul_pos hhScalePos (lt_min hh2Pos zero_lt_one)
    set varSI := p.xs.varianceInterval p.n prec
    by_cases hroundOn : (decide ((9 / 10 : ℚ) ≤ targetProb) && decide (0 < varSI.lo)) = true
    · have hpairEq : (if (decide ((9 / 10 : ℚ) ≤ targetProb) && decide (0 < varSI.lo)) = true then
          (h2Min + (1186 / 1000 : ℚ) * varSI.lo, rotBitsHi + (3 / 2 : ℚ)) else (h2Min, 0)) =
          (h2Min + (1186 / 1000 : ℚ) * varSI.lo, rotBitsHi + (3 / 2 : ℚ)) := ite_eq_left hroundOn
      simp only [hpairEq] at hcert2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hroundOn
      obtain ⟨ht9, hvarLoPos⟩ := hroundOn
      have hh2EffPos : 0 < h2Min + (1186 / 1000 : ℚ) * varSI.lo := by positivity
      have hpenNn : (0 : ℚ) ≤ rotBitsHi + 3 / 2 := by
        have hrotHiNn : (0 : ℚ) ≤ rotBitsHi := by
          dsimp only [rotBitsHi]
          split_ifs
          · exact le_rfl
          · exact le_max_left _ _
        linarith
      have hpenRes := certifyDualMSLSCRotPenAllRhoAllModelsTrulyUnbounded_sound
        hprec hh2MinPos hh2EffPos hpenNn htLo htHi hguard hcert2 hkLat hb2 hm1 hmMax hrho
      refine le_trans hpenRes ?_
      unfold dualMSLSCRotPenLog2CostReal dualMSLSCRotCoupledLog2CostReal
      dsimp only
      rw [ite_eq_left hp2]
      have hvarC := varianceInterval_contains p.xs p.n prec
      have hvarGe : (varSI.lo : ℝ) ≤ sigmaS ^ 2 := by
        have hvarNn : 0 ≤ p.xs.varianceReal p.n :=
          le_trans (by exact_mod_cast hvarLoPos.le) hvarC.1
        have hsq : sigmaS ^ 2 = p.xs.varianceReal p.n := Real.sq_sqrt hvarNn
        rw [hsq]; exact hvarC.1
      have hpiConst : (1186 / 1000 : ℝ) ≤ (4 * Real.pi ^ 2 / Real.log 2) / 48 := by
        have hpiGt : (3.1415 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
        have hln2Lt : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]
        have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
        rw [div_div, le_div_iff₀ (by positivity)]
        nlinarith
      set rSlope : ℝ := (((1186 / 1000 : ℚ) * varSI.lo : ℚ) : ℝ)
      have hroundSlope : ((p.n - kLat : ℕ) : ℝ) * rSlope ≤
          (4 * Real.pi ^ 2 / Real.log 2) * varRound := by
        have hvarRoundEq : varRound = (((p.n - kLat : ℕ) : ℝ) * sigmaS ^ 2) / 48 := by
          dsimp only [varRound]; rw [hp2]; norm_num
        rw [hvarRoundEq]
        have h1 : (1186 / 1000 : ℝ) * (varSI.lo : ℝ) ≤ ((4 * Real.pi ^ 2 / Real.log 2) / 48) * sigmaS ^ 2 :=
          mul_le_mul hpiConst hvarGe (by exact_mod_cast hvarLoPos.le) (by positivity)
        have h2 := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg (p.n - kLat))
        have hcast : rSlope = (1186 / 1000 : ℝ) * (varSI.lo : ℝ) := by
          dsimp only [rSlope]; push_cast; rfl
        rw [hcast]; linarith
      have ht9R : (9 / 10 : ℝ) ≤ (targetProb : ℝ) := by
        have h : ((9 / 10 : ℚ) : ℝ) ≤ (targetProb : ℝ) := by exact_mod_cast ht9
        norm_num at h; exact h
      have hmBoost := (dualLog2SamplesReal_add_varRound_lower ht9R (by exact_mod_cast htHi)
        hsigBasePos hvarRoundNn).2
      set mBase := dualLog2SamplesReal (targetProb : ℝ) sigBase
      set mEff := dualLog2SamplesReal (targetProb : ℝ) sigEff
      have hmBaseNn : 0 ≤ mBase := dualLog2SamplesReal_nonneg _ _
      have hrotBaseLeEff : max 0 (mBase - rotBits) ≤ max 0 (mEff - rotBits) :=
        max_le_max_left 0 (by linarith)
      apply log2AddReal_mono
      · have hh2MinEq : (h2Min : ℝ) = (hScale : ℝ) * min (hMod2Bits : ℝ) 1 := by
          simp [h2Min, Rat.cast_mul, Rat.cast_min]
        have hbranch1 : max 0 (mBase - rotBits) + ((p.n - kLat : ℕ) : ℝ) * (h2Min : ℝ) ≤
            max 0 (mEff - rotBits) + ((p.n - kLat : ℕ) : ℝ) * ((hScale : ℝ) * min (hMod2Bits : ℝ) 1) := by
          rw [hh2MinEq]; linarith
        have hbranch2 : max 0 (mBase - rotBits) +
            (((p.n - kLat : ℕ) : ℝ) * ((h2Min + (1186 / 1000 : ℚ) * varSI.lo : ℚ) : ℝ) - ((rotBitsHi + 3 / 2 : ℚ) : ℝ)) ≤
            max 0 (mEff - rotBits) + ((p.n - kLat : ℕ) : ℝ) * ((hScale : ℝ) * min (hMod2Bits : ℝ) 1) := by
          have hcastEff : ((h2Min + (1186 / 1000 : ℚ) * varSI.lo : ℚ) : ℝ) = (h2Min : ℝ) + rSlope := by
            dsimp only [rSlope]; push_cast; rfl
          have hcastPen : ((rotBitsHi + 3 / 2 : ℚ) : ℝ) = (rotBitsHi : ℝ) + 3 / 2 := by push_cast; rfl
          rw [hcastEff, hcastPen, hh2MinEq]
          have hmEffBound : mBase + ((p.n - kLat : ℕ) : ℝ) * rSlope - 3 / 2 ≤ mEff := by linarith
          by_cases hmR : mBase ≤ rotBits
          · rw [max_eq_left (by linarith : mBase - rotBits ≤ 0)]
            have hmEffGe : ((p.n - kLat : ℕ) : ℝ) * rSlope - (rotBitsHi : ℝ) - 3 / 2 ≤ mEff - rotBits := by
              linarith
            have hmaxGe := le_trans hmEffGe (le_max_right 0 (mEff - rotBits))
            linarith
          · rw [max_eq_right (by linarith : 0 ≤ mBase - rotBits)]
            have hmEffGe : (mBase - rotBits) + ((p.n - kLat : ℕ) : ℝ) * rSlope - (rotBitsHi : ℝ) - 3 / 2 ≤
                mEff - rotBits := by linarith
            have hmaxGe := le_trans hmEffGe (le_max_right 0 (mEff - rotBits))
            linarith
        have hmaxComb : max 0 (mBase - rotBits) +
            max (((p.n - kLat : ℕ) : ℝ) * (h2Min : ℝ))
              (((p.n - kLat : ℕ) : ℝ) * ((h2Min + (1186 / 1000 : ℚ) * varSI.lo : ℚ) : ℝ) - ((rotBitsHi + 3 / 2 : ℚ) : ℝ)) ≤
            max 0 (mEff - rotBits) + ((p.n - kLat : ℕ) : ℝ) * ((hScale : ℝ) * min (hMod2Bits : ℝ) 1) := by
          rcases le_total (((p.n - kLat : ℕ) : ℝ) * (h2Min : ℝ))
            (((p.n - kLat : ℕ) : ℝ) * ((h2Min + (1186 / 1000 : ℚ) * varSI.lo : ℚ) : ℝ) - ((rotBitsHi + 3 / 2 : ℚ) : ℝ)) with h | h
          · rw [max_eq_right h]; exact hbranch2
          · rw [max_eq_left h]; exact hbranch1
        exact hmaxComb
      · exact add_le_add le_rfl (max_le_max_left 0 (sub_le_sub_right hrotBaseLeEff _))
    · have hpairEq : (if (decide ((9 / 10 : ℚ) ≤ targetProb) && decide (0 < varSI.lo)) = true then
          (h2Min + (1186 / 1000 : ℚ) * varSI.lo, rotBitsHi + (3 / 2 : ℚ)) else (h2Min, 0)) =
          (h2Min, 0) := ite_eq_right hroundOn
      simp only [hpairEq] at hcert2
      have hpenRes := certifyDualMSLSCRotPenAllRhoAllModelsTrulyUnbounded_sound
        hprec hh2MinPos hh2MinPos le_rfl htLo htHi hguard hcert2 hkLat hb2 hm1 hmMax hrho
      refine le_trans hpenRes ?_
      unfold dualMSLSCRotPenLog2CostReal dualMSLSCRotCoupledLog2CostReal
      dsimp only
      rw [ite_eq_left hp2]
      have hrotBaseLeEff : max 0 (dualLog2SamplesReal (targetProb : ℝ) sigBase - rotBits) ≤
          max 0 (dualLog2SamplesReal (targetProb : ℝ) sigEff - rotBits) :=
        max_le_max_left 0 (by linarith)
      have hh2MinEq : (h2Min : ℝ) = (hScale : ℝ) * min (hMod2Bits : ℝ) 1 := by
        simp [h2Min, Rat.cast_mul, Rat.cast_min]
      apply log2AddReal_mono
      · simp only [Rat.cast_zero, sub_zero, max_self, hh2MinEq]
        linarith
      · exact add_le_add le_rfl (max_le_max_left 0 (sub_le_sub_right hrotBaseLeEff _))
  · -- Branch 2: `pMod ≥ 3` (using `hcertGe3` with `min hModGe3Bits (1584 / 1000) ≤ min hModGe3Bits (log₂ pMod)`!)
    have hpGe3 : 3 ≤ pMod := by omega
    set hGe3Min : ℚ := hScale * min hModGe3Bits (1584 / 1000)
    have hhGe3MinPos : 0 < hGe3Min := mul_pos hhScalePos (lt_min hhGe3Pos (by norm_num))
    have hge3Res := certifyDualMSLSCRotAllRhoAllModelsTrulyUnbounded_sound
      hprec hhGe3MinPos htLo htHi hguard hcertGe3 hkLat hb2 hm1 hmMax hrho
    refine le_trans hge3Res ?_
    unfold dualMSLSCRotLog2CostReal dualMSLSCRotCoupledLog2CostReal
    dsimp only
    rw [ite_eq_right hp2]
    have hrotBaseLeEff : max 0 (dualLog2SamplesReal (targetProb : ℝ) sigBase - rotBits) ≤
        max 0 (dualLog2SamplesReal (targetProb : ℝ) sigEff - rotBits) :=
      max_le_max_left 0 (by linarith)
    have hlogPGe : (1584 / 1000 : ℝ) ≤ Real.log (pMod : ℝ) / Real.log 2 :=
      le_trans log2_three_ge_1584
        (div_le_div_of_nonneg_right (Real.log_le_log (by norm_num) (by exact_mod_cast hpGe3))
          (Real.log_pos (by norm_num)).le)
    have hhGe3LeQ : (hGe3Min : ℝ) ≤ (hScale : ℝ) * min (hModGe3Bits : ℝ) (Real.log (pMod : ℝ) / Real.log 2) := by
      simp only [hGe3Min, Rat.cast_mul, Rat.cast_min, Rat.cast_div, Rat.cast_ofNat]
      exact mul_le_mul_of_nonneg_left (min_le_min le_rfl hlogPGe) hhScalePosR.le
    apply log2AddReal_mono
    · have hmul := mul_le_mul_of_nonneg_left hhGe3LeQ (Nat.cast_nonneg (p.n - kLat))
      linarith
    · exact add_le_add le_rfl (max_le_max_left 0 (sub_le_sub_right hrotBaseLeEff _))

/-! ### Wave 25/26 (A11 & P2 #9) — Unconditional `progCGuard` Discharge (`prec ≥ 10`) & `hprog`-Free Corollaries -/

/-- **`hprog`-Free Bounded Classic Dual Security Certificate Soundness Across ALL 31 `RedCostModel`s
(`prec ≥ 10`)**: -/
theorem certifyDualLowerBound_allModels_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBound rawParams model targetBits maxBeta targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c :=
  certifyDualLowerBound_allModels_sound hprec htLo htHi hguard (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Bounded Dual Hybrid / MATZOV Security Certificate Soundness Across ALL 31 `RedCostModel`s
(`prec ≥ 10`)**: -/
theorem certifyDualHybridLowerBound_allModels_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits perCoordSplitBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBound rawParams model targetBits maxBeta
      perCoordSplitBits targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridLowerBound_allModels_sound hprec htLo htHi hguard (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Bounded Classic Dual Soundness Across ALL 27 `d`-Monotone Models (`prec ≥ 10`)**: -/
theorem certifyDualLowerBound_linearSlope_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlin : 0 < model.linearSlopeLower)
    {targetBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualLowerBound rawParams model targetBits maxBeta targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ beta mUsed : ℕ, ∀ rho : ℝ,
      40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualLog2CostReal model p.n mUsed beta (targetProb : ℝ) rho sigmaS c :=
  certifyDualLowerBound_linearSlope_sound hlin hprec htLo htHi hguard (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Bounded Dual Hybrid Soundness Across ALL 27 `d`-Monotone Models (`prec ≥ 10`)**: -/
theorem certifyDualHybridLowerBound_linearSlope_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlin : 0 < model.linearSlopeLower)
    {targetBits perCoordSplitBits targetProb : ℚ} {maxBeta prec : ℕ}
    (hprec : 10 ≤ prec)
    (htLo : (1 / 2 : ℚ) < targetProb) (htHi : targetProb < 1)
    (hguard : dualGuard rawParams prec = true)
    (hcert : Dual.certifyDualHybridLowerBound rawParams model targetBits maxBeta
      perCoordSplitBits targetProb prec = true) :
    let p := rawParams.normalize prec
    let sigmaS := p.xs.stddevReal p.n
    let sigmaE := p.xe.stddevReal (p.m.getD p.n)
    let c := sigmaS * (p.q : ℝ) / sigmaE
    ∀ kLat beta mUsed : ℕ, ∀ rho : ℝ,
      kLat ≤ p.n → 40 ≤ beta → beta ≤ maxBeta → 1 ≤ mUsed → 1 ≤ rho →
      (targetBits : ℝ) ≤ dualHybridLog2CostReal model p.n kLat mUsed beta
        (perCoordSplitBits : ℝ) (targetProb : ℝ) rho sigmaS c :=
  certifyDualHybridLowerBound_linearSlope_sound hlin hprec htLo htHi hguard (RedCostModel.progCGuard_eq_true model hprec) hcert

end

end FormalProof4FHE.LWE.Estimator
