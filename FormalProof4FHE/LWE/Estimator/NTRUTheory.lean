/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.NTRU
public import FormalProof4FHE.LWE.Estimator.ParametersTheory
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
public import FormalProof4FHE.LWE.Estimator.PrimalHybridTheory
public import FormalProof4FHE.LWE.Estimator.SimulatorTheory
public import FormalProof4FHE.LWE.Estimator.GuessTheory
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Formal Soundness and Security Certificate Theorems for NTRU

This module formalizes the exact continuous real-valued homogeneous NTRU attack models and
proves end-to-end kernel-certified unbounded lower-bound soundness theorems across ALL 31
`RedCostModel`s for `FormalProof4FHE.LWE.Estimator.NTRU`:

1. **Exact Real Homogeneous NTRU Model**:
   `NTRURealParams`, `NTRURealParams.ofNTRUParams`, `logVol`, `lhs`, `rhs`, `succeeds`,
   `rhsLiNguyen`, `succeedsLiNguyen`, `rhsGSAFreeMordell`, `ntruBddSucceedsReal`,
   `ntruDsdThresholdReal`, `ntruDsdSucceedsReal`.
2. **Core Algebraic & Geometric Theorems**:
   - `ntru_homogeneous_logVol_diff`: exact log-volume difference `Real.log (q / τ)` between
     homogeneous NTRU and Kannan-embedded LWE at fixed `d`.
   - `ntru_usvp_iff_quad_nonneg`: exact quadratic equivalence for homogeneous NTRU uSVP.
   - `ntru_dslLogVolCirculant_eq`: exact closed-form identity connecting `DSL_logvol_circulant`
     and `[AC:DucWoe21]` Lemma 4.4.
   - `ntru_dslLogVolMatrix_mono_sigmasq`: monotonicity of `DSL_logvol_matrix` in `σ²`.
   - `ntru_normal_form_swap_preserves_product`: swapping `xs`/`xe` preserves `σ_s · σ_e` and
     inverts Bai-Galbraith scaling `ξ ↦ 1 / ξ`.
   - `ntru_bdd_iff_quad_nonneg`: exact concave quadratic equivalence for homogeneous NTRU BDD.
   - `ntru_dsd_iff_margin_nonpos`: exact algebraic reduction of DSD threshold to linear margin.
3. **Top-Level Kernel-Certified Soundness Theorems (ALL 31 `RedCostModel`s)**:
   - `NTRU.certifyUSVPUnbounded_sound`
   - `NTRU.certifyUSVPProvableProfileUnbounded_sound`
   - `NTRU.certifyUSVPProvableProfileUnbounded_gsaFree_sound`
   - `NTRU.certifyBDDUnbounded_sound`
   - `NTRU.certifyDSDUnbounded_sound`
-/

namespace FormalProof4FHE.LWE.Estimator.NTRU

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.Interval

noncomputable section

/-! ### 1. Exact Real-Valued Homogeneous NTRU Mathematical Model -/

/-- Exact real homogeneous NTRU parameters (`Vol(Λ_d) = q^{d-n} ξ^n`, `d ∈ [n, 2n]`). -/
structure NTRURealParams where
  n : ℕ
  q : ℕ
  sigmaE : ℝ
  sigmaS : ℝ
  xi : ℝ
  hn : 1 ≤ n
  hq : 2 ≤ q
  hSigmaE : 0 < sigmaE
  hSigmaS : 0 < sigmaS
  hXi : 0 < xi

/-- Unpack `precomputeGuard rawParams prec = true` into exact positivity invariants. -/
theorem precomputeGuard_unpack {rawParams : NTRUParams} {prec : ℕ}
    (hguard : precomputeGuard rawParams prec = true) :
    let p := rawParams.normalize prec
    let lwe := p.toLWEParams
    1 ≤ p.n ∧ 2 ≤ p.q ∧
    0 < (p.xe.varianceInterval p.effectiveM prec).lo ∧
    0 < (p.xs.varianceInterval p.n prec).lo ∧
    0 < (p.xe.stddevInterval p.effectiveM prec).lo ∧
    0 < (lwe.xiInterval prec).lo ∧
    lwe.xiSoundGuard prec = true := by
  intro p lwe
  unfold precomputeGuard at hguard
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
  refine ⟨hguard.1.1.1.1.1.1, hguard.1.1.1.1.1.2, hguard.1.1.1.1.2,
    hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, ?_⟩
  unfold LWEParams.xiSoundGuard
  exact hguard.2

/-- Construct the exact real `NTRURealParams` corresponding to `rawParams` (normalized). -/
def NTRURealParams.ofNTRUParams (rawParams : NTRUParams) (prec : ℕ)
    (hguard : precomputeGuard rawParams prec = true) : NTRURealParams :=
  let p := rawParams.normalize prec
  let lwe := p.toLWEParams
  have hg := precomputeGuard_unpack hguard
  have hsigE : 0 < p.xe.stddevReal p.effectiveM :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.1)
      (stddevInterval_contains p.xe p.effectiveM prec hg.2.2.1.le).1
  have hvarS : 0 < p.xs.varianceReal p.n :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.1)
      (varianceInterval_contains p.xs p.n prec).1
  have hsigS : 0 < p.xs.stddevReal p.n := by
    unfold NoiseDist.stddevReal
    exact Real.sqrt_pos.mpr hvarS
  have hxi : 0 < lwe.xiReal := by
    have hxiC : (lwe.xiInterval prec).Contains lwe.xiReal :=
      xiInterval_contains (p := lwe) (prec := prec)
        (by simpa [lwe, NTRUParams.toLWEParams] using hg.2.2.1.le)
        (by simpa [lwe, NTRUParams.toLWEParams] using hg.2.2.2.1.le)
        hg.2.2.2.2.2.2
    exact lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.2.1) hxiC.1
  { n := p.n
    q := p.q
    sigmaE := p.xe.stddevReal p.effectiveM
    sigmaS := p.xs.stddevReal p.n
    xi := lwe.xiReal
    hn := hg.1
    hq := hg.2.1
    hSigmaE := hsigE
    hSigmaS := hsigS
    hXi := hxi }

/-- Exact homogeneous NTRU lattice log-volume `ln det(Λ_d) = (d - n) ln q + n ln ξ`. -/
def NTRURealParams.logVol (P : NTRURealParams) (d : ℕ) : ℝ :=
  ((d - P.n : ℕ) : ℝ) * Real.log (P.q : ℝ) + (P.n : ℝ) * Real.log P.xi

/-- Exact homogeneous NTRU uSVP left-hand side `(1 / 2) ln(β σ_e²)`. -/
def NTRURealParams.lhs (P : NTRURealParams) (beta : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log ((beta : ℝ) * P.sigmaE ^ 2)

/-- Exact homogeneous NTRU uSVP right-hand side under GSA:
`(2 β - d - 1) ln δ(β) + ((d - n) ln q + n ln ξ) / d`. -/
def NTRURealParams.rhs (P : NTRURealParams) (beta d : ℕ) : ℝ :=
  logDeltaReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) + P.logVol d / (d : ℝ)

/-- Continuous homogeneous NTRU GSA uSVP success predicate. -/
def NTRURealParams.succeeds (P : NTRURealParams) (beta d : ℕ) : Prop :=
  P.lhs beta ≤ P.rhs beta d

/-- Exact homogeneous NTRU uSVP right-hand side under the provable Blichfeldt–Stirling / Li–Nguyen RHF. -/
def NTRURealParams.rhsLiNguyen (P : NTRURealParams) (beta d : ℕ) : ℝ :=
  logDeltaLiNguyenReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) + P.logVol d / (d : ℝ)

/-- Continuous homogeneous NTRU Blichfeldt–Stirling / Li–Nguyen uSVP success predicate. -/
def NTRURealParams.succeedsLiNguyen (P : NTRURealParams) (beta d : ℕ) : Prop :=
  P.lhs beta ≤ P.rhsLiNguyen beta d

/-- Worst-case GSA-free BKZ/Mordell tail-block lower bound `logVol / d - (d - β) ln δ_LN(β)`. -/
def NTRURealParams.rhsGSAFreeMordell (P : NTRURealParams) (beta d : ℕ) : ℝ :=
  P.logVol d / (d : ℝ) - ((d - beta : ℕ) : ℝ) * logDeltaLiNguyenReal beta

/-- General homogeneous NTRU uSVP quadratic `d · (rhs(δ, β, d) - lhs(β)) = a d² + b d + c`. -/
def ntruQuadEval (P : NTRURealParams) (logD : ℝ) (beta : ℕ) (d : ℝ) : ℝ :=
  (-logD) * d ^ 2 +
    ((2 * (beta : ℝ) - 1) * logD + Real.log (P.q : ℝ) - P.lhs beta) * d +
    (P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ))

/-- Exact real homogeneous NTRU BDD projected log-volume (NO Kannan `τ`!). -/
def ntruBddLogProjVolReal (d n q beta svpDim : ℕ) (xi : ℝ) : ℝ :=
  ∑ j ∈ Finset.Ico (d - svpDim) d, gsaLogNormReal d n q beta xi none j

/-- Exact real homogeneous NTRU BDD success predicate under GSA (`svp_dim = η`). -/
def ntruBddSucceedsReal (d n q beta svpDim : ℕ) (xi sigmaE : ℝ) : Prop :=
  bddLhsReal sigmaE svpDim ≤ logGHReal svpDim (ntruBddLogProjVolReal d n q beta svpDim xi)

/-- Concrete rational approximation of Euler-Mascheroni constant `γ` enclosed by `eulerGammaInterval`. -/
def ntruEulerGammaReal : ℝ := (5772156649015329 / 10000000000000000 : ℝ)

theorem eulerGammaInterval_contains_default :
    eulerGammaInterval.Contains ntruEulerGammaReal := by
  unfold eulerGammaInterval ntruEulerGammaReal Contains
  norm_num

private lemma log_one_add_div_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    (2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7 ≤
      Real.log ((1 + u) / (1 - u)) - 2 * u ∧
    Real.log ((1 + u) / (1 - u)) - 2 * u ≤
      (2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7 +
        (2 / 9 : ℝ) * u ^ 9 / (1 - u ^ 2) := by
  have h1pu : 0 < 1 + u := by linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  rw [Real.log_div h1pu.ne' h1mu.ne']
  constructor
  · set f : ℝ → ℝ := fun t =>
      Real.log (1 + t) - Real.log (1 - t) - 2 * t -
        ((2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5 + (2 / 7 : ℝ) * t ^ 7)
    have hfDeriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt f (2 * t ^ 8 / (1 - t ^ 2)) t := by
      intro t ht
      have hpt : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hmt : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpt
      have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_sub (1 : ℝ)).log hmt
      have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hd4 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
        have h := ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))
        convert h using 1; ring
      have hd5 : HasDerivAt (fun s : ℝ => (2 / 5 : ℝ) * s ^ 5) (2 * t ^ 4) t := by
        have h := ((hasDerivAt_pow 5 t).const_mul (2 / 5 : ℝ))
        convert h using 1; ring
      have hd6 : HasDerivAt (fun s : ℝ => (2 / 7 : ℝ) * s ^ 7) (2 * t ^ 6) t := by
        have h := ((hasDerivAt_pow 7 t).const_mul (2 / 7 : ℝ))
        convert h using 1; ring
      have hcomb := ((hd1.sub hd2).sub hd3).sub ((hd4.add hd5).add hd6)
      convert hcomb using 1
      have h1mt2 : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [hpt, hmt, h1mt2]; ring
    have hmono : MonotoneOn f (Set.Icc (0 : ℝ) u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hfDeriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hfDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem := interior_subset ht
        rw [(hfDeriv t hmem).deriv]
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
        exact div_nonneg (by positivity) h1mt2.le
    have h0 : f 0 ≤ f u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hf0 : f 0 = 0 := by simp [f]
    dsimp only [f] at h0; linarith
  · set g : ℝ → ℝ := fun t =>
      ((2 / 3 : ℝ) * t ^ 3 + (2 / 5 : ℝ) * t ^ 5 + (2 / 7 : ℝ) * t ^ 7 +
        (2 / 9 : ℝ) * t ^ 9 / (1 - u ^ 2)) -
      (Real.log (1 + t) - Real.log (1 - t) - 2 * t)
    have hgDeriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt g (2 * t ^ 8 * (u ^ 2 - t ^ 2) / ((1 - u ^ 2) * (1 - t ^ 2))) t := by
      intro t ht
      have hpt : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hmt : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
      have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add (1 : ℝ)).log hpt
      have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).const_sub (1 : ℝ)).log hmt
      have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
      have hd4 : HasDerivAt (fun s : ℝ => (2 / 3 : ℝ) * s ^ 3) (2 * t ^ 2) t := by
        have h := ((hasDerivAt_pow 3 t).const_mul (2 / 3 : ℝ))
        convert h using 1; ring
      have hd5 : HasDerivAt (fun s : ℝ => (2 / 5 : ℝ) * s ^ 5) (2 * t ^ 4) t := by
        have h := ((hasDerivAt_pow 5 t).const_mul (2 / 5 : ℝ))
        convert h using 1; ring
      have hd6 : HasDerivAt (fun s : ℝ => (2 / 7 : ℝ) * s ^ 7) (2 * t ^ 6) t := by
        have h := ((hasDerivAt_pow 7 t).const_mul (2 / 7 : ℝ))
        convert h using 1; ring
      have hd7 : HasDerivAt (fun s : ℝ => (2 / 9 : ℝ) * s ^ 9 / (1 - u ^ 2))
          (2 * t ^ 8 / (1 - u ^ 2)) t := by
        have h := (((hasDerivAt_pow 9 t).const_mul (2 / 9 : ℝ)).div_const (1 - u ^ 2))
        convert h using 1; ring
      have hcomb := (((hd4.add hd5).add hd6).add hd7).sub ((hd1.sub hd2).sub hd3)
      convert hcomb using 1
      have h1mt2 : (1 : ℝ) - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
      field_simp [hpt, hmt, h1mt2, h1mu2.ne']; ring
    have hmono : MonotoneOn g (Set.Icc (0 : ℝ) u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact fun t ht => (hgDeriv t ht).continuousAt.continuousWithinAt
      · exact fun t ht => (hgDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem := interior_subset ht
        rw [(hgDeriv t hmem).deriv]
        have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
        have hu2ge : 0 ≤ u ^ 2 - t ^ 2 := by nlinarith [hmem.1, hmem.2]
        exact div_nonneg (by positivity) (mul_pos h1mu2 h1mt2).le
    have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at h0; dsimp only [g] at h0; linarith

private def emMidHi (k : ℕ) : ℝ :=
  (harmonic k : ℝ) - Real.log ((k : ℝ) + 1 / 2) -
    1 / (24 * ((k : ℝ) + 1 / 2) ^ 2) + 7 / (960 * ((k : ℝ) + 1 / 2) ^ 4)

private def emMidLo (k : ℕ) : ℝ :=
  emMidHi k - 31 / (8064 * ((k : ℝ) + 1 / 2) ^ 6)

private lemma emMid_step {k : ℕ} (hk : 1 ≤ k) :
    emMidHi (k + 1) ≤ emMidHi k ∧ emMidLo k ≤ emMidLo (k + 1) := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  set u : ℝ := 1 / (2 * ((k : ℝ) + 1))
  have huPos : 0 < u := by dsimp only [u]; positivity
  have huLt1 : u < 1 := by dsimp only [u]; rw [div_lt_one (by linarith)]; linarith
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  set s : ℝ := u ^ 2
  have hsPos : 0 < s := sq_pos_of_pos huPos
  have hsLt1 : s < 1 := by dsimp only [s]; nlinarith
  have h1ms : 0 < 1 - s := by linarith
  have h1mu2 : (1 : ℝ) - u ^ 2 ≠ 0 := by dsimp only [s] at h1ms; linarith
  have hx1 : (k : ℝ) + 1 / 2 = (1 - u) / (2 * u) := by
    dsimp only [u]; field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]; ring
  have hx2 : ((k + 1 : ℕ) : ℝ) + 1 / 2 = (1 + u) / (2 * u) := by
    push_cast; dsimp only [u]; field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]
  have hlogDiff : Real.log (((k + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((k : ℝ) + 1 / 2) =
      Real.log ((1 + u) / (1 - u)) := by
    rw [hx1, hx2, ← Real.log_div (div_pos h1pu (by linarith)).ne' (div_pos h1mu (by linarith)).ne']
    congr 1; field_simp [huPos.ne', h1mu.ne']
  have hharm : (harmonic (k + 1) : ℝ) - (harmonic k : ℝ) = 2 * u := by
    rw [harmonic_succ]; push_cast
    dsimp only [u]; field_simp [show (k : ℝ) + 1 ≠ 0 by linarith]; ring
  obtain ⟨hlogLo, hlogHi⟩ := log_one_add_div_sub_bounds huPos.le huLt1
  have hhiDiff : emMidHi k - emMidHi (k + 1) =
      (Real.log ((1 + u) / (1 - u)) - 2 * u) +
        (-(2 / 3 : ℝ) * u ^ 3 / (1 - s) ^ 2 + (14 / 15 : ℝ) * u ^ 5 * (1 + s) / (1 - s) ^ 4) := by
    unfold emMidHi
    have h1 : (harmonic k : ℝ) - (harmonic (k + 1) : ℝ) = -(2 * u) := by linarith
    have h2 : Real.log (((k + 1 : ℕ) : ℝ) + 1 / 2) - Real.log ((k : ℝ) + 1 / 2) =
        Real.log ((1 + u) / (1 - u)) := hlogDiff
    have h3 : 1 / (24 * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 2) - 1 / (24 * ((k : ℝ) + 1 / 2) ^ 2) =
        -(2 / 3 : ℝ) * u ^ 3 / (1 - s) ^ 2 := by
      rw [hx1, hx2]; dsimp only [s]; field_simp [huPos.ne', h1mu.ne', h1pu.ne', h1mu2]; ring
    have h4 : 7 / (960 * ((k : ℝ) + 1 / 2) ^ 4) - 7 / (960 * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 4) =
        (14 / 15 : ℝ) * u ^ 5 * (1 + s) / (1 - s) ^ 4 := by
      rw [hx1, hx2]; dsimp only [s]; field_simp [huPos.ne', h1mu.ne', h1pu.ne', h1mu2]; ring
    linarith
  have hterm6 : 31 / (8064 * ((k : ℝ) + 1 / 2) ^ 6) - 31 / (8064 * (((k + 1 : ℕ) : ℝ) + 1 / 2) ^ 6) =
      (31 / 126 : ℝ) * u ^ 7 * (12 + 40 * s + 12 * s ^ 2) / (1 - s) ^ 6 := by
    rw [hx1, hx2]; dsimp only [s]; field_simp [huPos.ne', h1mu.ne', h1pu.ne', h1mu2]; ring
  constructor
  · have hpoly : 0 ≤ ((2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7) +
        (-(2 / 3 : ℝ) * u ^ 3 / (1 - s) ^ 2 + (14 / 15 : ℝ) * u ^ 5 * (1 + s) / (1 - s) ^ 4) := by
      have hid : ((2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7) +
          (-(2 / 3 : ℝ) * u ^ 3 / (1 - s) ^ 2 + (14 / 15 : ℝ) * u ^ 5 * (1 + s) / (1 - s) ^ 4) =
          u ^ 3 * s ^ 2 * ((62 / 21 - 148 / 105 * s) + s ^ 2 * (82 / 105 - 26 / 35 * s) +
            2 / 7 * s ^ 4) / (1 - s) ^ 4 := by
        dsimp only [s]; field_simp [h1mu2]; ring
      rw [hid]
      have hp1 : 0 ≤ 62 / 21 - 148 / 105 * s := by linarith
      have hp2 : 0 ≤ 82 / 105 - 26 / 35 * s := by linarith
      positivity
    linarith
  · have hloDiff : emMidLo (k + 1) - emMidLo k =
        -(emMidHi k - emMidHi (k + 1)) +
          (31 / 126 : ℝ) * u ^ 7 * (12 + 40 * s + 12 * s ^ 2) / (1 - s) ^ 6 := by
      unfold emMidLo; linarith
    have hpoly : 0 ≤ -((2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7 +
          (2 / 9 : ℝ) * u ^ 9 / (1 - s)) -
        (-(2 / 3 : ℝ) * u ^ 3 / (1 - s) ^ 2 + (14 / 15 : ℝ) * u ^ 5 * (1 + s) / (1 - s) ^ 4) +
        (31 / 126 : ℝ) * u ^ 7 * (12 + 40 * s + 12 * s ^ 2) / (1 - s) ^ 6 := by
      have hid : -((2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7 +
            (2 / 9 : ℝ) * u ^ 9 / (1 - s)) -
          (-(2 / 3 : ℝ) * u ^ 3 / (1 - s) ^ 2 + (14 / 15 : ℝ) * u ^ 5 * (1 + s) / (1 - s) ^ 4) +
          (31 / 126 : ℝ) * u ^ 7 * (12 + 40 * s + 12 * s ^ 2) / (1 - s) ^ 6 =
          u ^ 3 * s ^ 3 * ((254 / 15 - 112 / 45 * s) + s ^ 2 * (94 / 63 - 104 / 315 * s) +
            s ^ 4 * (64 / 315 - 4 / 63 * s)) / (1 - s) ^ 6 := by
        dsimp only [s]; field_simp [h1mu2]; ring
      rw [hid]
      have hp1 : 0 ≤ 254 / 15 - 112 / 45 * s := by linarith
      have hp2 : 0 ≤ 94 / 63 - 104 / 315 * s := by linarith
      have hp3 : 0 ≤ 64 / 315 - 4 / 63 * s := by linarith
      positivity
    have hlogHi' : Real.log ((1 + u) / (1 - u)) - 2 * u ≤
        (2 / 3 : ℝ) * u ^ 3 + (2 / 5 : ℝ) * u ^ 5 + (2 / 7 : ℝ) * u ^ 7 + (2 / 9 : ℝ) * u ^ 9 / (1 - s) :=
      hlogHi
    linarith

private lemma tendsto_emMidHi :
    Filter.Tendsto emMidHi Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1 / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h1).congr (fun k => by simp [one_div])
  have hlogDiff : Filter.Tendsto (fun k : ℕ => Real.log (((k : ℝ) + 1 / 2) / (k : ℝ))) Filter.atTop (nhds 0) := by
    have hinvK : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) / (k : ℝ)) Filter.atTop (nhds 0) := by
      have h := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
      simpa [div_eq_mul_inv] using h
    have hrat : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1 / 2) / (k : ℝ)) Filter.atTop (nhds 1) := by
      have hadd := (tendsto_const_nhds (x := (1 : ℝ))).add hinvK
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      field_simp [hkPos.ne']
    simpa [Function.comp_def, Real.log_one] using (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hrat
  have ht2 : Filter.Tendsto (fun k : ℕ => 1 / (24 * ((k : ℝ) + 1 / 2) ^ 2)) Filter.atTop (nhds 0) := by
    have h := ((hinv.pow 2).const_mul (1 / 24 : ℝ))
    simpa [div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h
  have ht4 : Filter.Tendsto (fun k : ℕ => 7 / (960 * ((k : ℝ) + 1 / 2) ^ 4)) Filter.atTop (nhds 0) := by
    have h := ((hinv.pow 4).const_mul (7 / 960 : ℝ))
    simpa [div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h
  have hcomb := ((Real.tendsto_eulerMascheroniSeq'.sub hlogDiff).sub ht2).add ht4
  rw [sub_zero, sub_zero, add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkNe : k ≠ 0 := by omega
  unfold emMidHi Real.eulerMascheroniSeq'
  rw [ite_eq_right hkNe, Real.log_div (by linarith) hkPos.ne']
  ring

private lemma tendsto_emMidLo :
    Filter.Tendsto emMidLo Filter.atTop (nhds Real.eulerMascheroniConstant) := by
  have hinv : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1 / 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => (k : ℝ) + 1 / 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact (tendsto_inv_atTop_zero.comp h1).congr (fun k => by simp [one_div])
  have ht6 : Filter.Tendsto (fun k : ℕ => 31 / (8064 * ((k : ℝ) + 1 / 2) ^ 6)) Filter.atTop (nhds 0) := by
    have h := ((hinv.pow 6).const_mul (31 / 8064 : ℝ))
    simpa [div_eq_mul_inv, mul_pow, mul_comm, mul_left_comm, mul_assoc] using h
  have h := tendsto_emMidHi.sub ht6
  rw [sub_zero] at h
  exact h

/-- **Certified Enclosure of the True Mathlib Euler–Mascheroni Constant (`Real.eulerMascheroniConstant`)**:
Proves `eulerGammaInterval.Contains Real.eulerMascheroniConstant` using midpoint Euler–Maclaurin
monotone bracketing at `k = 20` and certified `Interval.logRat (41 / 2) 44`! -/
theorem eulerGammaInterval_contains_true :
    eulerGammaInterval.Contains Real.eulerMascheroniConstant := by
  have hle : ∀ m : ℕ, emMidLo 20 ≤ emMidLo (20 + m) ∧ emMidHi (20 + m) ≤ emMidHi 20 := by
    intro m
    induction m with
    | zero => exact ⟨le_rfl, le_rfl⟩
    | succ j ih =>
      have hst := emMid_step (k := 20 + j) (by omega)
      have hadd : 20 + (j + 1) = (20 + j) + 1 := by omega
      rw [hadd]
      exact ⟨le_trans ih.1 hst.2, le_trans hst.1 ih.2⟩
  have hshift : Filter.Tendsto (fun m : ℕ => 20 + m) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by omega⟩
  have hloGamma : emMidLo 20 ≤ Real.eulerMascheroniConstant :=
    ge_of_tendsto (tendsto_emMidLo.comp hshift) (Filter.Eventually.of_forall fun m => (hle m).1)
  have hhiGamma : Real.eulerMascheroniConstant ≤ emMidHi 20 :=
    le_of_tendsto (tendsto_emMidHi.comp hshift) (Filter.Eventually.of_forall fun m => (hle m).2)
  have hH20 : (harmonic 20 : ℝ) = (55835135 / 15519504 : ℝ) := by
    have hq : harmonic 20 = (55835135 / 15519504 : ℚ) := by
      simp only [harmonic_succ, harmonic_zero]; norm_num
    rw [hq]; norm_num
  have hlogEq : Real.log ((20 : ℝ) + 1 / 2) =
      30 * Real.log ((1 + (1 / 31 : ℝ)) / (1 - (1 / 31 : ℝ))) +
      22 * Real.log ((1 + (1 / 49 : ℝ)) / (1 - (1 / 49 : ℝ))) +
      13 * Real.log ((1 + (1 / 161 : ℝ)) / (1 - (1 / 161 : ℝ))) +
      Real.log ((1 + (1 / 81 : ℝ)) / (1 - (1 / 81 : ℝ))) := by
    have hprod : ((20 : ℝ) + 1 / 2) =
        ((1 + (1 / 31 : ℝ)) / (1 - (1 / 31 : ℝ))) ^ (30 : ℕ) *
        ((1 + (1 / 49 : ℝ)) / (1 - (1 / 49 : ℝ))) ^ (22 : ℕ) *
        ((1 + (1 / 161 : ℝ)) / (1 - (1 / 161 : ℝ))) ^ (13 : ℕ) *
        ((1 + (1 / 81 : ℝ)) / (1 - (1 / 81 : ℝ))) := by norm_num
    rw [hprod,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hb31 := log_one_add_div_sub_bounds (u := 1 / 31) (by norm_num) (by norm_num)
  have hb49 := log_one_add_div_sub_bounds (u := 1 / 49) (by norm_num) (by norm_num)
  have hb161 := log_one_add_div_sub_bounds (u := 1 / 161) (by norm_num) (by norm_num)
  have hb81 := log_one_add_div_sub_bounds (u := 1 / 81) (by norm_num) (by norm_num)
  have hlogLo : (302042488614 / 100000000000 : ℝ) ≤ Real.log ((20 : ℝ) + 1 / 2) := by
    rw [hlogEq]; norm_num at hb31 hb49 hb161 hb81 ⊢; linarith [hb31.1, hb49.1, hb161.1, hb81.1]
  have hlogHi : Real.log ((20 : ℝ) + 1 / 2) ≤ (302042488615 / 100000000000 : ℝ) := by
    rw [hlogEq]; norm_num at hb31 hb49 hb161 hb81 ⊢; linarith [hb31.2, hb49.2, hb161.2, hb81.2]
  unfold eulerGammaInterval Contains
  constructor
  · have hnum : ((5772156649 / 10000000000 : ℚ) : ℝ) ≤ emMidLo 20 := by
      unfold emMidLo emMidHi; rw [hH20]; norm_num at hlogLo hlogHi ⊢; linarith
    exact le_trans hnum hloGamma
  · have hnum : emMidHi 20 ≤ ((5772156650 / 10000000000 : ℚ) : ℝ) := by
      unfold emMidHi; rw [hH20]; norm_num at hlogLo hlogHi ⊢; linarith
    exact le_trans hhiGamma hnum

/-- Exact half-integer Gauss digamma function `ψ(m / 2)` for `m ≥ 1`:
- Even `m = 2 k`: `ψ(k) = -γ + ∑_{j = 1}^{k - 1} 1 / j`
- Odd `m = 2 k + 1`: `ψ(k + 1/2) = -γ - 2 ln 2 + ∑_{j = 0}^{k - 1} 2 / (2 j + 1)`. -/
def digammaHalfIntReal (m : ℕ) (γ : ℝ) : ℝ :=
  if m % 2 = 0 then
    -γ + ∑ j ∈ Finset.Ico 1 (m / 2), (1 : ℝ) / (j : ℝ)
  else
    -γ - 2 * Real.log 2 + ∑ j ∈ Finset.range (m / 2), (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)

/-- Exact real `PrimalDSD.DSL_logvol_matrix(n, sigmasq)`. -/
def dslLogVolMatrixReal (n : ℕ) (sigmasq γ : ℝ) : ℝ :=
  (n : ℝ) * (Real.log sigmasq + Real.log 2 + digammaHalfIntReal (2 * n) γ) / 2 +
    (∑ i ∈ Finset.range n,
      (digammaHalfIntReal (2 * n - i) γ - digammaHalfIntReal (2 * n) γ)) / 2

/-- Exact real `PrimalDSD.DSL_logvol_circulant(n, sigmasq)` (`lambda0 + lambdai`). -/
def dslLogVolCirculantReal (n : ℕ) (sigmasq γ : ℝ) : ℝ :=
  (Real.log 2 - γ + Real.log (n : ℝ) + Real.log sigmasq) / 2 +
    ((n - 1 : ℕ) : ℝ) * (1 - γ + Real.log (n : ℝ) + Real.log sigmasq) / 2

/-- Exact real `PrimalDSD.proj_logloss` sum with conservative primitivity floor `-1`
(`∑_{d=2}^∞ ζ'(d)/ζ(d) ≈ -0.6305 > -1`):
`dsdPrimitivityFloor + (1 / 2) ∑_{l = k + 1}^n (ψ(l / 2) - ψ((n + l) / 2))`. -/
def dsdProjLossReal (n k : ℕ) (γ : ℝ := Real.eulerMascheroniConstant) : ℝ :=
  (dsdPrimitivityFloor : ℝ) +
    (1 / 2 : ℝ) * ∑ l ∈ Finset.Ioc k n, (digammaHalfIntReal l γ - digammaHalfIntReal (n + l) γ)

/-- Dispatch exact real dense-sublattice log-volume by `NTRUType`:
`.matrix` uses `dslLogVolMatrixReal`, while `.circulant`/`.fixed` use `dslLogVolCirculantReal`. -/
def dslLogVolForTypeReal (ntruType : NTRUType) (n : ℕ) (sigmasq γ : ℝ) : ℝ :=
  match ntruType with
  | .matrix => dslLogVolMatrixReal n sigmasq γ
  | .circulant | .fixed => dslLogVolCirculantReal n sigmasq γ

/-- Exact real projected dense-sublattice GH vector log-norm in `PrimalDSD` (`[AC:DucWoe21]` Claim 3.1
volume threshold with exact half-integer digamma projection loss + conservative primitivity floor `-1`):
`logGH(k, dslLogVol(ntruType) - ∑_{j = n+k}^{2n-1} ℓ_j + projLoss(n, k, γ)) + (1 / 2) ln(β / (n + k))`. -/
def ntruDsdThresholdReal (n q beta k : ℕ) (xi sigmaS : ℝ)
    (γ : ℝ := Real.eulerMascheroniConstant) (ntruType : NTRUType := .circulant) : ℝ :=
  let sufGSA : ℝ := -(((n : ℝ) ^ 2 - (k : ℝ) ^ 2) * logDeltaReal beta) +
    (((n : ℝ) - (k : ℝ)) / 2) * (Real.log (q : ℝ) + Real.log xi)
  let lnVolK : ℝ := dslLogVolForTypeReal ntruType n (sigmaS ^ 2) γ - sufGSA + dsdProjLossReal n k γ
  logGHReal k lnVolK + (1 / 2 : ℝ) * Real.log ((beta : ℝ) / ((n + k : ℕ) : ℝ))

/-- BKZ-`β` GSA Gram-Schmidt log-norm at the DSD insertion index `κ = n + k - β` in dimension `2 n`:
`ℓ_{n+k-β} = (2 β - 2 k - 1) ln δ(β) + (ln q + ln ξ) / 2`. -/
def ntruDsdGsoReal (q beta k : ℕ) (xi : ℝ) : ℝ :=
  (2 * (beta : ℝ) - 2 * (k : ℝ) - 1) * logDeltaReal beta + (Real.log (q : ℝ) + Real.log xi) / 2

/-- Real-valued `[AC:DucWoe21]` Claim 3.1 DSD volume-threshold trigger condition at `(β, k)` for a
given `NTRUType` (defaults to true `Real.eulerMascheroniConstant` and `.circulant`). -/
def ntruDsdSucceedsReal (n q beta k : ℕ) (xi sigmaS : ℝ)
    (γ : ℝ := Real.eulerMascheroniConstant) (ntruType : NTRUType := .circulant) : Prop :=
  ntruDsdThresholdReal n q beta k xi sigmaS γ ntruType ≤ ntruDsdGsoReal q beta k xi

/-! ### 2. Core Algebraic & Geometric Theorems -/

/-- **Exact Log-Volume Difference Theorem (Homogeneous NTRU vs. Kannan-Embedded LWE)**:
At any fixed dimension `d ≥ n + 1`, the homogeneous NTRU lattice `Vol = q^{d-n} ξ^n` exceeds the
Kannan-embedded LWE lattice `Vol = q^{d-n-1} ξ^n τ` by `Real.log (q / τ)`! -/
theorem ntru_homogeneous_logVol_diff (P : NTRURealParams) (τ : ℝ) (hτ : 0 < τ)
    (d : ℕ) (hd : P.n + 1 ≤ d) :
    P.logVol d -
      (Real.log τ + (P.n : ℝ) * Real.log P.xi + ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) =
      Real.log ((P.q : ℝ) / τ) := by
  have hqPos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast (show 0 < P.q by have := P.hq; omega)
  unfold NTRURealParams.logVol
  have hsub1 : ((d - P.n : ℕ) : ℝ) = (d : ℝ) - (P.n : ℝ) := Nat.cast_sub (by omega)
  have hsub2 : ((d - P.n - 1 : ℕ) : ℝ) = (d : ℝ) - (P.n : ℝ) - 1 := by
    have heq : d - P.n - 1 = d - (P.n + 1) := by omega
    rw [heq, Nat.cast_sub hd, Nat.cast_add, Nat.cast_one]; ring
  rw [hsub1, hsub2, Real.log_div hqPos.ne' hτ.ne']
  ring

/-- **General Homogeneous NTRU Quadratic Equivalence**:
For any `logD : ℝ` and `d ≥ P.n`, `P.lhs β ≤ logD * (2β - d - 1) + P.logVol d / d` holds iff
`0 ≤ ntruQuadEval P logD β d`. -/
theorem ntru_usvp_iff_quad_nonneg_gen (P : NTRURealParams) (logD : ℝ) (beta d : ℕ) (hd : P.n ≤ d) :
    P.lhs beta ≤ logD * (2 * (beta : ℝ) - (d : ℝ) - 1) + P.logVol d / (d : ℝ) ↔
      0 ≤ ntruQuadEval P logD beta (d : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by
    have := P.hn
    exact_mod_cast (show 0 < d by omega)
  unfold NTRURealParams.logVol ntruQuadEval
  rw [Nat.cast_sub hd]
  have hEq : (d : ℝ) * (logD * (2 * (beta : ℝ) - (d : ℝ) - 1) +
      (((d : ℝ) - (P.n : ℝ)) * Real.log (P.q : ℝ) + (P.n : ℝ) * Real.log P.xi) / (d : ℝ) -
      P.lhs beta) =
      (-logD) * (d : ℝ) ^ 2 +
        ((2 * (beta : ℝ) - 1) * logD + Real.log (P.q : ℝ) - P.lhs beta) * (d : ℝ) +
        (P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ)) := by
    field_simp [hdPos.ne']
    ring
  constructor
  · intro h
    have hdiff : 0 ≤ logD * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (((d : ℝ) - (P.n : ℝ)) * Real.log (P.q : ℝ) + (P.n : ℝ) * Real.log P.xi) / (d : ℝ) -
        P.lhs beta := by linarith
    have hmul := mul_nonneg hdPos.le hdiff
    linarith
  · intro h
    have hmul : 0 ≤ (d : ℝ) * (logD * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (((d : ℝ) - (P.n : ℝ)) * Real.log (P.q : ℝ) + (P.n : ℝ) * Real.log P.xi) / (d : ℝ) -
        P.lhs beta) := by linarith
    have hdiff := nonneg_of_mul_nonneg_right hmul hdPos
    linarith

/-- **Exact Quadratic Equivalence Theorem for Homogeneous NTRU uSVP**:
For any `d ≥ P.n`, `P.succeeds β d ↔ 0 ≤ ntruQuadEval P (logDeltaReal β) β d`. -/
theorem ntru_usvp_iff_quad_nonneg (P : NTRURealParams) (beta d : ℕ) (hd : P.n ≤ d) :
    P.succeeds beta d ↔ 0 ≤ ntruQuadEval P (logDeltaReal beta) beta (d : ℝ) :=
  ntru_usvp_iff_quad_nonneg_gen P (logDeltaReal beta) beta d hd

/-- **Closed-Form Identity for Circulant Dense-Sublattice Log-Volume (`[AC:DucWoe21]` Lemma 4.4)**:
Proves exact equality between `PrimalDSD.DSL_logvol_circulant`, the compact form
`(n / 2) (ln n + ln σ² - γ) + (ln 2 + (n - 1)) / 2`, and Lemma 4.4's
`(n / 2) (ln(2 n σ²) - γ) + ((n - 1) / 2) (1 - ln 2)`. -/
theorem ntru_dslLogVolCirculant_eq (n : ℕ) (hn : 1 ≤ n) (sigmasq γ : ℝ) (hs : 0 < sigmasq) :
    dslLogVolCirculantReal n sigmasq γ =
      ((n : ℝ) / 2) * (Real.log (n : ℝ) + Real.log sigmasq - γ) +
        (Real.log 2 + ((n - 1 : ℕ) : ℝ)) / 2 ∧
    dslLogVolCirculantReal n sigmasq γ =
      ((n : ℝ) / 2) * (Real.log (2 * (n : ℝ) * sigmasq) - γ) +
        (((n - 1 : ℕ) : ℝ) / 2) * (1 - Real.log 2) := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hlogProd : Real.log (2 * (n : ℝ) * sigmasq) =
      Real.log 2 + Real.log (n : ℝ) + Real.log sigmasq := by
    rw [Real.log_mul (by positivity) hs.ne', Real.log_mul (by norm_num) hnPos.ne']
  unfold dslLogVolCirculantReal
  rw [hsub, hlogProd]
  constructor <;> ring

/-- **Monotonicity of Matrix Dense-Sublattice Log-Volume in `σ²`**:
`dslLogVolMatrixReal n sigmasq γ` is monotone increasing in `sigmasq > 0`. -/
theorem ntru_dslLogVolMatrix_mono_sigmasq (n : ℕ) {s₁ s₂ : ℝ} (γ : ℝ)
    (hs₁ : 0 < s₁) (hle : s₁ ≤ s₂) :
    dslLogVolMatrixReal n s₁ γ ≤ dslLogVolMatrixReal n s₂ γ := by
  unfold dslLogVolMatrixReal
  have hlog : Real.log s₁ ≤ Real.log s₂ := Real.log_le_log hs₁ hle
  have hnNn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

/-- **Normal-Form Secret/Error Swap Invariance Theorem**:
Swapping `(σ_s, σ_e) ↦ (σ_e, σ_s)` preserves the product `σ_s · σ_e`, inverts the
Bai-Galbraith scaling factor `ξ = σ_e / σ_s ↦ 1 / ξ` (so `ln ξ' = -ln ξ`), and satisfies
`((d - n) ln q + n ln ξ) + ((d - n) ln q + n ln ξ') = 2 (d - n) ln q` (dual volume invariance)! -/
theorem ntru_normal_form_swap_preserves_product {σs σe : ℝ} (hs : 0 < σs) (he : 0 < σe) :
    σs * σe = σe * σs ∧
    (σe / σs) * (σs / σe) = 1 ∧
    Real.log (σs / σe) = -Real.log (σe / σs) := by
  refine ⟨mul_comm σs σe, ?_, ?_⟩
  · field_simp [hs.ne', he.ne']
  · rw [Real.log_div hs.ne' he.ne', Real.log_div he.ne' hs.ne']
    ring

/-! ### 3. Exact Homogeneous NTRU BDD Quadratic Equivalence -/

/-- Exact concave quadratic coefficients `(A, B, C)` for homogeneous NTRU BDD (NO Kannan `τ`!). -/
def ntruBddQuadAReal (beta : ℕ) : ℝ := -logDeltaReal beta

def ntruBddQuadBReal (q beta svpDim : ℕ) (sigmaE : ℝ) : ℝ :=
  (svpDim : ℝ) * logDeltaReal beta + Real.log (q : ℝ) + ghOffsetReal svpDim -
    bddLhsReal sigmaE svpDim

def ntruBddQuadCReal (n q : ℕ) (xi : ℝ) : ℝ :=
  (n : ℝ) * (Real.log xi - Real.log (q : ℝ))

def ntruBddQuadEvalReal (n q beta svpDim : ℕ) (xi sigmaE d : ℝ) : ℝ :=
  ntruBddQuadAReal beta * d ^ 2 + ntruBddQuadBReal q beta svpDim sigmaE * d +
    ntruBddQuadCReal n q xi

/-- **Exact Homogeneous NTRU BDD Quadratic Equivalence Theorem**:
Because homogeneous NTRU BDD has no Kannan `τ`, `η = svpDim` cancels out of `logProjVol / η`,
yielding `ntruBddSucceedsReal d n q β η ξ σ_e ↔ 0 ≤ A d² + B d + C` for `2 ≤ η` and `max n η ≤ d`! -/
theorem ntru_bdd_iff_quad_nonneg (d n q beta svpDim : ℕ)
    (hs : 2 ≤ svpDim) (hd : max n svpDim ≤ d) (xi sigmaE : ℝ) :
    ntruBddSucceedsReal d n q beta svpDim xi sigmaE ↔
      0 ≤ ntruBddQuadEvalReal n q beta svpDim xi sigmaE (d : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsPos : (0 : ℝ) < (svpDim : ℝ) := by exact_mod_cast (show 0 < svpDim by omega)
  have hη : svpDim ≤ d := le_trans (le_max_right _ _) hd
  have hdn : n ≤ d := le_trans (le_max_left _ _) hd
  unfold ntruBddSucceedsReal ntruBddLogProjVolReal
  rw [logGHReal_eq_offset (by omega), gsa_tail_logNorm_sum d n q beta svpDim (by omega) hη xi]
  unfold gsaLogVolReal ntruBddQuadEvalReal ntruBddQuadAReal ntruBddQuadBReal ntruBddQuadCReal
  rw [Nat.cast_sub hdn]
  have hAlg : (d : ℝ) *
      (ghOffsetReal svpDim +
        (-(svpDim : ℝ) * ((d : ℝ) - (svpDim : ℝ)) * logDeltaReal beta +
          (svpDim : ℝ) / (d : ℝ) * (((d : ℝ) - (n : ℝ)) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi)) /
          (svpDim : ℝ) -
        bddLhsReal sigmaE svpDim) =
      -logDeltaReal beta * (d : ℝ) ^ 2 +
        ((svpDim : ℝ) * logDeltaReal beta + Real.log (q : ℝ) + ghOffsetReal svpDim -
          bddLhsReal sigmaE svpDim) * (d : ℝ) +
        (n : ℝ) * (Real.log xi - Real.log (q : ℝ)) := by
    field_simp [hdPos.ne', hsPos.ne']
    ring
  constructor
  · intro h
    have hdiff : 0 ≤ ghOffsetReal svpDim +
        (-(svpDim : ℝ) * ((d : ℝ) - (svpDim : ℝ)) * logDeltaReal beta +
          (svpDim : ℝ) / (d : ℝ) * (((d : ℝ) - (n : ℝ)) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi)) /
          (svpDim : ℝ) -
        bddLhsReal sigmaE svpDim := by linarith
    have hmul := mul_nonneg hdPos.le hdiff
    linarith
  · intro h
    have hmul : 0 ≤ (d : ℝ) *
        (ghOffsetReal svpDim +
          (-(svpDim : ℝ) * ((d : ℝ) - (svpDim : ℝ)) * logDeltaReal beta +
            (svpDim : ℝ) / (d : ℝ) * (((d : ℝ) - (n : ℝ)) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi)) /
            (svpDim : ℝ) -
          bddLhsReal sigmaE svpDim) := by linarith
    have hdiff := nonneg_of_mul_nonneg_right hmul hdPos
    linarith

/-! ### 4. Exact DSD Algebraic Margin Decomposition -/

/-- Exact `β`-independent DSD constant term `constTerm(n, k)` over `ℝ` for any `NTRUType`. -/
def dsdConstTermReal (n q k : ℕ) (xi sigmaS γ : ℝ) (ntruType : NTRUType := .circulant) : ℝ :=
  ghOffsetReal k +
    (dslLogVolForTypeReal ntruType n (sigmaS ^ 2) γ + dsdProjLossReal n k γ) / (k : ℝ) -
    ((n : ℝ) / (2 * (k : ℝ))) * (Real.log (q : ℝ) + Real.log xi) -
    (1 / 2 : ℝ) * Real.log ((n + k : ℕ) : ℝ)

/-- Exact algebraic equivalence between `ntruDsdSucceedsReal` and the linear-in-`ln δ` margin
`((n² + k² + k) / k - 2 β) · ln δ(β) + (1 / 2) ln β + constTerm(n, k) ≤ 0` for any `NTRUType`. -/
theorem ntru_dsd_iff_margin_nonpos (n q beta k : ℕ) (xi sigmaS γ : ℝ)
    (hn : 1 ≤ n) (hb : 1 ≤ beta) (hk : 1 ≤ k) (ntruType : NTRUType := .circulant) :
    ntruDsdSucceedsReal n q beta k xi sigmaS γ ntruType ↔
      (((n : ℝ) ^ 2 + (k : ℝ) ^ 2 + (k : ℝ)) / (k : ℝ) - 2 * (beta : ℝ)) * logDeltaReal beta +
        (1 / 2 : ℝ) * Real.log (beta : ℝ) + dsdConstTermReal n q k xi sigmaS γ ntruType ≤ 0 := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have hnkPos : (0 : ℝ) < ((n + k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + k by omega)
  unfold ntruDsdSucceedsReal ntruDsdThresholdReal ntruDsdGsoReal dsdConstTermReal
  dsimp only
  rw [logGHReal_eq_offset hk, Real.log_div hbPos.ne' hnkPos.ne']
  have hEq :
      ghOffsetReal k +
        (dslLogVolForTypeReal ntruType n (sigmaS ^ 2) γ -
          (-(((n : ℝ) ^ 2 - (k : ℝ) ^ 2) * logDeltaReal beta) +
            (((n : ℝ) - (k : ℝ)) / 2) * (Real.log (q : ℝ) + Real.log xi)) +
          dsdProjLossReal n k γ) / (k : ℝ) +
        (1 / 2 : ℝ) * (Real.log (beta : ℝ) - Real.log ((n + k : ℕ) : ℝ)) -
        ((2 * (beta : ℝ) - 2 * (k : ℝ) - 1) * logDeltaReal beta +
          (Real.log (q : ℝ) + Real.log xi) / 2) =
      (((n : ℝ) ^ 2 + (k : ℝ) ^ 2 + (k : ℝ)) / (k : ℝ) - 2 * (beta : ℝ)) * logDeltaReal beta +
        (1 / 2 : ℝ) * Real.log (beta : ℝ) +
        (ghOffsetReal k +
          (dslLogVolForTypeReal ntruType n (sigmaS ^ 2) γ + dsdProjLossReal n k γ) / (k : ℝ) -
          ((n : ℝ) / (2 * (k : ℝ))) * (Real.log (q : ℝ) + Real.log xi) -
          (1 / 2 : ℝ) * Real.log ((n + k : ℕ) : ℝ)) := by
    field_simp [hkPos.ne']
    ring
  constructor <;> intro h <;> linarith

/-! ### 5. Precomputation Soundness & Helper Interval Lemmas -/

/-- Soundness contract connecting executable `NTRUPrecomp` to `NTRURealParams`. -/
structure NTRUPrecompSound (pre : NTRUPrecomp) (P : NTRURealParams) : Prop where
  hn : pre.n = P.n
  hq : pre.q = P.q
  hdMax : pre.dMax = 2 * P.n
  hlogQ : pre.logQ.Contains (Real.log (P.q : ℝ))
  hlogXi : pre.logXi.Contains (Real.log P.xi)
  hlogSigmaE : pre.logSigmaE.Contains (Real.log P.sigmaE)
  hsigmaESq : pre.sigmaESq.Contains (P.sigmaE ^ 2)
  hsigmaSSq : pre.sigmaSSq.Contains (P.sigmaS ^ 2)
  hquadC : pre.quadC.Contains ((P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ)))

theorem precompute_sound (rawParams : NTRUParams) (prec : ℕ)
    (hguard : precomputeGuard rawParams prec = true) :
    NTRUPrecompSound (precompute rawParams prec) (NTRURealParams.ofNTRUParams rawParams prec hguard) ∧
    0 < (precompute rawParams prec).sigmaESq.lo ∧
    0 < (precompute rawParams prec).sigmaSSq.lo := by
  set p := rawParams.normalize prec
  set lwe := p.toLWEParams
  have hg := precomputeGuard_unpack hguard
  have hvarE := varianceInterval_contains p.xe p.effectiveM prec
  have hvarEPos : 0 < p.xe.varianceReal p.effectiveM :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.2.1) hvarE.1
  have hsqE : (p.xe.stddevReal p.effectiveM) ^ 2 = p.xe.varianceReal p.effectiveM :=
    Real.sq_sqrt hvarEPos.le
  have hvarS := varianceInterval_contains p.xs p.n prec
  have hvarSPos : 0 < p.xs.varianceReal p.n :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.1) hvarS.1
  have hsqS : (p.xs.stddevReal p.n) ^ 2 = p.xs.varianceReal p.n :=
    Real.sq_sqrt hvarSPos.le
  have hsigE := stddevInterval_contains p.xe p.effectiveM prec hg.2.2.1.le
  have hxi := xiInterval_contains (p := lwe) (prec := prec)
    (by simpa [lwe, NTRUParams.toLWEParams] using hg.2.2.1.le)
    (by simpa [lwe, NTRUParams.toLWEParams] using hg.2.2.2.1.le)
    hg.2.2.2.2.2.2
  have hlogQ : (logRat (p.q : ℚ) prec).Contains (Real.log (p.q : ℝ)) := by
    have hq2 : 2 ≤ p.q := hg.2.1
    have hqPos : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
    simpa using logRat_contains (p.q : ℚ) hqPos prec
  have hlogSigE := hsigE.log hg.2.2.2.2.1 prec
  have hlogXi := hxi.log hg.2.2.2.2.2.1 prec
  have hquadC := ((hlogXi.sub hlogQ).scaleNonneg (Nat.cast_nonneg p.n)).roundOut prec
  refine ⟨?_, hg.2.2.1, hg.2.2.2.1⟩
  exact
    { hn := rfl
      hq := rfl
      hdMax := rfl
      hlogQ := hlogQ
      hlogXi := hlogXi
      hlogSigmaE := hlogSigE
      hsigmaESq := by dsimp only [precompute, NTRURealParams.ofNTRUParams]; rw [hsqE]; exact hvarE
      hsigmaSSq := by dsimp only [precompute, NTRURealParams.ofNTRUParams]; rw [hsqS]; exact hvarS
      hquadC := by simpa [precompute, NTRURealParams.ofNTRUParams] using hquadC }

private theorem divNat_contains {I : Interval} {x : ℝ} {k prec : ℕ}
    (hI : I.Contains x) (hk : 1 ≤ k) :
    (I.divNat k prec).Contains (x / (k : ℝ)) := by
  unfold Interval.divNat
  rw [ite_eq_right (by simp; omega : ¬ (k == 0) = true)]
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hraw : (⟨I.lo / (k : ℚ), I.hi / (k : ℚ)⟩ : Interval).Contains (x / (k : ℝ)) := by
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_right hI.1 hkPos.le
    · simp only [Rat.cast_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_right hI.2 hkPos.le
  exact hraw.roundOut prec

private theorem ratCeil_le_of_le_nat {x : ℚ} {d : ℕ} (h : (x : ℝ) ≤ (d : ℝ)) :
    (ratCeil x).toNat ≤ d := by
  have hxQ : x ≤ (d : ℚ) := by exact_mod_cast h
  have hceil : ratCeil x ≤ (d : ℤ) := by
    unfold ratCeil
    have hdpos : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast x.pos
    have hx_le : x.num ≤ (d : ℤ) * (x.den : ℤ) := by
      have hq : (x.num : ℚ) / (x.den : ℚ) ≤ (d : ℚ) := by rwa [Rat.num_div_den]
      have hdenQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
      exact_mod_cast (div_le_iff₀ hdenQ).mp hq
    have hneg : -(d : ℤ) * (x.den : ℤ) ≤ -x.num := by linarith
    have hdiv : -(d : ℤ) ≤ Int.fdiv (-x.num) (x.den : ℤ) := by
      have h1 := Int.mul_fdiv_add_fmod (-x.num) (x.den : ℤ)
      have hmod := Int.fmod_lt_of_pos (-x.num) hdpos
      nlinarith [mul_comm (x.den : ℤ) (Int.fdiv (-x.num) (x.den : ℤ))]
    omega
  exact Int.toNat_le.mpr hceil

private theorem usvpLhs_contains {pre : NTRUPrecomp} {P : NTRURealParams}
    (hs : NTRUPrecompSound pre P) (hSigPos : 0 < pre.sigmaESq.lo)
    {beta prec : ℕ} (hb : 1 ≤ beta) :
    (usvpLhs pre beta prec).Contains (P.lhs beta) := by
  unfold usvpLhs NTRURealParams.lhs
  have hinside := hs.hsigmaESq.scaleNonneg (Nat.cast_nonneg beta)
  have hpos : 0 < (scaleNonneg (beta : ℚ) pre.sigmaESq).lo := by
    unfold scaleNonneg; dsimp only
    exact mul_pos (by exact_mod_cast (show 0 < beta by omega)) hSigPos
  have hlog := hinside.log hpos prec
  have hhalf := hlog.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using hhalf

private theorem usvpQuadCoeffsWithLogD_contains {pre : NTRUPrecomp} {P : NTRURealParams}
    (hs : NTRUPrecompSound pre P) (hSigPos : 0 < pre.sigmaESq.lo)
    {bLo beta bHi prec : ℕ} {logD : Interval} {logDReal : ℝ}
    (hbLo : 1 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi)
    (hlogD : logD.Contains logDReal) :
    let coeff := usvpQuadCoeffsWithLogD pre bLo bHi logD prec
    coeff.1.Contains (-logDReal) ∧
    coeff.2.1.Contains ((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) ∧
    coeff.2.2.Contains ((P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ))) := by
  unfold usvpQuadCoeffsWithLogD
  dsimp only
  have ha : (neg logD).Contains (-logDReal) := hlogD.neg
  have hcoeff : (⟨((2 * bLo - 1 : ℕ) : ℚ), ((2 * bHi - 1 : ℕ) : ℚ)⟩ : Interval).Contains
      (2 * (beta : ℝ) - 1) := by
    have h1 : ((2 * bLo - 1 : ℕ) : ℝ) = 2 * (bLo : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * bLo), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have h2 : ((2 * bHi - 1 : ℕ) : ℝ) = 2 * (bHi : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * bHi), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    refine ⟨?_, ?_⟩
    · simp only [Rat.cast_natCast]; rw [h1]
      have hleR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
      linarith
    · simp only [Rat.cast_natCast]; rw [h2]
      have hleR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hhi
      linarith
  have hlhsC : (if bLo == bHi then usvpLhs pre bLo prec
      else ⟨(usvpLhs pre bLo prec).lo, max (usvpLhs pre bLo prec).lo (usvpLhs pre bHi prec).hi⟩).Contains
      (P.lhs beta) := by
    by_cases heq : (bLo == bHi) = true
    · rw [ite_eq_left heq]
      have hbeq : bLo = bHi := beq_iff_eq.mp heq
      have hbe : beta = bLo := by omega
      subst hbe
      exact usvpLhs_contains hs hSigPos hbLo
    · rw [ite_eq_right heq]
      have hL := usvpLhs_contains hs hSigPos hbLo (prec := prec)
      have hH := usvpLhs_contains hs hSigPos (by omega : 1 ≤ bHi) (prec := prec)
      have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → P.lhs a ≤ P.lhs b := by
        intro a b ha1 hab
        unfold NTRURealParams.lhs
        have haP : (0 : ℝ) < (a : ℝ) * P.sigmaE ^ 2 := mul_pos (by exact_mod_cast (show 0 < a by omega)) (sq_pos_of_pos P.hSigmaE)
        have hle : (a : ℝ) * P.sigmaE ^ 2 ≤ (b : ℝ) * P.sigmaE ^ 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hab) (sq_nonneg _)
        linarith [Real.log_le_log haP hle]
      refine ⟨le_trans hL.1 (hmono bLo beta hbLo hlo), ?_⟩
      simp only [Rat.cast_max]
      exact le_max_of_le_right (le_trans (hmono beta bHi (by omega) hhi) hH.2)
  have hb := (((hcoeff.mulRound hlogD prec).add hs.hlogQ).sub hlhsC).roundOut prec
  exact ⟨ha, hb, hs.hquadC⟩

private theorem noDSucceedsWithLogD_sound {pre : NTRUPrecomp} {P : NTRURealParams}
    (hs : NTRUPrecompSound pre P) (hSigPos : 0 < pre.sigmaESq.lo)
    {bLo beta bHi d prec : ℕ} {logD : Interval} {logDReal : ℝ}
    (hbLo : 1 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi)
    (hlogD : logD.Contains logDReal)
    (hdLo : max P.n beta ≤ d) (hdHi : d ≤ 2 * P.n)
    (hno : noDSucceedsWithLogD pre bLo bHi logD prec = true) :
    ¬ (P.lhs beta ≤ logDReal * (2 * (beta : ℝ) - (d : ℝ) - 1) + P.logVol d / (d : ℝ)) := by
  intro hsuc
  have hdn : P.n ≤ d := le_trans (le_max_left _ _) hdLo
  have hq_nn : 0 ≤ ntruQuadEval P logDReal beta (d : ℝ) :=
    (ntru_usvp_iff_quad_nonneg_gen P logDReal beta d hdn).mp hsuc
  have hcoeffs := usvpQuadCoeffsWithLogD_contains hs hSigPos (prec := prec) hbLo hlo hhi hlogD
  set aI := (usvpQuadCoeffsWithLogD pre bLo bHi logD prec).1
  set bI := (usvpQuadCoeffsWithLogD pre bLo bHi logD prec).2.1
  set cI := (usvpQuadCoeffsWithLogD pre bLo bHi logD prec).2.2
  have haI : aI.Contains (-logDReal) := hcoeffs.1
  have hbI : bI.Contains ((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) := hcoeffs.2.1
  have hcI : cI.Contains ((P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ))) := hcoeffs.2.2
  unfold noDSucceedsWithLogD at hno
  have htuple : usvpQuadCoeffsWithLogD pre bLo bHi logD prec = (aI, bI, cI) := rfl
  rw [htuple] at hno
  dsimp only at hno
  by_cases ha_ge : aI.hi ≥ 0
  · rw [ite_eq_left ha_ge] at hno; simp at hno
  rw [ite_eq_right ha_ge] at hno
  have ha_lt : -logDReal < 0 := lt_of_le_of_lt haI.2 (by exact_mod_cast (lt_of_not_ge ha_ge))
  set discI := sub (mulRound bI bI prec) (mulRound (scaleNonneg 4 aI) cI prec)
  by_cases hdisc_neg : discI.hi < 0
  · have hfourAC := (haI.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcI prec
    have hdiscI : discI.Contains
        (((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) ^ 2 -
          4 * (-logDReal) * ((P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ)))) := by
      simpa [discI, sq, mul_assoc] using (hbI.mulRound hbI prec).sub hfourAC
    have hdisc_lt := lt_of_le_of_lt hdiscI.2 (by exact_mod_cast hdisc_neg : (discI.hi : ℝ) < 0)
    have hneg := PrimalUSVP.quad_neg_of_disc_neg (d := (d : ℝ)) ha_lt hdisc_lt
    unfold ntruQuadEval at hq_nn; linarith
  rw [ite_eq_right hdisc_neg] at hno
  set negTwoA := scaleNonneg 2 (neg aI)
  by_cases hneg2a_le : negTwoA.lo ≤ 0
  · rw [ite_eq_left hneg2a_le] at hno; simp at hno
  rw [ite_eq_right hneg2a_le] at hno
  have hneg2aPos : 0 < negTwoA.lo := lt_of_not_ge hneg2a_le
  have hneg2aI : negTwoA.Contains (-2 * (-logDReal)) := by
    have h1 := haI.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    have heq : ((2 : ℚ) : ℝ) * -(-logDReal) = -2 * (-logDReal) := by ring
    rwa [heq] at h1
  set dPeak := divPos bI negTwoA prec
  have hdPeakI : dPeak.Contains
      (((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) / (-2 * (-logDReal))) :=
    hbI.divPos hneg2aI hneg2aPos prec
  have hevalQ : ∀ x : ℚ,
      (add (add (mulRound aI (mulRound (point x) (point x) prec) prec)
        (mulRound bI (point x) prec)) cI).Contains (ntruQuadEval P logDReal beta (x : ℝ)) := by
    intro x
    have hx := point_contains x
    simpa [ntruQuadEval, sq] using ((haI.mulRound (hx.mulRound hx prec) prec).add (hbI.mulRound hx prec)).add hcI
  set dMinNat := max pre.n bLo
  set dMaxNat := pre.dMax
  have hdMin_le_d : dMinNat ≤ d := by dsimp only [dMinNat]; rw [hs.hn]; omega
  have hd_le_dMax : d ≤ dMaxNat := by dsimp only [dMaxNat]; rw [hs.hdMax]; exact hdHi
  by_cases hempty : (dMaxNat : ℚ) < (dMinNat : ℚ)
  · have : dMaxNat < dMinNat := by exact_mod_cast hempty
    omega
  rw [ite_eq_right hempty] at hno
  by_cases hpeak_lo : dPeak.hi ≤ (dMinNat : ℚ)
  · rw [ite_eq_left hpeak_lo] at hno
    have hpeakR : ((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) / (-2 * (-logDReal)) ≤
        (dMinNat : ℝ) := le_trans hdPeakI.2 (by exact_mod_cast hpeak_lo)
    have hdMinR : (dMinNat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdMin_le_d
    have hq_le := PrimalUSVP.quad_le_of_ge_vertex (c := (P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ)))
      ha_lt hpeakR hdMinR
    have hq_end := hevalQ (dMinNat : ℚ)
    have hhi : ((add (add (mulRound aI (mulRound (point (dMinNat : ℚ)) (point (dMinNat : ℚ)) prec) prec)
        (mulRound bI (point (dMinNat : ℚ)) prec)) cI).hi : ℝ) < 0 := by
      exact_mod_cast (of_decide_eq_true hno)
    have hlt0 := lt_of_le_of_lt (by simpa using hq_end.2) hhi
    unfold ntruQuadEval at hq_nn hlt0; linarith
  rw [ite_eq_right hpeak_lo] at hno
  by_cases hpeak_hi : (dMaxNat : ℚ) ≤ dPeak.lo
  · rw [ite_eq_left hpeak_hi] at hno
    have hpeakR : (dMaxNat : ℝ) ≤
        ((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) / (-2 * (-logDReal)) :=
      le_trans (by exact_mod_cast hpeak_hi) hdPeakI.1
    have hdMaxR : (d : ℝ) ≤ (dMaxNat : ℝ) := by exact_mod_cast hd_le_dMax
    have hq_le := PrimalUSVP.quad_le_of_le_vertex (c := (P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ)))
      ha_lt hpeakR hdMaxR
    have hq_end := hevalQ (dMaxNat : ℚ)
    have hhi : ((add (add (mulRound aI (mulRound (point (dMaxNat : ℚ)) (point (dMaxNat : ℚ)) prec) prec)
        (mulRound bI (point (dMaxNat : ℚ)) prec)) cI).hi : ℝ) < 0 := by
      exact_mod_cast (of_decide_eq_true hno)
    have hlt0 := lt_of_le_of_lt (by simpa using hq_end.2) hhi
    unfold ntruQuadEval at hq_nn hlt0; linarith
  rw [ite_eq_right hpeak_hi] at hno
  simp at hno

private theorem certifiedDLowerBoundWithLogD_sound {pre : NTRUPrecomp} {P : NTRURealParams}
    (hs : NTRUPrecompSound pre P) (hSigPos : 0 < pre.sigmaESq.lo)
    {beta d prec : ℕ} {logD : Interval} {logDReal : ℝ}
    (hb : 1 ≤ beta) (hlogD : logD.Contains logDReal)
    (hdLo : max P.n beta ≤ d)
    (hsuc : P.lhs beta ≤ logDReal * (2 * (beta : ℝ) - (d : ℝ) - 1) + P.logVol d / (d : ℝ)) :
    certifiedDLowerBoundWithLogD pre beta logD prec ≤ d := by
  have hd_base : max pre.n beta ≤ d := by rw [hs.hn]; exact hdLo
  have hdn : P.n ≤ d := le_trans (le_max_left _ _) hdLo
  have hq_nn : 0 ≤ ntruQuadEval P logDReal beta (d : ℝ) :=
    (ntru_usvp_iff_quad_nonneg_gen P logDReal beta d hdn).mp hsuc
  have hcoeffs := usvpQuadCoeffsWithLogD_contains hs hSigPos (prec := prec) hb le_rfl le_rfl hlogD
  set aI := (usvpQuadCoeffsWithLogD pre beta beta logD prec).1
  set bI := (usvpQuadCoeffsWithLogD pre beta beta logD prec).2.1
  set cI := (usvpQuadCoeffsWithLogD pre beta beta logD prec).2.2
  have haI : aI.Contains (-logDReal) := hcoeffs.1
  have hbI : bI.Contains ((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) := hcoeffs.2.1
  have hcI : cI.Contains ((P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ))) := hcoeffs.2.2
  unfold certifiedDLowerBoundWithLogD
  have htuple : usvpQuadCoeffsWithLogD pre beta beta logD prec = (aI, bI, cI) := rfl
  rw [htuple]; dsimp only
  by_cases ha_ge : aI.hi ≥ 0
  · rw [ite_eq_left ha_ge]; exact hd_base
  rw [ite_eq_right ha_ge]
  set discI := sub (mulRound bI bI prec) (mulRound (scaleNonneg 4 aI) cI prec)
  by_cases hdisc_neg : discI.hi < 0
  · rw [ite_eq_left hdisc_neg]; exact hd_base
  rw [ite_eq_right hdisc_neg]
  set neg2aI := scaleNonneg 2 (neg aI)
  by_cases hneg2a_le : neg2aI.lo ≤ 0
  · rw [ite_eq_left hneg2a_le]; exact hd_base
  rw [ite_eq_right hneg2a_le]
  set discClamped : Interval := ⟨max 0 discI.lo, max 0 discI.hi⟩
  set d1I := divPos (sub bI (sqrt discClamped prec)) neg2aI prec
  by_cases hd1_le : d1I.lo ≤ ((max pre.n beta : ℕ) : ℚ)
  · rw [ite_eq_left hd1_le]; exact hd_base
  rw [ite_eq_right hd1_le]
  have ha_lt : -logDReal < 0 := lt_of_le_of_lt haI.2 (by exact_mod_cast (lt_of_not_ge ha_ge))
  have hroot := PrimalUSVP.quad_nonneg_imp_ge_small_root ha_lt hq_nn
  have hfourAC := (haI.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcI prec
  have hdiscI : discI.Contains
      (((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) ^ 2 -
        4 * (-logDReal) * ((P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ)))) := by
    simpa [discI, sq, mul_assoc] using (hbI.mulRound hbI prec).sub hfourAC
  have hdisc_clamped : discClamped.Contains
      (((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) ^ 2 -
        4 * (-logDReal) * ((P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ)))) := by
    refine ⟨?_, ?_⟩
    · simp only [discClamped, Rat.cast_max, Rat.cast_zero]; exact max_le hroot.1 hdiscI.1
    · simp only [discClamped, Rat.cast_max, Rat.cast_zero]; exact le_max_of_le_right hdiscI.2
  have hsqrtI := hdisc_clamped.sqrt (le_max_left 0 _) prec
  have hneg2aPos : 0 < neg2aI.lo := lt_of_not_ge hneg2a_le
  have hneg2aI : neg2aI.Contains (-2 * (-logDReal)) := by
    have h1 := haI.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    have heq : ((2 : ℚ) : ℝ) * -(-logDReal) = -2 * (-logDReal) := by ring
    rwa [heq] at h1
  have hd1I : d1I.Contains
      ((((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) -
          Real.sqrt (((2 * (beta : ℝ) - 1) * logDReal + Real.log (P.q : ℝ) - P.lhs beta) ^ 2 -
            4 * (-logDReal) * ((P.n : ℝ) * (Real.log P.xi - Real.log (P.q : ℝ))))) /
        (-2 * (-logDReal))) :=
    (hbI.sub hsqrtI).divPos hneg2aI hneg2aPos prec
  exact max_le hd_base (ratCeil_le_of_le_nat (le_trans hd1I.1 hroot.2))

/-! ### 6. Top-Level Kernel-Certified Homogeneous NTRU uSVP Soundness (ALL 31 Models) -/

/-- **Kernel-Certified Unbounded Homogeneous NTRU uSVP Soundness (ALL 31 `RedCostModel`s)**:
Whenever `precomputeGuard rawParams prec = true` and
`certifyUSVPUnbounded rawParams model targetBits blockStep prec = true`, for EVERY `β ≥ 2`
and EVERY `d ∈ [max P.n β, 2 P.n]` satisfying `P.succeeds β d`,
`(targetBits : ℝ) ≤ log2CostReal model β d`! -/
theorem certifyUSVPUnbounded_sound
    {rawParams : NTRUParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyUSVPUnbounded rawParams model targetBits blockStep prec = true) :
    let P := NTRURealParams.ofNTRUParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max P.n beta ≤ d → d ≤ 2 * P.n →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hdLo hdHi hsuc
  have ⟨hsPre, hSigPos, _⟩ := precompute_sound rawParams prec hpre
  set pre := precompute rawParams prec
  have hpreN : pre.n = P.n := hsPre.hn
  unfold certifyUSVPUnbounded at hcert
  by_cases htb0 : targetBits ≤ 0
  · exact le_trans (by exact_mod_cast htb0) (log2CostReal_nonneg_all model beta d)
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  have hsmallLoop : ∀ (rem bStart : ℕ), 2 ≤ bStart →
      checkUSVPSmallBeta pre prec bStart rem = true →
      ∀ b : ℕ, bStart ≤ b → b < bStart + rem → max P.n b ≤ d → d ≤ 2 * P.n → ¬ P.succeeds b d := by
    intro rem
    induction rem with
    | zero => intro bStart _ _ b h1 h2 _ _; omega
    | succ m ih =>
      intro bStart hbS hck b h1 h2 hd1 hd2
      rw [checkUSVPSmallBeta] at hck
      by_cases hno : noDSucceedsWithLogD pre bStart bStart (logDeltaInterval bStart prec) prec = true
      · rw [ite_eq_left hno] at hck
        by_cases heq : b = bStart
        · subst heq
          exact noDSucceedsWithLogD_sound hsPre hSigPos (by omega) le_rfl le_rfl
            (logDeltaInterval_contains b prec hprec) hd1 hd2 hno
        · exact ih (bStart + 1) (by omega) hck b (by omega) (by omega) hd1 hd2
      · rw [ite_eq_right hno] at hck; simp at hck
  have hsmallOk : checkUSVPSmallBeta pre prec 2 38 = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hsmallOk] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases hbLt40 : beta < 40
  · exact False.elim (hsmallLoop 38 2 le_rfl hsmallOk beta hb2 (by omega) hdLo hdHi hsuc)
  set ok40 : Bool :=
    decide (targetBits ≤ model.unboundedCostBlockLower 40 40 (max pre.n 40) prec) ||
    noDSucceedsWithLogD pre 40 40 (logDeltaInterval 40 prec) prec ||
    decide (targetBits ≤ model.unboundedCostBlockLower 40 40
      (certifiedDLowerBoundWithLogD pre 40 (logDeltaInterval 40 prec) prec) prec)
  have hok40 : ok40 = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hok40] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases h40Eq : beta = 40
  · subst h40Eq
    rcases Bool.or_eq_true_iff.mp hok40 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · have hd1 : max pre.n 40 ≤ d := by rw [hsPre.hn]; exact hdLo
        exact le_trans (by exact_mod_cast (of_decide_eq_true h1))
          (unboundedCostBlockLower_sound model le_rfl le_rfl le_rfl hd1)
      · exact False.elim (noDSucceedsWithLogD_sound hsPre hSigPos (by omega) le_rfl le_rfl
          (logDeltaInterval_contains 40 prec hprec) hdLo hdHi h2 hsuc)
    · have hdMin := certifiedDLowerBoundWithLogD_sound hsPre hSigPos (prec := prec) (by omega)
        (logDeltaInterval_contains 40 prec hprec) hdLo hsuc
      exact le_trans (by exact_mod_cast (of_decide_eq_true h3))
        (unboundedCostBlockLower_sound model le_rfl le_rfl le_rfl hdMin)
  have hb41 : 41 ≤ beta := by omega
  set bCut := model.unboundedBetaCutoff targetBits
  by_cases hgeCut : bCut ≤ beta
  · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut d
  rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
  have hptLoop : ∀ (rem bStart : ℕ), 41 ≤ bStart →
      checkUSVPPt model targetBits pre prec bStart rem = true →
      ∀ b : ℕ, bStart ≤ b → b < bStart + rem → max P.n b ≤ d → d ≤ 2 * P.n →
        P.succeeds b d → (targetBits : ℝ) ≤ log2CostReal model b d := by
    intro rem
    induction rem with
    | zero => intro bStart _ _ b h1 h2 _ _ _; omega
    | succ m ih =>
      intro bStart hbS hck b h1 h2 hd1 hd2 hs'
      rw [checkUSVPPt] at hck
      dsimp only at hck
      by_cases hbase : targetBits ≤ model.unboundedCostBlockLower bStart bStart (max pre.n bStart) prec
      · rw [ite_eq_left hbase] at hck
        by_cases heq : b = bStart
        · subst heq
          have hdB : max pre.n b ≤ d := by rw [hsPre.hn]; exact hd1
          exact le_trans (by exact_mod_cast hbase)
            (unboundedCostBlockLower_sound model (by omega) le_rfl le_rfl hdB)
        · exact ih (bStart + 1) (by omega) hck b (by omega) (by omega) hd1 hd2 hs'
      · rw [ite_eq_right hbase] at hck
        by_cases hno : noDSucceedsWithLogD pre bStart bStart (logDeltaInterval bStart prec) prec = true
        · rw [ite_eq_left hno] at hck
          by_cases heq : b = bStart
          · subst heq
            exact False.elim (noDSucceedsWithLogD_sound hsPre hSigPos (by omega) le_rfl le_rfl
              (logDeltaInterval_contains b prec hprec) hd1 hd2 hno hs')
          · exact ih (bStart + 1) (by omega) hck b (by omega) (by omega) hd1 hd2 hs'
        · rw [ite_eq_right hno] at hck
          by_cases hdM : targetBits ≤ model.unboundedCostBlockLower bStart bStart
              (certifiedDLowerBoundWithLogD pre bStart (logDeltaInterval bStart prec) prec) prec
          · rw [ite_eq_left hdM] at hck
            by_cases heq : b = bStart
            · subst heq
              have hdMin := certifiedDLowerBoundWithLogD_sound hsPre hSigPos (prec := prec) (by omega)
                (logDeltaInterval_contains b prec hprec) hd1 hs'
              exact le_trans (by exact_mod_cast hdM)
                (unboundedCostBlockLower_sound model (by omega) le_rfl le_rfl hdMin)
            · exact ih (bStart + 1) (by omega) hck b (by omega) (by omega) hd1 hd2 hs'
          · rw [ite_eq_right hdM] at hck; simp at hck
  set step := max 1 blockStep
  have hstep1 : 1 ≤ step := le_max_left _ _
  have hblkLoop : ∀ (rem bLo : ℕ), 41 ≤ bLo →
      checkUSVPBlocks model targetBits pre bCut step prec bLo rem = true →
      bLo ≤ beta → beta < min bCut (bLo + rem * step) →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro rem
    induction rem with
    | zero => intro bLo _ _ h1 h2; omega
    | succ m ih =>
      intro bLo hbLo hck h1 h2
      rw [checkUSVPBlocks] at hck
      rw [ite_eq_right (by omega : ¬ bLo ≥ bCut)] at hck
      dsimp only at hck
      set bHi := min (bCut - 1) (bLo + step - 1)
      set okBlk : Bool :=
        decide (targetBits ≤ model.unboundedCostBlockLower bLo bHi (max pre.n bLo) prec) ||
        noDSucceedsWithLogD pre bLo bHi (logDeltaBlockInterval bLo bHi prec) prec ||
        checkUSVPPt model targetBits pre prec bLo (bHi + 1 - bLo)
      have hokB : okBlk = true := by
        by_contra hne
        rw [Bool.eq_false_iff.mpr hne] at hck; simp at hck
      rw [ite_eq_left hokB] at hck
      by_cases hin : beta ≤ bHi
      · rcases Bool.or_eq_true_iff.mp hokB with h12 | h3
        · rcases Bool.or_eq_true_iff.mp h12 with h1' | h2'
          · have hdB : max pre.n bLo ≤ d := by rw [hpreN]; omega
            exact le_trans (by exact_mod_cast (of_decide_eq_true h1'))
              (unboundedCostBlockLower_sound model (by omega) h1 hin hdB)
          · have hlogDC := logDeltaBlockInterval_contains (Or.inr hbLo) h1 hin hprec
            exact False.elim (noDSucceedsWithLogD_sound hsPre hSigPos (by omega) h1 hin hlogDC hdLo hdHi h2' hsuc)
        · exact hptLoop (bHi + 1 - bLo) bLo hbLo h3 beta h1 (by omega) hdLo hdHi hsuc
      · have hnext : beta < min bCut (bHi + 1 + m * step) := by
          have : bHi = bLo + step - 1 := by omega
          have hmul : (m + 1) * step = step + m * step := by ring
          omega
        exact ih (bHi + 1) (by omega) hck (by omega) hnext
  set numBlocks := (bCut - 41 + step - 1) / step
  have hltCut : beta < bCut := Nat.lt_of_not_ge hgeCut
  have hcov : beta < min bCut (41 + numBlocks * step) := by
    have hdiv : step * numBlocks + (bCut - 41 + step - 1) % step = bCut - 41 + step - 1 :=
      Nat.div_add_mod (bCut - 41 + step - 1) step
    have hmod := Nat.mod_lt (bCut - 41 + step - 1) (show 0 < step by omega)
    have hcomm : numBlocks * step = step * numBlocks := Nat.mul_comm _ _
    omega
  exact hblkLoop numBlocks 41 le_rfl hcert hb41 hcov

/-! ### 7. Top-Level GH-Free & GSA-Free Blichfeldt–Stirling NTRU uSVP Soundness (ALL 31 Models) -/

/-- **Kernel-Certified Unbounded GH-Free Blichfeldt–Stirling / Li–Nguyen NTRU uSVP Soundness
(ALL 31 `RedCostModel`s)**: -/
theorem certifyUSVPProvableProfileUnbounded_sound
    {rawParams : NTRUParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ}
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyUSVPProvableProfileUnbounded rawParams model targetBits blockStep prec = true) :
    let P := NTRURealParams.ofNTRUParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max P.n beta ≤ d → d ≤ 2 * P.n →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hdLo hdHi hsuc
  have ⟨hsPre, hSigPos, _⟩ := precompute_sound rawParams prec hpre
  set pre := precompute rawParams prec
  have hpreN : pre.n = P.n := hsPre.hn
  unfold certifyUSVPProvableProfileUnbounded at hcert
  by_cases htb0 : targetBits ≤ 0
  · exact le_trans (by exact_mod_cast htb0) (log2CostReal_nonneg_all model beta d)
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  have hsmallLoop : ∀ (rem bStart : ℕ), 2 ≤ bStart →
      checkUSVPProvableSmallBeta pre prec bStart rem = true →
      ∀ b : ℕ, bStart ≤ b → b < bStart + rem → max P.n b ≤ d → d ≤ 2 * P.n → ¬ P.succeedsLiNguyen b d := by
    intro rem
    induction rem with
    | zero => intro bStart _ _ b h1 h2 _ _; omega
    | succ m ih =>
      intro bStart hbS hck b h1 h2 hd1 hd2
      rw [checkUSVPProvableSmallBeta] at hck
      by_cases hno : noDSucceedsWithLogD pre bStart bStart (logDeltaLiNguyenInterval bStart prec) prec = true
      · rw [ite_eq_left hno] at hck
        by_cases heq : b = bStart
        · subst heq
          exact noDSucceedsWithLogD_sound hsPre hSigPos (by omega) le_rfl le_rfl
            (logDeltaLiNguyenInterval_contains hbS) hd1 hd2 hno
        · exact ih (bStart + 1) (by omega) hck b (by omega) (by omega) hd1 hd2
      · rw [ite_eq_right hno] at hck; simp at hck
  have hsmallOk : checkUSVPProvableSmallBeta pre prec 2 38 = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hsmallOk] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases hbLt40 : beta < 40
  · exact False.elim (hsmallLoop 38 2 le_rfl hsmallOk beta hb2 (by omega) hdLo hdHi hsuc)
  have hb40 : 40 ≤ beta := by omega
  set bCut := model.unboundedBetaCutoff targetBits
  by_cases hgeCut : bCut ≤ beta
  · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut d
  rw [ite_eq_right (by omega : ¬ bCut ≤ 40)] at hcert
  have hptLoop : ∀ (rem bStart : ℕ), 40 ≤ bStart →
      checkUSVPProvablePt model targetBits pre prec bStart rem = true →
      ∀ b : ℕ, bStart ≤ b → b < bStart + rem → max P.n b ≤ d → d ≤ 2 * P.n →
        P.succeedsLiNguyen b d → (targetBits : ℝ) ≤ log2CostReal model b d := by
    intro rem
    induction rem with
    | zero => intro bStart _ _ b h1 h2 _ _ _; omega
    | succ m ih =>
      intro bStart hbS hck b h1 h2 hd1 hd2 hs'
      rw [checkUSVPProvablePt] at hck
      dsimp only at hck
      by_cases hbase : targetBits ≤ model.unboundedCostBlockLower bStart bStart (max pre.n bStart) prec
      · rw [ite_eq_left hbase] at hck
        by_cases heq : b = bStart
        · subst heq
          have hdB : max pre.n b ≤ d := by rw [hsPre.hn]; exact hd1
          exact le_trans (by exact_mod_cast hbase)
            (unboundedCostBlockLower_sound model (by omega) le_rfl le_rfl hdB)
        · exact ih (bStart + 1) (by omega) hck b (by omega) (by omega) hd1 hd2 hs'
      · rw [ite_eq_right hbase] at hck
        by_cases hno : noDSucceedsWithLogD pre bStart bStart (logDeltaLiNguyenInterval bStart prec) prec = true
        · rw [ite_eq_left hno] at hck
          by_cases heq : b = bStart
          · subst heq
            exact False.elim (noDSucceedsWithLogD_sound hsPre hSigPos (by omega) le_rfl le_rfl
              (logDeltaLiNguyenInterval_contains (by omega)) hd1 hd2 hno hs')
          · exact ih (bStart + 1) (by omega) hck b (by omega) (by omega) hd1 hd2 hs'
        · rw [ite_eq_right hno] at hck
          by_cases hdM : targetBits ≤ model.unboundedCostBlockLower bStart bStart
              (certifiedDLowerBoundWithLogD pre bStart (logDeltaLiNguyenInterval bStart prec) prec) prec
          · rw [ite_eq_left hdM] at hck
            by_cases heq : b = bStart
            · subst heq
              have hdMin := certifiedDLowerBoundWithLogD_sound hsPre hSigPos (prec := prec) (by omega)
                (logDeltaLiNguyenInterval_contains (prec := prec) (by omega)) hd1 hs'
              exact le_trans (by exact_mod_cast hdM)
                (unboundedCostBlockLower_sound model (by omega) le_rfl le_rfl hdMin)
            · exact ih (bStart + 1) (by omega) hck b (by omega) (by omega) hd1 hd2 hs'
          · rw [ite_eq_right hdM] at hck; simp at hck
  set step := max 1 blockStep
  have hstep1 : 1 ≤ step := le_max_left _ _
  have hblkLoop : ∀ (rem bLo : ℕ), 40 ≤ bLo →
      checkUSVPProvableBlocks model targetBits pre bCut step prec bLo rem = true →
      bLo ≤ beta → beta < min bCut (bLo + rem * step) →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro rem
    induction rem with
    | zero => intro bLo _ _ h1 h2; omega
    | succ m ih =>
      intro bLo hbLo hck h1 h2
      rw [checkUSVPProvableBlocks] at hck
      rw [ite_eq_right (by omega : ¬ bLo ≥ bCut)] at hck
      dsimp only at hck
      set bHi := min (bCut - 1) (bLo + step - 1)
      set okBlk : Bool :=
        decide (targetBits ≤ model.unboundedCostBlockLower bLo bHi (max pre.n bLo) prec) ||
        noDSucceedsWithLogD pre bLo bHi (logDeltaLiNguyenBlockInterval bLo bHi prec) prec ||
        checkUSVPProvablePt model targetBits pre prec bLo (bHi + 1 - bLo)
      have hokB : okBlk = true := by
        by_contra hne
        rw [Bool.eq_false_iff.mpr hne] at hck; simp at hck
      rw [ite_eq_left hokB] at hck
      by_cases hin : beta ≤ bHi
      · rcases Bool.or_eq_true_iff.mp hokB with h12 | h3
        · rcases Bool.or_eq_true_iff.mp h12 with h1' | h2'
          · have hdB : max pre.n bLo ≤ d := by rw [hpreN]; omega
            exact le_trans (by exact_mod_cast (of_decide_eq_true h1'))
              (unboundedCostBlockLower_sound model hbLo h1 hin hdB)
          · have hlogDC := logDeltaLiNguyenBlockInterval_contains (prec := prec) (by omega) h1 hin
            exact False.elim (noDSucceedsWithLogD_sound hsPre hSigPos (by omega) h1 hin hlogDC hdLo hdHi h2' hsuc)
        · exact hptLoop (bHi + 1 - bLo) bLo hbLo h3 beta h1 (by omega) hdLo hdHi hsuc
      · have hnext : beta < min bCut (bHi + 1 + m * step) := by
          have : bHi = bLo + step - 1 := by omega
          have hmul : (m + 1) * step = step + m * step := by ring
          omega
        exact ih (bHi + 1) (by omega) hck (by omega) hnext
  set numBlocks := (bCut - 40 + step - 1) / step
  have hltCut : beta < bCut := Nat.lt_of_not_ge hgeCut
  have hcov : beta < min bCut (40 + numBlocks * step) := by
    have hdiv : step * numBlocks + (bCut - 40 + step - 1) % step = bCut - 40 + step - 1 :=
      Nat.div_add_mod (bCut - 40 + step - 1) step
    have hmod := Nat.mod_lt (bCut - 40 + step - 1) (show 0 < step by omega)
    have hcomm : numBlocks * step = step * numBlocks := Nat.mul_comm _ _
    omega
  exact hblkLoop numBlocks 40 le_rfl hcert hb40 hcov

/-- **GENUINE GSA-FREE & GH-FREE UNIVERSAL ALL-31-MODEL NTRU SOUNDNESS**:
Whenever `certifyUSVPProvableProfileUnbounded` returns `true` (`decide +kernel`), for EVERY
`β ≥ 2` and EVERY `d ∈ [max P.n β, 2 P.n]`:
1. If `(β, d)` guarantees **universal** tail-block recovery across ALL arbitrary GSA-free
   BKZ-`β`/Mordell bases (`PrimalUSVP.IsBKZMordellProfile d β (P.logVol d)`), then
   `(targetBits : ℝ) ≤ log2CostReal model β d`; AND
2. Whenever the explicit worst-case GSA-free threshold `P.lhs β ≤ P.rhsGSAFreeMordell β d`
   holds, `(targetBits : ℝ) ≤ log2CostReal model β d`! -/
theorem certifyUSVPProvableProfileUnbounded_gsaFree_sound
    {rawParams : NTRUParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ}
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyUSVPProvableProfileUnbounded rawParams model targetBits blockStep prec = true) :
    let P := NTRURealParams.ofNTRUParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max P.n beta ≤ d → d ≤ 2 * P.n →
      ((∀ ℓ : Fin d → ℝ, PrimalUSVP.IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal model beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal model beta d) := by
  intro P beta d hb2 hdLo hdHi
  have hbd : beta ≤ d := le_trans (le_max_right _ _) hdLo
  have h1 : (∀ ℓ : Fin d → ℝ, PrimalUSVP.IsBKZMordellProfile d beta (P.logVol d) ℓ →
      ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro hall
    obtain ⟨hgsaProf, hgsaTail⟩ := PrimalUSVP.gsaLiNguyenProfile_isBKZMordellProfile hb2 hbd (P.logVol d)
    obtain ⟨i, hiGe, hiLe⟩ := hall (PrimalUSVP.gsaLiNguyenProfile d beta (P.logVol d)) hgsaProf
    have hsuc : P.succeedsLiNguyen beta d := by
      unfold NTRURealParams.succeedsLiNguyen NTRURealParams.rhsLiNguyen
      exact le_trans hiLe (hgsaTail i hiGe)
    exact certifyUSVPProvableProfileUnbounded_sound hpre hcert beta d hb2 hdLo hdHi hsuc
  refine ⟨h1, fun hwc => h1 fun ℓ hprof => ?_⟩
  obtain ⟨i, hiGe, hiMord⟩ := PrimalUSVP.bkz_mordell_profile_tail_max_ge hb2 hbd hprof
  exact ⟨i, hiGe, le_trans hwc hiMord⟩

/-! ### 8. Top-Level Kernel-Certified Homogeneous NTRU BDD Soundness (ALL 31 Models) -/

private theorem logSSliceExact_take_local {logSl : List Interval} {sLo sMid sHi : ℕ}
    (h : LogSSliceExact logSl sLo sHi) (h1 : sLo ≤ sMid) (h2 : sMid ≤ sHi) :
    LogSSliceExact (logSl.take (sMid - sLo + 1)) sLo sMid := by
  refine ⟨by rw [List.length_take, h.1]; omega, fun s hs1 hs2 => ?_⟩
  rcases h.2 s hs1 (le_trans hs2 h2) with ⟨hlt, hc⟩
  have hltT : s - sLo < (logSl.take (sMid - sLo + 1)).length := by rw [List.length_take]; omega
  exact ⟨hltT, by rwa [List.getElem_take]⟩

private theorem logSSliceExact_drop_local {logSl : List Interval} {sLo sMid sHi : ℕ}
    (h : LogSSliceExact logSl sLo sHi) (h1 : sLo ≤ sMid) (h2 : sMid < sHi) :
    LogSSliceExact (logSl.drop (sMid - sLo + 1)) (sMid + 1) sHi := by
  refine ⟨by rw [List.length_drop, h.1]; omega, fun s hs1 hs2 => ?_⟩
  rcases h.2 s (by omega) hs2 with ⟨hlt, hc⟩
  have hltD : s - (sMid + 1) < (logSl.drop (sMid - sLo + 1)).length := by rw [List.length_drop]; omega
  refine ⟨hltD, ?_⟩
  rw [List.getElem_drop]
  have hidx : (sMid - sLo + 1) + (s - (sMid + 1)) = s - sLo := by omega
  simpa [hidx] using hc

private theorem ghSliceAt_drop_local {ghSl : List Interval} {sStart k sLimit : ℕ}
    (h : GhSliceAt ghSl sStart sLimit) :
    GhSliceAt (ghSl.drop k) (sStart + k) sLimit := by
  intro s hs1 hs2
  rcases h s (by omega) hs2 with ⟨hlt, hc⟩
  have hltD : s - (sStart + k) < (ghSl.drop k).length := by rw [List.length_drop]; omega
  refine ⟨hltD, ?_⟩
  rw [List.getElem_drop]
  have hidx : k + (s - (sStart + k)) = s - sStart := by omega
  simpa [hidx] using hc

private theorem ntruBddTightDMinBlock_sound {n q beta svpDim d bLo sLo sHi prec : ℕ}
    {logQ quadC logD lhsI ghHull : Interval} {xi sigmaE : ℝ} {computeRoot : Bool}
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hquadC : quadC.Contains (ntruBddQuadCReal n q xi))
    (hlogD : logD.Contains (logDeltaReal beta))
    (hlhs : lhsI.Contains (bddLhsReal sigmaE svpDim))
    (hgh : ghHull.Contains (ghOffsetReal svpDim))
    (hbLo : bLo ≤ beta) (hsLo : 2 ≤ sLo) (hslo : sLo ≤ svpDim) (hshi : svpDim ≤ sHi)
    (hdLo : max n (max beta svpDim) ≤ d) (hdHi : d ≤ 2 * n)
    (hsuc : ntruBddSucceedsReal d n q beta svpDim xi sigmaE) :
    ∃ dTight : ℕ,
      ntruBddTightDMinBlock n logQ quadC logD bLo sLo sHi lhsI ghHull prec computeRoot = some dTight ∧
      dTight ≤ d := by
  have hq_nn : 0 ≤ ntruBddQuadEvalReal n q beta svpDim xi sigmaE (d : ℝ) :=
    (ntru_bdd_iff_quad_nonneg d n q beta svpDim (by omega) (by omega) xi sigmaE).mp hsuc
  have haI : (neg logD).Contains (ntruBddQuadAReal beta) := hlogD.neg
  have hetaI : (⟨(sLo : ℚ), (sHi : ℚ)⟩ : Interval).Contains (svpDim : ℝ) := by
    refine ⟨?_, ?_⟩ <;> simp only [Rat.cast_natCast] <;> exact_mod_cast (by assumption)
  have hbI : (sub (add (add (mulRound ⟨(sLo : ℚ), (sHi : ℚ)⟩ logD prec) logQ) ghHull) lhsI).roundOut prec
      |>.Contains (ntruBddQuadBReal q beta svpDim sigmaE) := by
    unfold ntruBddQuadBReal
    exact ((((hetaI.mulRound hlogD prec).add hlogQ).add hgh).sub hlhs).roundOut prec
  have hcI : quadC.Contains (ntruBddQuadCReal n q xi) := hquadC
  set aI := neg logD
  set bI := (sub (add (add (mulRound ⟨(sLo : ℚ), (sHi : ℚ)⟩ logD prec) logQ) ghHull) lhsI).roundOut prec
  set dMinNat := max n (max bLo sLo)
  have hdMin_le : dMinNat ≤ d := by omega
  unfold ntruBddTightDMinBlock
  dsimp only
  by_cases ha_ge : aI.hi ≥ 0
  · rw [ite_eq_left ha_ge]; exact ⟨dMinNat, rfl, hdMin_le⟩
  rw [ite_eq_right ha_ge]
  have ha_lt : ntruBddQuadAReal beta < 0 := lt_of_le_of_lt haI.2 (by exact_mod_cast (lt_of_not_ge ha_ge))
  have hnotEmpty : ¬ (2 * n < dMinNat) := by omega
  rw [ite_eq_right hnotEmpty]
  set discI := sub (mulRound bI bI prec) (mulRound (scaleNonneg 4 aI) quadC prec)
  have hfourAC := (haI.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcI prec
  have hdiscI : discI.Contains
      ((ntruBddQuadBReal q beta svpDim sigmaE) ^ 2 -
        4 * ntruBddQuadAReal beta * ntruBddQuadCReal n q xi) := by
    simpa [discI, sq, mul_assoc] using (hbI.mulRound hbI prec).sub hfourAC
  have hroot := PrimalUSVP.quad_nonneg_imp_ge_small_root ha_lt hq_nn
  have hnotDiscNeg : ¬ (discI.hi < 0) := by
    intro hlt
    have : (ntruBddQuadBReal q beta svpDim sigmaE) ^ 2 -
        4 * ntruBddQuadAReal beta * ntruBddQuadCReal n q xi < 0 :=
      lt_of_le_of_lt hdiscI.2 (by exact_mod_cast hlt)
    linarith
  rw [ite_eq_right hnotDiscNeg]
  set negTwoA := scaleNonneg 2 (neg aI)
  by_cases hneg2a_le : negTwoA.lo ≤ 0
  · rw [ite_eq_left hneg2a_le]; exact ⟨dMinNat, rfl, hdMin_le⟩
  rw [ite_eq_right hneg2a_le]
  have hneg2aPos : 0 < negTwoA.lo := lt_of_not_ge hneg2a_le
  have hneg2aI : negTwoA.Contains (-2 * ntruBddQuadAReal beta) := by
    have h1 := haI.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    have heq : ((2 : ℚ) : ℝ) * -ntruBddQuadAReal beta = -2 * ntruBddQuadAReal beta := by ring
    rwa [heq] at h1
  set dPeak := divPos bI negTwoA prec
  have hdPeakI : dPeak.Contains (ntruBddQuadBReal q beta svpDim sigmaE / (-2 * ntruBddQuadAReal beta)) :=
    hbI.divPos hneg2aI hneg2aPos prec
  have hevalQ : ∀ x : ℚ,
      (add (add (mulRound aI (mulRound (point x) (point x) prec) prec)
        (mulRound bI (point x) prec)) quadC).Contains
        (ntruBddQuadEvalReal n q beta svpDim xi sigmaE (x : ℝ)) := by
    intro x
    have hx := point_contains x
    simpa [ntruBddQuadEvalReal, sq] using ((haI.mulRound (hx.mulRound hx prec) prec).add (hbI.mulRound hx prec)).add hcI
  have hnotLeft : ¬ (dPeak.hi ≤ (dMinNat : ℚ) ∧
      (add (add (mulRound aI (mulRound (point (dMinNat : ℚ)) (point (dMinNat : ℚ)) prec) prec)
        (mulRound bI (point (dMinNat : ℚ)) prec)) quadC).hi < 0) := by
    rintro ⟨hpk, hneg⟩
    have hpkR : ntruBddQuadBReal q beta svpDim sigmaE / (-2 * ntruBddQuadAReal beta) ≤ (dMinNat : ℝ) :=
      le_trans hdPeakI.2 (by exact_mod_cast hpk)
    have hdMinR : (dMinNat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdMin_le
    have hq_le := PrimalUSVP.quad_le_of_ge_vertex (c := ntruBddQuadCReal n q xi) ha_lt hpkR hdMinR
    have hlt0 := lt_of_le_of_lt (by simpa using (hevalQ (dMinNat : ℚ)).2) (by exact_mod_cast hneg : ((_ : ℚ) : ℝ) < 0)
    unfold ntruBddQuadEvalReal at hq_nn hlt0; linarith
  have hnotRight : ¬ (((2 * n : ℕ) : ℚ) ≤ dPeak.lo ∧
      (add (add (mulRound aI (mulRound (point ((2 * n : ℕ) : ℚ)) (point ((2 * n : ℕ) : ℚ)) prec) prec)
        (mulRound bI (point ((2 * n : ℕ) : ℚ)) prec)) quadC).hi < 0) := by
    rintro ⟨hpk, hneg⟩
    have hpkR : ((2 * n : ℕ) : ℝ) ≤ ntruBddQuadBReal q beta svpDim sigmaE / (-2 * ntruBddQuadAReal beta) :=
      le_trans (by exact_mod_cast hpk) hdPeakI.1
    have hdHiR : (d : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast hdHi
    have hq_le := PrimalUSVP.quad_le_of_le_vertex (c := ntruBddQuadCReal n q xi) ha_lt hpkR hdHiR
    have hcast2n : (((2 * n : ℕ) : ℚ) : ℝ) = ((2 * n : ℕ) : ℝ) := by norm_cast
    have hq_end : ntruBddQuadEvalReal n q beta svpDim xi sigmaE ((2 * n : ℕ) : ℝ) ≤
        ((add (add (mulRound aI (mulRound (point ((2 * n : ℕ) : ℚ)) (point ((2 * n : ℕ) : ℚ)) prec) prec)
          (mulRound bI (point ((2 * n : ℕ) : ℚ)) prec)) quadC).hi : ℝ) := by
      rw [← hcast2n]; exact (hevalQ ((2 * n : ℕ) : ℚ)).2
    have hlt0 := lt_of_le_of_lt hq_end (by exact_mod_cast hneg : ((_ : ℚ) : ℝ) < 0)
    unfold ntruBddQuadEvalReal at hq_nn hlt0; linarith
  rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnotLeft)]
  rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnotRight)]
  by_cases hcr : (!computeRoot) = true
  · rw [ite_eq_left hcr]; exact ⟨dMinNat, rfl, hdMin_le⟩
  rw [ite_eq_right hcr]
  set discClamped : Interval := ⟨max 0 discI.lo, max 0 discI.hi⟩
  set d1I := divPos (sub bI (sqrt discClamped prec)) negTwoA prec
  by_cases hd1_le : d1I.lo ≤ (dMinNat : ℚ)
  · rw [ite_eq_left hd1_le]; exact ⟨dMinNat, rfl, hdMin_le⟩
  rw [ite_eq_right hd1_le]
  have hdisc_clamped : discClamped.Contains
      ((ntruBddQuadBReal q beta svpDim sigmaE) ^ 2 -
        4 * ntruBddQuadAReal beta * ntruBddQuadCReal n q xi) := by
    refine ⟨?_, ?_⟩
    · simp only [discClamped, Rat.cast_max, Rat.cast_zero]; exact max_le hroot.1 hdiscI.1
    · simp only [discClamped, Rat.cast_max, Rat.cast_zero]; exact le_max_of_le_right hdiscI.2
  have hsqrtI := hdisc_clamped.sqrt (le_max_left 0 _) prec
  have hd1I : d1I.Contains
      ((ntruBddQuadBReal q beta svpDim sigmaE -
          Real.sqrt ((ntruBddQuadBReal q beta svpDim sigmaE) ^ 2 -
            4 * ntruBddQuadAReal beta * ntruBddQuadCReal n q xi)) /
        (-2 * ntruBddQuadAReal beta)) :=
    (hbI.sub hsqrtI).divPos hneg2aI hneg2aPos prec
  exact ⟨max dMinNat (ratCeil d1I.lo).toNat, rfl, max_le hdMin_le (ratCeil_le_of_le_nat (le_trans hd1I.1 hroot.2))⟩

private theorem ntruBddCheckSmallBetaS_sound {n q prec : ℕ}
    {logQ quadC logSigmaE logDS : Interval} {xi sigmaE : ℝ}
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hquadC : quadC.Contains (ntruBddQuadCReal n q xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (fuel sLo sHi : ℕ) (lhsI : Interval) (logSl ghSl : List Interval) (ghH : Interval)
      (beta svpDim d : ℕ),
      2 ≤ beta → logDS.Contains (logDeltaReal beta) →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi →
      LogSSliceExact logSl sLo sHi → GhSliceAt ghSl sLo sHi →
      lhsI.Contains (bddLhsReal sigmaE svpDim) →
      ghH.Contains (ghOffsetReal svpDim) →
      ntruBddCheckSmallBetaS n logQ quadC logSigmaE logDS prec fuel sLo sHi lhsI logSl ghSl ghH = true →
      max n (max beta svpDim) ≤ d → d ≤ 2 * n →
      ¬ ntruBddSucceedsReal d n q beta svpDim xi sigmaE := by
  intro fuel
  induction fuel with
  | zero =>
    intro sLo sHi lhsI logSl ghSl ghH beta svpDim d hb2 hlogDS hsLo2 hsLo hsHi _ _ hlhs hgh hck hdLo hdHi hsuc
    unfold ntruBddCheckSmallBetaS at hck
    obtain ⟨dT, hdTEq, _⟩ := ntruBddTightDMinBlock_sound hlogQ hquadC hlogDS hlhs hgh hb2 hsLo2 hsLo hsHi hdLo hdHi hsuc
    rw [hdTEq] at hck; simp at hck
  | succ f ih =>
    intro sLo sHi lhsI logSl ghSl ghH beta svpDim d hb2 hlogDS hsLo2 hsLo hsHi hLogSl hGhSl hlhs hgh hck hdLo hdHi hsuc
    unfold ntruBddCheckSmallBetaS at hck
    obtain ⟨dT, hdTEq, _⟩ := ntruBddTightDMinBlock_sound hlogQ hquadC hlogDS hlhs hgh hb2 hsLo2 hsLo hsHi hdLo hdHi hsuc
    rw [hdTEq] at hck
    dsimp only at hck
    by_cases hlt : sLo < sHi
    · rw [ite_eq_left hlt] at hck
      obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hck
      set sMid := (sLo + sHi) / 2
      set leftLen := sMid - sLo + 1
      by_cases hle : svpDim ≤ sMid
      · have hL1 := logSSliceExact_take_local (sMid := sMid) hLogSl (by omega) (by omega)
        have hG1 := ghSliceAt_take (sMid := sMid) hGhSl (by omega)
        exact ih sLo sMid _ _ _ _ beta svpDim d hb2 hlogDS hsLo2 hsLo hle hL1 hG1
          (bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hle hlogSig hL1)
          (ghSliceAt_hull_contains hG1 hsLo hle) hok1 hdLo hdHi hsuc
      · have hL2 := logSSliceExact_drop_local (sMid := sMid) hLogSl (by omega) (by omega)
        have hG2 : GhSliceAt (ghSl.drop leftLen) (sMid + 1) sHi := by
          have := ghSliceAt_drop_local (k := leftLen) hGhSl
          rwa [show sLo + leftLen = sMid + 1 by omega] at this
        exact ih (sMid + 1) sHi _ _ _ _ beta svpDim d hb2 hlogDS (by omega) (by omega) hsHi hL2 hG2
          (bddLhsFromLogSlice_contains (prec_unused := prec) (by omega) (by omega) hsHi hlogSig hL2)
          (ghSliceAt_hull_contains hG2 (by omega) hsHi) hok2 hdLo hdHi hsuc
    · rw [ite_eq_right hlt] at hck; simp at hck

private theorem ntruBddCheckRectAllModels_sound (model : RedCostModel)
    {targetBits : ℚ} {n q prec : ℕ}
    {logQ quadC logSigmaE : Interval} {xi sigmaE : ℝ} (hprec : 8 ≤ prec)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hquadC : quadC.Contains (ntruBddQuadCReal n q xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (depth bLo bHi sLo sHi : ℕ) (logD : Interval) (bkzLo svpLo : ℚ)
      (lhsI : Interval) (logSl ghSl : List Interval) (ghH : Interval)
      (beta svpDim d : ℕ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi →
      LogSSliceExact logSl sLo sHi → GhSliceAt ghSl sLo sHi →
      logD.Contains (logDeltaReal beta) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (40 ≤ sLo → (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim) →
      lhsI.Contains (bddLhsReal sigmaE svpDim) →
      ghH.Contains (ghOffsetReal svpDim) →
      ntruBddCheckRectAllModels model targetBits n logQ quadC logSigmaE prec depth
        bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH = true →
      max n (max beta svpDim) ≤ d → d ≤ 2 * n →
      ntruBddSucceedsReal d n q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ log2AddReal (log2CostReal model beta d) (log2CostReal model svpDim svpDim) := by
  intro depth
  induction depth with
  | zero =>
    intro bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH beta svpDim d
      hbVal hbLo hbHi hsLo2 hsLo hsHi _ _ hlogD hbkzLo hsvpLo hlhs hgh hck hdLo hdHi hsuc
    unfold ntruBddCheckRectAllModels at hck
    by_cases h1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast h1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right h1] at hck
    by_cases h2 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · obtain ⟨h40s, htb⟩ := Bool.and_eq_true_iff.mp h2
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb)) (hsvpLo (of_decide_eq_true h40s))) (le_log2AddReal_right _ _)
    rw [ite_eq_right h2] at hck
    by_cases h3 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (point bkzLo) (point svpLo) prec).lo)) = true
    · obtain ⟨h3a, htb3⟩ := Bool.and_eq_true_iff.mp h3
      obtain ⟨h40s, _⟩ := Bool.and_eq_true_iff.mp h3a
      have haddC := log2Add_contains (point_contains bkzLo) (point_contains svpLo) prec
      have hmono := log2AddReal_mono hbkzLo (hsvpLo (of_decide_eq_true h40s))
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb3)) haddC.1) hmono
    rw [ite_eq_right h3] at hck
    dsimp only at hck
    obtain ⟨dTight, hdTEq, hdTLe⟩ := ntruBddTightDMinBlock_sound hlogQ hquadC hlogD hlhs hgh
      hbLo hsLo2 hsLo hsHi hdLo hdHi hsuc
    rw [hdTEq] at hck
    dsimp only at hck
    set bkzTight := if dTight > max n bLo then model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo
    have hbkzT : (bkzTight : ℝ) ≤ log2CostReal model beta d := by
      dsimp only [bkzTight]
      split_ifs
      · exact unboundedCostBlockLower_sound model (by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega) hbLo hbHi hdTLe
      · exact hbkzLo
    by_cases h4 : targetBits ≤ bkzTight
    · exact le_trans (le_trans (by exact_mod_cast h4) hbkzT) (le_log2AddReal_left _ _)
    rw [ite_eq_right h4] at hck
    by_cases h5 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzTight svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (point bkzTight) (point svpLo) prec).lo)) = true
    · obtain ⟨h5a, htb5⟩ := Bool.and_eq_true_iff.mp h5
      obtain ⟨h40s, _⟩ := Bool.and_eq_true_iff.mp h5a
      have haddC := log2Add_contains (point_contains bkzTight) (point_contains svpLo) prec
      have hmono := log2AddReal_mono hbkzT (hsvpLo (of_decide_eq_true h40s))
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb5)) haddC.1) hmono
    rw [ite_eq_right h5] at hck; simp at hck
  | succ dNext ih =>
    intro bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH beta svpDim d
      hbVal hbLo hbHi hsLo2 hsLo hsHi hLogSl hGhSl hlogD hbkzLo hsvpLo hlhs hgh hck hdLo hdHi hsuc
    unfold ntruBddCheckRectAllModels at hck
    by_cases h1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast h1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right h1] at hck
    by_cases h2 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · obtain ⟨h40s, htb⟩ := Bool.and_eq_true_iff.mp h2
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb)) (hsvpLo (of_decide_eq_true h40s))) (le_log2AddReal_right _ _)
    rw [ite_eq_right h2] at hck
    by_cases h3 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (point bkzLo) (point svpLo) prec).lo)) = true
    · obtain ⟨h3a, htb3⟩ := Bool.and_eq_true_iff.mp h3
      obtain ⟨h40s, _⟩ := Bool.and_eq_true_iff.mp h3a
      have haddC := log2Add_contains (point_contains bkzLo) (point_contains svpLo) prec
      have hmono := log2AddReal_mono hbkzLo (hsvpLo (of_decide_eq_true h40s))
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb3)) haddC.1) hmono
    rw [ite_eq_right h3] at hck
    dsimp only at hck
    obtain ⟨dTight, hdTEq, hdTLe⟩ := ntruBddTightDMinBlock_sound hlogQ hquadC hlogD hlhs hgh
      hbLo hsLo2 hsLo hsHi hdLo hdHi hsuc
    rw [hdTEq] at hck
    dsimp only at hck
    set bkzTight := if dTight > max n bLo then model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo
    have hbkzT : (bkzTight : ℝ) ≤ log2CostReal model beta d := by
      dsimp only [bkzTight]
      split_ifs
      · exact unboundedCostBlockLower_sound model (by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega) hbLo hbHi hdTLe
      · exact hbkzLo
    by_cases h4 : targetBits ≤ bkzTight
    · exact le_trans (le_trans (by exact_mod_cast h4) hbkzT) (le_log2AddReal_left _ _)
    rw [ite_eq_right h4] at hck
    by_cases h5 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzTight svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (point bkzTight) (point svpLo) prec).lo)) = true
    · obtain ⟨h5a, htb5⟩ := Bool.and_eq_true_iff.mp h5
      obtain ⟨h40s, _⟩ := Bool.and_eq_true_iff.mp h5a
      have haddC := log2Add_contains (point_contains bkzTight) (point_contains svpLo) prec
      have hmono := log2AddReal_mono hbkzT (hsvpLo (of_decide_eq_true h40s))
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb5)) haddC.1) hmono
    rw [ite_eq_right h5] at hck
    by_cases hsplitB : (decide (bLo < bHi) && (!decide (sLo < sHi) || (decide (targetBits ≤ bkzTight + 10) && decide (sHi - sLo < bHi - bLo)))) = true
    · rw [ite_eq_left hsplitB] at hck
      obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hck
      have hbLt : bLo < bHi := of_decide_eq_true ((Bool.and_eq_true_iff.mp hsplitB).1)
      have hb41 : 41 ≤ bLo := by
        rcases hbVal with ⟨rfl, rfl⟩ | h41
        · omega
        · exact h41
      set bMid := (bLo + bHi) / 2
      by_cases hleB : beta ≤ bMid
      · exact ih bLo bMid sLo sHi _ _ svpLo lhsI logSl ghSl ghH beta svpDim d
          (Or.inr hb41) hbLo hleB hsLo2 hsLo hsHi hLogSl hGhSl
          (logDeltaBlockInterval_contains (Or.inr hb41) hbLo hleB hprec)
          (unboundedCostBlockLower_sound model (by omega) hbLo hleB (by omega))
          hsvpLo hlhs hgh hok1 hdLo hdHi hsuc
      · exact ih (bMid + 1) bHi sLo sHi _ _ svpLo lhsI logSl ghSl ghH beta svpDim d
          (Or.inr (by omega)) (by omega) hbHi hsLo2 hsLo hsHi hLogSl hGhSl
          (logDeltaBlockInterval_contains (Or.inr (by omega)) (by omega) hbHi hprec)
          (unboundedCostBlockLower_sound model (by omega) (by omega) hbHi (by omega))
          hsvpLo hlhs hgh hok2 hdLo hdHi hsuc
    · rw [ite_eq_right hsplitB] at hck
      by_cases hsplitS : sLo < sHi
      · rw [ite_eq_left hsplitS] at hck
        obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hck
        set sMid := (sLo + sHi) / 2
        set leftLen := sMid - sLo + 1
        by_cases hleS : svpDim ≤ sMid
        · have hL1 := logSSliceExact_take_local (sMid := sMid) hLogSl (by omega) (by omega)
          have hG1 := ghSliceAt_take (sMid := sMid) hGhSl (by omega)
          exact ih bLo bHi sLo sMid logD bkzLo _ _ _ _ _ beta svpDim d
            hbVal hbLo hbHi hsLo2 hsLo hleS hL1 hG1 hlogD hbkzLo
            (fun h40s => by simp only [ite_eq_left h40s]; exact unboundedCostBlockLower_sound model h40s hsLo hleS hsLo)
            (bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hleS hlogSig hL1)
            (ghSliceAt_hull_contains hG1 hsLo hleS) hok1 hdLo hdHi hsuc
        · have hL2 := logSSliceExact_drop_local (sMid := sMid) hLogSl (by omega) (by omega)
          have hG2 : GhSliceAt (ghSl.drop leftLen) (sMid + 1) sHi := by
            have := ghSliceAt_drop_local (k := leftLen) hGhSl
            rwa [show sLo + leftLen = sMid + 1 by omega] at this
          exact ih bLo bHi (sMid + 1) sHi logD bkzLo _ _ _ _ _ beta svpDim d
            hbVal hbLo hbHi (by omega) (by omega) hsHi hL2 hG2 hlogD hbkzLo
            (fun h40s => by simp only [ite_eq_left h40s]; exact unboundedCostBlockLower_sound model h40s (by omega) hsHi (by omega))
            (bddLhsFromLogSlice_contains (prec_unused := prec) (by omega) (by omega) hsHi hlogSig hL2)
            (ghSliceAt_hull_contains hG2 (by omega) hsHi) hok2 hdLo hdHi hsuc
      · rw [ite_eq_right hsplitS] at hck; simp at hck

/-- **Kernel-Certified Unbounded Homogeneous NTRU BDD Soundness (ALL 31 `RedCostModel`s)**:
Whenever `precomputeGuard rawParams prec = true` and
`certifyBDDUnbounded rawParams model targetBits svpStep blockStep prec = true`, for EVERY
`β ≥ 2`, `η ≥ 2`, and `d ∈ [max P.n (max β η), 2 P.n]` satisfying `ntruBddSucceedsReal`,
`(targetBits : ℝ) ≤ log2AddReal (log2CostReal model β d) (log2CostReal model η η)`! -/
theorem certifyBDDUnbounded_sound
    {rawParams : NTRUParams} {model : RedCostModel}
    {targetBits : ℚ} {svpStep blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyBDDUnbounded rawParams model targetBits svpStep blockStep prec = true) :
    let P := NTRURealParams.ofNTRUParams rawParams prec hpre
    ∀ beta eta d : ℕ, 2 ≤ beta → 2 ≤ eta → max P.n (max beta eta) ≤ d → d ≤ 2 * P.n →
      ntruBddSucceedsReal d P.n P.q beta eta P.xi P.sigmaE →
      (targetBits : ℝ) ≤ log2AddReal (log2CostReal model beta d) (log2CostReal model eta eta) := by
  intro P beta eta d hb2 he2 hdLo hdHi hsuc
  have ⟨hsPre, _, _⟩ := precompute_sound rawParams prec hpre
  set pre := precompute rawParams prec
  have hpreN : pre.n = P.n := hsPre.hn
  unfold certifyBDDUnbounded at hcert
  by_cases htb0 : targetBits ≤ 0
  · exact le_trans (by exact_mod_cast htb0)
      (le_trans (log2CostReal_nonneg_all model beta d) (le_log2AddReal_left _ _))
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  set bStep := max 1 blockStep
  set sStep := max 1 svpStep
  set bCut := PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec
  by_cases hgeB : bCut ≤ beta
  · exact le_trans (bddEffectiveCutoffAllModels_sound model beta d hgeB (by omega)) (le_log2AddReal_left _ _)
  by_cases hgeS : bCut ≤ eta
  · exact le_trans (bddEffectiveCutoffAllModels_sound model eta eta hgeS le_rfl) (le_log2AddReal_right _ _)
  set sMax := max 49 bCut
  set logList := PrimalHybrid.bddFastLogList sMax prec
  set ghFrom2 := (PrimalHybrid.bddGhOffsetListFromLogList sMax logList prec).drop 2
  set logSFrom2 := logList.drop 2
  set numS := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
  set sBlocks := PrimalHybrid.bddBuildSBlocksAllModels model targetBits pre.logSigmaE bCut sStep prec 2 logSFrom2 ghFrom2 numS
  have hcovS : eta < min bCut (2 + numS * sStep) := by
    have hns : numS = (bCut - 2 + sStep - 1) / sStep := ite_eq_right (by omega)
    rw [hns]
    have hdiv := Nat.div_add_mod (bCut - 2 + sStep - 1) sStep
    have hmod := Nat.mod_lt (bCut - 2 + sStep - 1) (show 0 < sStep by omega)
    have hcomm : ((bCut - 2 + sStep - 1) / sStep) * sStep = sStep * ((bCut - 2 + sStep - 1) / sStep) := Nat.mul_comm _ _
    omega
  have hcovBlocks := bddBuildSBlocksAllModels_cover model (targetBits := targetBits) (sMax := sMax)
    (bCut := bCut) (sStep := sStep) (prec := prec) (logSigmaE := pre.logSigmaE)
    (le_max_right 49 bCut) (le_max_left 1 svpStep) numS 2 logSFrom2 ghFrom2
    beta eta d le_rfl he2 hcovS (logSStreamAt_fromFastLogArray sMax prec) (ghSliceAt_fromFastLogArray sMax prec)
  have hquadC : pre.quadC.Contains (ntruBddQuadCReal P.n P.q P.xi) := hsPre.hquadC
  have hsmallAll :
      ((([2, 5, 10, 15, 20, 25, 28] : List ℕ).map fun bRep => logDeltaInterval bRep prec).all fun logDS =>
        sBlocks.all fun (sLo, sHi, _, lhsI, logSl, ghSl, ghH) =>
          ntruBddCheckSmallBetaS pre.n pre.logQ pre.quadC pre.logSigmaE logDS prec 6 sLo sHi lhsI logSl ghSl ghH) = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hsmallAll] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases hbLt40 : beta < 40
  · obtain ⟨bRep, hbRepMem, hbRepEq⟩ :
        ∃ bRep ∈ ([2, 5, 10, 15, 20, 25, 28] : List ℕ), logDeltaReal beta = logDeltaReal bRep := by
      refine ⟨if beta < 5 then 2 else if beta < 10 then 5 else if beta < 15 then 10
        else if beta < 20 then 15 else if beta < 25 then 20 else if beta < 28 then 25 else 28, ?_, ?_⟩
      · interval_cases beta <;> decide
      · interval_cases beta <;> simp [logDeltaReal, deltaSmall]
    have hlogDS : (logDeltaInterval bRep prec).Contains (logDeltaReal beta) := by
      rw [hbRepEq]; exact logDeltaInterval_contains bRep prec hprec
    have hbucketOk := List.all_eq_true.mp hsmallAll _ (List.mem_map_of_mem hbRepMem)
    rcases hcovBlocks with
      hcost | ⟨sLo', sHi', _, lhsI, logSl, ghSl, ghH, hmem, hsLo2, hsLo, hsHi, hLogSl, hGhSl, hlhsEq, hghEq, _⟩
    · exact hcost
    · have hblkOk := List.all_eq_true.mp hbucketOk _ hmem
      dsimp only at hblkOk
      rw [hsPre.hn] at hblkOk
      have hlhsC : lhsI.Contains (bddLhsReal P.sigmaE eta) := by
        rw [hlhsEq]; exact bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hsHi hsPre.hlogSigmaE hLogSl
      have hghC : ghH.Contains (ghOffsetReal eta) := by
        rw [hghEq]; exact ghSliceAt_hull_contains hGhSl hsLo hsHi
      exact False.elim (ntruBddCheckSmallBetaS_sound hsPre.hlogQ hquadC hsPre.hlogSigmaE 6
        sLo' sHi' lhsI logSl ghSl ghH beta eta d hb2 hlogDS hsLo2 hsLo hsHi hLogSl hGhSl
        hlhsC hghC hblkOk hdLo hdHi hsuc)
  have hRowSound : ∀ (bLo bHi : ℕ) (logD : Interval) (bkzLo : ℚ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
        ntruBddCheckRectAllModels model targetBits pre.n pre.logQ pre.quadC pre.logSigmaE prec 8
          bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH) = true →
      (targetBits : ℝ) ≤ log2AddReal (log2CostReal model beta d) (log2CostReal model eta eta) := by
    intro bLo bHi logD bkzLo hbVal hbLo hbHi hlogDC hbkzLo hrow
    rcases hcovBlocks with
      hcost | ⟨sLo', sHi', svpLo, lhsI, logSl, ghSl, ghH, hmem, hsLo2, hsLo, hsHi, hLogSl, hSlBlock, hlhsEq, hghEq, hsvpS⟩
    · exact hcost
    · have hrect0 := List.all_eq_true.mp hrow _ hmem
      dsimp only at hrect0
      rw [hsPre.hn] at hrect0
      have hlhsC : lhsI.Contains (bddLhsReal P.sigmaE eta) := by
        rw [hlhsEq]; exact bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hsHi hsPre.hlogSigmaE hLogSl
      have hghC : ghH.Contains (ghOffsetReal eta) := by
        rw [hghEq]; exact ghSliceAt_hull_contains hSlBlock hsLo hsHi
      exact ntruBddCheckRectAllModels_sound model hprec hsPre.hlogQ hquadC hsPre.hlogSigmaE 8
        bLo bHi sLo' sHi' logD bkzLo svpLo lhsI logSl ghSl ghH
        beta eta d hbVal hbLo hbHi hsLo2 hsLo hsHi hLogSl hSlBlock hlogDC hbkzLo hsvpS
        hlhsC hghC hrect0 hdLo hdHi hsuc
  set logD40 := logDeltaInterval 40 prec
  set bkz40 := model.unboundedCostBlockLower 40 40 (max pre.n 40) prec
  set ok40 :=
    if targetBits ≤ bkz40 then true
    else sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
      ntruBddCheckRectAllModels model targetBits pre.n pre.logQ pre.quadC pre.logSigmaE prec 8
        40 40 sLo sHi logD40 bkz40 svpLo lhsI logSl ghSl ghH
  have hok40 : ok40 = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hok40] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases h40Eq : beta = 40
  · subst h40Eq
    dsimp only [ok40] at hok40
    have hdm40 : max pre.n 40 ≤ d := by rw [hpreN]; omega
    have hbkz40 : (bkz40 : ℝ) ≤ log2CostReal model 40 d :=
      unboundedCostBlockLower_sound model le_rfl le_rfl le_rfl hdm40
    by_cases hbig40 : targetBits ≤ bkz40
    · exact le_trans (le_trans (by exact_mod_cast hbig40) hbkz40) (le_log2AddReal_left _ _)
    · rw [ite_eq_right hbig40] at hok40
      exact hRowSound 40 40 logD40 bkz40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl
        (logDeltaInterval_contains 40 prec hprec) hbkz40 hok40
  have hb41 : 41 ≤ beta := by omega
  have hltB : beta < bCut := Nat.lt_of_not_ge hgeB
  rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
  set numB := (bCut - 41 + bStep - 1) / bStep
  have hcovB : beta < min bCut (41 + numB * bStep) := by
    have hdiv : bStep * numB + (bCut - 41 + bStep - 1) % bStep = bCut - 41 + bStep - 1 :=
      Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
    have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) (show 0 < bStep by omega)
    have hcomm : numB * bStep = bStep * numB := Nat.mul_comm _ _
    omega
  rcases bddBuildBMetaAllModels_cover (bLim := bCut) hprec (le_max_left 1 blockStep) numB 41 beta le_rfl hb41 hcovB with
    ⟨bLo', bHi', logD', hmemB, hbLo41, hbLoLe, hbHiGe, hlogDC⟩
  have hbEntry := List.all_eq_true.mp hcert _ hmemB
  dsimp only at hbEntry
  rw [ite_eq_right (by omega : ¬ bLo' ≥ bCut)] at hbEntry
  set bkzLo' := model.unboundedCostBlockLower bLo' bHi' (max pre.n bLo') prec
  have hdm' : max pre.n bLo' ≤ d := by rw [hpreN]; omega
  have hbkz' : (bkzLo' : ℝ) ≤ log2CostReal model beta d :=
    unboundedCostBlockLower_sound model (by omega) hbLoLe hbHiGe hdm'
  by_cases hbigB : targetBits ≤ bkzLo'
  · exact le_trans (le_trans (by exact_mod_cast hbigB) hbkz') (le_log2AddReal_left _ _)
  · rw [ite_eq_right hbigB] at hbEntry
    exact hRowSound bLo' bHi' logD' bkzLo' (Or.inr hbLo41) hbLoLe hbHiGe hlogDC hbkz' hbEntry

/-! ### 9. Top-Level Kernel-Certified Unbounded NTRU DSD Soundness (ALL 31 Models) -/

/-- Slice predicate for `dsdProjLossListAux` / `dsdConstTermListAux` indexed from `kStart` to `kEnd`. -/
private def RealSliceAt (f : ℕ → ℝ) (sl : List Interval) (kStart kEnd : ℕ) : Prop :=
  sl.length = kEnd + 1 - kStart ∧
  ∀ k : ℕ, kStart ≤ k → k ≤ kEnd →
    ∃ h : k - kStart < sl.length, (sl[k - kStart]'h).Contains (f k)

private theorem realSliceAt_take {f : ℕ → ℝ} {sl : List Interval} {kLo kMid kHi : ℕ}
    (h : RealSliceAt f sl kLo kHi) (h1 : kLo ≤ kMid) (h2 : kMid ≤ kHi) :
    RealSliceAt f (sl.take (kMid - kLo + 1)) kLo kMid := by
  refine ⟨by rw [List.length_take, h.1]; omega, fun k hk1 hk2 => ?_⟩
  rcases h.2 k hk1 (le_trans hk2 h2) with ⟨hlt, hc⟩
  have hltT : k - kLo < (sl.take (kMid - kLo + 1)).length := by rw [List.length_take]; omega
  exact ⟨hltT, by rwa [List.getElem_take]⟩

private theorem realSliceAt_drop {f : ℕ → ℝ} {sl : List Interval} {kLo kMid kHi : ℕ}
    (h : RealSliceAt f sl kLo kHi) (h1 : kLo ≤ kMid) (h2 : kMid < kHi) :
    RealSliceAt f (sl.drop (kMid - kLo + 1)) (kMid + 1) kHi := by
  refine ⟨by rw [List.length_drop, h.1]; omega, fun k hk1 hk2 => ?_⟩
  rcases h.2 k (by omega) hk2 with ⟨hlt, hc⟩
  have hltD : k - (kMid + 1) < (sl.drop (kMid - kLo + 1)).length := by rw [List.length_drop]; omega
  refine ⟨hltD, ?_⟩
  rw [List.getElem_drop]
  have hidx : (kMid - kLo + 1) + (k - (kMid + 1)) = k - kLo := by omega
  simpa [hidx] using hc

private theorem realSliceAt_hull_contains {f : ℕ → ℝ} {sl : List Interval} {kLo kHi k : ℕ}
    (h : RealSliceAt f sl kLo kHi) (h1 : kLo ≤ k) (h2 : k ≤ kHi) :
    (PrimalHybrid.bddGhListHull sl).Contains (f k) := by
  have hgoBounds : ∀ (xs : List Interval) (lo hi : ℚ),
      (PrimalHybrid.bddGhListHull.go lo hi xs).lo ≤ lo ∧
      hi ≤ (PrimalHybrid.bddGhListHull.go lo hi xs).hi ∧
      (∀ y ∈ xs, (PrimalHybrid.bddGhListHull.go lo hi xs).lo ≤ y.lo ∧
        y.hi ≤ (PrimalHybrid.bddGhListHull.go lo hi xs).hi) := by
    intro xs
    induction xs with
    | nil => intro lo hi; simp [PrimalHybrid.bddGhListHull.go]
    | cons a rest ih =>
      intro lo hi
      unfold PrimalHybrid.bddGhListHull.go
      obtain ⟨hlo, hhi, hmem⟩ := ih (min lo a.lo) (max hi a.hi)
      refine ⟨le_trans hlo (min_le_left _ _), le_trans (le_max_left _ _) hhi, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact ⟨le_trans hlo (min_le_right _ _), le_trans (le_max_right _ _) hhi⟩
      · exact hmem y hy'
  rcases h.2 k h1 h2 with ⟨hlt, hc⟩
  cases hsl : sl with
  | nil => simp [hsl] at hlt
  | cons a rest =>
    unfold PrimalHybrid.bddGhListHull
    obtain ⟨hlo, hhi, hmem⟩ := hgoBounds rest a.lo a.hi
    have helMem : (a :: rest)[k - kLo]'(by simpa [hsl] using hlt) ∈ a :: rest := List.getElem_mem _
    rcases List.mem_cons.mp helMem with heq | hrest
    · have hc' : a.Contains (f k) := by simpa [hsl, heq] using hc
      exact ⟨le_trans (by exact_mod_cast hlo) hc'.1, le_trans hc'.2 (by exact_mod_cast hhi)⟩
    · obtain ⟨hyl, hyh⟩ := hmem _ hrest
      have hc' : ((a :: rest)[k - kLo]'(by simpa [hsl] using hlt)).Contains (f k) := by simpa [hsl] using hc
      exact ⟨le_trans (by exact_mod_cast hyl) hc'.1, le_trans hc'.2 (by exact_mod_cast hyh)⟩

private theorem logFrom1_realSliceAt {logMax prec : ℕ} (hlogMax : 2 ≤ logMax) :
    let logFrom1 := point 0 :: (PrimalHybrid.bddFastLogList logMax prec).drop 2
    RealSliceAt (fun j => Real.log (j : ℝ)) (logFrom1.take logMax) 1 logMax := by
  intro logFrom1
  have hstream := logSStreamAt_fromFastLogArray logMax prec
  have hlenDrop : logMax - 1 ≤ ((PrimalHybrid.bddFastLogList logMax prec).drop 2).length := by
    rcases hstream logMax hlogMax le_rfl with ⟨hlt, _⟩; omega
  have hlen1 : logMax ≤ logFrom1.length := by
    dsimp only [logFrom1]; rw [List.length_cons]; omega
  refine ⟨by rw [List.length_take]; omega, fun j hj1 hjMax => ?_⟩
  have hltT : j - 1 < (logFrom1.take logMax).length := by rw [List.length_take]; omega
  refine ⟨hltT, ?_⟩
  rw [List.getElem_take]
  rcases (show j = 1 ∨ 2 ≤ j by omega) with rfl | hj2
  · simp only [Nat.sub_self, logFrom1, List.getElem_cons_zero]
    simpa using point_contains (0 : ℚ)
  · rcases hstream j hj2 hjMax with ⟨hlt2, hc2⟩
    have hidx : j - 1 = (j - 2) + 1 := by omega
    have hget : logFrom1[j - 1]'(by omega) = ((PrimalHybrid.bddFastLogList logMax prec).drop 2)[j - 2]'hlt2 := by
      dsimp only [logFrom1]; simp only [hidx, List.getElem_cons_succ]
    rwa [hget]

private theorem dslLogVolCirculantInterval_contains {n prec : ℕ} {sigmaSSq : Interval}
    {sigmaS γ : ℝ} (hn : 1 ≤ n) (hSigSPos : 0 < sigmaS)
    (hVarPos : 0 < sigmaSSq.lo) (hVar : sigmaSSq.Contains (sigmaS ^ 2))
    (hγ : eulerGammaInterval.Contains γ) :
    (dslLogVolCirculantInterval n sigmaSSq prec).Contains (dslLogVolCirculantReal n (sigmaS ^ 2) γ) := by
  rw [(ntru_dslLogVolCirculant_eq n hn (sigmaS ^ 2) γ (sq_pos_of_pos hSigSPos)).1]
  unfold dslLogVolCirculantInterval
  have hlnN : (logRat (n : ℚ) prec).Contains (Real.log (n : ℝ)) := by
    simpa [Rat.cast_natCast] using logRat_contains (n : ℚ) (by exact_mod_cast (show 0 < n by omega)) prec
  have hlnS := hVar.log hVarPos prec
  have hbase := (hlnN.add hlnS).sub hγ
  have hterm1 := hbase.scaleNonneg (by positivity : (0 : ℚ) ≤ (n : ℚ) / 2)
  have hterm2 := (ln2_contains.add (ofNat_contains (n - 1))).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  have htot := (hterm1.add hterm2).roundOut prec
  have hcast : (((n : ℚ) / 2 : ℚ) : ℝ) * (Real.log (n : ℝ) + Real.log (sigmaS ^ 2) - γ) +
      ((1 / 2 : ℚ) : ℝ) * (Real.log 2 + ((n - 1 : ℕ) : ℝ)) =
      ((n : ℝ) / 2) * (Real.log (n : ℝ) + Real.log (sigmaS ^ 2) - γ) +
        (Real.log 2 + ((n - 1 : ℕ) : ℝ)) / 2 := by
    push_cast; ring
  rwa [hcast] at htot

private theorem harmonicEvenLoop_contains (prec : ℕ) :
    ∀ (rem j : ℕ) (acc : Interval) (accR : ℝ),
      1 ≤ j → acc.Contains accR →
      (harmonicEvenLoop prec acc j rem).Contains
        (accR + ∑ l ∈ Finset.Ico j (j + rem), (1 : ℝ) / (l : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro j acc accR _ hacc
    simpa [harmonicEvenLoop] using hacc
  | succ m ih =>
    intro j acc accR hj1 hacc
    unfold harmonicEvenLoop
    have hdiv : (Interval.divNat (point 1) j prec).Contains ((1 : ℝ) / (j : ℝ)) :=
      divNat_contains (by simpa using point_contains (1 : ℚ)) hj1
    have hnext := (hacc.add hdiv).roundOut prec
    have hrec := ih (j + 1) _ (accR + (1 : ℝ) / (j : ℝ)) (by omega) hnext
    have hsplit : Finset.Ico j (j + (m + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + m)) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : j ∉ Finset.Ico (j + 1) (j + 1 + m) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc]
    exact hrec

private theorem harmonicOddLoop_contains (prec : ℕ) :
    ∀ (rem j : ℕ) (acc : Interval) (accR : ℝ),
      acc.Contains accR →
      (harmonicOddLoop prec acc j rem).Contains
        (accR + ∑ l ∈ Finset.Ico j (j + rem), (2 : ℝ) / ((2 * l + 1 : ℕ) : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro j acc accR hacc
    simpa [harmonicOddLoop] using hacc
  | succ m ih =>
    intro j acc accR hacc
    unfold harmonicOddLoop
    have hdiv : (Interval.divNat (point 2) (2 * j + 1) prec).Contains
        ((2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) :=
      divNat_contains (by simpa using point_contains (2 : ℚ)) (by omega)
    have hnext := (hacc.add hdiv).roundOut prec
    have hrec := ih (j + 1) _ (accR + (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) hnext
    have hsplit : Finset.Ico j (j + (m + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + m)) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : j ∉ Finset.Ico (j + 1) (j + 1 + m) := by simp
    rw [hsplit, Finset.sum_insert hnotmem, ← add_assoc]
    exact hrec

/-- **Interval Soundness of Half-Integer Gauss Digamma (`digammaHalfIntInterval`)**:
For every `m : ℕ` and `γ ∈ eulerGammaInterval`, `digammaHalfIntInterval m prec` encloses
`digammaHalfIntReal m γ`. -/
theorem digammaHalfIntInterval_contains (m prec : ℕ) {γ : ℝ}
    (hγ : eulerGammaInterval.Contains γ) :
    (digammaHalfIntInterval m prec).Contains (digammaHalfIntReal m γ) := by
  unfold digammaHalfIntInterval digammaHalfIntReal
  by_cases heven : m % 2 = 0
  · have hbeq : (m % 2 == 0) = true := beq_iff_eq.mpr heven
    rw [ite_eq_left hbeq, ite_eq_left heven]
    dsimp only
    have hsum : (if m / 2 ≤ 1 then point 0 else harmonicEvenLoop prec (point 0) 1 (m / 2 - 1)).Contains
        (∑ j ∈ Finset.Ico 1 (m / 2), (1 : ℝ) / (j : ℝ)) := by
      by_cases hk1 : m / 2 ≤ 1
      · rw [ite_eq_left hk1]
        have hempty : Finset.Ico 1 (m / 2) = ∅ := Finset.Ico_eq_empty (by omega)
        rw [hempty, Finset.sum_empty]
        simpa using point_contains (0 : ℚ)
      · rw [ite_eq_right hk1]
        have hloop := harmonicEvenLoop_contains prec (m / 2 - 1) 1 (point 0) 0 le_rfl
          (by simpa using point_contains (0 : ℚ))
        have hidx : 1 + (m / 2 - 1) = m / 2 := by omega
        simpa [hidx] using hloop
    exact (hγ.neg.add hsum).roundOut prec
  · have hbeq : ¬ (m % 2 == 0) = true := fun h => heven (beq_iff_eq.mp h)
    rw [ite_eq_right hbeq, ite_eq_right heven]
    dsimp only
    have hloop := harmonicOddLoop_contains prec (m / 2) 0 (point 0) 0
      (by simpa using point_contains (0 : ℚ))
    have hico : Finset.Ico 0 (0 + m / 2) = Finset.range (m / 2) := by
      ext l; simp [Finset.mem_range]
    rw [zero_add, hico] at hloop
    have h2ln2 : (scaleNonneg 2 Interval.ln2).Contains (2 * Real.log 2) := by
      simpa using ln2_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    exact ((hγ.neg.sub h2ln2).add hloop).roundOut prec

/-- Exact algebraic decomposition of `dslLogVolMatrixReal` into its `O(n)` even and odd
half-integer harmonic sums (cancelling `ψ(n)` identically). -/
theorem dslLogVolMatrixReal_eq_even_odd (n : ℕ) (sigmasq γ : ℝ) :
    dslLogVolMatrixReal n sigmasq γ =
      (1 / 2 : ℝ) * ((n : ℝ) * (Real.log sigmasq - γ) +
        (if n % 2 = 1 then Real.log 2 else 0) +
        ((∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ)) +
         (∑ k ∈ Finset.Ico ((n + 1) / 2) n, ∑ j ∈ Finset.range k, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)))) := by
  unfold dslLogVolMatrixReal
  have hcancel :
      (n : ℝ) * (Real.log sigmasq + Real.log 2 + digammaHalfIntReal (2 * n) γ) / 2 +
        (∑ i ∈ Finset.range n, (digammaHalfIntReal (2 * n - i) γ - digammaHalfIntReal (2 * n) γ)) / 2 =
      (n : ℝ) * (Real.log sigmasq + Real.log 2) / 2 +
        (∑ i ∈ Finset.range n, digammaHalfIntReal (2 * n - i) γ) / 2 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hcancel]
  have hreindex :
      ∑ i ∈ Finset.range n, digammaHalfIntReal (2 * n - i) γ =
      ∑ m ∈ Finset.Ico (n + 1) (2 * n + 1), digammaHalfIntReal m γ := by
    refine Finset.sum_bij (fun i _ => 2 * n - i) ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi; simp only [Finset.mem_Ico]; omega
    · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_range] at hi₁ hi₂; omega
    · intro m hm; simp only [Finset.mem_Ico] at hm
      exact ⟨2 * n - m, by simp only [Finset.mem_range]; omega, by omega⟩
    · intro _ _; rfl
  rw [hreindex, ← Finset.sum_filter_add_sum_filter_not (Finset.Ico (n + 1) (2 * n + 1)) (fun m => m % 2 = 0)]
  have hevenSum :
      ∑ m ∈ (Finset.Ico (n + 1) (2 * n + 1)).filter (fun m => m % 2 = 0), digammaHalfIntReal m γ =
      ((n - n / 2 : ℕ) : ℝ) * (-γ) +
        ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ) := by
    have hbij :
        ∑ m ∈ (Finset.Ico (n + 1) (2 * n + 1)).filter (fun m => m % 2 = 0), digammaHalfIntReal m γ =
        ∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), (-γ + ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ)) := by
      refine Finset.sum_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        refine ⟨2 * k, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      · intro m hm
        simp only [Finset.mem_filter] at hm
        unfold digammaHalfIntReal
        rw [ite_eq_left hm.2]
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : n + 1 - (n / 2 + 1) = n - n / 2 := by omega
    rw [hcard]
  have hoddSum :
      ∑ m ∈ (Finset.Ico (n + 1) (2 * n + 1)).filter (fun m => ¬ m % 2 = 0), digammaHalfIntReal m γ =
      ((n / 2 : ℕ) : ℝ) * (-γ - 2 * Real.log 2) +
        ∑ k ∈ Finset.Ico ((n + 1) / 2) n, ∑ j ∈ Finset.range k, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ) := by
    have hbij :
        ∑ m ∈ (Finset.Ico (n + 1) (2 * n + 1)).filter (fun m => ¬ m % 2 = 0), digammaHalfIntReal m γ =
        ∑ k ∈ Finset.Ico ((n + 1) / 2) n, (-γ - 2 * Real.log 2 + ∑ j ∈ Finset.range k, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_bij (fun m _ => m / 2) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_filter, Finset.mem_Ico] at hm ⊢; omega
      · intro m₁ hm₁ m₂ hm₂ heq; simp only [Finset.mem_filter, Finset.mem_Ico] at hm₁ hm₂; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        refine ⟨2 * k + 1, ?_, by omega⟩
        simp only [Finset.mem_filter, Finset.mem_Ico]; omega
      · intro m hm
        simp only [Finset.mem_filter] at hm
        unfold digammaHalfIntReal
        rw [ite_eq_right hm.2]
    rw [hbij, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hcard : n - (n + 1) / 2 = n / 2 := by omega
    rw [hcard]
  rw [hevenSum, hoddSum]
  have hsubNat : ((n - n / 2 : ℕ) : ℝ) = (n : ℝ) - ((n / 2 : ℕ) : ℝ) := Nat.cast_sub (Nat.div_le_self n 2)
  rw [hsubNat]
  by_cases hodd : n % 2 = 1
  · rw [ite_eq_left hodd]
    have h2 : 2 * (n / 2) + 1 = n := by omega
    have h2R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h2
    rw [← h2R]; ring
  · rw [ite_eq_right hodd]
    have h2 : 2 * (n / 2) = n := by omega
    have h2R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast h2
    rw [← h2R]; ring

private theorem dslMatrixEvenSumLoop_contains (a prec : ℕ) :
    ∀ (rem k : ℕ) (curE accE : Interval) (accR : ℝ),
      1 ≤ k →
      curE.Contains (∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ)) →
      accE.Contains accR →
      (dslMatrixEvenSumLoop a prec curE accE k rem).Contains
        (accR + ∑ l ∈ (Finset.Ico k (k + rem)).filter (fun l => a ≤ l),
          ∑ j ∈ Finset.Ico 1 l, (1 : ℝ) / (j : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro k curE accE accR _ _ hacc
    simpa [dslMatrixEvenSumLoop] using hacc
  | succ m ih =>
    intro k curE accE accR hk1 hcur hacc
    unfold dslMatrixEvenSumLoop
    have hdiv : (Interval.divNat (point 1) k prec).Contains ((1 : ℝ) / (k : ℝ)) :=
      divNat_contains (by simpa using point_contains (1 : ℚ)) hk1
    have hnextCur : ((curE.add (Interval.divNat (point 1) k prec)).roundOut prec).Contains
        (∑ j ∈ Finset.Ico 1 (k + 1), (1 : ℝ) / (j : ℝ)) := by
      have hsplit : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : k ∉ Finset.Ico 1 k := by simp
      rw [hsplit, Finset.sum_insert hnotmem, add_comm]
      exact (hcur.add hdiv).roundOut prec
    have hicoSplit : Finset.Ico k (k + (m + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + m)) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnotmem : k ∉ Finset.Ico (k + 1) (k + 1 + m) := by simp
    by_cases hak : a ≤ k
    · rw [ite_eq_left hak]
      have hnextAcc := (hacc.add hcur).roundOut prec
      have hrec := ih (k + 1) _ _ (accR + ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ)) (by omega) hnextCur hnextAcc
      rw [hicoSplit, Finset.filter_insert, ite_eq_left hak, Finset.sum_insert (by simp), ← add_assoc]
      exact hrec
    · rw [ite_eq_right hak]
      have hrec := ih (k + 1) _ _ accR (by omega) hnextCur hacc
      rw [hicoSplit, Finset.filter_insert, ite_eq_right hak]
      exact hrec

private theorem dslMatrixOddSumLoop_contains (c prec : ℕ) :
    ∀ (rem k : ℕ) (curO accO : Interval) (accR : ℝ),
      curO.Contains (∑ j ∈ Finset.range k, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) →
      accO.Contains accR →
      (dslMatrixOddSumLoop c prec curO accO k rem).Contains
        (accR + ∑ l ∈ (Finset.Ico k (k + rem)).filter (fun l => c ≤ l),
          ∑ j ∈ Finset.range l, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
  intro rem
  induction rem with
  | zero =>
    intro k curO accO accR _ hacc
    simpa [dslMatrixOddSumLoop] using hacc
  | succ m ih =>
    intro k curO accO accR hcur hacc
    unfold dslMatrixOddSumLoop
    have hdiv : (Interval.divNat (point 2) (2 * k + 1) prec).Contains
        ((2 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) :=
      divNat_contains (by simpa using point_contains (2 : ℚ)) (by omega)
    have hnextCur : ((curO.add (Interval.divNat (point 2) (2 * k + 1) prec)).roundOut prec).Contains
        (∑ j ∈ Finset.range (k + 1), (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
      rw [Finset.sum_range_succ]
      exact (hcur.add hdiv).roundOut prec
    have hicoSplit : Finset.Ico k (k + (m + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + m)) := by
      ext l; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    by_cases hck : c ≤ k
    · rw [ite_eq_left hck]
      have hnextAcc := (hacc.add hcur).roundOut prec
      have hrec := ih (k + 1) _ _ (accR + ∑ j ∈ Finset.range k, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) hnextCur hnextAcc
      rw [hicoSplit, Finset.filter_insert, ite_eq_left hck, Finset.sum_insert (by simp), ← add_assoc]
      exact hrec
    · rw [ite_eq_right hck]
      have hrec := ih (k + 1) _ _ accR hnextCur hacc
      rw [hicoSplit, Finset.filter_insert, ite_eq_right hck]
      exact hrec

/-- **Interval Soundness of Matrix Dense-Sublattice Log-Volume (`dslLogVolMatrixInterval`)**:
For every `n ≥ 1`, `sigmaS² ∈ sigmaSSq` (`0 < sigmaSSq.lo`), and `γ ∈ eulerGammaInterval`,
`dslLogVolMatrixInterval n sigmaSSq prec` encloses `dslLogVolMatrixReal n (sigmaS ^ 2) γ`. -/
theorem dslLogVolMatrixInterval_contains {n prec : ℕ} {sigmaSSq : Interval}
    {sigmaS γ : ℝ} (hn : 1 ≤ n)
    (hVarPos : 0 < sigmaSSq.lo) (hVar : sigmaSSq.Contains (sigmaS ^ 2))
    (hγ : eulerGammaInterval.Contains γ) :
    (dslLogVolMatrixInterval n sigmaSSq prec).Contains (dslLogVolMatrixReal n (sigmaS ^ 2) γ) := by
  rw [dslLogVolMatrixReal_eq_even_odd]
  unfold dslLogVolMatrixInterval
  rw [ite_eq_right (by simp; omega : ¬ (n == 0) = true)]
  dsimp only
  have hlnS := hVar.log hVarPos prec
  have htermBase := (hlnS.sub hγ).scaleNonneg (Nat.cast_nonneg n)
  have htermLn2 : (if n % 2 == 1 then Interval.ln2 else point 0).Contains
      (if n % 2 = 1 then Real.log 2 else 0) := by
    by_cases hodd : n % 2 = 1
    · rw [ite_eq_left (beq_iff_eq.mpr hodd), ite_eq_left hodd]; exact ln2_contains
    · rw [ite_eq_right (fun h => hodd (beq_iff_eq.mp h)), ite_eq_right hodd]
      simpa using point_contains (0 : ℚ)
  have hsumEven : (dslMatrixEvenSumLoop (n / 2 + 1) prec (point 0) (point 0) 1 n).Contains
      (∑ k ∈ Finset.Ico (n / 2 + 1) (n + 1), ∑ j ∈ Finset.Ico 1 k, (1 : ℝ) / (j : ℝ)) := by
    have h0 : (point (0 : ℚ)).Contains (∑ j ∈ Finset.Ico (1 : ℕ) 1, (1 : ℝ) / (j : ℝ)) := by
      simp only [Finset.Ico_self, Finset.sum_empty]; simpa using point_contains (0 : ℚ)
    have hloop := dslMatrixEvenSumLoop_contains (n / 2 + 1) prec n 1 (point 0) (point 0) 0 le_rfl h0
      (by simpa using point_contains (0 : ℚ))
    have hfilt : (Finset.Ico 1 (1 + n)).filter (fun l => n / 2 + 1 ≤ l) = Finset.Ico (n / 2 + 1) (n + 1) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, zero_add] at hloop
    exact hloop
  have hsumOdd : (dslMatrixOddSumLoop ((n + 1) / 2) prec (point 0) (point 0) 0 n).Contains
      (∑ k ∈ Finset.Ico ((n + 1) / 2) n, ∑ j ∈ Finset.range k, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
    have h0 : (point (0 : ℚ)).Contains (∑ j ∈ Finset.range 0, (2 : ℝ) / ((2 * j + 1 : ℕ) : ℝ)) := by
      simp only [Finset.range_zero, Finset.sum_empty]; simpa using point_contains (0 : ℚ)
    have hloop := dslMatrixOddSumLoop_contains ((n + 1) / 2) prec n 0 (point 0) (point 0) 0 h0
      (by simpa using point_contains (0 : ℚ))
    have hfilt : (Finset.Ico 0 (0 + n)).filter (fun l => (n + 1) / 2 ≤ l) = Finset.Ico ((n + 1) / 2) n := by
      ext l; simp only [Finset.mem_filter, Finset.mem_Ico]; omega
    rw [hfilt, zero_add] at hloop
    exact hloop
  have htot := (((htermBase.add htermLn2).add (hsumEven.add hsumOdd)).scaleNonneg
    (by norm_num : (0 : ℚ) ≤ 1 / 2)).roundOut prec
  simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] using htot

/-- **Unified Interval Soundness of Dense-Sublattice Log-Volume across ALL `NTRUType`s**: -/
theorem dslLogVolForTypeInterval_contains (t : NTRUType) {n prec : ℕ} {sigmaSSq : Interval}
    {sigmaS γ : ℝ} (hn : 1 ≤ n) (hSigSPos : 0 < sigmaS)
    (hVarPos : 0 < sigmaSSq.lo) (hVar : sigmaSSq.Contains (sigmaS ^ 2))
    (hγ : eulerGammaInterval.Contains γ) :
    (dslLogVolForTypeInterval t n sigmaSSq prec).Contains
      (dslLogVolForTypeReal t n (sigmaS ^ 2) γ) := by
  cases t with
  | matrix => exact dslLogVolMatrixInterval_contains hn hVarPos hVar hγ
  | circulant => exact dslLogVolCirculantInterval_contains hn hSigSPos hVarPos hVar hγ
  | fixed => exact dslLogVolCirculantInterval_contains hn hSigSPos hVarPos hVar hγ

private lemma digammaHalfIntReal_add_two (m : ℕ) (hm : 1 ≤ m) (γ : ℝ) :
    digammaHalfIntReal (m + 2) γ = digammaHalfIntReal m γ + 2 / (m : ℝ) := by
  unfold digammaHalfIntReal
  by_cases hev : m % 2 = 0
  · have hev2 : (m + 2) % 2 = 0 := by omega
    rw [ite_eq_left hev2, ite_eq_left hev]
    have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
    have hm2 : 1 ≤ m / 2 := by omega
    rw [hdiv, Finset.sum_Ico_succ_top hm2]
    have hcast : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
      have : m = 2 * (m / 2) := by omega
      exact_mod_cast this
    have hmPos : (0 : ℝ) < ((m / 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m / 2 by omega)
    rw [hcast]; field_simp [hmPos.ne']; ring
  · have hodd2 : (m + 2) % 2 ≠ 0 := by omega
    rw [ite_eq_right hodd2, ite_eq_right hev]
    have hdiv : (m + 2) / 2 = m / 2 + 1 := by omega
    rw [hdiv, Finset.sum_range_succ]
    have hcast : (2 * (m / 2) + 1 : ℕ) = m := by omega
    rw [hcast]; ring

/-- Generalized tail-recursive soundness invariant for `digammaHalfIntRevAux`. -/
private theorem digammaHalfIntRevAux_sound (prec : ℕ) {γ : ℝ} :
    ∀ (rem m : ℕ) (curOdd curEven : Interval) (acc : List Interval),
      1 ≤ m →
      acc.length ≤ m - 1 →
      (m % 2 = 1 → curOdd.Contains (digammaHalfIntReal m γ) ∧ curEven.Contains (digammaHalfIntReal (m + 1) γ)) →
      (m % 2 = 0 → curEven.Contains (digammaHalfIntReal m γ) ∧ curOdd.Contains (digammaHalfIntReal (m + 1) γ)) →
      (∀ i : ℕ, (hi : i < acc.length) → (acc[i]'hi).Contains (digammaHalfIntReal (m - 1 - i) γ)) →
      let res := digammaHalfIntRevAux prec m curOdd curEven acc rem
      res.1.length = acc.length + rem ∧
      (∀ i : ℕ, (hi : i < res.1.length) → (res.1[i]'hi).Contains (digammaHalfIntReal (m + rem - 1 - i) γ)) ∧
      ((m + rem) % 2 = 1 → res.2.1.Contains (digammaHalfIntReal (m + rem) γ) ∧ res.2.2.Contains (digammaHalfIntReal (m + rem + 1) γ)) ∧
      ((m + rem) % 2 = 0 → res.2.2.Contains (digammaHalfIntReal (m + rem) γ) ∧ res.2.1.Contains (digammaHalfIntReal (m + rem + 1) γ)) := by
  intro rem
  induction rem with
  | zero =>
    intro m curOdd curEven acc _ _ hodd heven hacc
    refine ⟨by simp [digammaHalfIntRevAux], ?_, ?_, ?_⟩
    · intro i hi
      simp only [digammaHalfIntRevAux, Nat.add_zero] at hi ⊢
      exact hacc i hi
    · simpa [digammaHalfIntRevAux] using hodd
    · simpa [digammaHalfIntRevAux] using heven
  | succ rem' ih =>
    intro m curOdd curEven acc hm1 hlen hodd heven hacc
    unfold digammaHalfIntRevAux
    by_cases hmOdd : m % 2 = 1
    · rw [ite_eq_left (by simp [hmOdd])]
      obtain ⟨hOddC, hEvenC⟩ := hodd hmOdd
      set nextOdd := (curOdd.add (divNat (point 2) m prec)).roundOut prec
      have hNextOddC : nextOdd.Contains (digammaHalfIntReal (m + 2) γ) := by
        rw [digammaHalfIntReal_add_two m hm1 γ]
        have hdiv := divNat_contains (point_contains (2 : ℚ)) hm1 (prec := prec)
        simpa [nextOdd] using (hOddC.add hdiv).roundOut prec
      have hacc' : ∀ i : ℕ, (hi : i < (curOdd :: acc).length) →
          ((curOdd :: acc)[i]'hi).Contains (digammaHalfIntReal (m + 1 - 1 - i) γ) := by
        intro i hi
        cases i with
        | zero => simpa using hOddC
        | succ i' =>
          have hi' : i' < acc.length := by simpa using hi
          have hsub : m - (i' + 1) = m - 1 - i' := by omega
          simpa [hsub] using hacc i' hi'
      have hstep := ih (m + 1) nextOdd curEven (curOdd :: acc) (by omega)
        (by simp; omega) (fun h => by omega)
        (fun _ => ⟨hEvenC, by simpa [Nat.add_assoc] using hNextOddC⟩) hacc'
      have hadd1 : m + 1 + rem' = m + (rem' + 1) := by omega
      have hlen1 : acc.length + 1 + rem' = acc.length + (rem' + 1) := by omega
      simpa [hadd1, hlen1] using hstep
    · have hmEv : m % 2 = 0 := by omega
      rw [ite_eq_right (by simp [hmEv])]
      obtain ⟨hEvenC, hOddC⟩ := heven hmEv
      set nextEven := (curEven.add (divNat (point 2) m prec)).roundOut prec
      have hNextEvenC : nextEven.Contains (digammaHalfIntReal (m + 2) γ) := by
        rw [digammaHalfIntReal_add_two m hm1 γ]
        have hdiv := divNat_contains (point_contains (2 : ℚ)) hm1 (prec := prec)
        simpa [nextEven] using (hEvenC.add hdiv).roundOut prec
      have hacc' : ∀ i : ℕ, (hi : i < (curEven :: acc).length) →
          ((curEven :: acc)[i]'hi).Contains (digammaHalfIntReal (m + 1 - 1 - i) γ) := by
        intro i hi
        cases i with
        | zero => simpa using hEvenC
        | succ i' =>
          have hi' : i' < acc.length := by simpa using hi
          have hsub : m - (i' + 1) = m - 1 - i' := by omega
          simpa [hsub] using hacc i' hi'
      have hstep := ih (m + 1) curOdd nextEven (curEven :: acc) (by omega)
        (by simp; omega)
        (fun _ => ⟨hOddC, by simpa [Nat.add_assoc] using hNextEvenC⟩) (fun h => by omega) hacc'
      have hadd1 : m + 1 + rem' = m + (rem' + 1) := by omega
      have hlen1 : acc.length + 1 + rem' = acc.length + (rem' + 1) := by omega
      simpa [hadd1, hlen1] using hstep

private theorem dsdProjLossReal_step (n k : ℕ) (γ : ℝ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    dsdProjLossReal n (k - 1) γ =
      dsdProjLossReal n k γ + (1 / 2 : ℝ) * (digammaHalfIntReal k γ - digammaHalfIntReal (n + k) γ) := by
  unfold dsdProjLossReal
  have hsplit : Finset.Ioc (k - 1) n = insert k (Finset.Ioc k n) := by
    ext l; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnotmem : k ∉ Finset.Ioc k n := by simp
  rw [hsplit, Finset.sum_insert hnotmem]
  ring

/-- Reversed slice predicate: `sl` has length `l` and `sl[i]` encloses `f (l - i)` (`0 ≤ i < l`). -/
private def RevSliceAt (f : ℕ → ℝ) (sl : List Interval) (l : ℕ) : Prop :=
  sl.length = l ∧
  ∀ i : ℕ, (hi : i < sl.length) → (sl[i]'hi).Contains (f (l - i))

private theorem dsdProjLossListAux_sound {n prec : ℕ} {γ : ℝ} :
    ∀ (dgKRev dgNKRev : List Interval) (l : ℕ) (curAcc : Interval) (acc : List Interval),
      1 ≤ l → l ≤ n →
      RevSliceAt (fun j => digammaHalfIntReal j γ) dgKRev l →
      RevSliceAt (fun j => digammaHalfIntReal (n + j) γ) dgNKRev l →
      curAcc.Contains (dsdProjLossReal n l γ) →
      (l = n → acc = []) →
      (l < n → RealSliceAt (fun j => dsdProjLossReal n j γ) acc (l + 1) n) →
      RealSliceAt (fun j => dsdProjLossReal n j γ) (dsdProjLossListAux prec dgKRev dgNKRev curAcc acc) 1 n := by
  intro dgKRev
  induction dgKRev with
  | nil => intro _ l _ _ hl1 _ hK; have := hK.1; simp at this; omega
  | cons dgK dgKRest ih =>
    intro dgNKRev l curAcc acc hl1 hln hK hNK hcur hnil hrest
    cases dgNKRev with
    | nil => have := hNK.1; simp at this; omega
    | cons dgNK dgNKRest =>
      unfold dsdProjLossListAux
      dsimp only
      have hcons : RealSliceAt (fun j => dsdProjLossReal n j γ) (curAcc :: acc) l n := by
        by_cases heq : l = n
        · have hacc : acc = [] := hnil heq
          rw [hacc]
          refine ⟨by simp; omega, fun k hk1 hk2 => ?_⟩
          have hkeq : k = l := by omega
          subst hkeq; exact ⟨by simp, by simpa using hcur⟩
        · have hsl := hrest (by omega)
          refine ⟨by rw [List.length_cons, hsl.1]; omega, fun k hk1 hk2 => ?_⟩
          by_cases hkeq : k = l
          · subst hkeq; exact ⟨by simp, by simpa using hcur⟩
          · rcases hsl.2 k (by omega) hk2 with ⟨hlt', hc'⟩
            have hidx : k - l = (k - (l + 1)) + 1 := by omega
            have hltC : k - l < (curAcc :: acc).length := by rw [hidx, List.length_cons]; omega
            refine ⟨hltC, ?_⟩
            have hget : (curAcc :: acc)[k - l]'hltC = acc[k - (l + 1)]'hlt' := by
              simp only [hidx, List.getElem_cons_succ]
            rwa [hget]
      cases hRest : dgKRest with
      | nil =>
        have hlEq : l = 1 := by have := hK.1; simp [hRest] at this; omega
        subst hlEq
        exact hcons
      | cons hd tl =>
        have hl2 : 2 ≤ l := by have := hK.1; simp [hRest] at this; omega
        have hdgK : dgK.Contains (digammaHalfIntReal l γ) := by
          have := hK.2 0 (by simp)
          simpa using this
        have hdgNK : dgNK.Contains (digammaHalfIntReal (n + l) γ) := by
          have := hNK.2 0 (by simp)
          simpa using this
        have hterm := (hdgK.sub hdgNK).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
        have hnextC : ((curAcc.add (scaleNonneg (1 / 2) (dgK.sub dgNK))).roundOut prec).Contains
            (dsdProjLossReal n (l - 1) γ) := by
          have hstep := dsdProjLossReal_step n l γ hl1 hln
          have hadd := (hcur.add hterm).roundOut prec
          have hrew : dsdProjLossReal n l γ +
              ((1 / 2 : ℚ) : ℝ) * (digammaHalfIntReal l γ - digammaHalfIntReal (n + l) γ) =
              dsdProjLossReal n (l - 1) γ := by
            simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hstep.symm
          rwa [hrew] at hadd
        have hKRest : RevSliceAt (fun j => digammaHalfIntReal j γ) (hd :: tl) (l - 1) := by
          refine ⟨by have := hK.1; simp [hRest] at this ⊢; omega, fun i hi => ?_⟩
          have hi' : i + 1 < (dgK :: dgKRest).length := by simp [hRest] at hi ⊢; omega
          have hc := hK.2 (i + 1) hi'
          have hget : (dgK :: dgKRest)[i + 1]'hi' = (hd :: tl)[i]'hi := by simp [hRest]
          have hidx : l - (i + 1) = (l - 1) - i := by omega
          rw [hget, hidx] at hc
          exact hc
        have hNKRest : RevSliceAt (fun j => digammaHalfIntReal (n + j) γ) dgNKRest (l - 1) := by
          refine ⟨by have := hNK.1; simp at this; omega, fun i hi => ?_⟩
          have hi' : i + 1 < (dgNK :: dgNKRest).length := by simp; exact hi
          have hc := hNK.2 (i + 1) hi'
          have hidx : l - (i + 1) = (l - 1) - i := by omega
          simpa [hidx] using hc
        simpa [hRest] using ih dgNKRest (l - 1) _ (curAcc :: acc) (by omega) (by omega)
          (hRest.symm ▸ hKRest) hNKRest hnextC (fun h => by omega)
          (fun _ => by simpa [Nat.sub_add_cancel hl1] using hcons)

private theorem ghFrom1_realSliceAt {n logMax prec : ℕ} (hn : 1 ≤ n) (hlogMax : n ≤ logMax) :
    let ghFrom1 := point 0 :: (PrimalHybrid.bddGhOffsetListFromLogList logMax
      (PrimalHybrid.bddFastLogList logMax prec) prec).drop 2
    RealSliceAt ghOffsetReal (ghFrom1.take n) 1 n := by
  intro ghFrom1
  have hgh2 := ghSliceAt_fromFastLogArray logMax prec
  have hlenDrop : logMax - 1 ≤ ((PrimalHybrid.bddGhOffsetListFromLogList logMax
      (PrimalHybrid.bddFastLogList logMax prec) prec).drop 2).length := by
    by_cases h2 : 2 ≤ logMax
    · rcases hgh2 logMax h2 le_rfl with ⟨hlt, _⟩; omega
    · omega
  have hlen1 : n ≤ ghFrom1.length := by
    dsimp only [ghFrom1]; rw [List.length_cons]; omega
  refine ⟨by rw [List.length_take]; omega, fun k hk1 hkn => ?_⟩
  have hltT : k - 1 < (ghFrom1.take n).length := by rw [List.length_take]; omega
  refine ⟨hltT, ?_⟩
  rw [List.getElem_take]
  rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
  · simp only [Nat.sub_self, ghFrom1, List.getElem_cons_zero]
    unfold ghOffsetReal
    simpa [Interval.ghConstant] using point_contains (0 : ℚ)
  · rcases hgh2 k hk2 (le_trans hkn hlogMax) with ⟨hlt2, hc2⟩
    have hidx : k - 1 = (k - 2) + 1 := by omega
    have hget : ghFrom1[k - 1]'(by omega) =
        ((PrimalHybrid.bddGhOffsetListFromLogList logMax (PrimalHybrid.bddFastLogList logMax prec) prec).drop 2)[k - 2]'hlt2 := by
      dsimp only [ghFrom1]; simp only [hidx, List.getElem_cons_succ]
    rwa [hget]

private theorem dsdConstTermListAux_sound {n q prec : ℕ} {ntruType : NTRUType}
    {dslLv logQPlusXi : Interval} {xi sigmaS γ : ℝ}
    (hdsl : dslLv.Contains (dslLogVolForTypeReal ntruType n (sigmaS ^ 2) γ))
    (hlogQX : logQPlusXi.Contains (Real.log (q : ℝ) + Real.log xi)) :
    ∀ (ghRem plRem logNKRem : List Interval) (kCur : ℕ),
      1 ≤ kCur → kCur ≤ n + 1 →
      (kCur ≤ n → RealSliceAt ghOffsetReal ghRem kCur n) →
      (kCur ≤ n → RealSliceAt (fun j => dsdProjLossReal n j γ) plRem kCur n) →
      (kCur ≤ n → RealSliceAt (fun j => Real.log ((n + j : ℕ) : ℝ)) logNKRem kCur n) →
      (kCur ≤ n → RealSliceAt (fun k => dsdConstTermReal n q k xi sigmaS γ ntruType)
        (dsdConstTermListAux n prec dslLv logQPlusXi kCur ghRem plRem logNKRem) kCur n) := by
  intro ghRem
  induction ghRem with
  | nil =>
    intro plRem logNKRem kCur _ _ hgh _ _ hkn
    have hlen := (hgh hkn).1; simp at hlen; omega
  | cons ghK ghRest ih =>
    intro plRem logNKRem kCur hk1 hkn1 hgh hpl hnk hkn
    cases plRem with
    | nil => have hlen := (hpl hkn).1; simp at hlen; omega
    | cons plK plRest =>
      cases logNKRem with
      | nil => have hlen := (hnk hkn).1; simp at hlen; omega
      | cons logNK logNKRest =>
        unfold dsdConstTermListAux
        dsimp only
        have hghK : ghK.Contains (ghOffsetReal kCur) := by
          rcases (hgh hkn).2 kCur le_rfl hkn with ⟨_, hc⟩; simpa using hc
        have hplK : plK.Contains (dsdProjLossReal n kCur γ) := by
          rcases (hpl hkn).2 kCur le_rfl hkn with ⟨_, hc⟩; simpa using hc
        have hlogNK : logNK.Contains (Real.log ((n + kCur : ℕ) : ℝ)) := by
          rcases (hnk hkn).2 kCur le_rfl hkn with ⟨_, hc⟩; simpa using hc
        have hvolDiv := divNat_contains (hdsl.add hplK) hk1 (prec := prec)
        have hqCoeffNn : (0 : ℚ) ≤ (n : ℚ) / ((2 * kCur : ℕ) : ℚ) := by positivity
        have hqTerm := hlogQX.scaleNonneg hqCoeffNn
        have hhalfNK := hlogNK.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
        have hctK : (((ghK.add ((dslLv.add plK).divNat kCur prec)).sub
            (scaleNonneg ((n : ℚ) / ((2 * kCur : ℕ) : ℚ)) logQPlusXi)).sub
            (scaleNonneg (1 / 2) logNK)).roundOut prec
            |>.Contains (dsdConstTermReal n q kCur xi sigmaS γ ntruType) := by
          have hraw := (((hghK.add hvolDiv).sub hqTerm).sub hhalfNK).roundOut prec
          unfold dsdConstTermReal
          have hrew : ghOffsetReal kCur + (dslLogVolForTypeReal ntruType n (sigmaS ^ 2) γ + dsdProjLossReal n kCur γ) / (kCur : ℝ) -
              (((n : ℚ) / ((2 * kCur : ℕ) : ℚ) : ℚ) : ℝ) * (Real.log (q : ℝ) + Real.log xi) -
              ((1 / 2 : ℚ) : ℝ) * Real.log ((n + kCur : ℕ) : ℝ) =
              ghOffsetReal kCur + (dslLogVolForTypeReal ntruType n (sigmaS ^ 2) γ + dsdProjLossReal n kCur γ) / (kCur : ℝ) -
              ((n : ℝ) / (2 * (kCur : ℝ))) * (Real.log (q : ℝ) + Real.log xi) -
              (1 / 2 : ℝ) * Real.log ((n + kCur : ℕ) : ℝ) := by
            push_cast; ring
          rwa [hrew] at hraw
        by_cases hlast : kCur = n
        · subst hlast
          have hghNil : ghRest = [] := by have := (hgh le_rfl).1; simp at this; exact this
          have hplNil : plRest = [] := by have := (hpl le_rfl).1; simp at this; exact this
          have hnkNil : logNKRest = [] := by have := (hnk le_rfl).1; simp at this; exact this
          rw [hghNil, hplNil, hnkNil]
          unfold dsdConstTermListAux
          refine ⟨by simp, fun k hk1' hk2' => ?_⟩
          have hkeq : k = kCur := by omega
          subst hkeq; exact ⟨by simp, by simpa using hctK⟩
        · have hlt : kCur < n := by omega
          have hghNext : RealSliceAt ghOffsetReal ghRest (kCur + 1) n := by
            simpa using realSliceAt_drop (hgh hkn) (kMid := kCur) le_rfl hlt
          have hplNext : RealSliceAt (fun j => dsdProjLossReal n j γ) plRest (kCur + 1) n := by
            simpa using realSliceAt_drop (hpl hkn) (kMid := kCur) le_rfl hlt
          have hnkNext : RealSliceAt (fun j => Real.log ((n + j : ℕ) : ℝ)) logNKRest (kCur + 1) n := by
            simpa using realSliceAt_drop (hnk hkn) (kMid := kCur) le_rfl hlt
          have htail := ih plRest logNKRest (kCur + 1) (by omega) (by omega)
            (fun _ => hghNext) (fun _ => hplNext) (fun _ => hnkNext) (by omega)
          set ctHead := (((ghK.add ((dslLv.add plK).divNat kCur prec)).sub
              (scaleNonneg ((n : ℚ) / ((2 * kCur : ℕ) : ℚ)) logQPlusXi)).sub
              (scaleNonneg (1 / 2) logNK)).roundOut prec
          refine ⟨by rw [List.length_cons, htail.1]; omega, fun k hk1' hk2' => ?_⟩
          by_cases hkeq : k = kCur
          · subst hkeq; exact ⟨by simp, by simpa [ctHead] using hctK⟩
          · rcases htail.2 k (by omega) hk2' with ⟨hlt', hc'⟩
            have hidx : k - kCur = (k - (kCur + 1)) + 1 := by omega
            have hltC : k - kCur < (ctHead :: dsdConstTermListAux n prec dslLv logQPlusXi (kCur + 1) ghRest plRest logNKRest).length := by
              rw [hidx, List.length_cons]; omega
            refine ⟨hltC, ?_⟩
            have hget : (ctHead :: dsdConstTermListAux n prec dslLv logQPlusXi (kCur + 1) ghRest plRest logNKRest)[k - kCur]'hltC =
                (dsdConstTermListAux n prec dslLv logQPlusXi (kCur + 1) ghRest plRest logNKRest)[k - (kCur + 1)]'hlt' := by
              simp only [hidx, List.getElem_cons_succ]
            rwa [hget]

private theorem dsdBuildKBlocks_cover {f : ℕ → ℝ} {n kStep : ℕ} (hkStep : 1 ≤ kStep) :
    ∀ (rem kLo : ℕ) (ctRem : List Interval) (k : ℕ),
      1 ≤ kLo → kLo ≤ k → k ≤ min n (kLo + rem * kStep - 1) →
      RealSliceAt f ctRem kLo n →
      ∃ kLo' kHi' ctSl ctH,
        (kLo', kHi', ctSl, ctH) ∈ dsdBuildKBlocks n kStep kLo ctRem rem ∧
        1 ≤ kLo' ∧ kLo' ≤ k ∧ k ≤ kHi' ∧ kHi' ≤ n ∧
        RealSliceAt f ctSl kLo' kHi' ∧
        ctH = PrimalHybrid.bddGhListHull ctSl := by
  intro rem
  induction rem with
  | zero => intro kLo _ k _ h1 h2; omega
  | succ m ih =>
    intro kLo ctRem k hkLo1 h1 h2 hslice
    unfold dsdBuildKBlocks
    rw [ite_eq_right (by omega : ¬ kLo > n)]
    dsimp only
    set kHi := min n (kLo + kStep - 1)
    by_cases hin : k ≤ kHi
    · exact ⟨kLo, kHi, ctRem.take (kHi - kLo + 1), PrimalHybrid.bddGhListHull (ctRem.take (kHi - kLo + 1)),
        List.mem_cons_self, hkLo1, h1, hin, Nat.min_le_left _ _,
        realSliceAt_take hslice (by omega) (Nat.min_le_left _ _), rfl⟩
    · have hkHiEq : kHi = kLo + kStep - 1 := by omega
      have hltN : kHi < n := by omega
      have hnextSl := realSliceAt_drop hslice (by omega : kLo ≤ kHi) hltN
      have hcovNext : k ≤ min n (kHi + 1 + m * kStep - 1) := by
        have hmul : (m + 1) * kStep = kStep + m * kStep := by ring
        omega
      rcases ih (kHi + 1) (ctRem.drop (kHi - kLo + 1)) k (by omega) (by omega) hcovNext hnextSl with
        ⟨kLo', kHi', ctSl', ctH', hmem, hrest⟩
      exact ⟨kLo', kHi', ctSl', ctH', List.mem_cons_of_mem _ hmem, hrest⟩

private theorem dsdSlopeCoeff_antitone {n k₁ k₂ : ℕ}
    (hk1 : 1 ≤ k₁) (h12 : k₁ ≤ k₂) (hk2n : k₂ ≤ n) :
    ((n : ℝ) ^ 2 + (k₂ : ℝ) ^ 2 + (k₂ : ℝ)) / (k₂ : ℝ) ≤
      ((n : ℝ) ^ 2 + (k₁ : ℝ) ^ 2 + (k₁ : ℝ)) / (k₁ : ℝ) := by
  have h1Pos : (0 : ℝ) < (k₁ : ℝ) := by exact_mod_cast (show 0 < k₁ by omega)
  have h2Pos : (0 : ℝ) < (k₂ : ℝ) := by exact_mod_cast (show 0 < k₂ by omega)
  have hdiff : ((n : ℝ) ^ 2 + (k₁ : ℝ) ^ 2 + (k₁ : ℝ)) / (k₁ : ℝ) -
      ((n : ℝ) ^ 2 + (k₂ : ℝ) ^ 2 + (k₂ : ℝ)) / (k₂ : ℝ) =
      (((k₂ : ℝ) - (k₁ : ℝ)) * ((n : ℝ) ^ 2 - (k₁ : ℝ) * (k₂ : ℝ))) / ((k₁ : ℝ) * (k₂ : ℝ)) := by
    field_simp [h1Pos.ne', h2Pos.ne']; ring
  have hk12 : (0 : ℝ) ≤ (k₂ : ℝ) - (k₁ : ℝ) := by
    have hleR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast h12
    linarith
  have hkn : (k₁ : ℝ) * (k₂ : ℝ) ≤ (n : ℝ) ^ 2 := by
    have ha : (k₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_trans h12 hk2n)
    have hb : (k₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2n
    nlinarith
  have hnum : 0 ≤ ((k₂ : ℝ) - (k₁ : ℝ)) * ((n : ℝ) ^ 2 - (k₁ : ℝ) * (k₂ : ℝ)) :=
    mul_nonneg hk12 (by linarith)
  have hdiv : 0 ≤ (((k₂ : ℝ) - (k₁ : ℝ)) * ((n : ℝ) ^ 2 - (k₁ : ℝ) * (k₂ : ℝ))) / ((k₁ : ℝ) * (k₂ : ℝ)) :=
    div_nonneg hnum (mul_pos h1Pos h2Pos).le
  linarith

private theorem dsdCheckBlock_sound {n q prec : ℕ} {ntruType : NTRUType} {xi sigmaS γ : ℝ}
    (hn : 1 ≤ n) (hprec : 8 ≤ prec) :
    ∀ (fuel bLo bHi : ℕ) (logD halfLogBeta : Interval) (kLo kHi : ℕ)
      (ctSl : List Interval) (ctH : Interval) (beta k : ℕ),
      1 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) →
      halfLogBeta.Contains ((1 / 2 : ℝ) * Real.log (beta : ℝ)) →
      1 ≤ kLo → kLo ≤ k → k ≤ kHi → kHi ≤ n →
      RealSliceAt (fun j => dsdConstTermReal n q j xi sigmaS γ ntruType) ctSl kLo kHi →
      ctH.Contains (dsdConstTermReal n q k xi sigmaS γ ntruType) →
      dsdCheckBlock n prec fuel bLo bHi logD halfLogBeta kLo kHi ctSl ctH = true →
      ¬ ntruDsdSucceedsReal n q beta k xi sigmaS γ ntruType := by
  intro fuel
  induction fuel with
  | zero =>
    intro bLo bHi logD halfLogBeta kLo kHi ctSl ctH beta k hbLo1 hbLo hbHi hlogD hhlB
      hkLo1 hkLo hkHi hkHiN _ hctH hck hsuc
    have hmar := (ntru_dsd_iff_margin_nonpos n q beta k xi sigmaS γ hn (by omega) (by omega) ntruType).mp hsuc
    have hslopeC : (⟨((n * n + kHi * kHi + kHi : ℕ) : ℚ) / (kHi : ℚ) - ((2 * bHi : ℕ) : ℚ),
        ((n * n + kLo * kLo + kLo : ℕ) : ℚ) / (kLo : ℚ) - ((2 * bLo : ℕ) : ℚ)⟩ : Interval).Contains
        (((n : ℝ) ^ 2 + (k : ℝ) ^ 2 + (k : ℝ)) / (k : ℝ) - 2 * (beta : ℝ)) := by
      have hloK := dsdSlopeCoeff_antitone (by omega : 1 ≤ k) hkHi hkHiN
      have hhiK := dsdSlopeCoeff_antitone hkLo1 hkLo (le_trans hkHi hkHiN)
      refine ⟨?_, ?_⟩
      · push_cast
        have hleR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hbHi
        have hsqN : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
        have hsqK : (kHi : ℝ) * (kHi : ℝ) = (kHi : ℝ) ^ 2 := (sq (kHi : ℝ)).symm
        rw [hsqN, hsqK]
        linarith
      · push_cast
        have hleR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hbLo
        have hsqN : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
        have hsqK : (kLo : ℝ) * (kLo : ℝ) = (kLo : ℝ) ^ 2 := (sq (kLo : ℝ)).symm
        rw [hsqN, hsqK]
        linarith
    have hmarC := ((hslopeC.mulRound hlogD prec).add hhlB).add hctH
    unfold dsdCheckBlock at hck
    dsimp only at hck
    by_cases hpos : 0 < (((mulRound
        ⟨((n * n + kHi * kHi + kHi : ℕ) : ℚ) / (kHi : ℚ) - ((2 * bHi : ℕ) : ℚ),
         ((n * n + kLo * kLo + kLo : ℕ) : ℚ) / (kLo : ℚ) - ((2 * bLo : ℕ) : ℚ)⟩ logD prec).add
        halfLogBeta).add ctH).lo
    · have hgt : 0 < (((n : ℝ) ^ 2 + (k : ℝ) ^ 2 + (k : ℝ)) / (k : ℝ) - 2 * (beta : ℝ)) *
          logDeltaReal beta + (1 / 2 : ℝ) * Real.log (beta : ℝ) + dsdConstTermReal n q k xi sigmaS γ ntruType :=
        lt_of_lt_of_le (by exact_mod_cast hpos) hmarC.1
      linarith
    · rw [ite_eq_right hpos] at hck; simp at hck
  | succ f ih =>
    intro bLo bHi logD halfLogBeta kLo kHi ctSl ctH beta k hbLo1 hbLo hbHi hlogD hhlB
      hkLo1 hkLo hkHi hkHiN hctSl hctH hck hsuc
    have hmar := (ntru_dsd_iff_margin_nonpos n q beta k xi sigmaS γ hn (by omega) (by omega) ntruType).mp hsuc
    have hslopeC : (⟨((n * n + kHi * kHi + kHi : ℕ) : ℚ) / (kHi : ℚ) - ((2 * bHi : ℕ) : ℚ),
        ((n * n + kLo * kLo + kLo : ℕ) : ℚ) / (kLo : ℚ) - ((2 * bLo : ℕ) : ℚ)⟩ : Interval).Contains
        (((n : ℝ) ^ 2 + (k : ℝ) ^ 2 + (k : ℝ)) / (k : ℝ) - 2 * (beta : ℝ)) := by
      have hloK := dsdSlopeCoeff_antitone (by omega : 1 ≤ k) hkHi hkHiN
      have hhiK := dsdSlopeCoeff_antitone hkLo1 hkLo (le_trans hkHi hkHiN)
      refine ⟨?_, ?_⟩
      · push_cast
        have hleR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hbHi
        have hsqN : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
        have hsqK : (kHi : ℝ) * (kHi : ℝ) = (kHi : ℝ) ^ 2 := (sq (kHi : ℝ)).symm
        rw [hsqN, hsqK]
        linarith
      · push_cast
        have hleR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hbLo
        have hsqN : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := (sq (n : ℝ)).symm
        have hsqK : (kLo : ℝ) * (kLo : ℝ) = (kLo : ℝ) ^ 2 := (sq (kLo : ℝ)).symm
        rw [hsqN, hsqK]
        linarith
    have hmarC := ((hslopeC.mulRound hlogD prec).add hhlB).add hctH
    unfold dsdCheckBlock at hck
    dsimp only at hck
    by_cases hpos : 0 < (((mulRound
        ⟨((n * n + kHi * kHi + kHi : ℕ) : ℚ) / (kHi : ℚ) - ((2 * bHi : ℕ) : ℚ),
         ((n * n + kLo * kLo + kLo : ℕ) : ℚ) / (kLo : ℚ) - ((2 * bLo : ℕ) : ℚ)⟩ logD prec).add
        halfLogBeta).add ctH).lo
    · have hgt : 0 < (((n : ℝ) ^ 2 + (k : ℝ) ^ 2 + (k : ℝ)) / (k : ℝ) - 2 * (beta : ℝ)) *
          logDeltaReal beta + (1 / 2 : ℝ) * Real.log (beta : ℝ) + dsdConstTermReal n q k xi sigmaS γ ntruType :=
        lt_of_lt_of_le (by exact_mod_cast hpos) hmarC.1
      linarith
    rw [ite_eq_right hpos] at hck
    by_cases hkSplit : kLo < kHi
    · rw [ite_eq_left hkSplit] at hck
      obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hck
      set kMid := (kLo + kHi) / 2
      by_cases hleK : k ≤ kMid
      · have hSl1 := realSliceAt_take (kMid := kMid) hctSl (by omega) (by omega)
        exact ih bLo bHi logD halfLogBeta kLo kMid _ _ beta k hbLo1 hbLo hbHi hlogD hhlB
          hkLo1 hkLo hleK (by omega) hSl1 (realSliceAt_hull_contains hSl1 hkLo hleK) hok1 hsuc
      · have hSl2 := realSliceAt_drop (kMid := kMid) hctSl (by omega) (by omega)
        exact ih bLo bHi logD halfLogBeta (kMid + 1) kHi _ _ beta k hbLo1 hbLo hbHi hlogD hhlB
          (by omega) (by omega) hkHi hkHiN hSl2 (realSliceAt_hull_contains hSl2 (by omega) hkHi) hok2 hsuc
    · rw [ite_eq_right hkSplit] at hck
      by_cases hbSplit : (decide (bLo < bHi) && decide (41 ≤ bLo)) = true
      · rw [ite_eq_left hbSplit] at hck
        obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hck
        have ⟨hbLt, hb41⟩ := Bool.and_eq_true_iff.mp hbSplit
        have hbLt' : bLo < bHi := of_decide_eq_true hbLt
        have hb41' : 41 ≤ bLo := of_decide_eq_true hb41
        set bMid := (bLo + bHi) / 2
        have hhlRange : ∀ a b : ℕ, 1 ≤ a → a ≤ beta → beta ≤ b →
            (scaleNonneg (1 / 2) ⟨(logRat (a : ℚ) prec).lo, (logRat (b : ℚ) prec).hi⟩).Contains
              ((1 / 2 : ℝ) * Real.log (beta : ℝ)) := by
          intro a b ha1 hab hbb
          have hL : (logRat (a : ℚ) prec).Contains (Real.log (a : ℝ)) := by
            simpa [Rat.cast_natCast] using logRat_contains (a : ℚ) (by exact_mod_cast (show 0 < a by omega)) prec
          have hH : (logRat (b : ℚ) prec).Contains (Real.log (b : ℝ)) := by
            simpa [Rat.cast_natCast] using logRat_contains (b : ℚ) (by exact_mod_cast (show 0 < b by omega)) prec
          have hlogC : (⟨(logRat (a : ℚ) prec).lo, (logRat (b : ℚ) prec).hi⟩ : Interval).Contains (Real.log (beta : ℝ)) :=
            ⟨le_trans hL.1 (Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hab)),
             le_trans (Real.log_le_log (by exact_mod_cast (show 0 < beta by omega)) (by exact_mod_cast hbb)) hH.2⟩
          simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hlogC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
        by_cases hleB : beta ≤ bMid
        · exact ih bLo bMid _ _ kLo kHi ctSl ctH beta k hbLo1 hbLo hleB
            (logDeltaBlockInterval_contains (Or.inr hb41') hbLo hleB hprec)
            (hhlRange bLo bMid hbLo1 hbLo hleB)
            hkLo1 hkLo hkHi hkHiN hctSl hctH hok1 hsuc
        · exact ih (bMid + 1) bHi _ _ kLo kHi ctSl ctH beta k (by omega) (by omega) hbHi
            (logDeltaBlockInterval_contains (Or.inr (by omega)) (by omega) hbHi hprec)
            (hhlRange (bMid + 1) bHi (by omega) (by omega) hbHi)
            hkLo1 hkLo hkHi hkHiN hctSl hctH hok2 hsuc
      · rw [ite_eq_right hbSplit] at hck; simp at hck

/-- **Kernel-Certified Unbounded NTRU DSD Soundness for any Euler-Mascheroni constant
`γ ∈ eulerGammaInterval` and ALL `NTRUType`s (`.matrix`, `.circulant`, `.fixed`) across ALL 31
`RedCostModel`s**: -/
theorem certifyDSDUnbounded_sound_for_gamma
    {rawParams : NTRUParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} {γ : ℝ}
    (hprec : 8 ≤ prec) (hγ : eulerGammaInterval.Contains γ)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyDSDUnbounded rawParams model targetBits blockStep prec = true) :
    let P := NTRURealParams.ofNTRUParams rawParams prec hpre
    ∀ beta : ℕ, 2 ≤ beta → beta ≤ 2 * P.n →
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ P.n ∧
        ntruDsdSucceedsReal P.n P.q beta k P.xi P.sigmaS γ rawParams.ntruType) →
      (targetBits : ℝ) ≤ log2CostReal model beta (2 * P.n) := by
  intro P beta hb2 hbHi ⟨k, hk1, hkn, hsuc⟩
  have ⟨hsPre, _, hSigSPos⟩ := precompute_sound rawParams prec hpre
  set pre := precompute rawParams prec
  unfold certifyDSDUnbounded at hcert
  by_cases htb0 : targetBits ≤ 0
  · exact le_trans (by exact_mod_cast htb0) (log2CostReal_nonneg_all model beta (2 * P.n))
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  have hn1 : 1 ≤ P.n := P.hn
  have hnNotZero : ¬ (pre.n == 0) = true := by
    have hpn : pre.n = P.n := hsPre.hn
    rw [hpn]; simp; omega
  rw [ite_eq_right hnNotZero] at hcert
  set n := pre.n
  have hnEq : n = P.n := hsPre.hn
  set d := 2 * n
  set bStep := max 1 blockStep
  set bCut := min (d + 1) (PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec)
  by_cases hgeCut : bCut ≤ beta
  · have hgeEff : PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec ≤ beta := by
      have : beta ≤ d := by dsimp only [d]; rw [hnEq]; exact hbHi
      omega
    exact bddEffectiveCutoffAllModels_sound model beta (2 * P.n) hgeEff hbHi
  have hltCut : beta < bCut := Nat.lt_of_not_ge hgeCut
  set logMax := max 49 d
  set logList := PrimalHybrid.bddFastLogList logMax prec
  set logFrom1 := point 0 :: logList.drop 2
  set logNKList := (logFrom1.drop n).take n
  set ghFrom1 := point 0 :: (PrimalHybrid.bddGhOffsetListFromLogList logMax logList prec).drop 2
  set ghForN := ghFrom1.take n
  set negGamma := Interval.neg eulerGammaInterval
  set curOdd0 := Interval.sub negGamma (Interval.scaleNonneg 2 Interval.ln2)
  set dgKRes := digammaHalfIntRevAux prec 1 curOdd0 negGamma [] n
  set dgKRev := dgKRes.1
  set oddMid := dgKRes.2.1
  set evenMid := dgKRes.2.2
  set dgNKRes := digammaHalfIntRevAux prec (n + 1) oddMid evenMid [] n
  set dgNKRev := dgNKRes.1
  set projLosses := dsdProjLossListAux prec dgKRev dgNKRev (point dsdPrimitivityFloor) []
  set dslLv := dslLogVolForTypeInterval rawParams.ntruType n pre.sigmaSSq prec
  set logQPlusXi := pre.logQ.add pre.logXi
  set constTerms := dsdConstTermListAux n prec dslLv logQPlusXi 1 ghForN projLosses logNKList
  set kStep := max 1 blockStep
  set numK := (n + kStep - 1) / kStep
  set kBlocks := dsdBuildKBlocks n kStep 1 constTerms numK
  have hlogAll : RealSliceAt (fun j => Real.log (j : ℝ)) (logFrom1.take logMax) 1 logMax :=
    logFrom1_realSliceAt (logMax := logMax) (prec := prec) (by omega)
  have hlogNKSl : RealSliceAt (fun j => Real.log ((P.n + j : ℕ) : ℝ)) logNKList 1 P.n := by
    have hd2n : 2 * P.n ≤ logMax := by dsimp only [logMax, d]; rw [hnEq]; exact le_max_right 49 _
    have h2n := realSliceAt_take (kMid := 2 * P.n) hlogAll (by omega) hd2n
    have hdrop := realSliceAt_drop (kMid := P.n) h2n hn1 (by omega)
    have heqList : logNKList = ((logFrom1.take logMax).take (2 * P.n - 1 + 1)).drop (P.n - 1 + 1) := by
      dsimp only [logNKList]
      rw [List.take_take, show min (2 * P.n - 1 + 1) logMax = 2 * P.n by omega,
        show P.n - 1 + 1 = P.n by omega, List.drop_take, show 2 * P.n - P.n = P.n by omega, hnEq]
    rw [heqList]
    refine ⟨by rw [hdrop.1]; omega, fun j hj1 hjn => ?_⟩
    rcases hdrop.2 (P.n + j) (by omega) (by omega) with ⟨hlt, hc⟩
    have hidx : (P.n + j) - (P.n + 1) = j - 1 := by omega
    have hlt' : j - 1 < (((logFrom1.take logMax).take (2 * P.n - 1 + 1)).drop (P.n - 1 + 1)).length := by omega
    refine ⟨hlt', ?_⟩
    simpa [hidx] using hc
  have hdgKRes := by
    have hcurEven0 : negGamma.Contains (digammaHalfIntReal 2 γ) := by
      unfold digammaHalfIntReal; simp [negGamma]; exact hγ.neg
    have hcurOdd0 : curOdd0.Contains (digammaHalfIntReal 1 γ) := by
      unfold digammaHalfIntReal
      have hsub := hγ.neg.sub (ln2_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2))
      simpa [curOdd0, negGamma, Rat.cast_ofNat] using hsub
    exact digammaHalfIntRevAux_sound prec (γ := γ) n 1 curOdd0 negGamma [] le_rfl (by simp)
      (fun _ => ⟨hcurOdd0, hcurEven0⟩) (fun h => by omega) (fun _ hi => by simp at hi)
  have hdgKRev : RevSliceAt (fun j => digammaHalfIntReal j γ) dgKRev P.n := by
    refine ⟨by have := hdgKRes.1; simp [dgKRev, dgKRes] at this ⊢; omega, fun i hi => ?_⟩
    have hc := hdgKRes.2.1 i hi
    simpa [dgKRev, dgKRes, hnEq] using hc
  have hdgNKRes := by
    have h1n : 1 + n = n + 1 := by omega
    exact digammaHalfIntRevAux_sound prec (γ := γ) n (n + 1) oddMid evenMid [] (by omega) (by simp)
      (by simpa [oddMid, evenMid, dgKRes, h1n] using hdgKRes.2.2.1)
      (by simpa [oddMid, evenMid, dgKRes, h1n] using hdgKRes.2.2.2)
      (fun _ hi => by simp at hi)
  have hdgNKRev : RevSliceAt (fun j => digammaHalfIntReal (P.n + j) γ) dgNKRev P.n := by
    refine ⟨by have := hdgNKRes.1; simp [dgNKRev, dgNKRes] at this ⊢; omega, fun i hi => ?_⟩
    have hc := hdgNKRes.2.1 i hi
    have hlen : dgNKRev.length = P.n := by have := hdgNKRes.1; simp [dgNKRev, dgNKRes] at this ⊢; omega
    have hsub : n + n - i = P.n + (P.n - i) := by omega
    simpa [dgNKRev, dgNKRes, hsub] using hc
  have hproj0 : (point dsdPrimitivityFloor).Contains (dsdProjLossReal P.n P.n γ) := by
    unfold dsdProjLossReal
    simp only [Finset.Ioc_self, Finset.sum_empty, mul_zero, add_zero]
    exact point_contains dsdPrimitivityFloor
  have hprojSl : RealSliceAt (fun j => dsdProjLossReal P.n j γ) projLosses 1 P.n := by
    exact dsdProjLossListAux_sound dgKRev dgNKRev P.n (point dsdPrimitivityFloor) []
      hn1 le_rfl hdgKRev hdgNKRev hproj0 (fun _ => rfl) (fun hlt => by omega)
  have hghSl : RealSliceAt ghOffsetReal ghForN 1 P.n := by
    have h := ghFrom1_realSliceAt (n := P.n) (logMax := logMax) (prec := prec) hn1 (by omega)
    simpa [ghForN, ghFrom1, hnEq] using h
  have hdslC : dslLv.Contains (dslLogVolForTypeReal rawParams.ntruType P.n (P.sigmaS ^ 2) γ) := by
    have h := dslLogVolForTypeInterval_contains rawParams.ntruType (prec := prec)
      hn1 P.hSigmaS hSigSPos hsPre.hsigmaSSq hγ
    simpa [dslLv, hnEq] using h
  have hlogQXC : logQPlusXi.Contains (Real.log (P.q : ℝ) + Real.log P.xi) :=
    hsPre.hlogQ.add hsPre.hlogXi
  have hctSl : RealSliceAt (fun j => dsdConstTermReal P.n P.q j P.xi P.sigmaS γ rawParams.ntruType) constTerms 1 P.n := by
    have h := dsdConstTermListAux_sound (n := P.n) (q := P.q) (prec := prec) (ntruType := rawParams.ntruType)
      hdslC hlogQXC ghForN projLosses logNKList 1 le_rfl (by omega)
      (fun _ => hghSl) (fun _ => hprojSl) (fun _ => hlogNKSl) hn1
    simpa [constTerms, hnEq] using h
  have hcovK : k ≤ min P.n (1 + numK * kStep - 1) := by
    have hdiv := Nat.div_add_mod (P.n + kStep - 1) kStep
    have hmod := Nat.mod_lt (P.n + kStep - 1) (show 0 < kStep by omega)
    have hcomm : ((P.n + kStep - 1) / kStep) * kStep = kStep * ((P.n + kStep - 1) / kStep) := Nat.mul_comm _ _
    have hnk : numK = (P.n + kStep - 1) / kStep := by simp [numK, hnEq]
    rw [hnk]; omega
  rcases dsdBuildKBlocks_cover (n := P.n) (kStep := kStep) (le_max_left 1 blockStep) numK 1 constTerms k
      le_rfl hk1 hcovK hctSl with
    ⟨kLo', kHi', ctSl', ctH', hmemK, hkLo1, hkLo, hkHi, hkHiN, hctSl', hctHEq⟩
  have hmemK' : (kLo', kHi', ctSl', ctH') ∈ kBlocks := by simpa [kBlocks, hnEq] using hmemK
  have hctHC : ctH'.Contains (dsdConstTermReal P.n P.q k P.xi P.sigmaS γ rawParams.ntruType) := by
    rw [hctHEq]; exact realSliceAt_hull_contains hctSl' hkLo hkHi
  have hhlBetaRange : ∀ bLo bHi : ℕ, 1 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
      (scaleNonneg (1 / 2)
        ⟨(logRat (bLo : ℚ) prec).lo,
         max (logRat (bLo : ℚ) prec).lo
             (if bLo == bHi then (logRat (bLo : ℚ) prec).hi else (logRat (bHi : ℚ) prec).hi)⟩).Contains
        ((1 / 2 : ℝ) * Real.log (beta : ℝ)) := by
    intro bLo bHi hb1 hlo hhi
    have hL : (logRat (bLo : ℚ) prec).Contains (Real.log (bLo : ℝ)) := by
      simpa [Rat.cast_natCast] using logRat_contains (bLo : ℚ) (by exact_mod_cast (show 0 < bLo by omega)) prec
    have hH : (logRat (bHi : ℚ) prec).Contains (Real.log (bHi : ℝ)) := by
      simpa [Rat.cast_natCast] using logRat_contains (bHi : ℚ) (by exact_mod_cast (show 0 < bHi by omega)) prec
    have hhiVal : Real.log (beta : ℝ) ≤
        ((if bLo == bHi then (logRat (bLo : ℚ) prec).hi else (logRat (bHi : ℚ) prec).hi : ℚ) : ℝ) := by
      by_cases heq : (bLo == bHi) = true
      · rw [ite_eq_left heq]
        have : bLo = bHi := beq_iff_eq.mp heq
        have : beta = bLo := by omega
        subst this; exact hL.2
      · rw [ite_eq_right heq]
        exact le_trans (Real.log_le_log (by exact_mod_cast (show 0 < beta by omega)) (by exact_mod_cast hhi)) hH.2
    have hlogC : (⟨(logRat (bLo : ℚ) prec).lo,
        max (logRat (bLo : ℚ) prec).lo
            (if bLo == bHi then (logRat (bLo : ℚ) prec).hi else (logRat (bHi : ℚ) prec).hi)⟩ : Interval).Contains
        (Real.log (beta : ℝ)) := by
      refine ⟨le_trans hL.1 (Real.log_le_log (by exact_mod_cast (show 0 < bLo by omega)) (by exact_mod_cast hlo)), ?_⟩
      simp only [Rat.cast_max]
      exact le_max_of_le_right hhiVal
    simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hlogC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  set smallBuckets : List (ℕ × ℕ × Interval) :=
    [ (2, 4, logDeltaInterval 2 prec)
    , (5, 9, logDeltaInterval 5 prec)
    , (10, 14, logDeltaInterval 10 prec)
    , (15, 19, logDeltaInterval 15 prec)
    , (20, 24, logDeltaInterval 20 prec)
    , (25, 27, logDeltaInterval 25 prec)
    , (28, 39, logDeltaInterval 28 prec) ]
  have hsmallAll :
      (smallBuckets.all fun (bLo, bHi, logDS) =>
        if bLo ≥ bCut then true
        else
          let bHiEff := min (bCut - 1) bHi
          let hl := scaleNonneg (1 / 2)
            ⟨(logRat (bLo : ℚ) prec).lo,
             max (logRat (bLo : ℚ) prec).lo
                 (if bLo == bHiEff then (logRat (bLo : ℚ) prec).hi else (logRat (bHiEff : ℚ) prec).hi)⟩
          kBlocks.all fun (kLo, kHi, ctSl, ctH) =>
            dsdCheckBlock n prec 8 bLo bHiEff logDS hl kLo kHi ctSl ctH) = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hsmallAll] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases hbLt40 : beta < 40
  · obtain ⟨bLo, bHi, logDS, hmemB, hbLo1, hbLoLe, hbHiGe, hlogDC⟩ :
        ∃ bLo bHi logDS, (bLo, bHi, logDS) ∈ smallBuckets ∧
          1 ≤ bLo ∧ bLo ≤ beta ∧ beta ≤ bHi ∧ logDS.Contains (logDeltaReal beta) := by
      have hcase :
          (2 ≤ beta ∧ beta ≤ 4) ∨ (5 ≤ beta ∧ beta ≤ 9) ∨ (10 ≤ beta ∧ beta ≤ 14) ∨
          (15 ≤ beta ∧ beta ≤ 19) ∨ (20 ≤ beta ∧ beta ≤ 24) ∨ (25 ≤ beta ∧ beta ≤ 27) ∨
          (28 ≤ beta ∧ beta ≤ 39) := by omega
      rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨2, 4, logDeltaInterval 2 prec, by simp [smallBuckets], by omega, h1, h2,
          by have : logDeltaReal beta = logDeltaReal 2 := by interval_cases beta <;> simp [logDeltaReal, deltaSmall]
             rw [this]; exact logDeltaInterval_contains 2 prec hprec⟩
      · exact ⟨5, 9, logDeltaInterval 5 prec, by simp [smallBuckets], by omega, h1, h2,
          by have : logDeltaReal beta = logDeltaReal 5 := by interval_cases beta <;> simp [logDeltaReal, deltaSmall]
             rw [this]; exact logDeltaInterval_contains 5 prec hprec⟩
      · exact ⟨10, 14, logDeltaInterval 10 prec, by simp [smallBuckets], by omega, h1, h2,
          by have : logDeltaReal beta = logDeltaReal 10 := by interval_cases beta <;> simp [logDeltaReal, deltaSmall]
             rw [this]; exact logDeltaInterval_contains 10 prec hprec⟩
      · exact ⟨15, 19, logDeltaInterval 15 prec, by simp [smallBuckets], by omega, h1, h2,
          by have : logDeltaReal beta = logDeltaReal 15 := by interval_cases beta <;> simp [logDeltaReal, deltaSmall]
             rw [this]; exact logDeltaInterval_contains 15 prec hprec⟩
      · exact ⟨20, 24, logDeltaInterval 20 prec, by simp [smallBuckets], by omega, h1, h2,
          by have : logDeltaReal beta = logDeltaReal 20 := by interval_cases beta <;> simp [logDeltaReal, deltaSmall]
             rw [this]; exact logDeltaInterval_contains 20 prec hprec⟩
      · exact ⟨25, 27, logDeltaInterval 25 prec, by simp [smallBuckets], by omega, h1, h2,
          by have : logDeltaReal beta = logDeltaReal 25 := by interval_cases beta <;> simp [logDeltaReal, deltaSmall]
             rw [this]; exact logDeltaInterval_contains 25 prec hprec⟩
      · exact ⟨28, 39, logDeltaInterval 28 prec, by simp [smallBuckets], by omega, h1, h2,
          by have : logDeltaReal beta = logDeltaReal 28 := by interval_cases beta <;> simp [logDeltaReal, deltaSmall]
             rw [this]; exact logDeltaInterval_contains 28 prec hprec⟩
    have hbucket := List.all_eq_true.mp hsmallAll _ hmemB
    dsimp only at hbucket
    rw [ite_eq_right (by omega : ¬ bLo ≥ bCut)] at hbucket
    have hkEntry := List.all_eq_true.mp hbucket _ hmemK'
    dsimp only at hkEntry
    rw [hnEq] at hkEntry
    exact False.elim (dsdCheckBlock_sound hn1 hprec 8 bLo (min (bCut - 1) bHi) logDS _ kLo' kHi' ctSl' ctH'
      beta k hbLo1 hbLoLe (by omega) hlogDC (hhlBetaRange bLo (min (bCut - 1) bHi) hbLo1 hbLoLe (by omega))
      hkLo1 hkLo hkHi hkHiN hctSl' hctHC hkEntry hsuc)
  rw [ite_eq_right (by omega : ¬ bCut ≤ 40)] at hcert
  set logD40 := logDeltaInterval 40 prec
  set bkz40 := model.unboundedCostBlockLower 40 40 d prec
  set ok40 :=
    if targetBits ≤ bkz40 then true
    else
      let hl40 := scaleNonneg (1 / 2)
        ⟨(logRat ((40 : ℕ) : ℚ) prec).lo,
         max (logRat ((40 : ℕ) : ℚ) prec).lo
             (if (40 : ℕ) == 40 then (logRat ((40 : ℕ) : ℚ) prec).hi else (logRat ((40 : ℕ) : ℚ) prec).hi)⟩
      kBlocks.all fun (kLo, kHi, ctSl, ctH) =>
        dsdCheckBlock n prec 8 40 40 logD40 hl40 kLo kHi ctSl ctH
  have hok40 : ok40 = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hok40] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases h40Eq : beta = 40
  · subst h40Eq
    dsimp only [ok40] at hok40
    by_cases hbig40 : targetBits ≤ bkz40
    · have hcost := unboundedCostBlockLower_sound model (bLo := 40) (beta := 40) (bHi := 40)
        (dMin := d) (d := 2 * P.n) (prec := prec) le_rfl le_rfl le_rfl (by simp [d, hnEq])
      exact le_trans (by exact_mod_cast hbig40) hcost
    · rw [ite_eq_right hbig40] at hok40
      have hkEntry := List.all_eq_true.mp hok40 _ hmemK'
      dsimp only at hkEntry
      rw [hnEq] at hkEntry
      exact False.elim (dsdCheckBlock_sound hn1 hprec 8 40 40 logD40 _ kLo' kHi' ctSl' ctH'
        40 k (by omega) le_rfl le_rfl (logDeltaInterval_contains 40 prec hprec)
        (hhlBetaRange 40 40 (by omega) le_rfl le_rfl)
        hkLo1 hkLo hkHi hkHiN hctSl' hctHC hkEntry hsuc)
  have hb41 : 41 ≤ beta := by omega
  rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
  set numB := (bCut - 41 + bStep - 1) / bStep
  have hcovB : beta < min bCut (41 + numB * bStep) := by
    have hdiv : bStep * numB + (bCut - 41 + bStep - 1) % bStep = bCut - 41 + bStep - 1 :=
      Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
    have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) (show 0 < bStep by omega)
    have hcomm : numB * bStep = bStep * numB := Nat.mul_comm _ _
    omega
  rcases bddBuildBMetaAllModels_cover (bLim := bCut) hprec (le_max_left 1 blockStep) numB 41 beta le_rfl hb41 hcovB with
    ⟨bLo', bHi', logD', hmemB, hbLo41, hbLoLe, hbHiGe, hlogDC⟩
  have hbEntry := List.all_eq_true.mp hcert _ hmemB
  dsimp only at hbEntry
  rw [ite_eq_right (by omega : ¬ bLo' ≥ bCut)] at hbEntry
  set bkzLo' := model.unboundedCostBlockLower bLo' bHi' d prec
  by_cases hbigB : targetBits ≤ bkzLo'
  · have hcost := unboundedCostBlockLower_sound model (dMin := d) (d := 2 * P.n) (prec := prec)
      (by omega) hbLoLe hbHiGe (by dsimp only [d]; rw [hnEq])
    exact le_trans (by exact_mod_cast hbigB) hcost
  · rw [ite_eq_right hbigB] at hbEntry
    have hkEntry := List.all_eq_true.mp hbEntry _ hmemK'
    dsimp only at hkEntry
    rw [hnEq] at hkEntry
    exact False.elim (dsdCheckBlock_sound hn1 hprec 8 bLo' bHi' logD' _ kLo' kHi' ctSl' ctH'
      beta k (by omega) hbLoLe hbHiGe hlogDC
      (hhlBetaRange bLo' bHi' (by omega) hbLoLe hbHiGe)
      hkLo1 hkLo hkHi hkHiN hctSl' hctHC hkEntry hsuc)

/-- **Kernel-Certified Unbounded NTRU DSD Claim 3.1 Volume-Threshold Soundness for ALL `NTRUType`s
(`.matrix`, `.circulant`, `.fixed`) and ALL 31 `RedCostModel`s (at True `Real.eulerMascheroniConstant`)**:
Whenever `precomputeGuard rawParams prec = true` and
`certifyDSDUnbounded rawParams model targetBits blockStep prec = true`, for EVERY `β ∈ [2, 2 P.n]`,
if the `[AC:DucWoe21]` Claim 3.1 DSD volume threshold triggers at any dense-sublattice intersection
dimension `k ∈ [1, P.n]` (evaluated at Mathlib's true `Real.eulerMascheroniConstant`, using exact
half-integer digamma projection loss + conservative primitivity floor `-1`, matrix dense-sublattice
log-volume for `.matrix` NTRU, and circulant log-volume for `.circulant`/`.fixed` NTRU), then
`(targetBits : ℝ) ≤ log2CostReal model β (2 P.n)`! -/
theorem certifyDSDUnbounded_sound
    {rawParams : NTRUParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyDSDUnbounded rawParams model targetBits blockStep prec = true) :
    let P := NTRURealParams.ofNTRUParams rawParams prec hpre
    ∀ beta : ℕ, 2 ≤ beta → beta ≤ 2 * P.n →
      (∃ k : ℕ, 1 ≤ k ∧ k ≤ P.n ∧
        ntruDsdSucceedsReal P.n P.q beta k P.xi P.sigmaS Real.eulerMascheroniConstant rawParams.ntruType) →
      (targetBits : ℝ) ≤ log2CostReal model beta (2 * P.n) :=
  certifyDSDUnbounded_sound_for_gamma hprec eulerGammaInterval_contains_true hpre hcert

/-! ### 10. Top-Level Kernel-Certified Unbounded Homogeneous NTRU Primal Hybrid Soundness (ALL 31 Models) -/

/-- Exact real `log₂` cost of homogeneous NTRU Primal BDD (`log2AddReal (log2Cost β d) (log2Cost η η)`). -/
def ntruBddLog2CostReal (model : RedCostModel) (beta d eta : ℕ) : ℝ :=
  log2AddReal (log2CostReal model beta d) (log2CostReal model eta eta)

/-- Exact real `log₂` cost of pure secret guessing / MITM / Grover at `ζ = n` for NTRU
(zero lattice reduction), crediting `rotScale * log₂(rotDim)` rotational speedup. -/
def ntruHybridPureGuessLog2CostReal (n rotDim : ℕ)
    (hSplitReal guessScale : ℝ) (useRingRot : Bool) (rotScale : ℝ := 1) : ℝ :=
  primalHybridPureGuessLog2CostReal n rotDim hSplitReal guessScale useRingRot rotScale

/-- Exact real `log₂` cost of homogeneous NTRU Primal Hybrid at secret-guessing dimension `zeta`,
BKZ blocksize `beta`, lattice dimension `d`, homogeneous SVP dimension `eta`,
rotational dimension `rotDim` (`1` for `.matrix`, `n` for `.circulant`/`.fixed`),
per-coordinate secret entropy `hSplitReal`, guessing scale `guessScaleReal`,
ring-rotation flag `useRingRot`, and amplification scale `ampScaleReal`. -/
def ntruHybridLog2CostReal (model : RedCostModel)
    (beta d eta zeta rotDim : ℕ)
    (hSplitReal guessScaleReal : ℝ) (useRingRot : Bool)
    (ampScaleReal : ℝ := 1) : ℝ :=
  let rotBits : ℝ :=
    if !useRingRot || max 1 rotDim ≤ 1 then 0
    else rotScaleReal ampScaleReal * (Real.log ((max 1 rotDim : ℕ) : ℝ) / Real.log 2)
  log2AddReal (ntruBddLog2CostReal model beta d eta)
    (max 0 (guessScaleReal * (zeta : ℝ) * hSplitReal - rotBits))

/-- Monotonicity of homogeneous NTRU BDD success in the residual secret dimension `nRem`:
when `0 < ξ ≤ q` (so `ln ξ - ln q ≤ 0`), decreasing `nRem` (`n₁ ≤ n₂`) can only make
`ntruBddSucceedsReal` easier to satisfy! -/
theorem ntruBddSucceedsReal_mono_nRem {d n₁ n₂ q beta eta : ℕ} {xi sigmaE : ℝ}
    (hn : n₁ ≤ n₂) (he : 2 ≤ eta) (hd : max n₂ eta ≤ d)
    (hxiPos : 0 < xi) (hxiLeQ : xi ≤ (q : ℝ))
    (hsuc : ntruBddSucceedsReal d n₂ q beta eta xi sigmaE) :
    ntruBddSucceedsReal d n₁ q beta eta xi sigmaE := by
  have hqnn := (ntru_bdd_iff_quad_nonneg d n₂ q beta eta he hd xi sigmaE).mp hsuc
  apply (ntru_bdd_iff_quad_nonneg d n₁ q beta eta he (by omega) xi sigmaE).mpr
  unfold ntruBddQuadEvalReal ntruBddQuadCReal at hqnn ⊢
  have hlogLe : Real.log xi ≤ Real.log (q : ℝ) := Real.log_le_log hxiPos hxiLeQ
  have hnR : (n₁ : ℝ) ≤ (n₂ : ℝ) := by exact_mod_cast hn
  have hmul : (n₂ : ℝ) * (Real.log xi - Real.log (q : ℝ)) ≤
      (n₁ : ℝ) * (Real.log xi - Real.log (q : ℝ)) := by nlinarith
  linarith

private theorem ntruBddTightDMinBlockAt_sound {nRem dMax q beta svpDim d bLo sLo sHi prec : ℕ}
    {logQ quadC logD lhsI ghHull : Interval} {xi sigmaE : ℝ} {computeRoot : Bool}
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hquadC : quadC.Contains (ntruBddQuadCReal nRem q xi))
    (hlogD : logD.Contains (logDeltaReal beta))
    (hlhs : lhsI.Contains (bddLhsReal sigmaE svpDim))
    (hgh : ghHull.Contains (ghOffsetReal svpDim))
    (hbLo : bLo ≤ beta) (hsLo : 2 ≤ sLo) (hslo : sLo ≤ svpDim) (hshi : svpDim ≤ sHi)
    (hdLo : max nRem (max beta svpDim) ≤ d) (hdHi : d ≤ dMax)
    (hsuc : ntruBddSucceedsReal d nRem q beta svpDim xi sigmaE) :
    ∃ dTight : ℕ,
      ntruBddTightDMinBlockAt nRem dMax logQ quadC logD bLo sLo sHi lhsI ghHull prec computeRoot = some dTight ∧
      dTight ≤ d := by
  have hq_nn : 0 ≤ ntruBddQuadEvalReal nRem q beta svpDim xi sigmaE (d : ℝ) :=
    (ntru_bdd_iff_quad_nonneg d nRem q beta svpDim (by omega) (by omega) xi sigmaE).mp hsuc
  have haI : (neg logD).Contains (ntruBddQuadAReal beta) := hlogD.neg
  have hetaI : (⟨(sLo : ℚ), (sHi : ℚ)⟩ : Interval).Contains (svpDim : ℝ) := by
    refine ⟨?_, ?_⟩ <;> simp only [Rat.cast_natCast] <;> exact_mod_cast (by assumption)
  have hbI : (sub (add (add (mulRound ⟨(sLo : ℚ), (sHi : ℚ)⟩ logD prec) logQ) ghHull) lhsI).roundOut prec
      |>.Contains (ntruBddQuadBReal q beta svpDim sigmaE) := by
    unfold ntruBddQuadBReal
    exact ((((hetaI.mulRound hlogD prec).add hlogQ).add hgh).sub hlhs).roundOut prec
  have hcI : quadC.Contains (ntruBddQuadCReal nRem q xi) := hquadC
  set aI := neg logD
  set bI := (sub (add (add (mulRound ⟨(sLo : ℚ), (sHi : ℚ)⟩ logD prec) logQ) ghHull) lhsI).roundOut prec
  set dMinNat := max nRem (max bLo sLo)
  have hdMin_le : dMinNat ≤ d := by omega
  unfold ntruBddTightDMinBlockAt
  dsimp only
  by_cases ha_ge : aI.hi ≥ 0
  · rw [ite_eq_left ha_ge]; exact ⟨dMinNat, rfl, hdMin_le⟩
  rw [ite_eq_right ha_ge]
  have ha_lt : ntruBddQuadAReal beta < 0 := lt_of_le_of_lt haI.2 (by exact_mod_cast (lt_of_not_ge ha_ge))
  have hnotEmpty : ¬ (dMax < dMinNat) := by omega
  rw [ite_eq_right hnotEmpty]
  set discI := sub (mulRound bI bI prec) (mulRound (scaleNonneg 4 aI) quadC prec)
  have hfourAC := (haI.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcI prec
  have hdiscI : discI.Contains
      ((ntruBddQuadBReal q beta svpDim sigmaE) ^ 2 -
        4 * ntruBddQuadAReal beta * ntruBddQuadCReal nRem q xi) := by
    simpa [discI, sq, mul_assoc] using (hbI.mulRound hbI prec).sub hfourAC
  have hroot := PrimalUSVP.quad_nonneg_imp_ge_small_root ha_lt hq_nn
  have hnotDiscNeg : ¬ (discI.hi < 0) := by
    intro hlt
    have : (ntruBddQuadBReal q beta svpDim sigmaE) ^ 2 -
        4 * ntruBddQuadAReal beta * ntruBddQuadCReal nRem q xi < 0 :=
      lt_of_le_of_lt hdiscI.2 (by exact_mod_cast hlt)
    linarith
  rw [ite_eq_right hnotDiscNeg]
  set negTwoA := scaleNonneg 2 (neg aI)
  by_cases hneg2a_le : negTwoA.lo ≤ 0
  · rw [ite_eq_left hneg2a_le]; exact ⟨dMinNat, rfl, hdMin_le⟩
  rw [ite_eq_right hneg2a_le]
  have hneg2aPos : 0 < negTwoA.lo := lt_of_not_ge hneg2a_le
  have hneg2aI : negTwoA.Contains (-2 * ntruBddQuadAReal beta) := by
    have h1 := haI.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    have heq : ((2 : ℚ) : ℝ) * -ntruBddQuadAReal beta = -2 * ntruBddQuadAReal beta := by ring
    rwa [heq] at h1
  set dPeak := divPos bI negTwoA prec
  have hdPeakI : dPeak.Contains (ntruBddQuadBReal q beta svpDim sigmaE / (-2 * ntruBddQuadAReal beta)) :=
    hbI.divPos hneg2aI hneg2aPos prec
  have hevalQ : ∀ x : ℚ,
      (add (add (mulRound aI (mulRound (point x) (point x) prec) prec)
        (mulRound bI (point x) prec)) quadC).Contains
        (ntruBddQuadEvalReal nRem q beta svpDim xi sigmaE (x : ℝ)) := by
    intro x
    have hx := point_contains x
    simpa [ntruBddQuadEvalReal, sq] using ((haI.mulRound (hx.mulRound hx prec) prec).add (hbI.mulRound hx prec)).add hcI
  have hnotLeft : ¬ (dPeak.hi ≤ (dMinNat : ℚ) ∧
      (add (add (mulRound aI (mulRound (point (dMinNat : ℚ)) (point (dMinNat : ℚ)) prec) prec)
        (mulRound bI (point (dMinNat : ℚ)) prec)) quadC).hi < 0) := by
    rintro ⟨hpk, hneg⟩
    have hpkR : ntruBddQuadBReal q beta svpDim sigmaE / (-2 * ntruBddQuadAReal beta) ≤ (dMinNat : ℝ) :=
      le_trans hdPeakI.2 (by exact_mod_cast hpk)
    have hdMinR : (dMinNat : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdMin_le
    have hq_le := PrimalUSVP.quad_le_of_ge_vertex (c := ntruBddQuadCReal nRem q xi) ha_lt hpkR hdMinR
    have hlt0 := lt_of_le_of_lt (by simpa using (hevalQ (dMinNat : ℚ)).2) (by exact_mod_cast hneg : ((_ : ℚ) : ℝ) < 0)
    unfold ntruBddQuadEvalReal at hq_nn hlt0; linarith
  have hnotRight : ¬ ((dMax : ℚ) ≤ dPeak.lo ∧
      (add (add (mulRound aI (mulRound (point (dMax : ℚ)) (point (dMax : ℚ)) prec) prec)
        (mulRound bI (point (dMax : ℚ)) prec)) quadC).hi < 0) := by
    rintro ⟨hpk, hneg⟩
    have hpkR : (dMax : ℝ) ≤ ntruBddQuadBReal q beta svpDim sigmaE / (-2 * ntruBddQuadAReal beta) :=
      le_trans (by exact_mod_cast hpk) hdPeakI.1
    have hdHiR : (d : ℝ) ≤ (dMax : ℝ) := by exact_mod_cast hdHi
    have hq_le := PrimalUSVP.quad_le_of_le_vertex (c := ntruBddQuadCReal nRem q xi) ha_lt hpkR hdHiR
    have hcastDMax : ((dMax : ℚ) : ℝ) = (dMax : ℝ) := by norm_cast
    have hq_end : ntruBddQuadEvalReal nRem q beta svpDim xi sigmaE (dMax : ℝ) ≤
        ((add (add (mulRound aI (mulRound (point (dMax : ℚ)) (point (dMax : ℚ)) prec) prec)
          (mulRound bI (point (dMax : ℚ)) prec)) quadC).hi : ℝ) := by
      rw [← hcastDMax]; exact (hevalQ (dMax : ℚ)).2
    have hlt0 := lt_of_le_of_lt hq_end (by exact_mod_cast hneg : ((_ : ℚ) : ℝ) < 0)
    unfold ntruBddQuadEvalReal at hq_nn hlt0; linarith
  rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnotLeft)]
  rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnotRight)]
  by_cases hcr : (!computeRoot) = true
  · rw [ite_eq_left hcr]; exact ⟨dMinNat, rfl, hdMin_le⟩
  rw [ite_eq_right hcr]
  set discClamped : Interval := ⟨max 0 discI.lo, max 0 discI.hi⟩
  set d1I := divPos (sub bI (sqrt discClamped prec)) negTwoA prec
  by_cases hd1_le : d1I.lo ≤ (dMinNat : ℚ)
  · rw [ite_eq_left hd1_le]; exact ⟨dMinNat, rfl, hdMin_le⟩
  rw [ite_eq_right hd1_le]
  have hdisc_clamped : discClamped.Contains
      ((ntruBddQuadBReal q beta svpDim sigmaE) ^ 2 -
        4 * ntruBddQuadAReal beta * ntruBddQuadCReal nRem q xi) := by
    refine ⟨?_, ?_⟩
    · simp only [discClamped, Rat.cast_max, Rat.cast_zero]; exact max_le hroot.1 hdiscI.1
    · simp only [discClamped, Rat.cast_max, Rat.cast_zero]; exact le_max_of_le_right hdiscI.2
  have hsqrtI := hdisc_clamped.sqrt (le_max_left 0 _) prec
  have hd1I : d1I.Contains
      ((ntruBddQuadBReal q beta svpDim sigmaE -
          Real.sqrt ((ntruBddQuadBReal q beta svpDim sigmaE) ^ 2 -
            4 * ntruBddQuadAReal beta * ntruBddQuadCReal nRem q xi)) /
        (-2 * ntruBddQuadAReal beta)) :=
    (hbI.sub hsqrtI).divPos hneg2aI hneg2aPos prec
  exact ⟨max dMinNat (ratCeil d1I.lo).toNat, rfl, max_le hdMin_le (ratCeil_le_of_le_nat (le_trans hd1I.1 hroot.2))⟩

private theorem ntruBddCheckSmallBetaSAt_sound {nRem dMax q prec : ℕ}
    {logQ quadC logSigmaE logDS : Interval} {xi sigmaE : ℝ}
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hquadC : quadC.Contains (ntruBddQuadCReal nRem q xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (fuel sLo sHi : ℕ) (lhsI : Interval) (logSl ghSl : List Interval) (ghH : Interval)
      (beta svpDim d : ℕ),
      2 ≤ beta → logDS.Contains (logDeltaReal beta) →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi →
      LogSSliceExact logSl sLo sHi → GhSliceAt ghSl sLo sHi →
      lhsI.Contains (bddLhsReal sigmaE svpDim) →
      ghH.Contains (ghOffsetReal svpDim) →
      ntruBddCheckSmallBetaSAt nRem dMax logQ quadC logSigmaE logDS prec fuel sLo sHi lhsI logSl ghSl ghH = true →
      max nRem (max beta svpDim) ≤ d → d ≤ dMax →
      ¬ ntruBddSucceedsReal d nRem q beta svpDim xi sigmaE := by
  intro fuel
  induction fuel with
  | zero =>
    intro sLo sHi lhsI logSl ghSl ghH beta svpDim d hb2 hlogDS hsLo2 hsLo hsHi _ _ hlhs hgh hck hdLo hdHi hsuc
    unfold ntruBddCheckSmallBetaSAt at hck
    obtain ⟨dT, hdTEq, _⟩ := ntruBddTightDMinBlockAt_sound hlogQ hquadC hlogDS hlhs hgh hb2 hsLo2 hsLo hsHi hdLo hdHi hsuc
    rw [hdTEq] at hck; simp at hck
  | succ f ih =>
    intro sLo sHi lhsI logSl ghSl ghH beta svpDim d hb2 hlogDS hsLo2 hsLo hsHi hLogSl hGhSl hlhs hgh hck hdLo hdHi hsuc
    unfold ntruBddCheckSmallBetaSAt at hck
    obtain ⟨dT, hdTEq, _⟩ := ntruBddTightDMinBlockAt_sound hlogQ hquadC hlogDS hlhs hgh hb2 hsLo2 hsLo hsHi hdLo hdHi hsuc
    rw [hdTEq] at hck
    dsimp only at hck
    by_cases hlt : sLo < sHi
    · rw [ite_eq_left hlt] at hck
      obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hck
      set sMid := (sLo + sHi) / 2
      set leftLen := sMid - sLo + 1
      by_cases hle : svpDim ≤ sMid
      · have hL1 := logSSliceExact_take_local (sMid := sMid) hLogSl (by omega) (by omega)
        have hG1 := ghSliceAt_take (sMid := sMid) hGhSl (by omega)
        exact ih sLo sMid _ _ _ _ beta svpDim d hb2 hlogDS hsLo2 hsLo hle hL1 hG1
          (bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hle hlogSig hL1)
          (ghSliceAt_hull_contains hG1 hsLo hle) hok1 hdLo hdHi hsuc
      · have hL2 := logSSliceExact_drop_local (sMid := sMid) hLogSl (by omega) (by omega)
        have hG2 : GhSliceAt (ghSl.drop leftLen) (sMid + 1) sHi := by
          have := ghSliceAt_drop_local (k := leftLen) hGhSl
          rwa [show sLo + leftLen = sMid + 1 by omega] at this
        exact ih (sMid + 1) sHi _ _ _ _ beta svpDim d hb2 hlogDS (by omega) (by omega) hsHi hL2 hG2
          (bddLhsFromLogSlice_contains (prec_unused := prec) (by omega) (by omega) hsHi hlogSig hL2)
          (ghSliceAt_hull_contains hG2 (by omega) hsHi) hok2 hdLo hdHi hsuc
    · rw [ite_eq_right hlt] at hck; simp at hck

private theorem ntruBddCheckRectAllModelsAt_sound (model : RedCostModel)
    {targetBits : ℚ} {nRem dMax q prec : ℕ}
    {logQ quadC logSigmaE : Interval} {xi sigmaE : ℝ} (hprec : 8 ≤ prec)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hquadC : quadC.Contains (ntruBddQuadCReal nRem q xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE)) :
    ∀ (depth bLo bHi sLo sHi : ℕ) (logD : Interval) (bkzLo svpLo : ℚ)
      (lhsI : Interval) (logSl ghSl : List Interval) (ghH : Interval)
      (beta svpDim d : ℕ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      2 ≤ sLo → sLo ≤ svpDim → svpDim ≤ sHi →
      LogSSliceExact logSl sLo sHi → GhSliceAt ghSl sLo sHi →
      logD.Contains (logDeltaReal beta) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (40 ≤ sLo → (svpLo : ℝ) ≤ log2CostReal model svpDim svpDim) →
      lhsI.Contains (bddLhsReal sigmaE svpDim) →
      ghH.Contains (ghOffsetReal svpDim) →
      ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec depth
        bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH = true →
      max nRem (max beta svpDim) ≤ d → d ≤ dMax →
      ntruBddSucceedsReal d nRem q beta svpDim xi sigmaE →
      (targetBits : ℝ) ≤ ntruBddLog2CostReal model beta d svpDim := by
  intro depth
  induction depth with
  | zero =>
    intro bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH beta svpDim d
      hbVal hbLo hbHi hsLo2 hsLo hsHi _ _ hlogD hbkzLo hsvpLo hlhs hgh hck hdLo hdHi hsuc
    unfold ntruBddCheckRectAllModelsAt at hck
    by_cases h1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast h1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right h1] at hck
    by_cases h2 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · obtain ⟨h40s, htb⟩ := Bool.and_eq_true_iff.mp h2
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb)) (hsvpLo (of_decide_eq_true h40s))) (le_log2AddReal_right _ _)
    rw [ite_eq_right h2] at hck
    by_cases h3 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (point bkzLo) (point svpLo) prec).lo)) = true
    · obtain ⟨h3a, htb3⟩ := Bool.and_eq_true_iff.mp h3
      obtain ⟨h40s, _⟩ := Bool.and_eq_true_iff.mp h3a
      have haddC := log2Add_contains (point_contains bkzLo) (point_contains svpLo) prec
      have hmono := log2AddReal_mono hbkzLo (hsvpLo (of_decide_eq_true h40s))
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb3)) haddC.1) hmono
    rw [ite_eq_right h3] at hck
    dsimp only at hck
    obtain ⟨dTight, hdTEq, hdTLe⟩ := ntruBddTightDMinBlockAt_sound hlogQ hquadC hlogD hlhs hgh
      hbLo hsLo2 hsLo hsHi hdLo hdHi hsuc
    rw [hdTEq] at hck
    dsimp only at hck
    set bkzTight := if dTight > max nRem bLo then model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo
    have hbkzT : (bkzTight : ℝ) ≤ log2CostReal model beta d := by
      dsimp only [bkzTight]
      split_ifs
      · exact unboundedCostBlockLower_sound model (by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega) hbLo hbHi hdTLe
      · exact hbkzLo
    by_cases h4 : targetBits ≤ bkzTight
    · exact le_trans (le_trans (by exact_mod_cast h4) hbkzT) (le_log2AddReal_left _ _)
    rw [ite_eq_right h4] at hck
    by_cases h5 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzTight svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (point bkzTight) (point svpLo) prec).lo)) = true
    · obtain ⟨h5a, htb5⟩ := Bool.and_eq_true_iff.mp h5
      obtain ⟨h40s, _⟩ := Bool.and_eq_true_iff.mp h5a
      have haddC := log2Add_contains (point_contains bkzTight) (point_contains svpLo) prec
      have hmono := log2AddReal_mono hbkzT (hsvpLo (of_decide_eq_true h40s))
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb5)) haddC.1) hmono
    rw [ite_eq_right h5] at hck; simp at hck
  | succ dNext ih =>
    intro bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH beta svpDim d
      hbVal hbLo hbHi hsLo2 hsLo hsHi hLogSl hGhSl hlogD hbkzLo hsvpLo hlhs hgh hck hdLo hdHi hsuc
    unfold ntruBddCheckRectAllModelsAt at hck
    by_cases h1 : targetBits ≤ bkzLo
    · exact le_trans (le_trans (by exact_mod_cast h1) hbkzLo) (le_log2AddReal_left _ _)
    rw [ite_eq_right h1] at hck
    by_cases h2 : (decide (40 ≤ sLo) && decide (targetBits ≤ svpLo)) = true
    · obtain ⟨h40s, htb⟩ := Bool.and_eq_true_iff.mp h2
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb)) (hsvpLo (of_decide_eq_true h40s))) (le_log2AddReal_right _ _)
    rw [ite_eq_right h2] at hck
    by_cases h3 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzLo svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (point bkzLo) (point svpLo) prec).lo)) = true
    · obtain ⟨h3a, htb3⟩ := Bool.and_eq_true_iff.mp h3
      obtain ⟨h40s, _⟩ := Bool.and_eq_true_iff.mp h3a
      have haddC := log2Add_contains (point_contains bkzLo) (point_contains svpLo) prec
      have hmono := log2AddReal_mono hbkzLo (hsvpLo (of_decide_eq_true h40s))
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb3)) haddC.1) hmono
    rw [ite_eq_right h3] at hck
    dsimp only at hck
    obtain ⟨dTight, hdTEq, hdTLe⟩ := ntruBddTightDMinBlockAt_sound hlogQ hquadC hlogD hlhs hgh
      hbLo hsLo2 hsLo hsHi hdLo hdHi hsuc
    rw [hdTEq] at hck
    dsimp only at hck
    set bkzTight := if dTight > max nRem bLo then model.unboundedCostBlockLower bLo bHi dTight prec else bkzLo
    have hbkzT : (bkzTight : ℝ) ≤ log2CostReal model beta d := by
      dsimp only [bkzTight]
      split_ifs
      · exact unboundedCostBlockLower_sound model (by rcases hbVal with ⟨rfl, _⟩ | h41 <;> omega) hbLo hbHi hdTLe
      · exact hbkzLo
    by_cases h4 : targetBits ≤ bkzTight
    · exact le_trans (le_trans (by exact_mod_cast h4) hbkzT) (le_log2AddReal_left _ _)
    rw [ite_eq_right h4] at hck
    by_cases h5 : (decide (40 ≤ sLo) && decide (targetBits ≤ max bkzTight svpLo + 1) &&
        decide (targetBits ≤ (RedCostModel.log2Add (point bkzTight) (point svpLo) prec).lo)) = true
    · obtain ⟨h5a, htb5⟩ := Bool.and_eq_true_iff.mp h5
      obtain ⟨h40s, _⟩ := Bool.and_eq_true_iff.mp h5a
      have haddC := log2Add_contains (point_contains bkzTight) (point_contains svpLo) prec
      have hmono := log2AddReal_mono hbkzT (hsvpLo (of_decide_eq_true h40s))
      exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true htb5)) haddC.1) hmono
    rw [ite_eq_right h5] at hck
    by_cases hsplitB : (decide (bLo < bHi) && (!decide (sLo < sHi) || (decide (targetBits ≤ bkzTight + 10) && decide (sHi - sLo < bHi - bLo)))) = true
    · rw [ite_eq_left hsplitB] at hck
      obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hck
      have hbLt : bLo < bHi := of_decide_eq_true ((Bool.and_eq_true_iff.mp hsplitB).1)
      have hb41 : 41 ≤ bLo := by
        rcases hbVal with ⟨rfl, rfl⟩ | h41
        · omega
        · exact h41
      set bMid := (bLo + bHi) / 2
      by_cases hleB : beta ≤ bMid
      · exact ih bLo bMid sLo sHi _ _ svpLo lhsI logSl ghSl ghH beta svpDim d
          (Or.inr hb41) hbLo hleB hsLo2 hsLo hsHi hLogSl hGhSl
          (logDeltaBlockInterval_contains (Or.inr hb41) hbLo hleB hprec)
          (unboundedCostBlockLower_sound model (by omega) hbLo hleB (by omega))
          hsvpLo hlhs hgh hok1 hdLo hdHi hsuc
      · exact ih (bMid + 1) bHi sLo sHi _ _ svpLo lhsI logSl ghSl ghH beta svpDim d
          (Or.inr (by omega)) (by omega) hbHi hsLo2 hsLo hsHi hLogSl hGhSl
          (logDeltaBlockInterval_contains (Or.inr (by omega)) (by omega) hbHi hprec)
          (unboundedCostBlockLower_sound model (by omega) (by omega) hbHi (by omega))
          hsvpLo hlhs hgh hok2 hdLo hdHi hsuc
    · rw [ite_eq_right hsplitB] at hck
      by_cases hsplitS : sLo < sHi
      · rw [ite_eq_left hsplitS] at hck
        obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hck
        set sMid := (sLo + sHi) / 2
        set leftLen := sMid - sLo + 1
        by_cases hleS : svpDim ≤ sMid
        · have hL1 := logSSliceExact_take_local (sMid := sMid) hLogSl (by omega) (by omega)
          have hG1 := ghSliceAt_take (sMid := sMid) hGhSl (by omega)
          exact ih bLo bHi sLo sMid logD bkzLo _ _ _ _ _ beta svpDim d
            hbVal hbLo hbHi hsLo2 hsLo hleS hL1 hG1 hlogD hbkzLo
            (fun h40s => by simp only [ite_eq_left h40s]; exact unboundedCostBlockLower_sound model h40s hsLo hleS hsLo)
            (bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hleS hlogSig hL1)
            (ghSliceAt_hull_contains hG1 hsLo hleS) hok1 hdLo hdHi hsuc
        · have hL2 := logSSliceExact_drop_local (sMid := sMid) hLogSl (by omega) (by omega)
          have hG2 : GhSliceAt (ghSl.drop leftLen) (sMid + 1) sHi := by
            have := ghSliceAt_drop_local (k := leftLen) hGhSl
            rwa [show sLo + leftLen = sMid + 1 by omega] at this
          exact ih bLo bHi (sMid + 1) sHi logD bkzLo _ _ _ _ _ beta svpDim d
            hbVal hbLo hbHi (by omega) (by omega) hsHi hL2 hG2 hlogD hbkzLo
            (fun h40s => by simp only [ite_eq_left h40s]; exact unboundedCostBlockLower_sound model h40s (by omega) hsHi (by omega))
            (bddLhsFromLogSlice_contains (prec_unused := prec) (by omega) (by omega) hsHi hlogSig hL2)
            (ghSliceAt_hull_contains hG2 (by omega) hsHi) hok2 hdLo hdHi hsuc
      · rw [ite_eq_right hsplitS] at hck; simp at hck

private theorem certifyNTRUBDDAtNRemPrecompAllModels_sound (model : RedCostModel)
    {nRem dMax q bCut bLim sMax sStep bStep prec : ℕ}
    {targetBits : ℚ} {logQ logXi logSigmaE logD40 : Interval}
    {smallDeltas : List Interval}
    {sBlocks : List (ℕ × ℕ × ℚ × Interval × List Interval × List Interval × Interval)}
    {bMeta : List (ℕ × ℕ × Interval)}
    {xi sigmaE : ℝ}
    (hprec : 8 ≤ prec)
    (_h49 : 49 ≤ sMax) (hbCutLe : bCut ≤ bLim) (hbLimLe : bLim ≤ sMax)
    (hsStep1 : 1 ≤ sStep) (hbStep1 : 1 ≤ bStep)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi))
    (hlogSig : logSigmaE.Contains (Real.log sigmaE))
    (hcutSound : ∀ beta d : ℕ, bCut ≤ beta → beta ≤ d → (targetBits : ℝ) ≤ log2CostReal model beta d)
    (hsmallEq : smallDeltas = ([2, 5, 10, 15, 20, 25, 28] : List ℕ).map fun bRep => logDeltaInterval bRep prec)
    (hlogD40Eq : logD40 = logDeltaInterval 40 prec)
    (hsBlocksEq : sBlocks =
      let logList := PrimalHybrid.bddFastLogList sMax prec
      let ghFrom2 := (PrimalHybrid.bddGhOffsetListFromLogList sMax logList prec).drop 2
      let logSFrom2 := logList.drop 2
      let numS := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
      PrimalHybrid.bddBuildSBlocksAllModels model targetBits logSigmaE bCut sStep prec 2 logSFrom2 ghFrom2 numS)
    (hbMetaEq : bMeta =
      let numB := if bLim ≤ 41 then 0 else (bLim - 41 + bStep - 1) / bStep
      PrimalHybrid.bddBuildBMetaAllModels bLim bStep prec 41 numB)
    (hcert : certifyNTRUBDDAtNRemPrecompAllModels nRem dMax model targetBits bCut logQ logXi logSigmaE
      smallDeltas logD40 sBlocks bMeta prec = true) :
    ∀ beta eta d : ℕ, 2 ≤ beta → 2 ≤ eta → max nRem (max beta eta) ≤ d → d ≤ dMax →
      ntruBddSucceedsReal d nRem q beta eta xi sigmaE →
      (targetBits : ℝ) ≤ ntruBddLog2CostReal model beta d eta := by
  intro beta eta d hb2 he2 hdLo hdHi hsuc
  unfold certifyNTRUBDDAtNRemPrecompAllModels at hcert
  by_cases htb0 : targetBits ≤ 0
  · exact le_trans (by exact_mod_cast htb0)
      (le_trans (log2CostReal_nonneg_all model beta d) (le_log2AddReal_left _ _))
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  by_cases hgeB : bCut ≤ beta
  · exact le_trans (hcutSound beta d hgeB (by omega)) (le_log2AddReal_left _ _)
  by_cases hgeS : bCut ≤ eta
  · exact le_trans (hcutSound eta eta hgeS le_rfl) (le_log2AddReal_right _ _)
  set quadC := (scaleNonneg (nRem : ℚ) (logXi.sub logQ)).roundOut prec
  have hquadC : quadC.Contains (ntruBddQuadCReal nRem q xi) := by
    unfold ntruBddQuadCReal
    simpa [quadC, Rat.cast_natCast] using ((hlogXi.sub hlogQ).scaleNonneg (Nat.cast_nonneg nRem)).roundOut prec
  set logList := PrimalHybrid.bddFastLogList sMax prec
  set ghFrom2 := (PrimalHybrid.bddGhOffsetListFromLogList sMax logList prec).drop 2
  set logSFrom2 := logList.drop 2
  set numS := if bCut ≤ 2 then 0 else (bCut - 2 + sStep - 1) / sStep
  have hcovS : eta < min bCut (2 + numS * sStep) := by
    have hns : numS = (bCut - 2 + sStep - 1) / sStep := ite_eq_right (by omega)
    rw [hns]
    have hdiv := Nat.div_add_mod (bCut - 2 + sStep - 1) sStep
    have hmod := Nat.mod_lt (bCut - 2 + sStep - 1) (show 0 < sStep by omega)
    have hcomm : ((bCut - 2 + sStep - 1) / sStep) * sStep = sStep * ((bCut - 2 + sStep - 1) / sStep) := Nat.mul_comm _ _
    omega
  have hcovBlocks := bddBuildSBlocksAllModels_cover model (targetBits := targetBits) (sMax := sMax)
    (bCut := bCut) (sStep := sStep) (prec := prec) (logSigmaE := logSigmaE)
    (le_trans hbCutLe hbLimLe) hsStep1 numS 2 logSFrom2 ghFrom2
    beta eta d le_rfl he2 hcovS (logSStreamAt_fromFastLogArray sMax prec) (ghSliceAt_fromFastLogArray sMax prec)
  rw [← hsBlocksEq] at hcovBlocks
  have hsmallAll :
      (smallDeltas.all fun logDS =>
        sBlocks.all fun (sLo, sHi, _, lhsI, logSl, ghSl, ghH) =>
          ntruBddCheckSmallBetaSAt nRem dMax logQ quadC logSigmaE logDS prec 6 sLo sHi lhsI logSl ghSl ghH) = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hsmallAll] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases hbLt40 : beta < 40
  · obtain ⟨bRep, hbRepMem, hbRepEq⟩ :
        ∃ bRep ∈ ([2, 5, 10, 15, 20, 25, 28] : List ℕ), logDeltaReal beta = logDeltaReal bRep := by
      refine ⟨if beta < 5 then 2 else if beta < 10 then 5 else if beta < 15 then 10
        else if beta < 20 then 15 else if beta < 25 then 20 else if beta < 28 then 25 else 28, ?_, ?_⟩
      · interval_cases beta <;> decide
      · interval_cases beta <;> simp [logDeltaReal, deltaSmall]
    have hlogDS : (logDeltaInterval bRep prec).Contains (logDeltaReal beta) := by
      rw [hbRepEq]; exact logDeltaInterval_contains bRep prec hprec
    have hbucketOk := List.all_eq_true.mp hsmallAll _ (by rw [hsmallEq]; exact List.mem_map_of_mem hbRepMem)
    rcases hcovBlocks with
      hcost | ⟨sLo', sHi', _, lhsI, logSl, ghSl, ghH, hmem, hsLo2, hsLo, hsHi, hLogSl, hGhSl, hlhsEq, hghEq, _⟩
    · exact hcost
    · have hblkOk := List.all_eq_true.mp hbucketOk _ hmem
      dsimp only at hblkOk
      have hlhsC : lhsI.Contains (bddLhsReal sigmaE eta) := by
        rw [hlhsEq]; exact bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hsHi hlogSig hLogSl
      have hghC : ghH.Contains (ghOffsetReal eta) := by
        rw [hghEq]; exact ghSliceAt_hull_contains hGhSl hsLo hsHi
      exact False.elim (ntruBddCheckSmallBetaSAt_sound hlogQ hquadC hlogSig 6
        sLo' sHi' lhsI logSl ghSl ghH beta eta d hb2 hlogDS hsLo2 hsLo hsHi hLogSl hGhSl
        hlhsC hghC hblkOk hdLo hdHi hsuc)
  have hRowSound : ∀ (bLo bHi : ℕ) (logD : Interval) (bkzLo : ℚ),
      ((bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo) →
      bLo ≤ beta → beta ≤ bHi →
      logD.Contains (logDeltaReal beta) →
      (bkzLo : ℝ) ≤ log2CostReal model beta d →
      (sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
        ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec 8
          bLo bHi sLo sHi logD bkzLo svpLo lhsI logSl ghSl ghH) = true →
      (targetBits : ℝ) ≤ ntruBddLog2CostReal model beta d eta := by
    intro bLo bHi logD bkzLo hbVal hbLo hbHi hlogDC hbkzLo hrow
    rcases hcovBlocks with
      hcost | ⟨sLo', sHi', svpLo, lhsI, logSl, ghSl, ghH, hmem, hsLo2, hsLo, hsHi, hLogSl, hSlBlock, hlhsEq, hghEq, hsvpS⟩
    · exact hcost
    · have hrect0 := List.all_eq_true.mp hrow _ hmem
      dsimp only at hrect0
      have hlhsC : lhsI.Contains (bddLhsReal sigmaE eta) := by
        rw [hlhsEq]; exact bddLhsFromLogSlice_contains (prec_unused := prec) hsLo2 hsLo hsHi hlogSig hLogSl
      have hghC : ghH.Contains (ghOffsetReal eta) := by
        rw [hghEq]; exact ghSliceAt_hull_contains hSlBlock hsLo hsHi
      exact ntruBddCheckRectAllModelsAt_sound model hprec hlogQ hquadC hlogSig 8
        bLo bHi sLo' sHi' logD bkzLo svpLo lhsI logSl ghSl ghH
        beta eta d hbVal hbLo hbHi hsLo2 hsLo hsHi hLogSl hSlBlock hlogDC hbkzLo hsvpS
        hlhsC hghC hrect0 hdLo hdHi hsuc
  set bkz40 := model.unboundedCostBlockLower 40 40 (max nRem 40) prec
  set ok40 :=
    if targetBits ≤ bkz40 then true
    else sBlocks.all fun (sLo, sHi, svpLo, lhsI, logSl, ghSl, ghH) =>
      ntruBddCheckRectAllModelsAt model targetBits nRem dMax logQ quadC logSigmaE prec 8
        40 40 sLo sHi logD40 bkz40 svpLo lhsI logSl ghSl ghH
  have hok40 : ok40 = true := by
    by_contra hne
    rw [Bool.eq_false_iff.mpr hne] at hcert; simp at hcert
  rw [hok40] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  by_cases h40Eq : beta = 40
  · subst h40Eq
    dsimp only [ok40] at hok40
    have hbkz40 : (bkz40 : ℝ) ≤ log2CostReal model 40 d :=
      unboundedCostBlockLower_sound model le_rfl le_rfl le_rfl (by omega)
    by_cases hbig40 : targetBits ≤ bkz40
    · exact le_trans (le_trans (by exact_mod_cast hbig40) hbkz40) (le_log2AddReal_left _ _)
    · rw [ite_eq_right hbig40] at hok40
      exact hRowSound 40 40 logD40 bkz40 (Or.inl ⟨rfl, rfl⟩) le_rfl le_rfl
        (by rw [hlogD40Eq]; exact logDeltaInterval_contains 40 prec hprec) hbkz40 hok40
  have hb41 : 41 ≤ beta := by omega
  have hltB : beta < bCut := Nat.lt_of_not_ge hgeB
  rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
  set numB := (bLim - 41 + bStep - 1) / bStep
  have hltLim : beta < bLim := lt_of_lt_of_le hltB hbCutLe
  have hcovB : beta < min bLim (41 + numB * bStep) := by
    have hdiv : bStep * numB + (bLim - 41 + bStep - 1) % bStep = bLim - 41 + bStep - 1 :=
      Nat.div_add_mod (bLim - 41 + bStep - 1) bStep
    have hmod := Nat.mod_lt (bLim - 41 + bStep - 1) (show 0 < bStep by omega)
    have hcomm : numB * bStep = bStep * numB := Nat.mul_comm _ _
    omega
  rcases bddBuildBMetaAllModels_cover (bLim := bLim) hprec hbStep1 numB 41 beta le_rfl hb41 hcovB with
    ⟨bLo', bHi', logD', hmemB, hbLo41, hbLoLe, hbHiGe, hlogDC⟩
  have hmemB' : (bLo', bHi', logD') ∈ bMeta := by
    rw [hbMetaEq, ite_eq_right (by omega : ¬ bLim ≤ 41)]
    exact hmemB
  have hbEntry := List.all_eq_true.mp hcert _ hmemB'
  dsimp only at hbEntry
  rw [ite_eq_right (by omega : ¬ bLo' ≥ bCut)] at hbEntry
  set bkzLo' := model.unboundedCostBlockLower bLo' bHi' (max nRem bLo') prec
  have hbkz' : (bkzLo' : ℝ) ≤ log2CostReal model beta d :=
    unboundedCostBlockLower_sound model (by omega) hbLoLe hbHiGe (by omega)
  by_cases hbigB : targetBits ≤ bkzLo'
  · exact le_trans (le_trans (by exact_mod_cast hbigB) hbkz') (le_log2AddReal_left _ _)
  · rw [ite_eq_right hbigB] at hbEntry
    exact hRowSound bLo' bHi' logD' bkzLo' (Or.inr hbLo41) hbLoLe hbHiGe hlogDC hbkz' hbEntry

/-- **Kernel-Certified Unbounded Homogeneous NTRU Primal Hybrid Soundness (ALL 31 `RedCostModel`s)**:
Whenever `precomputeGuard rawParams prec = true` and `certifyHybridUnbounded ... = true`,
certifies BOTH:
1. Pure guessing / MITM / Grover at `ζ = P.n` (`(targetBits : ℝ) ≤ ntruHybridPureGuessLog2CostReal ...`), AND
2. For EVERY `ζ < P.n`, `β ≥ 2`, `η ≥ 2`, and `d ∈ [max (P.n - ζ) (max β η), 2 P.n - ζ]`
   satisfying `ntruBddSucceedsReal d (P.n - ζ) P.q β η P.xi P.sigmaE`,
   `(targetBits : ℝ) ≤ ntruHybridLog2CostReal model β d η ζ rotDim hSplitReal guessScale useRingRot ampScale`! -/
theorem certifyHybridUnbounded_sound
    {rawParams : NTRUParams} {model : RedCostModel}
    {targetBits hSplitBits guessScale : ℚ} {hSplitReal : ℝ}
    (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {useRingRot : Bool} {zStep svpStep blockStep prec : ℕ}
    {ampScale : ℚ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyHybridUnbounded rawParams model targetBits hSplitBits
      guessScale useRingRot zStep svpStep blockStep prec ampScale = true) :
    let P := NTRURealParams.ofNTRUParams rawParams prec hpre
    let rotDim := if rawParams.ntruType == .matrix then 1 else P.n
    (targetBits : ℝ) ≤ ntruHybridPureGuessLog2CostReal P.n rotDim
      hSplitReal (guessScale : ℝ) useRingRot (rotScaleReal (ampScale : ℝ)) ∧
    ∀ zeta beta eta d : ℕ,
      zeta < P.n → 2 ≤ beta → 2 ≤ eta →
      max (P.n - zeta) (max beta eta) ≤ d → d ≤ 2 * P.n - zeta →
      ntruBddSucceedsReal d (P.n - zeta) P.q beta eta P.xi P.sigmaE →
      (targetBits : ℝ) ≤ ntruHybridLog2CostReal model beta d eta zeta rotDim
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
  intro P rotDim
  have ⟨hsPre, _, _⟩ := precompute_sound rawParams prec hpre
  set p := rawParams.normalize prec
  set pre := precompute rawParams prec
  have hpType : p.ntruType = rawParams.ntruType := by
    dsimp only [p]; unfold NTRUParams.normalize; dsimp only; split_ifs <;> rfl
  have hpN : p.n = P.n := rfl
  have hrotDimEq : (if p.ntruType == .matrix then 1 else p.n) = rotDim := by
    rw [hpType, hpN]
  unfold certifyHybridUnbounded at hcert
  by_cases hbad1 : (decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0)) = true
  · rw [ite_eq_left hbad1] at hcert; simp at hcert
  rw [ite_eq_right hbad1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad1
  have hhPos : (0 : ℚ) < hSplitBits := hbad1.1
  have hgPos : (0 : ℚ) < guessScale := hbad1.2
  dsimp only at hcert
  by_cases hnLt2 : p.n < 2
  · rw [ite_eq_left hnLt2] at hcert; simp at hcert
  rw [ite_eq_right hnLt2] at hcert
  set xi := p.xiInterval prec
  by_cases hxiGt : xi.hi > (p.q : ℚ)
  · rw [ite_eq_left hxiGt] at hcert; simp at hcert
  rw [ite_eq_right hxiGt] at hcert
  have hg := precomputeGuard_unpack hpre
  have hxiC : xi.Contains P.xi := by
    have h := xiInterval_contains (p := p.toLWEParams) (prec := prec)
      (by simpa [NTRUParams.toLWEParams] using hg.2.2.1.le)
      (by simpa [NTRUParams.toLWEParams] using hg.2.2.2.1.le)
      hg.2.2.2.2.2.2
    simpa [xi, NTRUParams.xiInterval, P, NTRURealParams.ofNTRUParams] using h
  have hxiLeQ : P.xi ≤ (P.q : ℝ) :=
    le_trans hxiC.2 (by exact_mod_cast (not_lt.mp hxiGt))
  set rotRawHi : ℚ :=
    if (useRingRot && decide (1 < rotDim)) = true then
      max 0 (Interval.log2 (Interval.ofNat rotDim) prec).hi
    else 0
  set rotScaleQ : ℚ := PrimalHybrid.rotScaleOf ampScale
  set rotBitsHi : ℚ := rotScaleQ * rotRawHi
  set pureGuessLo : ℚ := max 0 (guessScale * (P.n : ℚ) * hSplitBits - rotBitsHi)
  rw [hrotDimEq] at hcert
  change (if (!decide (targetBits ≤ pureGuessLo)) = true then false else _) = true at hcert
  by_cases hpureF : (!decide (targetBits ≤ pureGuessLo)) = true
  · rw [ite_eq_left hpureF] at hcert; simp at hcert
  rw [ite_eq_right hpureF] at hcert
  have hpureQ : targetBits ≤ pureGuessLo := by
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hpureF
  set rotScaleR : ℝ := rotScaleReal (ampScale : ℝ)
  have hrotScaleCast : (rotScaleQ : ℝ) = rotScaleR := rotScaleOf_cast ampScale
  have hrotScaleNn : (0 : ℝ) ≤ rotScaleR := rotScaleReal_nonneg (ampScale : ℝ)
  have hrotRawBound :
      (if useRingRot = true ∧ 1 < rotDim then
         Real.log (rotDim : ℝ) / Real.log 2
       else 0) ≤ (rotRawHi : ℝ) := by
    dsimp only [rotRawHi]
    by_cases hcond : useRingRot = true ∧ 1 < rotDim
    · have hcondB : (useRingRot && decide (1 < rotDim)) = true := by
        simp [hcond.1, hcond.2]
      rw [ite_eq_left hcond, ite_eq_left hcondB]
      have hpos : (0 : ℚ) < (Interval.ofNat rotDim).lo := by
        simpa [Interval.ofNat, Interval.point] using
          (Nat.cast_pos (α := ℚ).mpr (show 0 < rotDim by omega))
      have hc := (Interval.ofNat_contains rotDim).log2 hpos prec
      simp only [Rat.cast_max, Rat.cast_zero]
      exact le_trans hc.2 (le_max_right _ _)
    · have hcondB : ¬ (useRingRot && decide (1 < rotDim)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcond
      rw [ite_eq_right hcond, ite_eq_right hcondB]
      simp
  have hrotPure :
      (if useRingRot = true ∧ 1 < rotDim then
         rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2)
       else 0) ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsHi]
    rw [Rat.cast_mul, hrotScaleCast]
    have hmul := mul_le_mul_of_nonneg_left hrotRawBound hrotScaleNn
    by_cases hcond : useRingRot = true ∧ 1 < rotDim
    · simpa [hcond] using hmul
    · simpa [hcond] using hmul
  have hrotHybEq :
      (if (!useRingRot || decide (max 1 rotDim ≤ 1)) = true then (0 : ℝ)
       else rotScaleR * (Real.log ((max 1 rotDim : ℕ) : ℝ) / Real.log 2)) =
      (if useRingRot = true ∧ 1 < rotDim then
         rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2)
       else 0) := by
    by_cases hcond : useRingRot = true ∧ 1 < rotDim
    · have hnotB : ¬ (!useRingRot || decide (max 1 rotDim ≤ 1)) = true := by
        simp [hcond.1, show ¬ max 1 rotDim ≤ 1 by omega]
      rw [ite_eq_right hnotB, ite_eq_left hcond, Nat.max_eq_right (by omega : 1 ≤ rotDim)]
    · have hB : (!useRingRot || decide (max 1 rotDim ≤ 1)) = true := by
        cases hu : useRingRot
        · simp
        · have : rotDim ≤ 1 := by
            by_contra hgt; exact hcond ⟨hu, not_le.mp hgt⟩
          simp [show max 1 rotDim ≤ 1 by omega]
      rw [ite_eq_left hB, ite_eq_right hcond]
  have hguessBound : ∀ {zLo z : ℕ}, zLo ≤ z →
      ((max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) ≤
        max 0 ((guessScale : ℝ) * (z : ℝ) * hSplitReal -
          (if useRingRot = true ∧ 1 < rotDim then
             rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2)
           else 0)) := by
    intro zLo z hzLo
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    apply max_le_max_left 0
    have hzR : (zLo : ℝ) ≤ (z : ℝ) := by exact_mod_cast hzLo
    have hgR : 0 ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
    have hhR : 0 ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
    have hm1 : (guessScale : ℝ) * (zLo : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (z : ℝ) * (hSplitBits : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzR hgR) hhR
    have hm2 : (guessScale : ℝ) * (z : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (z : ℝ) * hSplitReal :=
      mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgR (Nat.cast_nonneg z))
    linarith
  have hpureSound : (targetBits : ℝ) ≤ ntruHybridPureGuessLog2CostReal P.n rotDim
      hSplitReal (guessScale : ℝ) useRingRot rotScaleR := by
    unfold ntruHybridPureGuessLog2CostReal primalHybridPureGuessLog2CostReal
    refine le_trans (show (targetBits : ℝ) ≤ (pureGuessLo : ℝ) by exact_mod_cast hpureQ) ?_
    dsimp only [pureGuessLo]
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    apply max_le_max_left 0
    have hgR : 0 ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
    have hm : (guessScale : ℝ) * (P.n : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (P.n : ℝ) * hSplitReal :=
      mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgR (Nat.cast_nonneg P.n))
    have hrotPure' : (if useRingRot = true ∧ 1 < rotDim then
        rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2) else 0) ≤
        (rotScaleQ : ℝ) * (rotRawHi : ℝ) := by
      simpa [rotBitsHi, Rat.cast_mul] using hrotPure
    linarith
  refine ⟨hpureSound, fun zeta beta eta d hzeta hb2 he2 hdLo hdHi hsuc => ?_⟩
  set zCutNat : ℕ := (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
  set zLim : ℕ := min (P.n - 1) zCutNat
  set cutoffOk : Bool :=
    zLim == P.n - 1 ||
    decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi))
  set tbl := PrimalHybrid.buildPrimalHybridBDDTablesAllModels model targetBits pre.logSigmaE svpStep blockStep prec
  change (if (!cutoffOk) = true then false
    else checkNTRUHybridLoopZAllModels P.n zLim (max 1 zStep) model targetBits hSplitBits
      guessScale rotBitsHi pre.logQ pre.logXi pre.logSigmaE tbl prec 0
      ((zLim + 1 + max 1 zStep - 1) / max 1 zStep)) = true at hcert
  by_cases hcutF : (!cutoffOk) = true
  · rw [ite_eq_left hcutF] at hcert; simp at hcert
  rw [ite_eq_right hcutF] at hcert
  have hcutOk : cutoffOk = true := by
    cases h : cutoffOk
    · exfalso; apply hcutF; simp [h]
    · rfl
  by_cases hzGtLim : zLim < zeta
  · simp only [cutoffOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
    rcases hcutOk with hlimEq | htbCut
    · rw [hlimEq] at hzGtLim; omega
    · have h1 : (targetBits : ℝ) ≤
          ((max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) := by
        exact_mod_cast htbCut
      have h2 := hguessBound (z := zeta) (show zLim + 1 ≤ zeta by omega)
      unfold ntruHybridLog2CostReal
      dsimp only
      rw [hrotHybEq]
      exact le_trans (le_trans h1 h2) (le_log2AddReal_right _ _)
  have hzLeLim : zeta ≤ zLim := not_lt.mp hzGtLim
  set bStep := max 1 blockStep
  set bLim := max (PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec)
    (max (PrimalHybrid.bddEffectiveCutoffAllModels model (targetBits - 1 / 4) bStep prec)
         (PrimalHybrid.bddEffectiveCutoffAllModels model (targetBits - 1) bStep prec))
  have hblock : ∀ {zLo zHi : ℕ}, zLo ≤ zeta → zeta ≤ zHi →
      checkNTRUHybridZBlockAllModels P.n model targetBits hSplitBits guessScale rotBitsHi
        pre.logQ pre.logXi pre.logSigmaE tbl prec zLo zHi = true →
      (targetBits : ℝ) ≤ ntruHybridLog2CostReal model beta d eta zeta rotDim
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro zLo zHi hzLo hzHi hbk
    unfold checkNTRUHybridZBlockAllModels at hbk
    by_cases hzGeN : zHi ≥ P.n
    · rw [ite_eq_left hzGeN] at hbk; simp at hbk
    rw [ite_eq_right hzGeN] at hbk
    dsimp only at hbk
    set guessLo : ℚ := max 0 (guessScale * (zLo : ℚ) * hSplitBits - rotBitsHi)
    by_cases htbG : targetBits ≤ guessLo
    · unfold ntruHybridLog2CostReal
      dsimp only; rw [hrotHybEq]
      exact le_trans (le_trans (by exact_mod_cast htbG) (hguessBound hzLo)) (le_log2AddReal_right _ _)
    rw [ite_eq_right htbG] at hbk
    have hdLoHi : max (P.n - zHi) (max beta eta) ≤ d := by omega
    have hdHiLo : d ≤ 2 * P.n - zLo := by omega
    have hsucHi : ntruBddSucceedsReal d (P.n - zHi) P.q beta eta P.xi P.sigmaE :=
      ntruBddSucceedsReal_mono_nRem (by omega : P.n - zHi ≤ P.n - zeta) he2
        (by omega : max (P.n - zeta) eta ≤ d) P.hXi hxiLeQ hsuc
    have hfinish : ∀ {bddNeed : ℚ},
        targetBits ≤ (RedCostModel.log2Add (Interval.point bddNeed) (Interval.point guessLo) prec).lo →
        (bddNeed : ℝ) ≤ ntruBddLog2CostReal model beta d eta →
        (targetBits : ℝ) ≤ ntruHybridLog2CostReal model beta d eta zeta rotDim
          hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
      intro bddNeed haddQ hbddLe
      have haddLe : (targetBits : ℝ) ≤
          ((RedCostModel.log2Add (Interval.point bddNeed) (Interval.point guessLo) prec).lo : ℝ) := by
        exact_mod_cast haddQ
      have hcAdd := log2Add_contains (Interval.point_contains bddNeed) (Interval.point_contains guessLo) prec
      unfold ntruHybridLog2CostReal
      dsimp only; rw [hrotHybEq]
      exact le_trans haddLe (le_trans hcAdd.1 (log2AddReal_mono hbddLe (hguessBound hzLo)))
    by_cases h1 : decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1)) (Interval.point guessLo) prec).lo) = true
    · rw [ite_eq_left h1] at hbk
      have hbddLe := certifyNTRUBDDAtNRemPrecompAllModels_sound model
        (bCut := tbl.bCut1) (bLim := bLim) (sMax := max 49 bLim)
        (sStep := max 1 svpStep) (bStep := bStep)
        hprec (le_max_left _ _)
        (show PrimalHybrid.bddEffectiveCutoffAllModels model (targetBits - 1) bStep prec ≤ bLim from le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
        hsPre.hlogQ hsPre.hlogXi hsPre.hlogSigmaE (bddEffectiveCutoffAllModels_sound model)
        rfl rfl rfl rfl hbk beta eta d hb2 he2 hdLoHi hdHiLo hsucHi
      exact hfinish (of_decide_eq_true h1) hbddLe
    rw [ite_eq_right h1] at hbk
    by_cases hq : decide (targetBits ≤ (RedCostModel.log2Add (Interval.point (targetBits - 1 / 4)) (Interval.point guessLo) prec).lo) = true
    · rw [ite_eq_left hq] at hbk
      have hbddLe := certifyNTRUBDDAtNRemPrecompAllModels_sound model
        (bCut := tbl.bCutQ) (bLim := bLim) (sMax := max 49 bLim)
        (sStep := max 1 svpStep) (bStep := bStep)
        hprec (le_max_left _ _)
        (show PrimalHybrid.bddEffectiveCutoffAllModels model (targetBits - 1 / 4) bStep prec ≤ bLim from le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
        hsPre.hlogQ hsPre.hlogXi hsPre.hlogSigmaE (bddEffectiveCutoffAllModels_sound model)
        rfl rfl rfl rfl hbk beta eta d hb2 he2 hdLoHi hdHiLo hsucHi
      exact hfinish (of_decide_eq_true hq) hbddLe
    rw [ite_eq_right hq] at hbk
    have ⟨h0, hbdd0⟩ := Bool.and_eq_true_iff.mp hbk
    have hbddLe := certifyNTRUBDDAtNRemPrecompAllModels_sound model
      (bCut := tbl.bCut0) (bLim := bLim) (sMax := max 49 bLim)
      (sStep := max 1 svpStep) (bStep := bStep)
      hprec (le_max_left _ _)
      (show PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec ≤ bLim from le_max_left _ _)
      (le_max_right _ _) (le_max_left 1 svpStep) (le_max_left 1 blockStep)
      hsPre.hlogQ hsPre.hlogXi hsPre.hlogSigmaE (bddEffectiveCutoffAllModels_sound model)
      rfl rfl rfl rfl hbdd0 beta eta d hb2 he2 hdLoHi hdHiLo hsucHi
    exact hfinish (of_decide_eq_true h0) hbddLe
  have hbisect : ∀ (fuel zLo zHi : ℕ), zLo ≤ zeta → zeta ≤ zHi →
      checkNTRUHybridZBisectAllModels P.n model targetBits hSplitBits guessScale rotBitsHi
        pre.logQ pre.logXi pre.logSigmaE tbl prec zLo zHi fuel = true →
      (targetBits : ℝ) ≤ ntruHybridLog2CostReal model beta d eta zeta rotDim
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro fuel
    induction fuel with
    | zero =>
      intro zLo zHi hzLo hzHi hok
      unfold checkNTRUHybridZBisectAllModels at hok
      exact hblock hzLo hzHi hok
    | succ k ih =>
      intro zLo zHi hzLo hzHi hok
      unfold checkNTRUHybridZBisectAllModels at hok
      by_cases hbk : checkNTRUHybridZBlockAllModels P.n model targetBits hSplitBits guessScale rotBitsHi
          pre.logQ pre.logXi pre.logSigmaE tbl prec zLo zHi = true
      · exact hblock hzLo hzHi hbk
      rw [ite_eq_right hbk] at hok
      by_cases hge : zLo ≥ zHi
      · rw [ite_eq_left hge] at hok; simp at hok
      rw [ite_eq_right hge] at hok
      have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
      set mid := (zLo + zHi) / 2
      by_cases hle : zeta ≤ mid
      · exact ih zLo mid hzLo hle hok1
      · exact ih (mid + 1) zHi (by omega) hzHi hok2
  set zSt := max 1 zStep
  set numZ := (zLim + 1 + zSt - 1) / zSt
  have hcovZ : zeta < min (zLim + 1) (0 + numZ * zSt) := by
    have hstPos : 0 < zSt := by omega
    have hdiv := Nat.div_add_mod (zLim + 1 + zSt - 1) zSt
    have hmod := Nat.mod_lt (zLim + 1 + zSt - 1) hstPos
    dsimp only [numZ]
    have hcomm : ((zLim + 1 + zSt - 1) / zSt) * zSt = zSt * ((zLim + 1 + zSt - 1) / zSt) := Nat.mul_comm _ _
    omega
  have hloopZ : ∀ (rem z0 : ℕ), z0 ≤ zeta → zeta < min (zLim + 1) (z0 + rem * zSt) →
      checkNTRUHybridLoopZAllModels P.n zLim zSt model targetBits hSplitBits guessScale rotBitsHi
        pre.logQ pre.logXi pre.logSigmaE tbl prec z0 rem = true →
      (targetBits : ℝ) ≤ ntruHybridLog2CostReal model beta d eta zeta rotDim
        hSplitReal (guessScale : ℝ) useRingRot (ampScale : ℝ) := by
    intro rem
    induction rem with
    | zero => intro z0 h1 h2 _; omega
    | succ m ih =>
      intro z0 h1 h2 hok
      unfold checkNTRUHybridLoopZAllModels at hok
      rw [ite_eq_right (by omega : ¬ z0 > zLim)] at hok
      dsimp only at hok
      set zHi := min zLim (z0 + zSt - 1)
      have hbis : checkNTRUHybridZBisectAllModels P.n model targetBits hSplitBits guessScale rotBitsHi
          pre.logQ pre.logXi pre.logSigmaE tbl prec z0 zHi 4 = true := by
        by_contra hne
        rw [Bool.eq_false_iff.mpr hne] at hok; simp at hok
      rw [ite_eq_left hbis] at hok
      by_cases hin : zeta ≤ zHi
      · exact hbisect 4 z0 zHi h1 hin hbis
      · have hnext : zeta < min (zLim + 1) (zHi + 1 + m * zSt) := by
          have : zHi = z0 + zSt - 1 := by omega
          have hmul : (m + 1) * zSt = zSt + m * zSt := by ring
          omega
        exact ih (zHi + 1) (by omega) hnext hok
  exact hloopZ numZ 0 (Nat.zero_le _) hcovZ hcert

/-! ### 11. Top-Level Kernel-Certified NTRU MITM & Secret-Support Soundness -/

/-- Cyclic-rotation speedup penalty in bits for NTRU secret-search/MITM attacks:
`0` for `.matrix` NTRU, and `(if quantumCert then 1/2 else 1) · log₂(n)` for `.circulant`/`.fixed` NTRU. -/
def ntruRotPenaltyReal (ntruType : NTRUType) (n : ℕ) (quantumCert : Bool) : ℝ :=
  if ntruType = .matrix then 0
  else (if quantumCert then (1 / 2 : ℝ) else 1) * (Real.log (n : ℝ) / Real.log 2)

private lemma lweNormalize_n_eq (lwe : LWEParams) (prec : ℕ) : (lwe.normalize prec).n = lwe.n := by
  unfold LWEParams.normalize
  by_cases h : LWEParams.xeNarrowerThanXs lwe prec = true
  · rw [ite_eq_left h]
    cases hm : lwe.m with
    | none => rfl
    | some m => dsimp only; split_ifs <;> rfl
  · rw [ite_eq_right h]

/-- **Kernel-Certified NTRU Secret-Support & MITM/Rep-0 Soundness (with Cyclic-Rotation Penalty)**:
Whenever `certifyMITMAndSupportUnbounded rawParams targetBits quantumCert prec = true`
(`decide +kernel`), for `p := ((rawParams.normalize prec).toLWEParams).normalize prec` and
`rotPenalty := ntruRotPenaltyReal rawParams.ntruType p.n quantumCert` (`0` for `.matrix`,
`(if quantumCert then 1/2 else 1) · log₂(p.n)` for `.circulant`/`.fixed`):
1. `(targetBits : ℝ) ≤ Real.log (exactSupportCardReal p.xs p.n) / Real.log 2 - rotPenalty` (exhaustive search),
2. `(targetBits : ℝ) ≤ (1 / 2) · Real.log (exactSupportCardReal p.xs p.n) / Real.log 2 - rotPenalty` (MITM / Grover `√|S|`), AND
3. For `.sparseTernary posCnt negCnt`, `posCnt + negCnt ≤ p.n` and for **EVERY** valid
   zero-cancellation count `eps`, `(targetBits : ℝ)` lower-bounds classical (`quantumCert = false`)
   or quantum (`quantumCert = true`) May (`CRYPTO 2021`) `Rep-0` representation-MITM cost minus `rotPenalty`! -/
theorem certifyMITMAndSupportUnbounded_sound
    {rawParams : NTRUParams} {targetBits : ℚ} {quantumCert : Bool} {prec : ℕ}
    (hcert : certifyMITMAndSupportUnbounded rawParams targetBits quantumCert prec = true) :
    let p := ((rawParams.normalize prec).toLWEParams).normalize prec
    let rotPenalty := ntruRotPenaltyReal rawParams.ntruType p.n quantumCert
    (targetBits : ℝ) ≤ Real.log (exactSupportCardReal p.xs p.n) / Real.log 2 - rotPenalty ∧
    (targetBits : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (exactSupportCardReal p.xs p.n) / Real.log 2) - rotPenalty ∧
    (∀ posCnt negCnt : ℕ, p.xs = .sparseTernary posCnt negCnt →
      posCnt + negCnt ≤ p.n ∧
        ∀ eps : ℕ,
          2 * eps ≤ p.n - (posCnt + negCnt) →
          (posCnt - posCnt / 2) + eps + (negCnt - negCnt / 2) + eps ≤ p.n →
          (targetBits : ℝ) ≤
            (if quantumCert then (1 / 2 : ℝ) else 1) *
              log2AddReal ((1 / 2 : ℝ) * may21Rep0Log2L1Real p.n posCnt negCnt eps)
                (may21Rep0Log2L1Real p.n posCnt negCnt eps -
                  may21Rep0Log2RReal p.n posCnt negCnt eps) - rotPenalty) := by
  intro p rotPenalty
  unfold certifyMITMAndSupportUnbounded at hcert
  dsimp only at hcert
  set lwe := (rawParams.normalize prec).toLWEParams
  by_cases hn0 : (lwe.n == 0) = true
  · rw [ite_eq_left hn0] at hcert; simp at hcert
  rw [ite_eq_right hn0] at hcert
  have hnPos : 0 < lwe.n := by
    have : lwe.n ≠ 0 := by simpa [beq_iff_eq] using hn0
    omega
  have hpnEq : p.n = lwe.n := lweNormalize_n_eq lwe prec
  set rotShift : ℚ :=
    if rawParams.ntruType == .matrix then 0
    else
      let rotHi := (log2 (ofNat lwe.n) prec).hi
      if quantumCert then rotHi / 2 else rotHi
  set effTarget : ℚ := targetBits + rotShift
  have hrotLe : rotPenalty ≤ (rotShift : ℝ) := by
    dsimp only [rotPenalty, rotShift]
    unfold ntruRotPenaltyReal
    rw [hpnEq]
    have hnPosQ : (0 : ℚ) < (lwe.n : ℚ) := by exact_mod_cast hnPos
    have hlogC : (log2 (ofNat lwe.n) prec).Contains (Real.log (lwe.n : ℝ) / Real.log 2) := by
      have h := (point_contains (lwe.n : ℚ)).log2 (by simpa [point] using hnPosQ) prec
      simpa [ofNat, Rat.cast_natCast] using h
    cases rawParams.ntruType
    · have hbeq : (NTRUType.matrix == NTRUType.matrix) = true := by decide
      rw [ite_eq_left rfl, ite_eq_left hbeq, Rat.cast_zero]
    · have hne : NTRUType.circulant ≠ NTRUType.matrix := by decide
      have hbeq : ¬ ((NTRUType.circulant == NTRUType.matrix) = true) := by decide
      cases quantumCert
      · rw [ite_eq_right hne, ite_eq_right hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hlogC.2
      · rw [ite_eq_right hne, ite_eq_right hbeq]
        simp only [↓reduceIte, Rat.cast_div, Rat.cast_ofNat]; linarith [hlogC.2]
    · have hne : NTRUType.fixed ≠ NTRUType.matrix := by decide
      have hbeq : ¬ ((NTRUType.fixed == NTRUType.matrix) = true) := by decide
      cases quantumCert
      · rw [ite_eq_right hne, ite_eq_right hbeq]
        simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hlogC.2
      · rw [ite_eq_right hne, ite_eq_right hbeq]
        simp only [↓reduceIte, Rat.cast_div, Rat.cast_ofNat]; linarith [hlogC.2]
  obtain ⟨hsup, hmitm⟩ := Bool.and_eq_true_iff.mp hcert
  have hfull := Guess.certifySupportLowerBound_sound hsup
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hfull
  have heffCast : (effTarget : ℝ) = (targetBits : ℝ) + (rotShift : ℝ) := by
    dsimp only [effTarget]; push_cast; rfl
  rw [heffCast] at hfull
  cases quantumCert with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hmitm ⊢
    obtain ⟨hsqrt, hrep⟩ := Guess.certifyMITMAndRep0LowerBound_sound hmitm
    rw [heffCast] at hsqrt
    refine ⟨by linarith, by linarith, fun posCnt negCnt hxs => ?_⟩
    obtain ⟨hsum, hrepEps⟩ := hrep posCnt negCnt hxs
    refine ⟨hsum, fun eps h1 h2 => ?_⟩
    have h3 := hrepEps eps h1 h2
    rw [heffCast] at h3
    linarith
  | true =>
    simp only [↓reduceIte] at hmitm ⊢
    obtain ⟨hsqrt, hrep⟩ := Guess.certifyQuantumMITMAndRep0LowerBound_sound hmitm
    rw [heffCast] at hsqrt
    refine ⟨by linarith, by linarith, fun posCnt negCnt hxs => ?_⟩
    obtain ⟨hsum, hrepEps⟩ := hrep posCnt negCnt hxs
    refine ⟨hsum, fun eps h1 h2 => ?_⟩
    have h3 := hrepEps eps h1 h2
    rw [heffCast] at h3
    linarith

/-! ### 12. Top-Level Kernel-Certified Unbounded Homogeneous NTRU Babai Nearest-Plane (`η = 1`) Hybrid Soundness -/

/-- Exact real homogeneous NTRU GSA last Gram-Schmidt log-norm `ln ‖b*_{d-1}‖` (NO Kannan `τ`!). -/
def ntruGsaLastLogBStarReal (d nRem q beta : ℕ) (xi : ℝ) : ℝ :=
  gsaLogVolReal d nRem q xi none / (d : ℝ) - ((d - 1 : ℕ) : ℝ) * logDeltaReal beta

/-- Exact reverse-index identity connecting homogeneous GSA `gsaLogNormReal ... (d - 1 - j)` to
`ntruGsaLastLogBStarReal + 2 j ln δ(β)` for every `j < d`. -/
theorem gsaLogNormReal_rev_eq_ntruLast (d nRem q beta j : ℕ) (hj : j < d) (xi : ℝ) :
    gsaLogNormReal d nRem q beta xi none (d - 1 - j) =
      ntruGsaLastLogBStarReal d nRem q beta xi + 2 * (j : ℝ) * logDeltaReal beta := by
  unfold gsaLogNormReal ntruGsaLastLogBStarReal
  have hsub1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hsub2 : ((d - 1 - j : ℕ) : ℝ) = (d : ℝ) - 1 - (j : ℝ) := by
    have heq : d - 1 - j = d - (j + 1) := by omega
    rw [heq, Nat.cast_sub (by omega : j + 1 ≤ d), Nat.cast_add, Nat.cast_one]
    ring
  rw [hsub1, hsub2]
  ring

/-- Exact real homogeneous NTRU Babai Nearest-Plane (`η = 1`, NO Kannan `τ`) survival probability
`∏_{j < d} erf(‖b*_j‖ / (2√2 σ_e))` under GSA. -/
def ntruBabaiSuccessProbReal (d nRem q beta : ℕ) (xi sigmaE : ℝ) : ℝ :=
  ∏ j : Fin d,
    erfReal (Real.exp (gsaLogNormReal d nRem q beta xi none j.val) /
      (2 * Real.sqrt 2 * sigmaE))

/-- Exact real homogeneous NTRU Babai Nearest-Plane (`η = 1`) repetition penalty in bits:
`-log₂(ntruBabaiSuccessProbReal d nRem q beta xi sigmaE) = log₂(1 / p_NP) ≥ 0`. -/
def ntruBabaiLog2FailProbReal (d nRem q beta : ℕ) (xi sigmaE : ℝ) : ℝ :=
  -(Real.log (ntruBabaiSuccessProbReal d nRem q beta xi sigmaE) / Real.log 2)

/-- Exact multi-coordinate homogeneous NTRU GSA Babai tail log-sum:
`∑_{j=0}^{d-1} max(0, ln(√(2π) σ_e) - ln ‖b*_{d-1-j}‖)`. -/
def ntruGsaBabaiTailLogSumReal (d nRem q beta : ℕ) (xi sigmaE : ℝ) : ℝ :=
  let gap := Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
    ntruGsaLastLogBStarReal d nRem q beta xi
  let step := 2 * logDeltaReal beta
  ∑ j ∈ Finset.range d, max 0 (gap - (j : ℝ) * step)

/-- Exact real `log₂` cost of homogeneous NTRU Babai Nearest-Plane (`η = 1`, NO Kannan `τ`)
Primal Hybrid combining BKZ-`β` reduction cost `log2CostReal model β d`, secret guessing
`guessScale * ζ * hSplit`, Babai Nearest-Plane repetition/amplification penalty
`-ampScale * log₂(p_NP) = ampScale * ntruBabaiLog2FailProbReal`, and optional circulant
rotational speedup `rotScaleReal ampScale * log₂(ringDeg)`.
At `ζ = 0`, this ALSO covers pure homogeneous NTRU BDD with Babai Nearest-Plane (`η = 1`). -/
def ntruBabaiHybridLog2CostReal (model : RedCostModel)
    (beta d zeta n ringDeg q : ℕ)
    (xi sigmaE hSplit guessScale ampScale : ℝ) (useRingRot : Bool) : ℝ :=
  let rotBits : ℝ :=
    if !useRingRot || max 1 ringDeg ≤ 1 then 0
    else rotScaleReal ampScale * (Real.log ((max 1 ringDeg : ℕ) : ℝ) / Real.log 2)
  log2AddReal (log2CostReal model beta d)
    (max 0 (guessScale * (zeta : ℝ) * hSplit +
      ampScale * ntruBabaiLog2FailProbReal d (n - zeta) q beta xi sigmaE - rotBits))

private lemma erfReal_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < erfReal u := by
  unfold erfReal
  apply mul_pos (by positivity)
  have hcontE : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have hlo : ∫ _ in (0 : ℝ)..u, Real.exp (-(u ^ 2)) ≤ ∫ t in (0 : ℝ)..u, Real.exp (-(t ^ 2)) :=
    intervalIntegral.integral_mono_on hu.le
      (continuous_const.intervalIntegrable 0 u)
      (hcontE.intervalIntegrable 0 u)
      (fun t ht => Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2]))
  have hconst : ∫ _ in (0 : ℝ)..u, Real.exp (-(u ^ 2)) = u * Real.exp (-(u ^ 2)) := by
    simp
  have hpos : 0 < u * Real.exp (-(u ^ 2)) := mul_pos hu (Real.exp_pos _)
  linarith

theorem ntruBabaiSuccessProbReal_pos (d nRem q beta : ℕ) {xi sigmaE : ℝ}
    (hsig : 0 < sigmaE) :
    0 < ntruBabaiSuccessProbReal d nRem q beta xi sigmaE := by
  unfold ntruBabaiSuccessProbReal
  exact Finset.prod_pos fun _ _ => erfReal_pos_of_pos (by positivity)

theorem ntruBabaiSuccessProbReal_le_one (d nRem q beta : ℕ) {xi sigmaE : ℝ}
    (hsig : 0 < sigmaE) :
    ntruBabaiSuccessProbReal d nRem q beta xi sigmaE ≤ 1 := by
  unfold ntruBabaiSuccessProbReal
  have hle : ∀ (s : Finset (Fin d)),
      (∏ j ∈ s, erfReal (Real.exp (gsaLogNormReal d nRem q beta xi none j.val) /
        (2 * Real.sqrt 2 * sigmaE))) ≤ 1 := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have haNn : 0 ≤ erfReal (Real.exp (gsaLogNormReal d nRem q beta xi none a.val) /
          (2 * Real.sqrt 2 * sigmaE)) := (erfReal_pos_of_pos (by positivity)).le
      have haLe : erfReal (Real.exp (gsaLogNormReal d nRem q beta xi none a.val) /
          (2 * Real.sqrt 2 * sigmaE)) ≤ 1 := erfReal_le_one
      have hsNn : 0 ≤ ∏ j ∈ s, erfReal (Real.exp (gsaLogNormReal d nRem q beta xi none j.val) /
          (2 * Real.sqrt 2 * sigmaE)) :=
        Finset.prod_nonneg fun _ _ => (erfReal_pos_of_pos (by positivity)).le
      nlinarith
  exact hle Finset.univ

theorem ntruBabaiLog2FailProbReal_nonneg (d nRem q beta : ℕ) {xi sigmaE : ℝ}
    (hsig : 0 < sigmaE) :
    0 ≤ ntruBabaiLog2FailProbReal d nRem q beta xi sigmaE := by
  unfold ntruBabaiLog2FailProbReal
  have hpos := ntruBabaiSuccessProbReal_pos d nRem q beta (xi := xi) hsig
  have hle1 := ntruBabaiSuccessProbReal_le_one d nRem q beta (xi := xi) hsig
  have hlogLe : Real.log (ntruBabaiSuccessProbReal d nRem q beta xi sigmaE) ≤ 0 := by
    simpa [Real.log_one] using Real.log_le_log hpos hle1
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← neg_div]
  exact div_nonneg (by linarith) hln2.le

/-- Reverse-index representation of the homogeneous NTRU Babai survival product. -/
theorem ntruBabaiSuccessProbReal_eq_rev_prod (d nRem q beta : ℕ) (xi sigmaE : ℝ) :
    ntruBabaiSuccessProbReal d nRem q beta xi sigmaE =
      ∏ j ∈ Finset.range d,
        erfReal (Real.exp (ntruGsaLastLogBStarReal d nRem q beta xi +
          2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE)) := by
  unfold ntruBabaiSuccessProbReal
  rw [Fin.prod_univ_eq_prod_range (fun i =>
    erfReal (Real.exp (gsaLogNormReal d nRem q beta xi none i) / (2 * Real.sqrt 2 * sigmaE)))]
  refine Finset.prod_bij (fun i _ => d - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi ⊢; omega
  · intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_range] at hi₁ hi₂; omega
  · intro j hj
    rw [Finset.mem_range] at hj
    exact ⟨d - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    have hrev := gsaLogNormReal_rev_eq_ntruLast d nRem q beta (d - 1 - i) (by omega) xi
    have hidx : d - 1 - (d - 1 - i) = i := by omega
    rw [hidx] at hrev
    rw [hrev]

/-- **Multi-Coordinate Homogeneous NTRU Babai Nearest-Plane Product Upper Bound**:
For EVERY `d`, `nRem`, `q`, `beta`, `xi`, and `sigmaE > 0`,
`ntruBabaiSuccessProbReal d nRem q beta xi sigmaE ≤ exp(-ntruGsaBabaiTailLogSumReal d nRem q beta xi sigmaE)`. -/
theorem ntru_babai_tail_prod_erf_le_exp_neg_sum (d nRem q beta : ℕ) {xi sigmaE : ℝ}
    (hsig : 0 < sigmaE) :
    ntruBabaiSuccessProbReal d nRem q beta xi sigmaE ≤
      Real.exp (-(ntruGsaBabaiTailLogSumReal d nRem q beta xi sigmaE)) := by
  rw [ntruBabaiSuccessProbReal_eq_rev_prod]
  unfold ntruGsaBabaiTailLogSumReal
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  have htermNn : ∀ j : ℕ, 0 ≤ erfReal (Real.exp (ntruGsaLastLogBStarReal d nRem q beta xi +
      2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE)) := fun j =>
    (erfReal_pos_of_pos (by positivity)).le
  have htermLe : ∀ j : ℕ,
      erfReal (Real.exp (ntruGsaLastLogBStarReal d nRem q beta xi +
        2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE)) ≤
      Real.exp (-max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
        ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta))) := fun j => by
    set R : ℝ := Real.exp (ntruGsaLastLogBStarReal d nRem q beta xi +
      2 * (j : ℝ) * logDeltaReal beta)
    have hRPos : 0 < R := Real.exp_pos _
    have hlin := babai_last_coord_erf_le_linear hRPos hsig
    have hle1 : erfReal (R / (2 * Real.sqrt 2 * sigmaE)) ≤ 1 := erfReal_le_one
    have hnegMax :
        Real.exp (-max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
          ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta))) =
        min 1 (R / (Real.sqrt (2 * Real.pi) * sigmaE)) := by
      have hexpEq :
          Real.exp (-(Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
            ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta))) =
          R / (Real.sqrt (2 * Real.pi) * sigmaE) := by
        have hdenPos : 0 < Real.sqrt (2 * Real.pi) * sigmaE :=
          mul_pos (Real.sqrt_pos.mpr (by positivity)) hsig
        rw [show -(Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
              ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta)) =
            (ntruGsaLastLogBStarReal d nRem q beta xi + 2 * (j : ℝ) * logDeltaReal beta) -
              Real.log (Real.sqrt (2 * Real.pi) * sigmaE) by ring,
            Real.exp_sub, Real.exp_log hdenPos]
      by_cases h0 : 0 ≤ Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
          ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta)
      · rw [max_eq_right h0, hexpEq, min_eq_right]
        rw [← hexpEq]
        exact Real.exp_le_one_iff.mpr (by linarith)
      · push Not at h0
        rw [max_eq_left h0.le, neg_zero, Real.exp_zero, min_eq_left]
        rw [← hexpEq]
        exact Real.one_le_exp (by linarith)
    rw [hnegMax]
    exact le_min hle1 hlin
  have hprod : ∀ (s : Finset ℕ),
      (∏ j ∈ s, erfReal (Real.exp (ntruGsaLastLogBStarReal d nRem q beta xi +
        2 * (j : ℝ) * logDeltaReal beta) / (2 * Real.sqrt 2 * sigmaE))) ≤
      ∏ j ∈ s, Real.exp (-max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
        ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta))) := by
    intro s
    classical
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact mul_le_mul (htermLe a) ih
        (Finset.prod_nonneg fun j _ => htermNn j) (Real.exp_pos _).le
  exact hprod (Finset.range d)

/-- Logarithmic consequence: `ntruGsaBabaiTailLogSumReal / ln 2 ≤ ntruBabaiLog2FailProbReal`. -/
theorem ntruGsaBabaiTailLogSumReal_div_ln2_le_log2FailProb (d nRem q beta : ℕ)
    {xi sigmaE : ℝ} (hsig : 0 < sigmaE) :
    ntruGsaBabaiTailLogSumReal d nRem q beta xi sigmaE / Real.log 2 ≤
      ntruBabaiLog2FailProbReal d nRem q beta xi sigmaE := by
  unfold ntruBabaiLog2FailProbReal
  have hpos := ntruBabaiSuccessProbReal_pos d nRem q beta (xi := xi) hsig
  have hle := ntru_babai_tail_prod_erf_le_exp_neg_sum d nRem q beta (xi := xi) hsig
  have hlog : Real.log (ntruBabaiSuccessProbReal d nRem q beta xi sigmaE) ≤
      -(ntruGsaBabaiTailLogSumReal d nRem q beta xi sigmaE) := by
    have h1 := Real.log_le_log hpos hle
    rwa [Real.log_exp] at h1
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (by linarith) hln2.le

/-- Soundness of `PrimalHybrid.gsaBabaiTailLogSumBlockLower` against homogeneous NTRU's
`ntruGsaBabaiTailLogSumReal` across ALL `d ≥ dMin`. -/
theorem ntruGsaBabaiTailLogSumBlockLower_sound
    {dMin d nRem q beta : ℕ} {logSqrt2PiSigLo bStarHi logDHi : ℚ} {xi sigmaE : ℝ}
    (hdMin : dMin ≤ d)
    (hsigLo : (logSqrt2PiSigLo : ℝ) ≤ Real.log (Real.sqrt (2 * Real.pi) * sigmaE))
    (hbStarHi : ntruGsaLastLogBStarReal d nRem q beta xi ≤ (bStarHi : ℝ))
    (hlogDHi : logDeltaReal beta ≤ (logDHi : ℝ)) :
    (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) ≤
      ntruGsaBabaiTailLogSumReal d nRem q beta xi sigmaE := by
  unfold PrimalHybrid.gsaBabaiTailLogSumBlockLower ntruGsaBabaiTailLogSumReal
  dsimp only
  set gapLo : ℚ := logSqrt2PiSigLo - bStarHi
  set stepHi : ℚ := 2 * logDHi
  have hsumNn : 0 ≤ ∑ j ∈ Finset.range d,
      max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
        ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta)) :=
    Finset.sum_nonneg fun _ _ => le_max_left 0 _
  by_cases hbad : (decide (gapLo ≤ 0) || decide (stepHi ≤ 0) || (dMin == 0)) = true
  · rw [ite_eq_left hbad, Rat.cast_zero]; exact hsumNn
  rw [ite_eq_right hbad]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le] at hbad
  set kNat : ℕ := min dMin ((Interval.ratFloor (gapLo / stepHi)).toNat + 1)
  set tri : ℕ := kNat * (kNat - 1) / 2
  rw [Rat.cast_max, Rat.cast_zero]
  apply max_le hsumNn
  have hkLeD : kNat ≤ d := le_trans (min_le_left _ _) hdMin
  have hsub :
      ∑ j ∈ Finset.range kNat,
        max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
          ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta)) ≤
      ∑ j ∈ Finset.range d,
        max 0 (Real.log (Real.sqrt (2 * Real.pi) * sigmaE) -
          ntruGsaLastLogBStarReal d nRem q beta xi - (j : ℝ) * (2 * logDeltaReal beta)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkLeD) (fun _ _ _ => le_max_left 0 _)
  refine le_trans ?_ hsub
  have htriEq : ∑ j ∈ Finset.range kNat, (j : ℝ) = (tri : ℝ) := by
    have hnat : ∑ j ∈ Finset.range kNat, j = tri := Finset.sum_range_id kNat
    rw [← Nat.cast_sum, hnat]
  have hlinSum : ((((kNat : ℚ) * gapLo - (tri : ℚ) * stepHi : ℚ)) : ℝ) =
      ∑ j ∈ Finset.range kNat, ((gapLo : ℝ) - (j : ℝ) * (stepHi : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.sum_mul, htriEq]
    push_cast; rfl
  rw [hlinSum]
  refine Finset.sum_le_sum fun j _ => ?_
  have hgapLe : (gapLo : ℝ) ≤
      Real.log (Real.sqrt (2 * Real.pi) * sigmaE) - ntruGsaLastLogBStarReal d nRem q beta xi := by
    dsimp only [gapLo]; rw [Rat.cast_sub]; linarith
  have hstepLe : 2 * logDeltaReal beta ≤ (stepHi : ℝ) := by
    dsimp only [stepHi]; push_cast; linarith
  have hterm : (gapLo : ℝ) - (j : ℝ) * (stepHi : ℝ) ≤
      Real.log (Real.sqrt (2 * Real.pi) * sigmaE) - ntruGsaLastLogBStarReal d nRem q beta xi -
        (j : ℝ) * (2 * logDeltaReal beta) := by
    have hjNn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have := mul_le_mul_of_nonneg_left hstepLe hjNn
    linarith
  exact le_trans hterm (le_max_right 0 _)

/-- Exact closed-form upper-bound soundness of `ntruGsaLastLogBStarBlockUpper` across ALL
`nRem ∈ [nRemMin, nRemMax]` and ALL `d ∈ [dMin, dMax]` (`2 ≤ dMin ≤ d ≤ dMax`, `nRem ≤ d`). -/
theorem ntruGsaLastLogBStarBlockUpper_sound
    {nRemMin nRem nRemMax dMin d dMax q beta prec : ℕ}
    {logQ logXi : Interval} {logDLo : ℚ} {xi : ℝ}
    (hnLo : nRemMin ≤ nRem) (hnHi : nRem ≤ nRemMax)
    (hd2 : 2 ≤ dMin) (hdMin : dMin ≤ d) (hdMax : d ≤ dMax) (hdRem : nRem ≤ d)
    (hlogDPos : 0 < logDLo) (hlogDLe : (logDLo : ℝ) ≤ logDeltaReal beta)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogXi : logXi.Contains (Real.log xi)) :
    ntruGsaLastLogBStarReal d nRem q beta xi ≤
      (ntruGsaLastLogBStarBlockUpper nRemMin nRemMax dMin dMax logQ logXi logDLo prec : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdMinPos : (0 : ℝ) < (dMin : ℝ) := by exact_mod_cast (show 0 < dMin by omega)
  have hdMaxPos : (0 : ℝ) < (dMax : ℝ) := by exact_mod_cast (show 0 < dMax by omega)
  have hdMinLeD : (dMin : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdMin
  have hdLeDMax : (d : ℝ) ≤ (dMax : ℝ) := by exact_mod_cast hdMax
  have hlogDPosR : (0 : ℝ) < (logDLo : ℝ) := by exact_mod_cast hlogDPos
  have hrew : ntruGsaLastLogBStarReal d nRem q beta xi =
      Real.log (q : ℝ) + ((nRem : ℝ) * (Real.log xi - Real.log (q : ℝ))) / (d : ℝ) -
        ((d - 1 : ℕ) : ℝ) * logDeltaReal beta := by
    unfold ntruGsaLastLogBStarReal gsaLogVolReal
    rw [Nat.cast_sub hdRem]
    field_simp [hdPos.ne']
    ring
  rw [hrew]
  unfold ntruGsaLastLogBStarBlockUpper
  dsimp only
  set diffHi : ℚ := logXi.hi - logQ.lo
  set cHi : ℚ := if 0 ≤ diffHi then (nRemMax : ℚ) * diffHi else (nRemMin : ℚ) * diffHi
  have hdiffLe : Real.log xi - Real.log (q : ℝ) ≤ (diffHi : ℝ) := by
    dsimp only [diffHi]; push_cast; linarith [hlogXi.2, hlogQ.1]
  have hcLe : (nRem : ℝ) * (Real.log xi - Real.log (q : ℝ)) ≤ (cHi : ℝ) := by
    have h1 : (nRem : ℝ) * (Real.log xi - Real.log (q : ℝ)) ≤ (nRem : ℝ) * (diffHi : ℝ) :=
      mul_le_mul_of_nonneg_left hdiffLe (Nat.cast_nonneg nRem)
    refine le_trans h1 ?_
    dsimp only [cHi]
    by_cases hd0 : 0 ≤ diffHi
    · rw [ite_eq_left hd0]; push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnHi) (by exact_mod_cast hd0)
    · rw [ite_eq_right hd0]; push_cast
      have hdNeg : (diffHi : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hd0).le
      exact mul_le_mul_of_nonpos_right (by exact_mod_cast hnLo) hdNeg
  have hdivCLe : ((nRem : ℝ) * (Real.log xi - Real.log (q : ℝ))) / (d : ℝ) ≤ (cHi : ℝ) / (d : ℝ) :=
    div_le_div_of_nonneg_right hcLe hdPos.le
  have hdeltaTerm : ((d - 1 : ℕ) : ℝ) * (logDLo : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * logDeltaReal beta :=
    mul_le_mul_of_nonneg_left hlogDLe (Nat.cast_nonneg _)
  have hdm1Eq : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hdmMin1Eq : ((dMin - 1 : ℕ) : ℝ) = (dMin : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dMin), Nat.cast_one]
  have hdmMax1Eq : ((dMax - 1 : ℕ) : ℝ) = (dMax : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ dMax), Nat.cast_one]
  by_cases hc0 : 0 ≤ cHi
  · rw [ite_eq_left hc0]
    push_cast
    have hc0R : (0 : ℝ) ≤ (cHi : ℝ) := by exact_mod_cast hc0
    have hdivMin : (cHi : ℝ) / (d : ℝ) ≤ (cHi : ℝ) / (dMin : ℝ) :=
      div_le_div_of_nonneg_left hc0R hdMinPos hdMinLeD
    have hdmMono : ((dMin - 1 : ℕ) : ℝ) * (logDLo : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * (logDLo : ℝ) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (show dMin - 1 ≤ d - 1 by omega)) hlogDPosR.le
    linarith [hlogQ.2]
  · rw [ite_eq_right hc0]
    set negC : ℚ := -cHi
    have hnegCPosQ : 0 < negC := by dsimp only [negC]; linarith [not_le.mp hc0]
    have hnegCPosR : (0 : ℝ) < (negC : ℝ) := by exact_mod_cast hnegCPosQ
    have hcEqNeg : (cHi : ℝ) = -(negC : ℝ) := by dsimp only [negC]; push_cast; ring
    by_cases hconMin : negC ≤ (dMin : ℚ) * (dMin : ℚ) * logDLo
    · rw [ite_eq_left hconMin]
      push_cast
      have hconR : (negC : ℝ) ≤ (dMin : ℝ) * (dMin : ℝ) * (logDLo : ℝ) := by exact_mod_cast hconMin
      have hprodGe : (negC : ℝ) ≤ (d : ℝ) * (dMin : ℝ) * (logDLo : ℝ) :=
        le_trans hconR (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hdMinLeD hdMinPos.le) hlogDPosR.le)
      have hmonoF : (negC : ℝ) / (dMin : ℝ) + (dMin : ℝ) * (logDLo : ℝ) ≤
          (negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ) := by
        have hdiffF : ((negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ)) -
            ((negC : ℝ) / (dMin : ℝ) + (dMin : ℝ) * (logDLo : ℝ)) =
            (((d : ℝ) - (dMin : ℝ)) * ((d : ℝ) * (dMin : ℝ) * (logDLo : ℝ) - (negC : ℝ))) /
              ((d : ℝ) * (dMin : ℝ)) := by
          field_simp [hdPos.ne', hdMinPos.ne']; ring
        have hnn : 0 ≤ (((d : ℝ) - (dMin : ℝ)) * ((d : ℝ) * (dMin : ℝ) * (logDLo : ℝ) - (negC : ℝ))) /
            ((d : ℝ) * (dMin : ℝ)) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hdPos hdMinPos).le
        linarith
      rw [hcEqNeg, neg_div] at hdivCLe
      rw [hdm1Eq] at hdeltaTerm ⊢
      rw [hdmMin1Eq]
      linarith [hlogQ.2]
    · rw [ite_eq_right hconMin]
      by_cases hconMax : (dMax : ℚ) * (dMax : ℚ) * logDLo ≤ negC
      · rw [ite_eq_left hconMax]
        push_cast
        have hconR : (dMax : ℝ) * (dMax : ℝ) * (logDLo : ℝ) ≤ (negC : ℝ) := by exact_mod_cast hconMax
        have hprodLe : (d : ℝ) * (dMax : ℝ) * (logDLo : ℝ) ≤ (negC : ℝ) :=
          le_trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hdLeDMax hdMaxPos.le) hlogDPosR.le) hconR
        have hmonoF : (negC : ℝ) / (dMax : ℝ) + (dMax : ℝ) * (logDLo : ℝ) ≤
            (negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ) := by
          have hdiffF : ((negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ)) -
              ((negC : ℝ) / (dMax : ℝ) + (dMax : ℝ) * (logDLo : ℝ)) =
              (((dMax : ℝ) - (d : ℝ)) * ((negC : ℝ) - (d : ℝ) * (dMax : ℝ) * (logDLo : ℝ))) /
                ((d : ℝ) * (dMax : ℝ)) := by
            field_simp [hdPos.ne', hdMaxPos.ne']; ring
          have hnn : 0 ≤ (((dMax : ℝ) - (d : ℝ)) * ((negC : ℝ) - (d : ℝ) * (dMax : ℝ) * (logDLo : ℝ))) /
              ((d : ℝ) * (dMax : ℝ)) :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hdPos hdMaxPos).le
          linarith
        rw [hcEqNeg, neg_div] at hdivCLe
        rw [hdm1Eq] at hdeltaTerm ⊢
        rw [hdmMax1Eq]
        linarith [hlogQ.2]
      · rw [ite_eq_right hconMax]
        push_cast
        have hsqrtC := sqrtRat_contains (negC * logDLo) (mul_pos hnegCPosQ hlogDPos).le prec
        have hsqrtEq : Real.sqrt (((negC * logDLo : ℚ) : ℝ)) =
            Real.sqrt (((negC : ℝ) / (d : ℝ)) * ((d : ℝ) * (logDLo : ℝ))) := by
          congr 1; push_cast; field_simp [hdPos.ne']
        have hamgm : 2 * Real.sqrt (((negC : ℝ) / (d : ℝ)) * ((d : ℝ) * (logDLo : ℝ))) ≤
            (negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ) := by
          set u : ℝ := (negC : ℝ) / (d : ℝ)
          set v : ℝ := (d : ℝ) * (logDLo : ℝ)
          have hu : 0 ≤ u := div_nonneg hnegCPosR.le hdPos.le
          have hv : 0 ≤ v := mul_nonneg hdPos.le hlogDPosR.le
          have hsq : 0 ≤ (Real.sqrt u - Real.sqrt v) ^ 2 := sq_nonneg _
          have hexp : (Real.sqrt u - Real.sqrt v) ^ 2 = u + v - 2 * Real.sqrt (u * v) := by
            rw [sub_sq, Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_mul hu]
            ring
          linarith
        have hsqrtLo : 2 * (((Interval.sqrtRat (negC * logDLo) prec).lo : ℚ) : ℝ) ≤
            (negC : ℝ) / (d : ℝ) + (d : ℝ) * (logDLo : ℝ) := by
          have h1 := hsqrtC.1
          rw [hsqrtEq] at h1
          linarith
        rw [hcEqNeg, neg_div] at hdivCLe
        rw [hdm1Eq] at hdeltaTerm ⊢
        linarith [hlogQ.2]

/-- **Kernel-Certified Unbounded Homogeneous NTRU Babai Nearest-Plane (`η = 1`) Hybrid Soundness
(`∀ ζ ≤ P.n`, including Pure Guessing `ζ = P.n` AND `0 ≤ ζ < P.n`, `∀ β ≥ 2`,
`∀ d ∈ [max (P.n - ζ) β, 2 P.n - ζ]`, ALL 31 `RedCostModel`s, ZERO `bddSucceeds` assumption!)**:
Whenever `precomputeGuard rawParams prec = true` and `certifyBabaiHybridUnbounded ... = true`,
certifies BOTH:
1. Pure guessing / MITM / Grover at `ζ = P.n` (`(targetBits : ℝ) ≤ ntruHybridPureGuessLog2CostReal ...`), AND
2. For EVERY `ζ < P.n`, `β ≥ 2`, and `d ∈ [max (P.n - ζ) β, 2 P.n - ζ]`,
   `(targetBits : ℝ) ≤ ntruBabaiHybridLog2CostReal model β d ζ P.n rotDim P.q P.xi P.sigmaE hSplitReal guessScale ampScale useRingRot`!
At `ζ = 0`, this also certifies pure homogeneous NTRU BDD with Babai Nearest-Plane (`η = 1`). -/
theorem certifyBabaiHybridUnbounded_sound
    {rawParams : NTRUParams} {model : RedCostModel}
    {targetBits hSplitBits guessScale : ℚ} {hSplitReal : ℝ}
    (hSplitLe : (hSplitBits : ℝ) ≤ hSplitReal)
    {useRingRot : Bool} {zStep blockStep prec : ℕ}
    {ampScale : ℚ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyBabaiHybridUnbounded rawParams model targetBits hSplitBits
      guessScale useRingRot zStep blockStep prec ampScale = true) :
    let P := NTRURealParams.ofNTRUParams rawParams prec hpre
    let rotDim := if rawParams.ntruType == .matrix then 1 else P.n
    (targetBits : ℝ) ≤ ntruHybridPureGuessLog2CostReal P.n rotDim
      hSplitReal (guessScale : ℝ) useRingRot (rotScaleReal (ampScale : ℝ)) ∧
    ∀ zeta beta d : ℕ,
      zeta < P.n → 2 ≤ beta →
      max (P.n - zeta) beta ≤ d → d ≤ 2 * P.n - zeta →
      (targetBits : ℝ) ≤ ntruBabaiHybridLog2CostReal model beta d zeta P.n rotDim P.q
        P.xi P.sigmaE hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
  intro P rotDim
  have ⟨hsPre, _, _⟩ := precompute_sound rawParams prec hpre
  set p := rawParams.normalize prec
  set pre := precompute rawParams prec
  have hpType : p.ntruType = rawParams.ntruType := by
    dsimp only [p]; unfold NTRUParams.normalize; dsimp only; split_ifs <;> rfl
  have hpN : p.n = P.n := rfl
  have hrotDimEq : (if p.ntruType == .matrix then 1 else p.n) = rotDim := by
    rw [hpType, hpN]
  unfold certifyBabaiHybridUnbounded at hcert
  by_cases hbad1 : (decide (hSplitBits ≤ 0) || decide (guessScale ≤ 0) || decide (ampScale < 0)) = true
  · rw [ite_eq_left hbad1] at hcert; simp at hcert
  rw [ite_eq_right hbad1] at hcert
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad1
  have hhPos : (0 : ℚ) < hSplitBits := hbad1.1.1
  have hgPos : (0 : ℚ) < guessScale := hbad1.1.2
  have haNn : (0 : ℚ) ≤ ampScale := hbad1.2
  have haNnR : (0 : ℝ) ≤ (ampScale : ℝ) := by exact_mod_cast haNn
  by_cases htb0 : targetBits ≤ 0
  · have htbR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast htb0
    refine ⟨?_, fun zeta beta d _ _ _ _ => ?_⟩
    · unfold ntruHybridPureGuessLog2CostReal primalHybridPureGuessLog2CostReal
      exact le_trans htbR (le_max_left 0 _)
    · unfold ntruBabaiHybridLog2CostReal
      exact le_trans htbR (le_trans (log2CostReal_nonneg_all model beta d) (le_log2AddReal_left _ _))
  rw [ite_eq_right htb0] at hcert
  dsimp only at hcert
  by_cases hnLt2 : p.n < 2
  · rw [ite_eq_left hnLt2] at hcert; simp at hcert
  rw [ite_eq_right hnLt2] at hcert
  set rotRawHi : ℚ :=
    if (useRingRot && decide (1 < rotDim)) = true then
      max 0 (Interval.log2 (Interval.ofNat rotDim) prec).hi
    else 0
  set rotScaleQ : ℚ := PrimalHybrid.rotScaleOf ampScale
  set rotBitsHi : ℚ := rotScaleQ * rotRawHi
  set pureGuessLo : ℚ := max 0 (guessScale * (P.n : ℚ) * hSplitBits - rotBitsHi)
  rw [hrotDimEq] at hcert
  change (if (!decide (targetBits ≤ pureGuessLo)) = true then false else _) = true at hcert
  by_cases hpureF : (!decide (targetBits ≤ pureGuessLo)) = true
  · rw [ite_eq_left hpureF] at hcert; simp at hcert
  rw [ite_eq_right hpureF] at hcert
  have hpureQ : targetBits ≤ pureGuessLo := by
    simpa only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] using hpureF
  set rotScaleR : ℝ := rotScaleReal (ampScale : ℝ)
  have hrotScaleCast : (rotScaleQ : ℝ) = rotScaleR := rotScaleOf_cast ampScale
  have hrotScaleNn : (0 : ℝ) ≤ rotScaleR := rotScaleReal_nonneg (ampScale : ℝ)
  have hrotRawBound :
      (if useRingRot = true ∧ 1 < rotDim then
         Real.log (rotDim : ℝ) / Real.log 2
       else 0) ≤ (rotRawHi : ℝ) := by
    dsimp only [rotRawHi]
    by_cases hcond : useRingRot = true ∧ 1 < rotDim
    · have hcondB : (useRingRot && decide (1 < rotDim)) = true := by
        simp [hcond.1, hcond.2]
      rw [ite_eq_left hcond, ite_eq_left hcondB]
      have hpos : (0 : ℚ) < (Interval.ofNat rotDim).lo := by
        simpa [Interval.ofNat, Interval.point] using
          (Nat.cast_pos (α := ℚ).mpr (show 0 < rotDim by omega))
      have hc := (Interval.ofNat_contains rotDim).log2 hpos prec
      simp only [Rat.cast_max, Rat.cast_zero]
      exact le_trans hc.2 (le_max_right _ _)
    · have hcondB : ¬ (useRingRot && decide (1 < rotDim)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcond
      rw [ite_eq_right hcond, ite_eq_right hcondB]
      simp
  have hrotPure :
      (if useRingRot = true ∧ 1 < rotDim then
         rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2)
       else 0) ≤ (rotBitsHi : ℝ) := by
    dsimp only [rotBitsHi]
    rw [Rat.cast_mul, hrotScaleCast]
    have hmul := mul_le_mul_of_nonneg_left hrotRawBound hrotScaleNn
    by_cases hcond : useRingRot = true ∧ 1 < rotDim
    · simpa [hcond] using hmul
    · simpa [hcond] using hmul
  have hrotHybEq :
      (if (!useRingRot || decide (max 1 rotDim ≤ 1)) = true then (0 : ℝ)
       else rotScaleR * (Real.log ((max 1 rotDim : ℕ) : ℝ) / Real.log 2)) =
      (if useRingRot = true ∧ 1 < rotDim then
         rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2)
       else 0) := by
    by_cases hcond : useRingRot = true ∧ 1 < rotDim
    · have hnotB : ¬ (!useRingRot || decide (max 1 rotDim ≤ 1)) = true := by
        simp [hcond.1, show ¬ max 1 rotDim ≤ 1 by omega]
      rw [ite_eq_right hnotB, ite_eq_left hcond, Nat.max_eq_right (by omega : 1 ≤ rotDim)]
    · have hB : (!useRingRot || decide (max 1 rotDim ≤ 1)) = true := by
        cases hu : useRingRot
        · simp
        · have : rotDim ≤ 1 := by
            by_contra hgt; exact hcond ⟨hu, not_le.mp hgt⟩
          simp [show max 1 rotDim ≤ 1 by omega]
      rw [ite_eq_left hB, ite_eq_right hcond]
  have hpureSound : (targetBits : ℝ) ≤ ntruHybridPureGuessLog2CostReal P.n rotDim
      hSplitReal (guessScale : ℝ) useRingRot rotScaleR := by
    unfold ntruHybridPureGuessLog2CostReal primalHybridPureGuessLog2CostReal
    refine le_trans (show (targetBits : ℝ) ≤ (pureGuessLo : ℝ) by exact_mod_cast hpureQ) ?_
    dsimp only [pureGuessLo]
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast]
    apply max_le_max_left 0
    have hgR : 0 ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
    have hm : (guessScale : ℝ) * (P.n : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (P.n : ℝ) * hSplitReal :=
      mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgR (Nat.cast_nonneg P.n))
    have hrotPure' : (if useRingRot = true ∧ 1 < rotDim then
        rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2) else 0) ≤
        (rotScaleQ : ℝ) * (rotRawHi : ℝ) := by
      simpa [rotBitsHi, Rat.cast_mul] using hrotPure
    linarith
  refine ⟨hpureSound, fun zeta beta d hzeta hb2 hdLo hdHi => ?_⟩
  set logSqrt2PiSigLo : ℚ :=
    (Interval.add
      (Interval.scaleNonneg (1 / 2) (Interval.add Interval.ln2 (Interval.log Interval.pi prec)))
      pre.logSigmaE).lo
  have hlogSqrt2PiSigLe : (logSqrt2PiSigLo : ℝ) ≤ Real.log (Real.sqrt (2 * Real.pi) * P.sigmaE) := by
    have hpiC := Interval.pi_contains.log (by norm_num [Interval.pi]) prec
    have h2piLog : ((Interval.scaleNonneg (1 / 2)
        (Interval.add Interval.ln2 (Interval.log Interval.pi prec)))).Contains
        (Real.log (Real.sqrt (2 * Real.pi))) := by
      have hc := (Interval.ln2_contains.add hpiC).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
      have heq : ((1 / 2 : ℚ) : ℝ) * (Real.log 2 + Real.log Real.pi) = Real.log (Real.sqrt (2 * Real.pi)) := by
        rw [Real.log_sqrt (by positivity), ← Real.log_mul (by norm_num) Real.pi_pos.ne']
        push_cast; ring
      rwa [heq] at hc
    have htot := h2piLog.add hsPre.hlogSigmaE
    rw [Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' P.hSigmaE.ne']
    exact htot.1
  have hguessRawBound : ∀ {zLo : ℕ}, zLo ≤ zeta →
      ((guessScale * (zLo : ℚ) * hSplitBits : ℚ) : ℝ) ≤
        (guessScale : ℝ) * (zeta : ℝ) * hSplitReal := by
    intro zLo hzLo
    simp only [Rat.cast_mul, Rat.cast_natCast]
    have hzR : (zLo : ℝ) ≤ (zeta : ℝ) := by exact_mod_cast hzLo
    have hgR : 0 ≤ (guessScale : ℝ) := by exact_mod_cast hgPos.le
    have hhR : 0 ≤ (hSplitBits : ℝ) := by exact_mod_cast hhPos.le
    have hm1 : (guessScale : ℝ) * (zLo : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (zeta : ℝ) * (hSplitBits : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzR hgR) hhR
    have hm2 : (guessScale : ℝ) * (zeta : ℝ) * (hSplitBits : ℝ) ≤
        (guessScale : ℝ) * (zeta : ℝ) * hSplitReal :=
      mul_le_mul_of_nonneg_left hSplitLe (mul_nonneg hgR (Nat.cast_nonneg zeta))
    linarith
  have hfailNn : 0 ≤ (ampScale : ℝ) * ntruBabaiLog2FailProbReal d (P.n - zeta) P.q beta P.xi P.sigmaE :=
    mul_nonneg haNnR (ntruBabaiLog2FailProbReal_nonneg d (P.n - zeta) P.q beta P.hSigmaE)
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2HiLe : Real.log 2 ≤ (Interval.ln2.hi : ℝ) := Interval.ln2_contains.2
  have hampBound : ∀ {dMin : ℕ} {bStarHi logDHi : ℚ},
      dMin ≤ d →
      ntruGsaLastLogBStarReal d (P.n - zeta) P.q beta P.xi ≤ (bStarHi : ℝ) →
      logDeltaReal beta ≤ (logDHi : ℝ) →
      ((ampScale * (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi / Interval.ln2.hi) : ℚ) : ℝ) ≤
        (ampScale : ℝ) * ntruBabaiLog2FailProbReal d (P.n - zeta) P.q beta P.xi P.sigmaE := by
    intro dMin bStarHi logDHi hdMin hbStarHi hlogDHi
    push_cast
    apply mul_le_mul_of_nonneg_left _ haNnR
    have hnumNn : (0 : ℝ) ≤ (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) := by
      unfold PrimalHybrid.gsaBabaiTailLogSumBlockLower; dsimp only
      split_ifs
      · norm_num
      · exact_mod_cast le_max_left (0 : ℚ) _
    have hnumLe := ntruGsaBabaiTailLogSumBlockLower_sound hdMin hlogSqrt2PiSigLe hbStarHi hlogDHi
    have hdiv1 : (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) / (Interval.ln2.hi : ℝ) ≤
        (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_left hnumNn hln2Pos hln2HiLe
    have hdiv2 : (PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDHi : ℝ) / Real.log 2 ≤
        ntruGsaBabaiTailLogSumReal d (P.n - zeta) P.q beta P.xi P.sigmaE / Real.log 2 :=
      div_le_div_of_nonneg_right hnumLe hln2Pos.le
    have hdiv3 := ntruGsaBabaiTailLogSumReal_div_ln2_le_log2FailProb d (P.n - zeta) P.q beta (xi := P.xi) P.hSigmaE
    linarith
  have honlineBound : ∀ {zLo : ℕ} {ampLo : ℚ},
      zLo ≤ zeta →
      (ampLo : ℝ) ≤ (ampScale : ℝ) * ntruBabaiLog2FailProbReal d (P.n - zeta) P.q beta P.xi P.sigmaE →
      ((max 0 (guessScale * (zLo : ℚ) * hSplitBits + ampLo - rotBitsHi) : ℚ) : ℝ) ≤
        max 0 ((guessScale : ℝ) * (zeta : ℝ) * hSplitReal +
          (ampScale : ℝ) * ntruBabaiLog2FailProbReal d (P.n - zeta) P.q beta P.xi P.sigmaE -
          (if useRingRot = true ∧ 1 < rotDim then
             rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2)
           else 0)) := by
    intro zLo ampLo hzLo hampLe
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_add]
    apply max_le_max_left 0
    have hgr := hguessRawBound hzLo
    linarith [hrotPure]
  set zCutNat : ℕ := (Interval.ratCeil (max 0 ((targetBits + rotBitsHi) / (guessScale * hSplitBits)))).toNat
  set zLim : ℕ := min (P.n - 1) zCutNat
  set cutoffOk : Bool :=
    zLim == P.n - 1 ||
    decide (targetBits ≤ max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi))
  set bStep := max 1 blockStep
  set bCut := PrimalHybrid.bddEffectiveCutoffAllModels model targetBits bStep prec
  set smallBuckets : List (ℕ × Interval) :=
    ([2, 5, 10, 15, 20, 25, 28] : List ℕ).map fun bRep => (bRep, logDeltaInterval bRep prec)
  set logD40 := logDeltaInterval 40 prec
  set numB := if bCut ≤ 41 then 0 else (bCut - 41 + bStep - 1) / bStep
  set bMeta := PrimalHybrid.bddBuildBMetaAllModels bCut bStep prec 41 numB
  change (if (!cutoffOk) = true then false
    else checkNTRUBabaiLoopZ P.n zLim (max 1 zStep) model targetBits hSplitBits
      guessScale ampScale rotBitsHi logSqrt2PiSigLo pre.logQ pre.logXi
      smallBuckets logD40 bCut bMeta prec 0
      ((zLim + 1 + max 1 zStep - 1) / max 1 zStep)) = true at hcert
  by_cases hcutF : (!cutoffOk) = true
  · rw [ite_eq_left hcutF] at hcert; simp at hcert
  rw [ite_eq_right hcutF] at hcert
  have hcutOk : cutoffOk = true := by
    cases h : cutoffOk
    · exfalso; apply hcutF; simp [h]
    · rfl
  -- Large `beta ≥ bCut`
  by_cases hgeB : bCut ≤ beta
  · have hbkz := bddEffectiveCutoffAllModels_sound model beta d hgeB (le_trans (le_max_right _ _) hdLo)
    unfold ntruBabaiHybridLog2CostReal
    exact le_trans hbkz (le_log2AddReal_left _ _)
  have hltB : beta < bCut := Nat.lt_of_not_ge hgeB
  -- Large `zeta > zLim`
  by_cases hzGtLim : zLim < zeta
  · simp only [cutoffOk, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcutOk
    rcases hcutOk with hlimEq | htbCut
    · rw [hlimEq] at hzGtLim; omega
    · have h1 : (targetBits : ℝ) ≤
          ((max 0 (guessScale * ((zLim + 1 : ℕ) : ℚ) * hSplitBits - rotBitsHi) : ℚ) : ℝ) := by
        exact_mod_cast htbCut
      have h2 := honlineBound (zLo := zLim + 1) (ampLo := 0) (by omega) (by simpa using hfailNn)
      simp only [add_zero] at h2
      unfold ntruBabaiHybridLog2CostReal
      dsimp only; rw [hrotHybEq]
      exact le_trans (le_trans h1 h2) (le_log2AddReal_right _ _)
  have hzLeLim : zeta ≤ zLim := not_lt.mp hzGtLim
  have hcombBound : ∀ {bkzQ onlineQ : ℚ},
      (bkzQ : ℝ) ≤ log2CostReal model beta d →
      (onlineQ : ℝ) ≤ max 0 ((guessScale : ℝ) * (zeta : ℝ) * hSplitReal +
        (ampScale : ℝ) * ntruBabaiLog2FailProbReal d (P.n - zeta) P.q beta P.xi P.sigmaE -
        (if useRingRot = true ∧ 1 < rotDim then
           rotScaleR * (Real.log (rotDim : ℝ) / Real.log 2)
         else 0)) →
      (decide (targetBits ≤ onlineQ) ||
        decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzQ) (Interval.point onlineQ) prec).lo)) = true →
      (targetBits : ℝ) ≤ ntruBabaiHybridLog2CostReal model beta d zeta P.n rotDim P.q
        P.xi P.sigmaE hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro bkzQ onlineQ hbkzLe honLe hdisj
    unfold ntruBabaiHybridLog2CostReal
    dsimp only; rw [hrotHybEq]
    rcases Bool.or_eq_true_iff.mp hdisj with hon | hadd
    · exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true hon)) honLe) (le_log2AddReal_right _ _)
    · have hc := log2Add_contains (Interval.point_contains bkzQ) (Interval.point_contains onlineQ) prec
      exact le_trans (by exact_mod_cast (of_decide_eq_true hadd))
        (le_trans hc.1 (log2AddReal_mono hbkzLe honLe))
  -- Soundness of 1D `β`-bisection
  have hbBisect : ∀ {zLo zHi : ℕ}, zLo ≤ zeta → zeta ≤ zHi → zHi < P.n →
      ∀ (fuel bLo bHi : ℕ) (logD : Interval),
        41 ≤ bLo → bLo ≤ beta → beta ≤ bHi →
        logD.Contains (logDeltaReal beta) →
        checkNTRUBabaiBBisect model targetBits
          (guessScale * (zLo : ℚ) * hSplitBits) rotBitsHi ampScale logSqrt2PiSigLo
          (P.n - zHi) (P.n - zLo) (2 * P.n - zLo) pre.logQ pre.logXi prec fuel bLo bHi logD = true →
        (targetBits : ℝ) ≤ ntruBabaiHybridLog2CostReal model beta d zeta P.n rotDim P.q
          P.xi P.sigmaE hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro zLo zHi hzLo hzHi hzLtN fuel
    induction fuel with
    | zero =>
      intro bLo bHi logD hb41 hbLo hbHi hlogDC hok
      unfold checkNTRUBabaiBBisect at hok
      dsimp only at hok
      set dMin := max (P.n - zHi) bLo
      have hdMinLe : dMin ≤ d := by omega
      have hdLeMax : d ≤ 2 * P.n - zLo := by omega
      rw [ite_eq_right (by omega : ¬ 2 * P.n - zLo < dMin)] at hok
      by_cases hld0 : logD.lo ≤ 0
      · rw [ite_eq_left hld0] at hok; simp at hok
      rw [ite_eq_right hld0] at hok
      have hbStar := ntruGsaLastLogBStarBlockUpper_sound (nRemMin := P.n - zHi) (nRem := P.n - zeta)
        (nRemMax := P.n - zLo) (dMin := dMin) (d := d) (dMax := 2 * P.n - zLo) (prec := prec)
        (by omega) (by omega) (by omega) hdMinLe hdLeMax (by omega)
        (not_le.mp hld0) hlogDC.1 hsPre.hlogQ hsPre.hlogXi
      have honLe := honlineBound hzLo (hampBound hdMinLe hbStar hlogDC.2)
      set bStarHi := ntruGsaLastLogBStarBlockUpper (P.n - zHi) (P.n - zLo) dMin (2 * P.n - zLo) pre.logQ pre.logXi logD.lo prec
      set tailSumLo := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logD.hi
      set onlineLo := max 0 (guessScale * (zLo : ℚ) * hSplitBits + ampScale * (tailSumLo / Interval.ln2.hi) - rotBitsHi)
      by_cases htbOn : targetBits ≤ onlineLo
      · unfold ntruBabaiHybridLog2CostReal
        dsimp only; rw [hrotHybEq]
        exact le_trans (le_trans (by exact_mod_cast htbOn) honLe) (le_log2AddReal_right _ _)
      rw [ite_eq_right htbOn] at hok
      set bkzLo := model.unboundedCostBlockLower bLo bHi dMin prec
      have hbkzLe := unboundedCostBlockLower_sound (prec := prec) model (by omega : 40 ≤ bLo) hbLo hbHi hdMinLe
      by_cases htbBkz : targetBits ≤ bkzLo
      · unfold ntruBabaiHybridLog2CostReal
        exact le_trans (le_trans (by exact_mod_cast htbBkz) hbkzLe) (le_log2AddReal_left _ _)
      rw [ite_eq_right htbBkz] at hok
      by_cases hpass : (decide (targetBits ≤ max bkzLo onlineLo + 1) &&
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point onlineLo) prec).lo)) = true
      · exact hcombBound hbkzLe honLe (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mp hpass).2))
      · rw [ite_eq_right hpass] at hok; simp at hok
    | succ f ih =>
      intro bLo bHi logD hb41 hbLo hbHi hlogDC hok
      unfold checkNTRUBabaiBBisect at hok
      dsimp only at hok
      set dMin := max (P.n - zHi) bLo
      have hdMinLe : dMin ≤ d := by omega
      have hdLeMax : d ≤ 2 * P.n - zLo := by omega
      rw [ite_eq_right (by omega : ¬ 2 * P.n - zLo < dMin)] at hok
      by_cases hld0 : logD.lo ≤ 0
      · rw [ite_eq_left hld0] at hok; simp at hok
      rw [ite_eq_right hld0] at hok
      have hbStar := ntruGsaLastLogBStarBlockUpper_sound (nRemMin := P.n - zHi) (nRem := P.n - zeta)
        (nRemMax := P.n - zLo) (dMin := dMin) (d := d) (dMax := 2 * P.n - zLo) (prec := prec)
        (by omega) (by omega) (by omega) hdMinLe hdLeMax (by omega)
        (not_le.mp hld0) hlogDC.1 hsPre.hlogQ hsPre.hlogXi
      have honLe := honlineBound hzLo (hampBound hdMinLe hbStar hlogDC.2)
      set bStarHi := ntruGsaLastLogBStarBlockUpper (P.n - zHi) (P.n - zLo) dMin (2 * P.n - zLo) pre.logQ pre.logXi logD.lo prec
      set tailSumLo := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logD.hi
      set onlineLo := max 0 (guessScale * (zLo : ℚ) * hSplitBits + ampScale * (tailSumLo / Interval.ln2.hi) - rotBitsHi)
      by_cases htbOn : targetBits ≤ onlineLo
      · unfold ntruBabaiHybridLog2CostReal
        dsimp only; rw [hrotHybEq]
        exact le_trans (le_trans (by exact_mod_cast htbOn) honLe) (le_log2AddReal_right _ _)
      rw [ite_eq_right htbOn] at hok
      set bkzLo := model.unboundedCostBlockLower bLo bHi dMin prec
      have hbkzLe := unboundedCostBlockLower_sound (prec := prec) model (by omega : 40 ≤ bLo) hbLo hbHi hdMinLe
      by_cases htbBkz : targetBits ≤ bkzLo
      · unfold ntruBabaiHybridLog2CostReal
        exact le_trans (le_trans (by exact_mod_cast htbBkz) hbkzLe) (le_log2AddReal_left _ _)
      rw [ite_eq_right htbBkz] at hok
      by_cases hpass : (decide (targetBits ≤ max bkzLo onlineLo + 1) &&
          decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkzLo) (Interval.point onlineLo) prec).lo)) = true
      · exact hcombBound hbkzLe honLe (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mp hpass).2))
      rw [ite_eq_right hpass] at hok
      by_cases hsplitB : bLo < bHi
      · rw [ite_eq_left hsplitB] at hok
        obtain ⟨hL, hR⟩ := Bool.and_eq_true_iff.mp hok
        set bMid := (bLo + bHi) / 2
        by_cases hleMid : beta ≤ bMid
        · exact ih bLo bMid (logDeltaBlockInterval bLo bMid prec) hb41 hbLo hleMid
            (logDeltaBlockInterval_contains (Or.inr hb41) hbLo hleMid hprec) hL
        · exact ih (bMid + 1) bHi (logDeltaBlockInterval (bMid + 1) bHi prec) (by omega) (by omega) hbHi
            (logDeltaBlockInterval_contains (Or.inr (by omega)) (by omega) hbHi hprec) hR
      · rw [ite_eq_right hsplitB] at hok; simp at hok
  -- Soundness of a single `[zLo, zHi]` block
  have hzBlock : ∀ {zLo zHi : ℕ}, zLo ≤ zeta → zeta ≤ zHi →
      checkNTRUBabaiZBlock P.n model targetBits hSplitBits guessScale ampScale
        rotBitsHi logSqrt2PiSigLo pre.logQ pre.logXi smallBuckets logD40 bCut bMeta prec zLo zHi = true →
      (targetBits : ℝ) ≤ ntruBabaiHybridLog2CostReal model beta d zeta P.n rotDim P.q
        P.xi P.sigmaE hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro zLo zHi hzLo hzHi hbk
    unfold checkNTRUBabaiZBlock at hbk
    by_cases hzGeN : zHi ≥ P.n
    · rw [ite_eq_left hzGeN] at hbk; simp at hbk
    rw [ite_eq_right hzGeN] at hbk
    dsimp only at hbk
    set guessRawLo : ℚ := guessScale * (zLo : ℚ) * hSplitBits
    set guessLo : ℚ := max 0 (guessRawLo - rotBitsHi)
    by_cases htbG : targetBits ≤ guessLo
    · have h2 := honlineBound (zLo := zLo) (ampLo := 0) hzLo (by simpa using hfailNn)
      simp only [add_zero] at h2
      unfold ntruBabaiHybridLog2CostReal
      dsimp only; rw [hrotHybEq]
      exact le_trans (le_trans (by exact_mod_cast htbG) h2) (le_log2AddReal_right _ _)
    rw [ite_eq_right htbG] at hbk
    have hdLeMax : d ≤ 2 * P.n - zLo := by omega
    have hsmAll : (smallBuckets.all fun (bBucketLo, logDI) =>
        let dMin := max (P.n - zHi) bBucketLo
        if 2 * P.n - zLo < dMin then true
        else if logDI.lo ≤ 0 then false
        else
          let bStarHi := ntruGsaLastLogBStarBlockUpper (P.n - zHi) (P.n - zLo) dMin (2 * P.n - zLo) pre.logQ pre.logXi logDI.lo prec
          let tailSumLo : ℚ := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin logSqrt2PiSigLo bStarHi logDI.hi
          let ampLo : ℚ := ampScale * (tailSumLo / Interval.ln2.hi)
          let onlineLo : ℚ := max 0 (guessRawLo + ampLo - rotBitsHi)
          decide (targetBits ≤ onlineLo) ||
            (decide (targetBits ≤ max 0 onlineLo + 1) &&
              decide (targetBits ≤ (RedCostModel.log2Add (Interval.point 0) (Interval.point onlineLo) prec).lo))) = true := by
      by_contra hne
      rw [Bool.eq_false_iff.mpr hne] at hbk; simp at hbk
    rw [hsmAll] at hbk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbk
    by_cases hlt40 : beta < 40
    · obtain ⟨bRep, hbRepMem, hbRep2, hbRepLe, hbRepEq⟩ :
          ∃ bRep ∈ ([2, 5, 10, 15, 20, 25, 28] : List ℕ), 2 ≤ bRep ∧ bRep ≤ beta ∧ logDeltaReal beta = logDeltaReal bRep := by
        refine ⟨if beta < 5 then 2 else if beta < 10 then 5 else if beta < 15 then 10
          else if beta < 20 then 15 else if beta < 25 then 20 else if beta < 28 then 25 else 28, ?_, ?_, ?_, ?_⟩
        · interval_cases beta <;> decide
        · interval_cases beta <;> decide
        · interval_cases beta <;> decide
        · interval_cases beta <;> simp [logDeltaReal, deltaSmall]
      have hmemB : (bRep, logDeltaInterval bRep prec) ∈ smallBuckets :=
        List.mem_map_of_mem hbRepMem
      have hbuckOk := List.all_eq_true.mp hsmAll _ hmemB
      dsimp only at hbuckOk
      set dMin := max (P.n - zHi) bRep
      have hdMinLe : dMin ≤ d := by omega
      rw [ite_eq_right (by omega : ¬ 2 * P.n - zLo < dMin)] at hbuckOk
      by_cases hld0 : (logDeltaInterval bRep prec).lo ≤ 0
      · rw [ite_eq_left hld0] at hbuckOk; simp at hbuckOk
      rw [ite_eq_right hld0] at hbuckOk
      have hlogDC : (logDeltaInterval bRep prec).Contains (logDeltaReal beta) := by
        rw [hbRepEq]; exact logDeltaInterval_contains bRep prec hprec
      have hbStar := ntruGsaLastLogBStarBlockUpper_sound (nRemMin := P.n - zHi) (nRem := P.n - zeta)
        (nRemMax := P.n - zLo) (dMin := dMin) (d := d) (dMax := 2 * P.n - zLo) (prec := prec)
        (by omega) (by omega) (by omega) hdMinLe hdLeMax (by omega)
        (not_le.mp hld0) hlogDC.1 hsPre.hlogQ hsPre.hlogXi
      have honLe := honlineBound hzLo (hampBound hdMinLe hbStar hlogDC.2)
      have hbkz0 : ((0 : ℚ) : ℝ) ≤ log2CostReal model beta d := by
        rw [Rat.cast_zero]; exact log2CostReal_nonneg_all model beta d
      rcases Bool.or_eq_true_iff.mp hbuckOk with hon | haddAnd
      · exact hcombBound hbkz0 honLe (Bool.or_eq_true_iff.mpr (Or.inl hon))
      · exact hcombBound hbkz0 honLe (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mp haddAnd).2))
    set dMin40 := max (P.n - zHi) 40
    set ok40 : Bool :=
      if 2 * P.n - zLo < dMin40 then true
      else if logD40.lo ≤ 0 then false
      else
        let bStarHi40 := ntruGsaLastLogBStarBlockUpper (P.n - zHi) (P.n - zLo) dMin40 (2 * P.n - zLo) pre.logQ pre.logXi logD40.lo prec
        let tailSumLo40 : ℚ := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin40 logSqrt2PiSigLo bStarHi40 logD40.hi
        let ampLo40 : ℚ := ampScale * (tailSumLo40 / Interval.ln2.hi)
        let onlineLo40 : ℚ := max 0 (guessRawLo + ampLo40 - rotBitsHi)
        if targetBits ≤ onlineLo40 then true
        else
          let bkz40 := model.unboundedCostBlockLower 40 40 dMin40 prec
          decide (targetBits ≤ bkz40) ||
            (decide (targetBits ≤ max bkz40 onlineLo40 + 1) &&
              decide (targetBits ≤ (RedCostModel.log2Add (Interval.point bkz40) (Interval.point onlineLo40) prec).lo))
    have hok40 : ok40 = true := by
      by_contra hne
      rw [Bool.eq_false_iff.mpr hne] at hbk; simp at hbk
    rw [hok40] at hbk
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbk
    by_cases h40Eq : beta = 40
    · subst h40Eq
      have hdMin40Le : dMin40 ≤ d := by omega
      dsimp only [ok40] at hok40
      rw [ite_eq_right (by omega : ¬ 2 * P.n - zLo < dMin40)] at hok40
      by_cases hld40_0 : logD40.lo ≤ 0
      · rw [ite_eq_left hld40_0] at hok40; simp at hok40
      rw [ite_eq_right hld40_0] at hok40
      have hlogD40C := logDeltaInterval_contains 40 prec hprec
      have hbStar40 := ntruGsaLastLogBStarBlockUpper_sound (nRemMin := P.n - zHi) (nRem := P.n - zeta)
        (nRemMax := P.n - zLo) (dMin := dMin40) (d := d) (dMax := 2 * P.n - zLo) (prec := prec)
        (by omega) (by omega) (by omega) hdMin40Le hdLeMax (by omega)
        (not_le.mp hld40_0) hlogD40C.1 hsPre.hlogQ hsPre.hlogXi
      have honLe40 := honlineBound hzLo (hampBound hdMin40Le hbStar40 hlogD40C.2)
      set bStarHi40 := ntruGsaLastLogBStarBlockUpper (P.n - zHi) (P.n - zLo) dMin40 (2 * P.n - zLo) pre.logQ pre.logXi logD40.lo prec
      set tailSumLo40 : ℚ := PrimalHybrid.gsaBabaiTailLogSumBlockLower dMin40 logSqrt2PiSigLo bStarHi40 logD40.hi
      set onlineLo40 : ℚ := max 0 (guessRawLo + ampScale * (tailSumLo40 / Interval.ln2.hi) - rotBitsHi)
      by_cases htbOn40 : targetBits ≤ onlineLo40
      · unfold ntruBabaiHybridLog2CostReal
        dsimp only; rw [hrotHybEq]
        exact le_trans (le_trans (by exact_mod_cast htbOn40) honLe40) (le_log2AddReal_right _ _)
      rw [ite_eq_right htbOn40] at hok40
      have hbkz40Le := unboundedCostBlockLower_sound (prec := prec) model le_rfl le_rfl le_rfl hdMin40Le
      rcases Bool.or_eq_true_iff.mp hok40 with h1 | h23
      · unfold ntruBabaiHybridLog2CostReal
        exact le_trans (le_trans (by exact_mod_cast (of_decide_eq_true h1)) hbkz40Le) (le_log2AddReal_left _ _)
      · exact hcombBound hbkz40Le honLe40 (Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mp h23).2))
    have hb41 : 41 ≤ beta := by omega
    rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hbk
    have hcovB : beta < min bCut (41 + numB * bStep) := by
      have hnb : numB = (bCut - 41 + bStep - 1) / bStep := ite_eq_right (by omega)
      rw [hnb]
      have hdiv := Nat.div_add_mod (bCut - 41 + bStep - 1) bStep
      have hmod := Nat.mod_lt (bCut - 41 + bStep - 1) (show 0 < bStep by omega)
      have hcomm : ((bCut - 41 + bStep - 1) / bStep) * bStep = bStep * ((bCut - 41 + bStep - 1) / bStep) := Nat.mul_comm _ _
      omega
    rcases bddBuildBMetaAllModels_cover (bLim := bCut) hprec (le_max_left 1 blockStep) numB 41 beta le_rfl hb41 hcovB with
      ⟨bLo', bHi', logD', hmemB, hbLo41, hbLoLe, hbHiGe, hlogDC⟩
    have hbEntry := List.all_eq_true.mp hbk _ hmemB
    dsimp only at hbEntry
    rw [ite_eq_right (by omega : ¬ bLo' ≥ bCut)] at hbEntry
    exact hbBisect hzLo hzHi (not_le.mp hzGeN) 5 bLo' bHi' logD' hbLo41 hbLoLe hbHiGe hlogDC hbEntry
  have hzBisect : ∀ (fuel zLo zHi : ℕ), zLo ≤ zeta → zeta ≤ zHi →
      checkNTRUBabaiZBisect P.n model targetBits hSplitBits guessScale ampScale
        rotBitsHi logSqrt2PiSigLo pre.logQ pre.logXi smallBuckets logD40 bCut bMeta prec zLo zHi fuel = true →
      (targetBits : ℝ) ≤ ntruBabaiHybridLog2CostReal model beta d zeta P.n rotDim P.q
        P.xi P.sigmaE hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro fuel
    induction fuel with
    | zero =>
      intro zLo zHi hzLo hzHi hok
      unfold checkNTRUBabaiZBisect at hok
      exact hzBlock hzLo hzHi hok
    | succ k ih =>
      intro zLo zHi hzLo hzHi hok
      unfold checkNTRUBabaiZBisect at hok
      by_cases hbk : checkNTRUBabaiZBlock P.n model targetBits hSplitBits guessScale ampScale
          rotBitsHi logSqrt2PiSigLo pre.logQ pre.logXi smallBuckets logD40 bCut bMeta prec zLo zHi = true
      · exact hzBlock hzLo hzHi hbk
      rw [ite_eq_right hbk] at hok
      by_cases hge : zLo ≥ zHi
      · rw [ite_eq_left hge] at hok; simp at hok
      rw [ite_eq_right hge] at hok
      have ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hok
      set mid := (zLo + zHi) / 2
      by_cases hle : zeta ≤ mid
      · exact ih zLo mid hzLo hle hok1
      · exact ih (mid + 1) zHi (by omega) hzHi hok2
  set zSt := max 1 zStep
  set numZ := (zLim + 1 + zSt - 1) / zSt
  have hcovZ : zeta < min (zLim + 1) (0 + numZ * zSt) := by
    have hstPos : 0 < zSt := by omega
    have hdiv := Nat.div_add_mod (zLim + 1 + zSt - 1) zSt
    have hmod := Nat.mod_lt (zLim + 1 + zSt - 1) hstPos
    dsimp only [numZ]
    have hcomm : ((zLim + 1 + zSt - 1) / zSt) * zSt = zSt * ((zLim + 1 + zSt - 1) / zSt) := Nat.mul_comm _ _
    omega
  have hloopZ : ∀ (rem z0 : ℕ), z0 ≤ zeta → zeta < min (zLim + 1) (z0 + rem * zSt) →
      checkNTRUBabaiLoopZ P.n zLim zSt model targetBits hSplitBits guessScale ampScale rotBitsHi
        logSqrt2PiSigLo pre.logQ pre.logXi smallBuckets logD40 bCut bMeta prec z0 rem = true →
      (targetBits : ℝ) ≤ ntruBabaiHybridLog2CostReal model beta d zeta P.n rotDim P.q
        P.xi P.sigmaE hSplitReal (guessScale : ℝ) (ampScale : ℝ) useRingRot := by
    intro rem
    induction rem with
    | zero => intro z0 h1 h2 _; omega
    | succ m ih =>
      intro z0 h1 h2 hok
      unfold checkNTRUBabaiLoopZ at hok
      rw [ite_eq_right (by omega : ¬ z0 > zLim)] at hok
      dsimp only at hok
      set zHi := min zLim (z0 + zSt - 1)
      have hbis : checkNTRUBabaiZBisect P.n model targetBits hSplitBits guessScale ampScale
          rotBitsHi logSqrt2PiSigLo pre.logQ pre.logXi smallBuckets logD40 bCut bMeta prec z0 zHi 4 = true := by
        by_contra hne
        rw [Bool.eq_false_iff.mpr hne] at hok; simp at hok
      rw [ite_eq_left hbis] at hok
      by_cases hin : zeta ≤ zHi
      · exact hzBisect 4 z0 zHi h1 hin hbis
      · have hnext : zeta < min (zLim + 1) (zHi + 1 + m * zSt) := by
          have : zHi = z0 + zSt - 1 := by omega
          have hmul : (m + 1) * zSt = zSt + m * zSt := by ring
          omega
        exact ih (zHi + 1) (by omega) hnext hok
  exact hloopZ numZ 0 (Nat.zero_le _) hcovZ hcert

end

end FormalProof4FHE.LWE.Estimator.NTRU
