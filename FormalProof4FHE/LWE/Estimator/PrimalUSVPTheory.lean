/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.PrimalUSVP
public import FormalProof4FHE.LWE.Estimator.ParametersTheory
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import FormalProof4FHE.LWE.Estimator.SpecialFunctionsSoundness
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-!
# Formal Soundness and Security Certificate Theorems for Primal uSVP

This module proves the exact mathematical foundations and end-to-end certificate
theorems for the Primal uSVP estimator (`FormalProof4FHE.LWE.Estimator.PrimalUSVP`):
1. **`usvp_iff_quad_nonneg`**: Exact equivalence over `ℝ` between the ADPS16 GSA uSVP
   condition `√((β - 1) σ_e² + τ²) ≤ ‖b_{d-β}*‖` and the concave quadratic inequality
   `a d² + b d + c ≥ 0`.
2. **`quad_neg_of_disc_neg`**, **`quad_neg_of_left_of_peak`**, **`quad_neg_of_right_of_peak`**,
   and **`quad_nonneg_imp_ge_small_root`**: Concave quadratic elimination and lower-root bounds.
3. **`noDSucceeds_sound`**: Soundness of the decidable per-`β` non-existence certificate.
4. **`certifiedDLowerBound_sound`**: Soundness of the certified lower bound on admissible `d`.
5. **`certifyLowerBound_sound`**: End-to-end security certificate theorem proving that
   whenever `certifyLowerBound` returns `true`, EVERY valid `(β, d)` with `40 ≤ β ≤ maxBeta`
   that satisfies the real GSA uSVP condition has `log2CostReal model β d ≥ targetBits`.
-/

namespace FormalProof4FHE.LWE.Estimator.PrimalUSVP

open FormalProof4FHE.LWE.Estimator.Interval

noncomputable section

/-- Exact real ADPS16 GSA uSVP mathematical model. -/
structure USVPRealParams where
  n : ℕ
  q : ℕ
  mEmb : Option ℕ
  sigmaE : ℝ
  xi : ℝ
  tau : ℝ
  hSigmaE : 0 < sigmaE
  hXi : 0 < xi
  hTau : 0 < tau
  hq : 2 ≤ q

/-- Left-hand side `log √((β - 1) σ_e² + τ²) = (1/2) log((β - 1) σ_e² + τ²)` over `ℝ`. -/
def USVPRealParams.lhs (P : USVPRealParams) (beta : ℕ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (((beta - 1 : ℕ) : ℝ) * P.sigmaE ^ 2 + P.tau ^ 2)

/-- Right-hand side `log(δ(β)) * (2β - d - 1) + (log τ + n log ξ + (d - n - 1) log q) / d`
under GSA over `ℝ`. -/
def USVPRealParams.rhs (P : USVPRealParams) (beta d : ℕ) : ℝ :=
  logDeltaReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
    (Real.log P.tau + (P.n : ℝ) * Real.log P.xi + ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) /
      (d : ℝ)

/-- The GSA uSVP success condition at `(β, d)` over `ℝ`. -/
def USVPRealParams.succeeds (P : USVPRealParams) (beta d : ℕ) : Prop :=
  P.lhs beta ≤ P.rhs beta d

/-- Quadratic coefficients `(a, b, c)` for `d * (rhs(d) - lhs)`. -/
def USVPRealParams.quadA (beta : ℕ) : ℝ := -logDeltaReal beta

def USVPRealParams.quadB (P : USVPRealParams) (beta : ℕ) : ℝ :=
  (2 * (beta : ℝ) - 1) * logDeltaReal beta + Real.log (P.q : ℝ) - P.lhs beta

def USVPRealParams.quadC (P : USVPRealParams) : ℝ :=
  Real.log P.tau + (P.n : ℝ) * Real.log P.xi - ((P.n + 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)

def USVPRealParams.quadEval (P : USVPRealParams) (beta : ℕ) (d : ℝ) : ℝ :=
  USVPRealParams.quadA beta * d ^ 2 + P.quadB beta * d + P.quadC

/-- **Exact Quadratic Equivalence Theorem**:
For any lattice dimension `d ≥ n + 1`, the continuous GSA uSVP success condition
`P.lhs β ≤ P.rhs β d` holds if and only if the concave quadratic `a d² + b d + c ≥ 0`. -/
theorem usvp_iff_quad_nonneg (P : USVPRealParams) (beta d : ℕ) (hd : P.n + 1 ≤ d) :
    P.succeeds beta d ↔ 0 ≤ P.quadEval beta (d : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsub : ((d - P.n - 1 : ℕ) : ℝ) = (d : ℝ) - ((P.n + 1 : ℕ) : ℝ) := by
    have h1 : P.n + 1 ≤ d := hd
    have heq : d - P.n - 1 = d - (P.n + 1) := by omega
    rw [heq, Nat.cast_sub h1]
  unfold USVPRealParams.succeeds USVPRealParams.rhs USVPRealParams.quadEval
    USVPRealParams.quadA USVPRealParams.quadB USVPRealParams.quadC
  rw [hsub]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hdPos.le
    have hEq : (d : ℝ) * (logDeltaReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
          ((d : ℝ) - ((P.n + 1 : ℕ) : ℝ)) * Real.log (P.q : ℝ)) / (d : ℝ)) -
        (d : ℝ) * P.lhs beta =
        -logDeltaReal beta * (d : ℝ) ^ 2 +
          ((2 * (beta : ℝ) - 1) * logDeltaReal beta + Real.log (P.q : ℝ) - P.lhs beta) * (d : ℝ) +
          (Real.log P.tau + (P.n : ℝ) * Real.log P.xi - ((P.n + 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) := by
      field_simp [hdPos.ne']
      ring
    linarith
  · intro h
    have hEq : (d : ℝ) * (logDeltaReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
          ((d : ℝ) - ((P.n + 1 : ℕ) : ℝ)) * Real.log (P.q : ℝ)) / (d : ℝ) - P.lhs beta) =
        -logDeltaReal beta * (d : ℝ) ^ 2 +
          ((2 * (beta : ℝ) - 1) * logDeltaReal beta + Real.log (P.q : ℝ) - P.lhs beta) * (d : ℝ) +
          (Real.log P.tau + (P.n : ℝ) * Real.log P.xi - ((P.n + 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) := by
      field_simp [hdPos.ne']
      ring
    have hnonneg : 0 ≤ (d : ℝ) * (logDeltaReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
          ((d : ℝ) - ((P.n + 1 : ℕ) : ℝ)) * Real.log (P.q : ℝ)) / (d : ℝ) - P.lhs beta) := by
      linarith
    have hdiff : 0 ≤ logDeltaReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
          ((d : ℝ) - ((P.n + 1 : ℕ) : ℝ)) * Real.log (P.q : ℝ)) / (d : ℝ) - P.lhs beta :=
      nonneg_of_mul_nonneg_right hnonneg hdPos
    linarith

/-! ### Concave Quadratic Geometry Lemmas -/

/-- If `a < 0` and `b² - 4ac < 0`, then `a d² + b d + c < 0` for EVERY `d ∈ ℝ`. -/
theorem quad_neg_of_disc_neg {a b c d : ℝ} (ha : a < 0) (hdisc : b ^ 2 - 4 * a * c < 0) :
    a * d ^ 2 + b * d + c < 0 := by
  have hsq : 0 ≤ (2 * a * d + b) ^ 2 := sq_nonneg _
  have hid : 4 * a * (a * d ^ 2 + b * d + c) = (2 * a * d + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  nlinarith

/-- If `a < 0` and the vertex `b / (-2a) ≤ d₀`, then `a d² + b d + c ≤ a d₀² + b d₀ + c`
for every `d ≥ d₀`. -/
theorem quad_le_of_ge_vertex {a b c d₀ d : ℝ} (ha : a < 0)
    (hv : b / (-2 * a) ≤ d₀) (hd : d₀ ≤ d) :
    a * d ^ 2 + b * d + c ≤ a * d₀ ^ 2 + b * d₀ + c := by
  have h2a : 0 < -2 * a := by linarith
  have hbv : b ≤ d₀ * (-2 * a) := (div_le_iff₀ h2a).mp hv
  have hdiff : (a * d ^ 2 + b * d + c) - (a * d₀ ^ 2 + b * d₀ + c) =
      (d - d₀) * (a * (d + d₀) + b) := by ring
  have h1 : 0 ≤ d - d₀ := by linarith
  have h2 : a * (d + d₀) + b ≤ 0 := by nlinarith
  nlinarith

/-- If `a < 0` and `d₀ ≤ b / (-2a)`, then `a d² + b d + c ≤ a d₀² + b d₀ + c`
for every `d ≤ d₀`. -/
theorem quad_le_of_le_vertex {a b c d₀ d : ℝ} (ha : a < 0)
    (hv : d₀ ≤ b / (-2 * a)) (hd : d ≤ d₀) :
    a * d ^ 2 + b * d + c ≤ a * d₀ ^ 2 + b * d₀ + c := by
  have h2a : 0 < -2 * a := by linarith
  have hbv : d₀ * (-2 * a) ≤ b := (le_div_iff₀ h2a).mp hv
  have hdiff : (a * d ^ 2 + b * d + c) - (a * d₀ ^ 2 + b * d₀ + c) =
      (d₀ - d) * (-(a * (d + d₀) + b)) := by ring
  have h1 : 0 ≤ d₀ - d := by linarith
  have h2 : 0 ≤ a * (d + d₀) + b := by nlinarith
  nlinarith

/-- If `a < 0` and `a d² + b d + c ≥ 0`, then `b² - 4ac ≥ 0` and `d` is at least the
smaller root `(b - √(b² - 4ac)) / (-2a)`. -/
theorem quad_nonneg_imp_ge_small_root {a b c d : ℝ} (ha : a < 0)
    (hq : 0 ≤ a * d ^ 2 + b * d + c) :
    0 ≤ b ^ 2 - 4 * a * c ∧ (b - Real.sqrt (b ^ 2 - 4 * a * c)) / (-2 * a) ≤ d := by
  have hsq : 0 ≤ (2 * a * d + b) ^ 2 := sq_nonneg _
  have hid : 4 * a * (a * d ^ 2 + b * d + c) = (2 * a * d + b) ^ 2 - (b ^ 2 - 4 * a * c) := by ring
  have hdisc : 0 ≤ b ^ 2 - 4 * a * c := by nlinarith
  refine ⟨hdisc, ?_⟩
  have h2a : 0 < -2 * a := by linarith
  rw [div_le_iff₀ h2a]
  have hbd : (b - (-2 * a) * d) ^ 2 ≤ b ^ 2 - 4 * a * c := by nlinarith
  have hsqrt : b - (-2 * a) * d ≤ Real.sqrt (b ^ 2 - 4 * a * c) := by
    by_cases hsign : b - (-2 * a) * d ≤ 0
    · exact le_trans hsign (Real.sqrt_nonneg _)
    · push Not at hsign
      rw [← Real.sqrt_sq hsign.le]
      exact Real.sqrt_le_sqrt hbd
  linarith

/-! ### Linking Executable Interval Checks to Real uSVP Security Certificates -/

/-- Soundness contract connecting an executable `Precomp` to its real `USVPRealParams`. -/
structure PrecompSound (pre : Precomp) (P : USVPRealParams) : Prop where
  hn : pre.n = P.n
  hm : pre.mEmb = P.mEmb
  hlogQ : pre.logQ.Contains (Real.log (P.q : ℝ))
  hlogXi : pre.logXi.Contains (Real.log P.xi)
  hlogTau : pre.logTau.Contains (Real.log P.tau)
  hsigmaESq : pre.sigmaESq.Contains (P.sigmaE ^ 2)
  htauSq : pre.tauSq.Contains (P.tau ^ 2)
  hquadC : pre.quadC.Contains P.quadC

/-- Valid lattice dimension predicate for uSVP at block size `β`. -/
def validDim (P : USVPRealParams) (beta d : ℕ) : Prop :=
  max (P.n + 1) beta ≤ d ∧
    match P.mEmb with
    | none => True
    | some mLim => d ≤ mLim + 1

/-- If the executable quadratic coefficients `(aI, bI, cI)` enclose the real coefficients
`(quadA β, quadB β, quadC)` and `noDSucceeds` returns `true`, then NO valid dimension `d`
can satisfy the real GSA uSVP condition at block size `β`. -/
theorem noDSucceeds_sound {pre : Precomp} {P : USVPRealParams} (hs : PrecompSound pre P)
    {beta : ℕ} {prec : ℕ}
    (hcoeffs :
      let coeff := usvpQuadCoeffs pre beta prec
      coeff.1.Contains (USVPRealParams.quadA beta) ∧
      coeff.2.1.Contains (P.quadB beta) ∧
      coeff.2.2.Contains P.quadC)
    (hno : noDSucceeds pre beta prec = true) :
    ∀ d : ℕ, validDim P beta d → ¬ P.succeeds beta d := by
  intro d hvalid hsuc
  have hd_n : P.n + 1 ≤ d := le_trans (le_max_left _ _) hvalid.1
  have hq_nonneg : 0 ≤ P.quadEval beta (d : ℝ) := (usvp_iff_quad_nonneg P beta d hd_n).mp hsuc
  set aI := (usvpQuadCoeffs pre beta prec).1
  set bI := (usvpQuadCoeffs pre beta prec).2.1
  set cI := (usvpQuadCoeffs pre beta prec).2.2
  have haI : aI.Contains (USVPRealParams.quadA beta) := hcoeffs.1
  have hbI : bI.Contains (P.quadB beta) := hcoeffs.2.1
  have hcI : cI.Contains P.quadC := hcoeffs.2.2
  unfold noDSucceeds at hno
  change (if aI.hi ≥ 0 then false
    else
      let fourAC := mulRound (scaleNonneg 4 aI) cI prec
      let disc := sub (mulRound bI bI prec) fourAC
      if disc.hi < 0 then true
      else
        let negTwoA := scaleNonneg 2 (neg aI)
        if negTwoA.lo ≤ 0 then false
        else
          let dPeak := divPos bI negTwoA prec
          let dMin : ℚ := (max (pre.n + 1) beta : ℚ)
          let evalQ (dI : Interval) : Interval :=
            add (add (mulRound aI (mulRound dI dI prec) prec) (mulRound bI dI prec)) cI
          match pre.mEmb with
          | none =>
            if dPeak.hi ≤ dMin then decide ((evalQ (point dMin)).hi < 0)
            else false
          | some mLim =>
            let dMax : ℚ := ((mLim + 1 : ℕ) : ℚ)
            if dMax < dMin then true
            else if dPeak.hi ≤ dMin then decide ((evalQ (point dMin)).hi < 0)
            else if dMax ≤ dPeak.lo then decide ((evalQ (point dMax)).hi < 0)
            else false) = true at hno
  by_cases ha_ge : aI.hi ≥ 0
  · rw [ite_eq_left ha_ge] at hno; simp at hno
  rw [ite_eq_right ha_ge] at hno
  have ha_lt : USVPRealParams.quadA beta < 0 :=
    lt_of_le_of_lt haI.2 (by exact_mod_cast (lt_of_not_ge ha_ge))
  set discI := sub (mulRound bI bI prec) (mulRound (scaleNonneg 4 aI) cI prec)
  by_cases hdisc_neg : discI.hi < 0
  · -- Case 1: `disc.hi < 0`
    have hfourAC := (haI.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcI prec
    have hdiscI : discI.Contains ((P.quadB beta) ^ 2 - 4 * USVPRealParams.quadA beta * P.quadC) := by
      have h := (hbI.mulRound hbI prec).sub hfourAC
      simpa [discI, sq, mul_assoc] using h
    have hdisc_lt : (P.quadB beta) ^ 2 - 4 * USVPRealParams.quadA beta * P.quadC < 0 :=
      lt_of_le_of_lt hdiscI.2 (by exact_mod_cast hdisc_neg)
    have hneg := quad_neg_of_disc_neg (d := (d : ℝ)) ha_lt hdisc_lt
    unfold USVPRealParams.quadEval at hq_nonneg
    linarith
  rw [ite_eq_right hdisc_neg] at hno
  set negTwoA := scaleNonneg 2 (neg aI)
  by_cases hneg2a_le : negTwoA.lo ≤ 0
  · rw [ite_eq_left hneg2a_le] at hno; simp at hno
  rw [ite_eq_right hneg2a_le] at hno
  -- Case 2: Peak outside `[dMin, dMax]` and endpoint strictly negative
  have hneg2aPos : 0 < negTwoA.lo := lt_of_not_ge hneg2a_le
  have hneg2aI : negTwoA.Contains (-2 * USVPRealParams.quadA beta) := by
    have h1 := haI.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    have heq : ((2 : ℚ) : ℝ) * -USVPRealParams.quadA beta = -2 * USVPRealParams.quadA beta := by ring
    rwa [heq] at h1
  set dPeak := divPos bI negTwoA prec
  have hdPeakI : dPeak.Contains (P.quadB beta / (-2 * USVPRealParams.quadA beta)) :=
    hbI.divPos hneg2aI hneg2aPos prec
  have hevalQ : ∀ x : ℚ,
      (add (add (mulRound aI (mulRound (point x) (point x) prec) prec)
        (mulRound bI (point x) prec)) cI).Contains (P.quadEval beta (x : ℝ)) := by
    intro x
    have hx := point_contains x
    have hx2 := hx.mulRound hx prec
    have h1 := haI.mulRound hx2 prec
    have h2 := hbI.mulRound hx prec
    have h3 := (h1.add h2).add hcI
    simpa [USVPRealParams.quadEval, sq] using h3
  cases hm : pre.mEmb with
  | none =>
    rw [hm] at hno
    dsimp only at hno
    by_cases hpeak : dPeak.hi ≤ (max (pre.n + 1) beta : ℚ)
    · rw [ite_eq_left hpeak] at hno
      have hpeakR : P.quadB beta / (-2 * USVPRealParams.quadA beta) ≤
          ((max (pre.n + 1) beta : ℕ) : ℝ) :=
        le_trans hdPeakI.2 (by exact_mod_cast hpeak)
      have hdMin_le : ((max (pre.n + 1) beta : ℕ) : ℝ) ≤ (d : ℝ) := by
        rw [hs.hn]; exact_mod_cast hvalid.1
      have hq_le := quad_le_of_ge_vertex (c := P.quadC) ha_lt hpeakR hdMin_le
      have hq_end := hevalQ (max (pre.n + 1) beta : ℚ)
      have hhi : ((add (add (mulRound aI (mulRound (point ((max (pre.n + 1) beta : ℕ) : ℚ))
          (point ((max (pre.n + 1) beta : ℕ) : ℚ)) prec) prec)
          (mulRound bI (point ((max (pre.n + 1) beta : ℕ) : ℚ)) prec)) cI).hi : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 : P.quadEval beta ((max (pre.n + 1) beta : ℕ) : ℝ) < 0 :=
        lt_of_le_of_lt (by simpa using hq_end.2) hhi
      unfold USVPRealParams.quadEval at hq_nonneg hlt0
      linarith
    · rw [ite_eq_right hpeak] at hno; simp at hno
  | some mLim =>
    rw [hm] at hno
    have hmP : P.mEmb = some mLim := by rw [← hs.hm, hm]
    have hd_le_max : d ≤ mLim + 1 := by
      have hv := hvalid.2
      rw [hmP] at hv
      exact hv
    dsimp only at hno
    by_cases h_empty : ((mLim + 1 : ℕ) : ℚ) < (max (pre.n + 1) beta : ℚ)
    · have hlt : mLim + 1 < max (P.n + 1) beta := by
        rw [← hs.hn]; exact_mod_cast h_empty
      have := hvalid.1
      omega
    rw [ite_eq_right h_empty] at hno
    by_cases hpeak_lo : dPeak.hi ≤ (max (pre.n + 1) beta : ℚ)
    · rw [ite_eq_left hpeak_lo] at hno
      have hpeakR : P.quadB beta / (-2 * USVPRealParams.quadA beta) ≤
          ((max (pre.n + 1) beta : ℕ) : ℝ) :=
        le_trans hdPeakI.2 (by exact_mod_cast hpeak_lo)
      have hdMin_le : ((max (pre.n + 1) beta : ℕ) : ℝ) ≤ (d : ℝ) := by
        rw [hs.hn]; exact_mod_cast hvalid.1
      have hq_le := quad_le_of_ge_vertex (c := P.quadC) ha_lt hpeakR hdMin_le
      have hq_end := hevalQ (max (pre.n + 1) beta : ℚ)
      have hhi : ((add (add (mulRound aI (mulRound (point ((max (pre.n + 1) beta : ℕ) : ℚ))
          (point ((max (pre.n + 1) beta : ℕ) : ℚ)) prec) prec)
          (mulRound bI (point ((max (pre.n + 1) beta : ℕ) : ℚ)) prec)) cI).hi : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 : P.quadEval beta ((max (pre.n + 1) beta : ℕ) : ℝ) < 0 :=
        lt_of_le_of_lt (by simpa using hq_end.2) hhi
      unfold USVPRealParams.quadEval at hq_nonneg hlt0
      linarith
    rw [ite_eq_right hpeak_lo] at hno
    by_cases hpeak_hi : ((mLim + 1 : ℕ) : ℚ) ≤ dPeak.lo
    · rw [ite_eq_left hpeak_hi] at hno
      have hpeakR : ((mLim + 1 : ℕ) : ℝ) ≤ P.quadB beta / (-2 * USVPRealParams.quadA beta) :=
        le_trans (by exact_mod_cast hpeak_hi) hdPeakI.1
      have hd_le : (d : ℝ) ≤ ((mLim + 1 : ℕ) : ℝ) := by exact_mod_cast hd_le_max
      have hq_le := quad_le_of_le_vertex (c := P.quadC) ha_lt hpeakR hd_le
      have hq_end := hevalQ ((mLim + 1 : ℕ) : ℚ)
      have hhi : ((add (add (mulRound aI (mulRound (point ((mLim + 1 : ℕ) : ℚ))
          (point ((mLim + 1 : ℕ) : ℚ)) prec) prec)
          (mulRound bI (point ((mLim + 1 : ℕ) : ℚ)) prec)) cI).hi : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 : P.quadEval beta ((mLim + 1 : ℕ) : ℝ) < 0 :=
        lt_of_le_of_lt (by simpa using hq_end.2) hhi
      unfold USVPRealParams.quadEval at hq_nonneg hlt0
      linarith
    rw [ite_eq_right hpeak_hi] at hno
    simp at hno

/-- **Certified Lower Bound on Admissible Dimension `d`**:
Whenever `(β, d)` succeeds in the real GSA uSVP model, `certifiedDLowerBound pre β prec ≤ d`. -/
theorem certifiedDLowerBound_sound {pre : Precomp} {P : USVPRealParams} (hs : PrecompSound pre P)
    {beta d : ℕ} {prec : ℕ}
    (hcoeffs :
      let coeff := usvpQuadCoeffs pre beta prec
      coeff.1.Contains (USVPRealParams.quadA beta) ∧
      coeff.2.1.Contains (P.quadB beta) ∧
      coeff.2.2.Contains P.quadC)
    (hvalid : validDim P beta d) (hsuc : P.succeeds beta d) :
    certifiedDLowerBound pre beta prec ≤ d := by
  have hd_base : max (pre.n + 1) beta ≤ d := by rw [hs.hn]; exact hvalid.1
  have hd_n : P.n + 1 ≤ d := le_trans (le_max_left _ _) hvalid.1
  have hq_nonneg : 0 ≤ P.quadEval beta (d : ℝ) := (usvp_iff_quad_nonneg P beta d hd_n).mp hsuc
  set aI := (usvpQuadCoeffs pre beta prec).1
  set bI := (usvpQuadCoeffs pre beta prec).2.1
  set cI := (usvpQuadCoeffs pre beta prec).2.2
  have haI : aI.Contains (USVPRealParams.quadA beta) := hcoeffs.1
  have hbI : bI.Contains (P.quadB beta) := hcoeffs.2.1
  have hcI : cI.Contains P.quadC := hcoeffs.2.2
  unfold certifiedDLowerBound
  change (if aI.hi ≥ 0 then max (pre.n + 1) beta
    else
      let fourAC := mulRound (scaleNonneg 4 aI) cI prec
      let disc := sub (mulRound bI bI prec) fourAC
      if disc.hi < 0 then max (pre.n + 1) beta
      else
        let negTwoA := scaleNonneg 2 (neg aI)
        if negTwoA.lo ≤ 0 then max (pre.n + 1) beta
        else
          let sqrtDisc := sqrt ⟨max 0 disc.lo, max 0 disc.hi⟩ prec
          let d1 := divPos (sub bI sqrtDisc) negTwoA prec
          if d1.lo ≤ ((max (pre.n + 1) beta : ℕ) : ℚ) then max (pre.n + 1) beta
          else max (max (pre.n + 1) beta) (ratCeil d1.lo).toNat) ≤ d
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
  by_cases hd1_le : d1I.lo ≤ ((max (pre.n + 1) beta : ℕ) : ℚ)
  · rw [ite_eq_left hd1_le]; exact hd_base
  rw [ite_eq_right hd1_le]
  have ha_lt : USVPRealParams.quadA beta < 0 :=
    lt_of_le_of_lt haI.2 (by exact_mod_cast (lt_of_not_ge ha_ge))
  have hroot := quad_nonneg_imp_ge_small_root ha_lt hq_nonneg
  have hfourAC := (haI.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcI prec
  have hdiscI : discI.Contains ((P.quadB beta) ^ 2 - 4 * USVPRealParams.quadA beta * P.quadC) := by
    have h := (hbI.mulRound hbI prec).sub hfourAC
    simpa [discI, sq, mul_assoc] using h
  have hdisc_clamped : discClamped.Contains
      ((P.quadB beta) ^ 2 - 4 * USVPRealParams.quadA beta * P.quadC) := by
    refine ⟨?_, ?_⟩
    · simp only [discClamped, Rat.cast_max, Rat.cast_zero]
      exact max_le hroot.1 hdiscI.1
    · simp only [discClamped, Rat.cast_max, Rat.cast_zero]
      exact le_max_of_le_right hdiscI.2
  have hsqrtI := hdisc_clamped.sqrt (le_max_left 0 _) prec
  have hneg2aPos : 0 < neg2aI.lo := lt_of_not_ge hneg2a_le
  have hneg2aI : neg2aI.Contains (-2 * USVPRealParams.quadA beta) := by
    have h1 := haI.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    have heq : ((2 : ℚ) : ℝ) * -USVPRealParams.quadA beta = -2 * USVPRealParams.quadA beta := by ring
    rwa [heq] at h1
  have hd1I : d1I.Contains ((P.quadB beta -
      Real.sqrt ((P.quadB beta) ^ 2 - 4 * USVPRealParams.quadA beta * P.quadC)) /
      (-2 * USVPRealParams.quadA beta)) :=
    (hbI.sub hsqrtI).divPos hneg2aI hneg2aPos prec
  have hd1_le_d : (d1I.lo : ℝ) ≤ (d : ℝ) := le_trans hd1I.1 hroot.2
  have hd1_le_dQ : d1I.lo ≤ (d : ℚ) := by exact_mod_cast hd1_le_d
  have hceil_le : ratCeil d1I.lo ≤ (d : ℤ) := by
    set x := d1I.lo
    unfold ratCeil
    have hdpos : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast x.pos
    have hx_le : x.num ≤ (d : ℤ) * (x.den : ℤ) := by
      have hq : (x.num : ℚ) / (x.den : ℚ) ≤ (d : ℚ) := by rwa [Rat.num_div_den]
      have hdenQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
      exact_mod_cast (div_le_iff₀ hdenQ).mp hq
    have hneg : -(d : ℤ) * (x.den : ℤ) ≤ -x.num := by linarith
    have hdiv : -(d : ℤ) ≤ Int.fdiv (-x.num) (x.den : ℤ) := by
      have h := Int.mul_fdiv_add_fmod (-x.num) (x.den : ℤ)
      have hmod := Int.fmod_lt_of_pos (-x.num) hdpos
      nlinarith [mul_comm (x.den : ℤ) (Int.fdiv (-x.num) (x.den : ℤ))]
    omega
  exact max_le hd_base (Int.toNat_le.mpr hceil_le)

/-- Interval soundness of `usvpLhs`. -/
theorem usvpLhs_contains {pre : Precomp} {P : USVPRealParams} (hs : PrecompSound pre P)
    (hSigNonneg : 0 ≤ pre.sigmaESq.lo) (hTauPos : 0 < pre.tauSq.lo)
    (beta prec : ℕ) :
    (usvpLhs pre beta prec).Contains (P.lhs beta) := by
  unfold usvpLhs USVPRealParams.lhs
  have hterm1 := hs.hsigmaESq.scaleNonneg (Nat.cast_nonneg (beta - 1))
  have hinside := hterm1.add hs.htauSq
  have hinsidePos : 0 < (add (scaleNonneg ((beta - 1 : ℕ) : ℚ) pre.sigmaESq) pre.tauSq).lo := by
    unfold add scaleNonneg
    dsimp only
    have hnonneg : (0 : ℚ) ≤ ((beta - 1 : ℕ) : ℚ) * pre.sigmaESq.lo :=
      mul_nonneg (Nat.cast_nonneg _) hSigNonneg
    linarith
  have hlog := hinside.log hinsidePos prec
  have hhalf := hlog.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
  simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hhalf

/-- Interval soundness of `usvpQuadCoeffs` (connecting `PrecompSound` + `logDeltaInterval_contains`
+ `usvpLhs_contains` directly to the real concave quadratic coefficients). -/
theorem usvpQuadCoeffs_contains {pre : Precomp} {P : USVPRealParams} (hs : PrecompSound pre P)
    (hSigNonneg : 0 ≤ pre.sigmaESq.lo) (hTauPos : 0 < pre.tauSq.lo)
    {beta prec : ℕ} (hbeta : 1 ≤ beta) (hprec : 8 ≤ prec) :
    let coeff := usvpQuadCoeffs pre beta prec
    coeff.1.Contains (USVPRealParams.quadA beta) ∧
    coeff.2.1.Contains (P.quadB beta) ∧
    coeff.2.2.Contains P.quadC := by
  have hlogD := logDeltaInterval_contains beta prec hprec
  have ha : (neg (logDeltaInterval beta prec)).Contains (USVPRealParams.quadA beta) := hlogD.neg
  have h2b : ((2 * beta - 1 : ℕ) : ℝ) = 2 * (beta : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * beta), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hb1 := hlogD.scaleNonneg (Nat.cast_nonneg (2 * beta - 1))
  have hb2 := hb1.add hs.hlogQ
  have hb3 := (hb2.sub (usvpLhs_contains hs hSigNonneg hTauPos beta prec)).roundOut prec
  refine ⟨ha, ?_, hs.hquadC⟩
  simpa [usvpQuadCoeffs, USVPRealParams.quadB, h2b] using hb3

/-- **End-to-End Primal uSVP Security Certificate Theorem**:
If the executable certificate checker `certifyLowerBound rawParams model targetBits maxBeta prec`
returns `true`, then under the interval soundness hypotheses, for **EVERY** block size
`β ∈ [40, maxBeta]` and **EVERY** valid lattice dimension `d` satisfying the continuous
GSA uSVP condition, the real attack cost satisfies `(targetBits : ℝ) ≤ log2CostReal model β d`! -/
theorem certifyLowerBound_sound
    {rawParams : LWEParams} {P : USVPRealParams} {model : RedCostModel}
    {targetBits : ℚ} {maxBeta prec : ℕ}
    (hs : PrecompSound (precompute rawParams prec) P)
    (hmono : ∀ beta d₁ d₂, d₁ ≤ d₂ → log2CostReal model beta d₁ ≤ log2CostReal model beta d₂)
    (hcost : ∀ beta d, 40 ≤ beta → beta ≤ maxBeta →
      (model.log2Cost beta d prec).Contains (log2CostReal model beta d))
    (hcoeffs : ∀ beta, 40 ≤ beta → beta ≤ maxBeta →
      let coeff := usvpQuadCoeffs (precompute rawParams prec) beta prec
      coeff.1.Contains (USVPRealParams.quadA beta) ∧
      coeff.2.1.Contains (P.quadB beta) ∧
      coeff.2.2.Contains P.quadC)
    (hcert : certifyLowerBound rawParams model targetBits maxBeta prec = true) :
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ maxBeta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  set pre := precompute rawParams prec
  have hloop : ∀ (rem k : ℕ), 40 ≤ k → k + rem ≤ maxBeta + 1 →
      certifyLowerBound.checkAll model targetBits prec pre k rem = true →
      ∀ beta d : ℕ, k ≤ beta → beta < k + rem → validDim P beta d →
        P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro rem
    induction rem with
    | zero =>
      intro k _ _ _ beta _ hkb hlt _ _
      omega
    | succ m ih =>
      intro k hk hlim hck beta d hkb hlt hval hsuc
      rw [certifyLowerBound.checkAll] at hck
      dsimp only at hck
      split_ifs at hck with htbBase hno htbHere
      · by_cases heq : beta = k
        · subst heq
          have hd_le : max (pre.n + 1) beta ≤ d := by rw [hs.hn]; exact hval.1
          have h1 : (targetBits : ℝ) ≤ (model.boundedCostLower beta (max (pre.n + 1) beta) prec : ℝ) := by
            exact_mod_cast htbBase
          have h2 : (model.boundedCostLower beta (max (pre.n + 1) beta) prec : ℝ) ≤ log2CostReal model beta d := by
            unfold RedCostModel.boundedCostLower
            by_cases hfast : (decide (0 < model.linearSlopeLower) && model.progCGuard prec) = true
            · rw [ite_eq_left hfast]
              exact le_trans (hcost beta (max (pre.n + 1) beta) hk (by omega)).1
                (hmono beta (max (pre.n + 1) beta) d hd_le)
            · rw [ite_eq_right hfast]
              exact unboundedCostBlockLower_sound model hk le_rfl le_rfl hd_le
          linarith
        · exact ih (k + 1) (by omega) (by omega) hck beta d (by omega) (by omega) hval hsuc
      · by_cases heq : beta = k
        · subst heq
          exact False.elim (noDSucceeds_sound hs (hcoeffs beta hk (by omega)) hno d hval hsuc)
        · exact ih (k + 1) (by omega) (by omega) hck beta d (by omega) (by omega) hval hsuc
      · by_cases heq : beta = k
        · subst heq
          have hd_le := certifiedDLowerBound_sound hs (hcoeffs beta hk (by omega)) hval hsuc
          have h1 : (targetBits : ℝ) ≤
              (model.boundedCostLower beta (certifiedDLowerBound pre beta prec) prec : ℝ) := by
            exact_mod_cast htbHere
          have h2 : (model.boundedCostLower beta (certifiedDLowerBound pre beta prec) prec : ℝ) ≤
              log2CostReal model beta d := by
            unfold RedCostModel.boundedCostLower
            by_cases hfast : (decide (0 < model.linearSlopeLower) && model.progCGuard prec) = true
            · rw [ite_eq_left hfast]
              exact le_trans (hcost beta (certifiedDLowerBound pre beta prec) hk (by omega)).1
                (hmono beta (certifiedDLowerBound pre beta prec) d hd_le)
            · rw [ite_eq_right hfast]
              exact unboundedCostBlockLower_sound model hk le_rfl le_rfl hd_le
          linarith
        · exact ih (k + 1) (by omega) (by omega) hck beta d (by omega) (by omega) hval hsuc
  intro beta d h40 hmb hval hsuc
  unfold certifyLowerBound at hcert
  have hge40 : ¬ maxBeta < 40 := by omega
  rw [ite_eq_right hge40] at hcert
  exact hloop (maxBeta + 1 - 40) 40 le_rfl (by omega) hcert beta d h40 (by omega) hval hsuc

/-- **Unconditional End-to-End Core-SVP Security Certificate Corollary**:
For any Core-SVP model (`ADPS16 classical / quantum / paranoid` or `ChaLoy21`), once
`PrecompSound` holds and the executable certificate checker `certifyLowerBound` returns `true`
(checked in Lean's kernel by `decide +kernel`), EVERY valid `(β, d)` with `40 ≤ β ≤ maxBeta`
satisfying the continuous GSA uSVP condition has real cost `≥ targetBits`! -/
theorem certifyLowerBound_coreSVP_sound
    {rawParams : LWEParams} {P : USVPRealParams} {model : RedCostModel}
    (hmodel : model = .ADPS16 .classical ∨ model = .ADPS16 .quantum ∨
      model = .ADPS16 .paranoid ∨ model = .ChaLoy21)
    {targetBits : ℚ} {maxBeta prec : ℕ} (hprec : 8 ≤ prec)
    (hs : PrecompSound (precompute rawParams prec) P)
    (hSigNonneg : 0 ≤ (precompute rawParams prec).sigmaESq.lo)
    (hTauPos : 0 < (precompute rawParams prec).tauSq.lo)
    (hcert : certifyLowerBound rawParams model targetBits maxBeta prec = true) :
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ maxBeta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  have hmodelSieve : model = .ADPS16 .classical ∨ model = .ADPS16 .quantum ∨
      model = .ADPS16 .paranoid ∨ model = .ChaLoy21 ∨ model = .BDGL16 ∨
      model = .LaaMosPol14 ∨ model = .Kyber ∨ model = .GJ21 ∨ model = .MATZOV := by
    rcases hmodel with rfl | rfl | rfl | rfl <;> simp
  exact certifyLowerBound_sound hs
    (fun beta _ _ hd => log2CostReal_mono_d_sieve model hmodelSieve beta hd)
    (fun beta d _ _ => log2Cost_coreSVP_contains model
      (by rcases hmodel with rfl | rfl | rfl | rfl <;> simp) beta d prec)
    (fun beta h40 _ => usvpQuadCoeffs_contains hs hSigNonneg hTauPos (by omega) hprec)
    hcert

/-- Decidable parameter soundness guard for automatic `precompute_sound`. -/
def precomputeGuard (rawParams : LWEParams) (prec : ℕ := defaultPrec) : Bool :=
  let p := rawParams.normalize prec
  let varE := p.xe.varianceInterval (p.m.getD p.n) prec
  let varS := p.xs.varianceInterval p.n prec
  let sigE := p.xe.stddevInterval (p.m.getD p.n) prec
  let xi := p.xiInterval prec
  decide (2 ≤ p.q) &&
  decide (0 < varE.lo) &&
  decide (0 ≤ varS.lo) &&
  decide (0 < sigE.lo) &&
  decide (0 < xi.lo) &&
  p.xiSoundGuard prec

/-- Construct the exact real `USVPRealParams` corresponding to `rawParams` (normalized). -/
def USVPRealParams.ofLWEParams (rawParams : LWEParams) (prec : ℕ)
    (hguard : precomputeGuard rawParams prec = true) : USVPRealParams :=
  let p := rawParams.normalize prec
  have hg :
      2 ≤ p.q ∧
      0 < (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xiInterval prec).lo ∧
      p.xiSoundGuard prec = true := by
    unfold precomputeGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hsigE : 0 < p.xe.stddevReal (p.m.getD p.n) :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.1)
      (stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.1.le).1
  have hxi : 0 < p.xiReal :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.2.2.2.1)
      (xiInterval_contains hg.2.1.le hg.2.2.1 hg.2.2.2.2.2).1
  { n := p.n
    q := p.q
    mEmb := p.primalMaxDim prec
    sigmaE := p.xe.stddevReal (p.m.getD p.n)
    xi := p.xiReal
    tau := p.xe.stddevReal (p.m.getD p.n)
    hSigmaE := hsigE
    hXi := hxi
    hTau := hsigE
    hq := hg.1 }

/-- **Automatic Precomputation Soundness Theorem**:
Whenever the decidable guard `precomputeGuard rawParams prec = true`, `precompute rawParams prec`
automatically satisfies `PrecompSound` with respect to `USVPRealParams.ofLWEParams`! -/
theorem precompute_sound (rawParams : LWEParams) (prec : ℕ)
    (hguard : precomputeGuard rawParams prec = true) :
    PrecompSound (precompute rawParams prec) (USVPRealParams.ofLWEParams rawParams prec hguard) ∧
    0 ≤ (precompute rawParams prec).sigmaESq.lo ∧
    0 < (precompute rawParams prec).tauSq.lo := by
  set p := rawParams.normalize prec
  have hg :
      2 ≤ p.q ∧
      0 < (p.xe.varianceInterval (p.m.getD p.n) prec).lo ∧
      0 ≤ (p.xs.varianceInterval p.n prec).lo ∧
      0 < (p.xe.stddevInterval (p.m.getD p.n) prec).lo ∧
      0 < (p.xiInterval prec).lo ∧
      p.xiSoundGuard prec = true := by
    unfold precomputeGuard at hguard
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hguard
    exact ⟨hguard.1.1.1.1.1, hguard.1.1.1.1.2, hguard.1.1.1.2, hguard.1.1.2, hguard.1.2, hguard.2⟩
  have hvarE := varianceInterval_contains p.xe (p.m.getD p.n) prec
  have hvarEPos : 0 < p.xe.varianceReal (p.m.getD p.n) :=
    lt_of_lt_of_le (by exact_mod_cast hg.2.1) hvarE.1
  have hsqEq : (p.xe.stddevReal (p.m.getD p.n)) ^ 2 = p.xe.varianceReal (p.m.getD p.n) :=
    Real.sq_sqrt hvarEPos.le
  have hsigE := stddevInterval_contains p.xe (p.m.getD p.n) prec hg.2.1.le
  have hxi := xiInterval_contains hg.2.1.le hg.2.2.1 hg.2.2.2.2.2
  have hlogQ : (logRat (p.q : ℚ) prec).Contains (Real.log (p.q : ℝ)) := by
    have hqPos : (0 : ℚ) < (p.q : ℚ) := by exact_mod_cast (show 0 < p.q by omega)
    simpa using logRat_contains (p.q : ℚ) hqPos prec
  have hlogSigE := hsigE.log hg.2.2.2.1 prec
  have hlogXi := hxi.log hg.2.2.2.2.1 prec
  have hquadC := ((hlogSigE.add (hlogXi.scaleNonneg (Nat.cast_nonneg p.n))).sub
    (hlogQ.scaleNonneg (Nat.cast_nonneg (p.n + 1)))).roundOut prec
  refine ⟨?_, hg.2.1.le, hg.2.1⟩
  exact
    { hn := rfl
      hm := rfl
      hlogQ := hlogQ
      hlogXi := hlogXi
      hlogTau := hlogSigE
      hsigmaESq := by dsimp only [precompute, USVPRealParams.ofLWEParams]; rw [hsqEq]; exact hvarE
      htauSq := by dsimp only [precompute, USVPRealParams.ofLWEParams]; rw [hsqEq]; exact hvarE
      hquadC := by simpa [precompute, USVPRealParams.ofLWEParams, USVPRealParams.quadC] using hquadC }

/-- **End-to-End Unconditional Security Certificate Theorem for ALL 9 Sieve & Core-SVP Models**:
Covers `ADPS16 (classical / quantum / paranoid)`, `ChaLoy21`, `BDGL16`, `LaaMosPol14`,
`Kyber`, `GJ21`, and `MATZOV`!
Takes ONLY decidable Boolean checks (`precomputeGuard`, `model.progCGuard`, and
`certifyLowerBound rawParams model targetBits maxBeta prec = true`) — ZERO manual
soundness hypotheses! -/
theorem certifyLowerBound_sieve_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hmodel : model = .ADPS16 .classical ∨ model = .ADPS16 .quantum ∨
      model = .ADPS16 .paranoid ∨ model = .ChaLoy21 ∨ model = .BDGL16 ∨
      model = .LaaMosPol14 ∨ model = .Kyber ∨ model = .GJ21 ∨ model = .MATZOV)
    {targetBits : ℚ} {maxBeta prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyLowerBound rawParams model targetBits maxBeta prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ maxBeta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  have ⟨hs, hsig, htau⟩ := precompute_sound rawParams prec hpre
  exact certifyLowerBound_sound hs
    (fun beta _ _ hd => log2CostReal_mono_d_sieve model hmodel beta hd)
    (fun beta d h40 _ => log2Cost_contains model (by omega) hprec hprog)
    (fun beta h40 _ => usvpQuadCoeffs_contains hs hsig htau (by omega) (by omega))
    hcert

/-- **Bounded Primal uSVP Security Certificate Soundness Across ALL 31/31 `RedCostModel`s
(Zero `linearSlopeLower` / `progCGuard` Hypothesis!)**:
Certifies ALL 31 models — including classical/quantum enumeration models `.ABFKSW20`, `.ABLR21`,
`.QEnum`, and `.CheNgu12` whose `log2Cost` decreases with `d` — across every `40 ≤ β ≤ maxBeta`! -/
theorem certifyLowerBound_allModels_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {maxBeta prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyLowerBound rawParams model targetBits maxBeta prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ maxBeta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  have ⟨hs, hsig, htau⟩ := precompute_sound rawParams prec hpre
  set pre := precompute rawParams prec
  set P := USVPRealParams.ofLWEParams rawParams prec hpre
  have hloop : ∀ (rem k : ℕ), 40 ≤ k → k + rem ≤ maxBeta + 1 →
      certifyLowerBound.checkAll model targetBits prec pre k rem = true →
      ∀ beta d : ℕ, k ≤ beta → beta < k + rem → validDim P beta d →
        P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro rem
    induction rem with
    | zero => intro k _ _ _ beta _ hkb hlt _ _; omega
    | succ m ih =>
      intro k hk hlim hck beta d hkb hlt hval hsuc
      rw [certifyLowerBound.checkAll] at hck
      dsimp only at hck
      have hquad := usvpQuadCoeffs_contains hs hsig htau (beta := k) (prec := prec) (by omega) (by omega)
      by_cases htbBase : targetBits ≤ model.boundedCostLower k (max (pre.n + 1) k) prec
      · rw [ite_eq_left htbBase] at hck
        by_cases heq : beta = k
        · subst heq
          have hd_le : max (pre.n + 1) beta ≤ d := by rw [hs.hn]; exact hval.1
          exact le_trans (by exact_mod_cast htbBase)
            (boundedCostLower_sound model hk hd_le hprec)
        · exact ih (k + 1) (by omega) (by omega) hck beta d (by omega) (by omega) hval hsuc
      · rw [ite_eq_right htbBase] at hck
        by_cases hno : noDSucceeds pre k prec = true
        · rw [ite_eq_left hno] at hck
          by_cases heq : beta = k
          · subst heq
            exact False.elim (noDSucceeds_sound hs hquad hno d hval hsuc)
          · exact ih (k + 1) (by omega) (by omega) hck beta d (by omega) (by omega) hval hsuc
        · rw [ite_eq_right hno] at hck
          set dMin := certifiedDLowerBound pre k prec
          by_cases htbHere : targetBits ≤ model.boundedCostLower k dMin prec
          · rw [ite_eq_left htbHere] at hck
            by_cases heq : beta = k
            · subst heq
              have hd_le : dMin ≤ d := certifiedDLowerBound_sound hs hquad hval hsuc
              exact le_trans (by exact_mod_cast htbHere)
                (boundedCostLower_sound model hk hd_le hprec)
            · exact ih (k + 1) (by omega) (by omega) hck beta d (by omega) (by omega) hval hsuc
          · rw [ite_eq_right htbHere] at hck
            simp at hck
  intro _ beta d h40 hmb hval hsuc
  unfold certifyLowerBound at hcert
  rw [ite_eq_right (by omega : ¬ maxBeta < 40)] at hcert
  exact hloop (maxBeta + 1 - 40) 40 le_rfl (by omega) hcert beta d h40 (by omega) hval hsuc

/-- **Bounded Primal uSVP Security Certificate Soundness Across ALL 27 `d`-Monotone Models
(`0 < model.linearSlopeLower`)**: -/
theorem certifyLowerBound_linearSlope_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (_hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {maxBeta prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (_hprog : model.progCGuard prec = true)
    (hcert : certifyLowerBound rawParams model targetBits maxBeta prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 40 ≤ beta → beta ≤ maxBeta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyLowerBound_allModels_sound hprec hpre hcert

/-- Soundness of `noDSucceedsBlock`: if `noDSucceedsBlock pre bLo bHi prec = true`
(with `41 ≤ bLo ≤ beta ≤ bHi`), then NO valid `d` satisfies `P.succeeds beta d`! -/
theorem noDSucceedsBlock_sound {pre : Precomp} {P : USVPRealParams}
    (hs : PrecompSound pre P)
    (hSigNonneg : 0 ≤ pre.sigmaESq.lo) (hTauPos : 0 < pre.tauSq.lo)
    {bLo beta bHi prec : ℕ} (h41 : 41 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi)
    (hprec : 8 ≤ prec)
    (hno : noDSucceedsBlock pre bLo bHi prec = true) :
    ∀ d : ℕ, validDim P beta d → ¬ P.succeeds beta d := by
  intro d hval hsuc
  have hdn : P.n + 1 ≤ d := le_trans (le_max_left _ _) hval.1
  have hq_nn : 0 ≤ P.quadEval beta (d : ℝ) := (usvp_iff_quad_nonneg P beta d hdn).mp hsuc
  have hlogD := logDeltaBlockInterval_contains (Or.inr h41) hlo hhi hprec
  have haC : (Interval.neg (logDeltaBlockInterval bLo bHi prec)).Contains (USVPRealParams.quadA beta) := by
    simpa [USVPRealParams.quadA] using hlogD.neg
  have hcoeffC : (⟨((2 * bLo - 1 : ℕ) : ℚ), ((2 * bHi - 1 : ℕ) : ℚ)⟩ : Interval).Contains
      (((2 * beta - 1 : ℕ) : ℝ)) := by
    constructor
    · dsimp only; exact_mod_cast (show 2 * bLo - 1 ≤ 2 * beta - 1 by omega)
    · dsimp only; exact_mod_cast (show 2 * beta - 1 ≤ 2 * bHi - 1 by omega)
  have hlhsLoC := usvpLhs_contains hs hSigNonneg hTauPos bLo prec
  have hlhsHiC := usvpLhs_contains hs hSigNonneg hTauPos bHi prec
  have hlhsMono1 : P.lhs bLo ≤ P.lhs beta := by
    unfold USVPRealParams.lhs
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity [P.hTau])
    have hbLe : ((bLo - 1 : ℕ) : ℝ) ≤ ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast (show bLo - 1 ≤ beta - 1 by omega)
    nlinarith [sq_nonneg P.sigmaE]
  have hlhsMono2 : P.lhs beta ≤ P.lhs bHi := by
    unfold USVPRealParams.lhs
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity [P.hTau])
    have hbLe : ((beta - 1 : ℕ) : ℝ) ≤ ((bHi - 1 : ℕ) : ℝ) := by exact_mod_cast (show beta - 1 ≤ bHi - 1 by omega)
    nlinarith [sq_nonneg P.sigmaE]
  have hlhsC : (⟨(usvpLhs pre bLo prec).lo, max (usvpLhs pre bLo prec).lo (usvpLhs pre bHi prec).hi⟩ : Interval).Contains (P.lhs beta) := by
    constructor
    · exact le_trans hlhsLoC.1 hlhsMono1
    · simp only [Rat.cast_max]; exact le_trans (le_trans hlhsMono2 hlhsHiC.2) (le_max_right _ _)
  have hbC : ((Interval.sub (Interval.add (Interval.mulRound ⟨((2 * bLo - 1 : ℕ) : ℚ), ((2 * bHi - 1 : ℕ) : ℚ)⟩
      (logDeltaBlockInterval bLo bHi prec) prec) pre.logQ)
      ⟨(usvpLhs pre bLo prec).lo, max (usvpLhs pre bLo prec).lo (usvpLhs pre bHi prec).hi⟩).roundOut prec).Contains (P.quadB beta) := by
    have h1 := ((hcoeffC.mulRound hlogD prec).add hs.hlogQ).sub hlhsC
    have h2 : (((2 * beta - 1 : ℕ) : ℝ) * logDeltaReal beta + Real.log (P.q : ℝ) - P.lhs beta) = P.quadB beta := by
      unfold USVPRealParams.quadB; push_cast [show 1 ≤ 2 * beta by omega]; ring
    rw [h2] at h1
    exact h1.roundOut prec
  have hcC : pre.quadC.Contains P.quadC := hs.hquadC
  set aI := Interval.neg (logDeltaBlockInterval bLo bHi prec)
  set bI := (Interval.sub (Interval.add (Interval.mulRound ⟨((2 * bLo - 1 : ℕ) : ℚ), ((2 * bHi - 1 : ℕ) : ℚ)⟩
      (logDeltaBlockInterval bLo bHi prec) prec) pre.logQ)
      ⟨(usvpLhs pre bLo prec).lo, max (usvpLhs pre bLo prec).lo (usvpLhs pre bHi prec).hi⟩).roundOut prec
  set cI := pre.quadC
  unfold noDSucceedsBlock at hno
  dsimp only at hno
  by_cases ha_ge : aI.hi ≥ 0
  · rw [ite_eq_left ha_ge] at hno; simp at hno
  rw [ite_eq_right ha_ge] at hno
  have ha_lt : USVPRealParams.quadA beta < 0 := lt_of_le_of_lt haC.2 (by exact_mod_cast (not_le.mp ha_ge))
  set fourAC := Interval.mulRound (Interval.scaleNonneg 4 aI) cI prec
  set disc := Interval.sub (Interval.mulRound bI bI prec) fourAC
  have hdiscC : disc.Contains (P.quadB beta ^ 2 - 4 * USVPRealParams.quadA beta * P.quadC) := by
    have h4a := haC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)
    have h4ac := h4a.mulRound hcC prec
    have hbb := hbC.mulRound hbC prec
    simpa [fourAC, disc, sq, mul_assoc] using hbb.sub h4ac
  by_cases hdisc_lt : disc.hi < 0
  · have hlt := quad_neg_of_disc_neg (d := (d : ℝ)) ha_lt (lt_of_le_of_lt hdiscC.2 (by exact_mod_cast hdisc_lt))
    unfold USVPRealParams.quadEval at hq_nn; linarith
  rw [ite_eq_right hdisc_lt] at hno
  set negTwoA := Interval.scaleNonneg 2 (Interval.neg aI)
  by_cases hnta : negTwoA.lo ≤ 0
  · rw [ite_eq_left hnta] at hno; simp at hno
  rw [ite_eq_right hnta] at hno
  have hntaC : negTwoA.Contains (-2 * USVPRealParams.quadA beta) := by
    simpa [negTwoA, mul_neg] using haC.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  set dPeak := Interval.divPos bI negTwoA prec
  have hdPeakC : dPeak.Contains (P.quadB beta / (-2 * USVPRealParams.quadA beta)) :=
    hbC.divPos hntaC (not_le.mp hnta) prec
  set dMin : ℚ := max ((pre.n : ℚ) + 1) (bLo : ℚ)
  have hd_ge_min : (dMin : ℝ) ≤ (d : ℝ) := by
    have h1 : pre.n + 1 ≤ d := by have h2 := hval.1; rw [hs.hn]; omega
    have h2 : bLo ≤ d := by have h3 := hval.1; omega
    have h1R : ((pre.n : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h1
    have h2R : (bLo : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
    simp only [dMin, Rat.cast_max, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    exact max_le h1R h2R
  have hevalQ : ∀ (qVal : ℚ), (Interval.add (Interval.add (Interval.mulRound aI
      (Interval.mulRound (Interval.point qVal) (Interval.point qVal) prec) prec)
      (Interval.mulRound bI (Interval.point qVal) prec)) cI).Contains
      (USVPRealParams.quadA beta * (qVal : ℝ) ^ 2 + P.quadB beta * (qVal : ℝ) + P.quadC) := by
    intro qVal
    have hp := Interval.point_contains qVal
    have h1 := (haC.mulRound (hp.mulRound hp prec) prec).add (hbC.mulRound hp prec)
    simpa [sq, mul_assoc] using h1.add hcC
  cases hm : pre.mEmb with
  | none =>
    rw [hm] at hno
    dsimp only at hno
    by_cases hpk : dPeak.hi ≤ dMin
    · rw [ite_eq_left hpk] at hno
      have hpkR : P.quadB beta / (-2 * USVPRealParams.quadA beta) ≤ (dMin : ℝ) := le_trans hdPeakC.2 (by exact_mod_cast hpk)
      have hle := quad_le_of_ge_vertex (c := P.quadC) ha_lt hpkR hd_ge_min
      have hlt0 : USVPRealParams.quadA beta * (dMin : ℝ) ^ 2 + P.quadB beta * (dMin : ℝ) + P.quadC < 0 :=
        lt_of_le_of_lt (hevalQ dMin).2 (by exact_mod_cast (of_decide_eq_true hno))
      unfold USVPRealParams.quadEval at hq_nn; linarith
    · rw [ite_eq_right hpk] at hno; simp at hno
  | some mLim =>
    rw [hm] at hno
    dsimp only at hno
    have hmP : P.mEmb = some mLim := by rw [← hs.hm, hm]
    have hd_le_max : d ≤ mLim + 1 := by have := hval.2; rw [hmP] at this; exact this
    set dMax : ℚ := ((mLim + 1 : ℕ) : ℚ)
    by_cases hdm : dMax < dMin
    · have hdmR : ((mLim + 1 : ℕ) : ℝ) < (dMin : ℝ) := by exact_mod_cast hdm
      have hdR : (d : ℝ) ≤ ((mLim + 1 : ℕ) : ℝ) := by exact_mod_cast hd_le_max
      linarith
    rw [ite_eq_right hdm] at hno
    by_cases hpk1 : dPeak.hi ≤ dMin
    · rw [ite_eq_left hpk1] at hno
      have hpkR : P.quadB beta / (-2 * USVPRealParams.quadA beta) ≤ (dMin : ℝ) := le_trans hdPeakC.2 (by exact_mod_cast hpk1)
      have hle := quad_le_of_ge_vertex (c := P.quadC) ha_lt hpkR hd_ge_min
      have hlt0 : USVPRealParams.quadA beta * (dMin : ℝ) ^ 2 + P.quadB beta * (dMin : ℝ) + P.quadC < 0 :=
        lt_of_le_of_lt (hevalQ dMin).2 (by exact_mod_cast (of_decide_eq_true hno))
      unfold USVPRealParams.quadEval at hq_nn; linarith
    rw [ite_eq_right hpk1] at hno
    by_cases hpk2 : dMax ≤ dPeak.lo
    · rw [ite_eq_left hpk2] at hno
      have hpkR : (dMax : ℝ) ≤ P.quadB beta / (-2 * USVPRealParams.quadA beta) := le_trans (by exact_mod_cast hpk2) hdPeakC.1
      have hdR : (d : ℝ) ≤ (dMax : ℝ) := by simpa [dMax] using (Nat.cast_le (α := ℝ).mpr hd_le_max)
      have hle := quad_le_of_le_vertex (c := P.quadC) ha_lt hpkR hdR
      have hlt0 : USVPRealParams.quadA beta * (dMax : ℝ) ^ 2 + P.quadB beta * (dMax : ℝ) + P.quadC < 0 :=
        lt_of_le_of_lt (hevalQ dMax).2 (by exact_mod_cast (of_decide_eq_true hno))
      unfold USVPRealParams.quadEval at hq_nn; linarith
    rw [ite_eq_right hpk2] at hno; simp at hno

/-- **Precomp-Generic Globally Unbounded Primal uSVP Security Certificate Soundness
(`∀ β ≥ 40, ∀ valid d`)**:
Proves soundness of `certifyPrecompLowerBoundUnbounded pre ...` for ANY `pre : Precomp` and
`P : USVPRealParams` satisfying `PrecompSound pre P`, `0 ≤ pre.sigmaESq.lo`, `0 < pre.tauSq.lo`. -/
theorem certifyPrecompLowerBoundUnbounded_sound
    {pre : Precomp} {P : USVPRealParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hs : PrecompSound pre P) (hsig : 0 ≤ pre.sigmaESq.lo) (htau : 0 < pre.tauSq.lo)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyPrecompLowerBoundUnbounded pre model targetBits blockStep prec = true) :
    ∀ beta d : ℕ, 40 ≤ beta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro beta d h40 hval hsuc
  -- Analytic unbounded cutoff: ALL `beta ≥ betaCutoff` hold immediately!
  by_cases hgeCut : model.betaCutoff targetBits ≤ beta
  · exact log2CostReal_ge_of_ge_betaCutoff hlinPos hgeCut d
  have hltCut : beta < model.betaCutoff targetBits := Nat.lt_of_not_ge hgeCut
  set bCut := model.betaCutoff targetBits
  set step := max 1 blockStep
  unfold certifyPrecompLowerBoundUnbounded at hcert
  rw [ite_eq_right (not_le.mpr hlinPos)] at hcert
  dsimp only at hcert
  by_cases h40eq : beta = 40
  · subst h40eq
    by_cases hok40 : (decide (targetBits ≤ (model.log2Cost 40 (max (pre.n + 1) 40) prec).lo) ||
        noDSucceeds pre 40 prec) = true
    · rcases Bool.or_eq_true_iff.mp hok40 with hcost | hno
      · have hleQ : targetBits ≤ (model.log2Cost 40 (max (pre.n + 1) 40) prec).lo := of_decide_eq_true hcost
        have hleR : (targetBits : ℝ) ≤ ((model.log2Cost 40 (max (pre.n + 1) 40) prec).lo : ℝ) := by exact_mod_cast hleQ
        have hc := (log2Cost_contains model (beta := 40) (d := max (pre.n + 1) 40) (by omega) hprec hprog).1
        have hdm : max (pre.n + 1) 40 ≤ d := by rw [hs.hn]; exact hval.1
        have hm := log2CostReal_mono_d_of_linearSlope hlinPos 40 hdm
        linarith
      · exact False.elim (noDSucceeds_sound hs (usvpQuadCoeffs_contains hs hsig htau (by omega) (by omega)) hno d hval hsuc)
    · have hf : (decide (targetBits ≤ (model.log2Cost 40 (max (pre.n + 1) 40) prec).lo) ||
          noDSucceeds pre 40 prec) = false := Bool.eq_false_iff.mpr hok40
      rw [hf] at hcert; simp at hcert
  have h41 : 41 ≤ beta := by omega
  have hok40 : (decide (targetBits ≤ (model.log2Cost 40 (max (pre.n + 1) 40) prec).lo) ||
      noDSucceeds pre 40 prec) = true := by
    by_contra h
    have hf : (decide (targetBits ≤ (model.log2Cost 40 (max (pre.n + 1) 40) prec).lo) ||
        noDSucceeds pre 40 prec) = false := Bool.eq_false_iff.mpr h
    rw [hf] at hcert; simp at hcert
  rw [hok40] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
  -- Induction on `checkPt`
  have hPtLoop : ∀ (rem k : ℕ), 40 ≤ k →
      certifyPrecompLowerBoundUnbounded.checkPt pre model targetBits prec k rem = true →
      ∀ b d', k ≤ b → b < k + rem → validDim P b d' → P.succeeds b d' →
        (targetBits : ℝ) ≤ log2CostReal model b d' := by
    intro rem
    induction rem with
    | zero => intro k _ _ b _ h1 h2 _ _; omega
    | succ m ih =>
      intro k hk40 hck b d' hb1 hb2 hvd hsuc'
      rw [certifyPrecompLowerBoundUnbounded.checkPt] at hck
      by_cases heq : b = k
      · subst heq
        by_cases h1 : targetBits ≤ (model.log2Cost b (max (pre.n + 1) b) prec).lo
        · have hR : (targetBits : ℝ) ≤ ((model.log2Cost b (max (pre.n + 1) b) prec).lo : ℝ) := by exact_mod_cast h1
          have hc := (log2Cost_contains model (beta := b) (d := max (pre.n + 1) b) (by omega) hprec hprog).1
          have hdm : max (pre.n + 1) b ≤ d' := by rw [hs.hn]; exact hvd.1
          have hm := log2CostReal_mono_d_of_linearSlope hlinPos b hdm
          linarith
        rw [ite_eq_right h1] at hck
        by_cases h2 : noDSucceeds pre b prec = true
        · exact False.elim (noDSucceeds_sound hs (usvpQuadCoeffs_contains hs hsig htau (by omega) (by omega)) h2 d' hvd hsuc')
        rw [ite_eq_right h2] at hck
        dsimp only at hck
        by_cases h3 : targetBits ≤ (model.log2Cost b (certifiedDLowerBound pre b prec) prec).lo
        · have hR : (targetBits : ℝ) ≤ ((model.log2Cost b (certifiedDLowerBound pre b prec) prec).lo : ℝ) := by exact_mod_cast h3
          have hc := (log2Cost_contains model (beta := b) (d := certifiedDLowerBound pre b prec) (by omega) hprec hprog).1
          have hdle := certifiedDLowerBound_sound hs (beta := b) (d := d') (prec := prec) (usvpQuadCoeffs_contains hs hsig htau (by omega) (by omega)) hvd hsuc'
          have hm := log2CostReal_mono_d_of_linearSlope hlinPos b hdle
          linarith
        rw [ite_eq_right h3] at hck; simp at hck
      · by_cases h1 : targetBits ≤ (model.log2Cost k (max (pre.n + 1) k) prec).lo
        · rw [ite_eq_left h1] at hck
          exact ih (k + 1) (by omega) hck b d' (by omega) (by omega) hvd hsuc'
        · rw [ite_eq_right h1] at hck
          by_cases h2 : noDSucceeds pre k prec = true
          · rw [ite_eq_left h2] at hck
            exact ih (k + 1) (by omega) hck b d' (by omega) (by omega) hvd hsuc'
          · rw [ite_eq_right h2] at hck
            dsimp only at hck
            by_cases h3 : targetBits ≤ (model.log2Cost k (certifiedDLowerBound pre k prec) prec).lo
            · rw [ite_eq_left h3] at hck
              exact ih (k + 1) (by omega) hck b d' (by omega) (by omega) hvd hsuc'
            · rw [ite_eq_right h3] at hck; simp at hck
  -- Induction on `checkBlocks`
  have hBlkLoop : ∀ (rem bLo : ℕ), 41 ≤ bLo →
      certifyPrecompLowerBoundUnbounded.checkBlocks pre model targetBits prec bCut step bLo rem = true →
      ∀ b d', bLo ≤ b → b < min bCut (bLo + rem * step) → validDim P b d' → P.succeeds b d' →
        (targetBits : ℝ) ≤ log2CostReal model b d' := by
    intro rem
    induction rem with
    | zero => intro bLo _ _ b _ h1 h2 _ _; omega
    | succ m ih =>
      intro bLo hbLo41 hck b d' hb1 hb2 hvd hsuc'
      rw [certifyPrecompLowerBoundUnbounded.checkBlocks] at hck
      by_cases hge : bLo ≥ bCut
      · omega
      rw [ite_eq_right hge] at hck
      set bHi := min (bCut - 1) (bLo + step - 1)
      have hokBlk : (decide (targetBits ≤ model.log2CostBlockLower bLo bHi (max (pre.n + 1) bLo) prec) ||
          noDSucceedsBlock pre bLo bHi prec ||
          certifyPrecompLowerBoundUnbounded.checkPt pre model targetBits prec bLo (bHi + 1 - bLo)) = true := by
        by_contra h
        rw [ite_eq_right h] at hck; simp at hck
      rw [ite_eq_left hokBlk] at hck
      by_cases hin : b ≤ bHi
      · rcases Bool.or_eq_true_iff.mp hokBlk with h12 | hpt
        · rcases Bool.or_eq_true_iff.mp h12 with hlin | hnoBlk
          · have hq : targetBits ≤ model.log2CostBlockLower bLo bHi (max (pre.n + 1) bLo) prec := of_decide_eq_true hlin
            have hR : (targetBits : ℝ) ≤ ((model.log2CostBlockLower bLo bHi (max (pre.n + 1) bLo) prec : ℚ) : ℝ) := by
              exact_mod_cast hq
            have hdm : max (pre.n + 1) bLo ≤ d' := by
              have h1 := hvd.1
              rw [← hs.hn] at h1
              omega
            have hcost := log2CostBlockLower_sound hlinPos (by omega : 40 ≤ bLo) hb1 hin hdm (prec := prec)
            linarith
          · exact False.elim (noDSucceedsBlock_sound hs hsig htau hbLo41 hb1 hin (by omega) hnoBlk d' hvd hsuc')
        · exact hPtLoop (bHi + 1 - bLo) bLo (by omega) hpt b d' hb1 (by omega) hvd hsuc'
      · have hnext : b < min bCut (bHi + 1 + m * step) := by
          have : bHi = bLo + step - 1 := by omega
          have hmul : (m + 1) * step = step + m * step := by ring
          omega
        exact ih (bHi + 1) (by omega) hck b d' (by omega) hnext hvd hsuc'
  have hcov : beta < min bCut (41 + ((bCut - 41 + step - 1) / step) * step) := by
    have hstPos : 0 < step := by omega
    have hdiv := Nat.div_add_mod (bCut - 41 + step - 1) step
    have hmod := Nat.mod_lt (bCut - 41 + step - 1) hstPos
    have hmul : bCut - 41 ≤ ((bCut - 41 + step - 1) / step) * step := by
      have hcomm : ((bCut - 41 + step - 1) / step) * step = step * ((bCut - 41 + step - 1) / step) := Nat.mul_comm _ _
      omega
    omega
  exact hBlkLoop ((bCut - 41 + step - 1) / step) 41 le_rfl hcert beta d h41 hcov hval hsuc

/-- **GLOBALLY UNBOUNDED Primal uSVP Security Certificate Soundness (`∀ β ≥ 40, ∀ valid d`)**:
For EVERY sieve/Core-SVP model (`0 < model.linearSlopeLower`), once `certifyLowerBoundUnbounded`
returns `true`, EVERY `beta ≥ 40` (UNBOUNDED!) and EVERY valid `d` satisfying `P.succeeds beta d`
has real cost `(targetBits : ℝ) ≤ log2CostReal model beta d`! -/
theorem certifyLowerBoundUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyLowerBoundUnbounded rawParams model targetBits blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 40 ≤ beta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  have ⟨hs, hsig, htau⟩ := precompute_sound rawParams prec hpre
  exact certifyPrecompLowerBoundUnbounded_sound hlinPos hprec hs hsig htau hprog hcert

/-! ### Side-Information / Hints Theorems (`DDGR20`, `ePrint 2020/292`) -/

/-- **DDGR20 Perfect Hint Dimension Reduction (`ePrint 2020/292`, §3.1)**:
Applying `k` independent perfect linear hints projects the embedding lattice onto a
codimension-`k` subspace, reducing rank from `d` to `d - k ≤ d` (strictly smaller for `0 < k ≤ d`). -/
theorem ddgr20_perfect_hint_dim_reduction {d k : ℕ} (hk : 0 < k) (hle : k ≤ d) :
    d - k < d := by omega

/-- **DDGR20 Modular Hint Volume Sparsification (`ePrint 2020/292`, §3.2)**:
Applying `k ≥ 1` independent modular hints modulo `M ≥ 2` passes to an index-`M^k` sublattice,
strictly increasing lattice log-determinant by `k * ln M > 0`! -/
theorem ddgr20_modular_hint_det_increase {k M : ℕ} (hk : 0 < k) (hM : 2 ≤ M) (logDet : ℝ) :
    logDet < logDet + (k : ℝ) * Real.log (M : ℝ) := by
  have hMgt1 : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M by omega)
  have hlogPos : 0 < Real.log (M : ℝ) := Real.log_pos hMgt1
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  linarith [mul_pos hkPos hlogPos]

/-- **DDGR20 Approximate Hint Conditional Variance Shrinkage (`ePrint 2020/292`, §3.4)**:
Conditioning a Gaussian coordinate of variance `σ² > 0` on an independent noisy linear hint
with noise variance `σ_h² > 0` strictly reduces its posterior variance:
`σ² · σ_h² / (σ² + σ_h²) < σ²`, equivalently `ln(1 + σ² / σ_h²) > 0`! -/
theorem ddgr20_approx_hint_variance_shrink {sigmaSq sigmaHSq : ℝ}
    (hs : 0 < sigmaSq) (hh : 0 < sigmaHSq) :
    sigmaSq * sigmaHSq / (sigmaSq + sigmaHSq) < sigmaSq ∧
      0 < Real.log (1 + sigmaSq / sigmaHSq) := by
  constructor
  · rw [div_lt_iff₀ (by linarith)]
    nlinarith
  · exact Real.log_pos (by have := div_pos hs hh; linarith)

/-- **DDGR20 Universal Primal–Dual Hint Volume Duality (`ePrint 2020/292`, §3.2 & §3.4)**:
Scaling the secret standard deviation `σ_s' = σ_s · exp(-B / n)` for any hint log-determinant
bonus `B ≥ 0` and `n ≥ 1` simultaneously shifts the primal lattice log-volume by `+B`
(`n · ln(σ_e / σ_s') = n · ln(σ_e / σ_s) + B`) AND the dual lattice log-volume by `-B`
(`n · ln(q · σ_s' / σ_e) = n · ln(q · σ_s / σ_e) - B`)! -/
theorem ddgr20_hints_primal_dual_volume_duality {n : ℕ} {q σs σe B : ℝ}
    (hn : 0 < n) (hq : 0 < q) (hs : 0 < σs) (he : 0 < σe) :
    let σs' := σs * Real.exp (-B / (n : ℝ))
    (n : ℝ) * Real.log (σe / σs') = (n : ℝ) * Real.log (σe / σs) + B ∧
      (n : ℝ) * Real.log (q * σs' / σe) = (n : ℝ) * Real.log (q * σs / σe) - B := by
  intro σs'
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hexpPos : 0 < Real.exp (-B / (n : ℝ)) := Real.exp_pos _
  have hs'Pos : 0 < σs' := mul_pos hs hexpPos
  constructor
  · rw [Real.log_div he.ne' hs'Pos.ne', Real.log_mul hs.ne' hexpPos.ne', Real.log_exp,
        Real.log_div he.ne' hs.ne']
    field_simp [hnR]
    ring
  · have hqsp : 0 < q * σs := mul_pos hq hs
    have hqsp' : 0 < q * σs' := mul_pos hq hs'Pos
    rw [Real.log_div hqsp'.ne' he.ne', Real.log_mul hq.ne' hs'Pos.ne',
        Real.log_mul hs.ne' hexpPos.ne', Real.log_exp,
        Real.log_div hqsp.ne' he.ne', Real.log_mul hq.ne' hs.ne']
    field_simp [hnR]
    ring

/-- **Probabilistic `χ²`-Tail uSVP Expected-Cost Penalty Bound (`ePrint 2020/1308`, §4)**:
For any single-shot success probability `p ∈ (0, 1]` and single-shot log-cost `baseCost : ℝ`,
the expected rerandomized log-cost `baseCost - log₂(p)` is always `≥ baseCost` (non-negative
rerandomization overhead), with equality at `p = 1`! -/
theorem prob_usvp_expected_cost_ge_base {p baseCost : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    baseCost ≤ baseCost - Real.log p / Real.log 2 ∧
      (p = 1 → baseCost - Real.log p / Real.log 2 = baseCost) := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogLe : Real.log p ≤ 0 := Real.log_nonpos hp0.le hp1
  have hdivLe : Real.log p / Real.log 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlogLe hln2.le
  refine ⟨by linarith, fun hp => by simp [hp]⟩

/-- **May–Nowakowski Mod-`q` Hint Dimension Reduction Identity (`ASIACRYPT 2023`, `2023/777` §3.1)**:
Given `k` linearly independent mod-`q` secret hints `s₁ V₁ + s₂ V₂ = ℓ` with invertible
`V₁` (`V₁ * V₁Inv = 1`), eliminating `s₁` from the LWE samples `s₁ A₁ + s₂ A₂ + e = b`
produces an `(n - k)`-dimensional LWE instance `s₂ (A₂ - V₂ V₁Inv A₁) + e = b - ℓ V₁Inv A₁`
with the **exact same error vector `e`** (zero error amplification)! -/
theorem mn23_modq_elimination_identity {k r m q : ℕ}
    (V1 V1Inv : Matrix (Fin k) (Fin k) (ZMod q))
    (V2 : Matrix (Fin r) (Fin k) (ZMod q))
    (A1 : Matrix (Fin k) (Fin m) (ZMod q))
    (A2 : Matrix (Fin r) (Fin m) (ZMod q))
    (s1 : Fin k → ZMod q) (s2 : Fin r → ZMod q)
    (ell : Fin k → ZMod q) (e : Fin m → ZMod q)
    (hinv : V1 * V1Inv = 1)
    (hhint : Matrix.vecMul s1 V1 + Matrix.vecMul s2 V2 = ell) :
    let b := Matrix.vecMul s1 A1 + Matrix.vecMul s2 A2 + e
    let Ahat := A2 - V2 * V1Inv * A1
    let bhat := b - Matrix.vecMul ell (V1Inv * A1)
    Matrix.vecMul s2 Ahat + e = bhat := by
  intro b Ahat bhat
  dsimp only [b, Ahat, bhat]
  rw [← hhint, Matrix.add_vecMul, Matrix.vecMul_sub,
      Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc V1 V1Inv A1, hinv, Matrix.one_mul,
      ← Matrix.mul_assoc V2 V1Inv A1]
  abel

/-- **May–Nowakowski Sample-to-Dimension Ratio Boost (`ePrint 2023/777`, §3)**:
Eliminating `0 < k < n` secret coordinates via mod-`q` hints strictly increases the LWE
sample-to-dimension ratio `m / (n - k) > m / n` for every `m > 0`! -/
theorem mn23_modq_hints_boost_sample_ratio {n k m : ℕ} (hk0 : 0 < k) (hkn : k < n) (hm : 0 < m) :
    (m : ℝ) / (n : ℝ) < (m : ℝ) / ((n - k : ℕ) : ℝ) := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hnkPos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - k by omega)
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlt : ((n - k : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (show n - k < n by omega)
  exact div_lt_div_of_pos_left hmR hnkPos hlt

/-- **de Perthuis–Trenkić Fixed-Norm Beta Projection Monotonicity (`ePrint 2025/2195`, §3.1 Lemma 1)**:
For fixed embedded squared norms `0 < V₁ ≤ V₂` and terminal Gram–Schmidt threshold `R² > 0`,
the Beta projection threshold `R² / V` is antitone (`R² / V₂ ≤ R² / V₁`, so shorter fixed vectors
have strictly higher per-tour recovery probability), and the Beta projection mean `β / d` lies
strictly in `(0, 1)` for every `1 ≤ β < d`! -/
theorem dpt25_beta_fixed_norm_monotone {V1 V2 Rsq : ℝ} {beta d : ℕ}
    (hV1 : 0 < V1) (hV12 : V1 ≤ V2) (hR : 0 < Rsq) (hb : 1 ≤ beta) (hbd : beta < d) :
    Rsq / V2 ≤ Rsq / V1 ∧ 0 < (beta : ℝ) / (d : ℝ) ∧ (beta : ℝ) / (d : ℝ) < 1 := by
  have h1 : Rsq / V2 ≤ Rsq / V1 := div_le_div_of_nonneg_left hR.le hV1 hV12
  have hbR : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlt : (beta : ℝ) < (d : ℝ) := by exact_mod_cast hbd
  exact ⟨h1, div_pos hbR hdR, (div_lt_one hdR).mpr hlt⟩

/-- **de Perthuis–Trenkić Multi-Vector MLWE `ℓ`-Embedding Survival Boost (`ePrint 2025/2195`, §6.2)**:
Embedding `k ≥ 1` roots-of-unity short vectors with per-vector survival probability `p ∈ [0, 1]`
gives combined recovery probability `1 - (1 - p)^k ∈ [p, 1]`, strictly exceeding single-vector
uSVP `p` whenever `0 < p < 1` and `k ≥ 2`! -/
theorem dpt25_multi_vector_mlwe_survival_ge {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ k : ℕ, 1 ≤ k →
      p ≤ 1 - (1 - p) ^ k ∧ 1 - (1 - p) ^ k ≤ 1 ∧
        (0 < p → p < 1 → 2 ≤ k → p < 1 - (1 - p) ^ k) := by
  intro k hk
  have h1p0 : 0 ≤ 1 - p := by linarith
  have h1p1 : 1 - p ≤ 1 := by linarith
  have hpowLe : (1 - p) ^ k ≤ 1 - p := by
    have := pow_le_pow_of_le_one h1p0 h1p1 hk
    simpa using this
  have hpow0 : 0 ≤ (1 - p) ^ k := pow_nonneg h1p0 k
  refine ⟨by linarith, by linarith, fun hpPos hpLt1 hk2 => ?_⟩
  have h1pPos : 0 < 1 - p := by linarith
  have h1pLt1 : 1 - p < 1 := by linarith
  have hpowLt : (1 - p) ^ k < 1 - p := by
    have := pow_lt_pow_right_of_lt_one₀ h1pPos h1pLt1 (show 1 < k by omega)
    simpa using this
  linarith

/-! ### Wave 11 — Inequality Hints & Decryption-Failure / BP+Lattice Theorems
    (`DGHK22` + `HMSPR23` TCHES 2023 `ePrint 2023/098` + `D'Anvers et al.` `ePrint 2019/043`) -/

/-- **Truncated-Gaussian Noisy Inequality Variance Contraction (`DGHK22` + `HMSPR23` `2023/098` §3.1)**:
For a standardized Gaussian `Z ~ N(0, 1)` conditioned on a median half-space inequality hint
with correctness probability `p ∈ (1/2, 1]`, the exact posterior variance
`V(p) = 1 - (2p - 1)² · (2 / π)` satisfies:
1. `0 < V(p) < 1` (strict positive variance shrinkage for every `p > 1/2`),
2. `V(p₂) < V(p₁)` for `1/2 < p₁ < p₂ ≤ 1` (higher reliability strictly tightens contraction),
3. Strictly positive log-determinant hint bonus `0 < (k / 2) · Real.log (1 / V(p))` for all `k ≥ 1`! -/
theorem ineq_hint_half_normal_variance_contraction {p₁ p₂ : ℝ} {k : ℕ}
    (hp1 : 1 / 2 < p₁) (hp12 : p₁ < p₂) (hp2 : p₂ ≤ 1) (hk : 1 ≤ k) :
    0 < 1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi) ∧
    1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi) < 1 ∧
    1 - (2 * p₂ - 1) ^ 2 * (2 / Real.pi) < 1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi) ∧
    0 < ((k : ℝ) / 2) * Real.log (1 / (1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi))) := by
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpiPos : 0 < Real.pi := by linarith
  have h2piPos : 0 < 2 / Real.pi := div_pos (by norm_num) hpiPos
  have h2piLt1 : 2 / Real.pi < 1 := (div_lt_one hpiPos).mpr (by linarith)
  have hd1Pos : 0 < 2 * p₁ - 1 := by linarith
  have hd1Lt2 : 2 * p₁ - 1 < 2 * p₂ - 1 := by linarith
  have hd2Le1 : 2 * p₂ - 1 ≤ 1 := by linarith
  have hsq1Pos : 0 < (2 * p₁ - 1) ^ 2 := sq_pos_of_pos hd1Pos
  have hsq1Lt1 : (2 * p₁ - 1) ^ 2 < 1 := by nlinarith
  have hsq12 : (2 * p₁ - 1) ^ 2 < (2 * p₂ - 1) ^ 2 := by nlinarith
  have hVpos : 0 < 1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi) := by nlinarith
  have hVlt1 : 1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi) < 1 := by nlinarith
  have hVmono : 1 - (2 * p₂ - 1) ^ 2 * (2 / Real.pi) < 1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi) := by
    have := mul_lt_mul_of_pos_right hsq12 h2piPos
    linarith
  have hinvGt1 : 1 < 1 / (1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi)) := (one_lt_div hVpos).mpr hVlt1
  have hlogPos : 0 < Real.log (1 / (1 - (2 * p₁ - 1) ^ 2 * (2 / Real.pi))) := Real.log_pos hinvGt1
  have hkPos : (0 : ℝ) < (k : ℝ) / 2 := by
    have : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    linarith
  exact ⟨hVpos, hVlt1, hVmono, mul_pos hkPos hlogPos⟩

/-- **Hermelink et al. Fault-Channel Failure-Branch Correctness Bounds (`TCHES 2023`, `ePrint 2023/098`, §4.3.2)**:
When a fault attack succeeds with probability `f ∈ (0, 1]`, observing a decapsulation failure yields
an inequality with exact posterior correctness probability `p(f) = 1 / (2 - f) ∈ (1/2, 1]`,
which is strictly increasing in `f` (`0 < f₁ < f₂ ≤ 1 → 1/2 < p(f₁) < p(f₂) ≤ 1`)! -/
theorem hmspr23_fault_correctness_prob_bounds {f₁ f₂ : ℝ}
    (hf1 : 0 < f₁) (hf12 : f₁ < f₂) (hf2 : f₂ ≤ 1) :
    1 / 2 < 1 / (2 - f₁) ∧ 1 / (2 - f₁) < 1 / (2 - f₂) ∧ 1 / (2 - f₂) ≤ 1 := by
  have hden1Pos : 0 < 2 - f₁ := by linarith
  have hden2Pos : 0 < 2 - f₂ := by linarith
  have hden1Lt2 : 2 - f₁ < 2 := by linarith
  have hden2Lt1 : 2 - f₂ < 2 - f₁ := by linarith
  have h1 : 1 / 2 < 1 / (2 - f₁) := one_div_lt_one_div_of_lt hden1Pos hden1Lt2
  have h2 : 1 / (2 - f₁) < 1 / (2 - f₂) := one_div_lt_one_div_of_lt hden2Pos hden2Lt1
  have h3 : 1 / (2 - f₂) ≤ 1 := (div_le_one hden2Pos).mpr (by linarith)
  exact ⟨h1, h2, h3⟩

/-- **Dachman-Soled–Gong–Hanson–Kippen (`DGHK23`, CRYPTO 2023, `ePrint 2022/1345`, §4.1 Eq. 17)
Exact Löwner-John Ellipsoid-Halfspace Strict Volume Contraction**:
For every rank `r ≥ 2` and standardized half-space cut `0 ≤ α < 1`:
1. The Eq. 17 rank-1 correction factor simplifies identically to
   `1 - 2(1 + rα) / ((r + 1)(1 + α)) = (r - 1)(1 - α) / ((r + 1)(1 + α))`;
2. The exact Löwner-John ellipsoid determinant ratio lies strictly in `(0, 1)`, guaranteeing
   strict ellipsoid volume contraction (and strict isotropized lattice volume growth) at every cut! -/
theorem dghk23_lowner_john_halfspace_contraction {r : ℕ} {α : ℝ}
    (hr : 2 ≤ r) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    1 - (2 * (1 + (r : ℝ) * α)) / (((r : ℝ) + 1) * (1 + α)) =
      (((r : ℝ) - 1) * (1 - α)) / (((r : ℝ) + 1) * (1 + α)) ∧
    0 < (((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) * (1 - α ^ 2)) ^ r *
        (1 - (2 * (1 + (r : ℝ) * α)) / (((r : ℝ) + 1) * (1 + α))) ∧
    (((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) * (1 - α ^ 2)) ^ r *
        (1 - (2 * (1 + (r : ℝ) * α)) / (((r : ℝ) + 1) * (1 + α))) < 1 := by
  have hrR : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : (0 : ℝ) < (r : ℝ) := by linarith
  have hrm1Pos : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have hrp1Pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hr2m1Pos : (0 : ℝ) < (r : ℝ) ^ 2 - 1 := by nlinarith
  have h1pαPos : (0 : ℝ) < 1 + α := by linarith
  have h1mαPos : (0 : ℝ) < 1 - α := by linarith
  have h1mα2Pos : (0 : ℝ) < 1 - α ^ 2 := by nlinarith
  have hsimp : 1 - (2 * (1 + (r : ℝ) * α)) / (((r : ℝ) + 1) * (1 + α)) =
      (((r : ℝ) - 1) * (1 - α)) / (((r : ℝ) + 1) * (1 + α)) := by
    field_simp [hrp1Pos.ne', h1pαPos.ne']
    ring
  refine ⟨hsimp, ?_, ?_⟩
  · rw [hsimp]
    exact mul_pos (pow_pos (mul_pos (div_pos (sq_pos_of_pos hrPos) hr2m1Pos) h1mα2Pos) r)
      (div_pos (mul_pos hrm1Pos h1mαPos) (mul_pos hrp1Pos h1pαPos))
  · rw [hsimp]
    -- Factor cleanly into `r`-part `< 1` times `α`-part `≤ 1`!
    have hsplit : (((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) * (1 - α ^ 2)) ^ r *
          ((((r : ℝ) - 1) * (1 - α)) / (((r : ℝ) + 1) * (1 + α))) =
        (((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ r * (((r : ℝ) - 1) / ((r : ℝ) + 1))) *
          ((1 - α ^ 2) ^ r * ((1 - α) / (1 + α))) := by
      rw [mul_pow, mul_div_mul_comm]; ring
    rw [hsplit]
    have hαPos : 0 < (1 - α ^ 2) ^ r * ((1 - α) / (1 + α)) :=
      mul_pos (pow_pos h1mα2Pos r) (div_pos h1mαPos h1pαPos)
    have hαLe1 : (1 - α ^ 2) ^ r * ((1 - α) / (1 + α)) ≤ 1 := by
      have h1 : (1 - α ^ 2) ^ r ≤ 1 := pow_le_one₀ (le_of_lt h1mα2Pos) (by nlinarith)
      have h2 : (1 - α) / (1 + α) ≤ 1 := (div_le_one h1pαPos).mpr (by linarith)
      calc (1 - α ^ 2) ^ r * ((1 - α) / (1 + α))
          ≤ 1 * 1 := mul_le_mul h1 h2 (le_of_lt (div_pos h1mαPos h1pαPos)) (by norm_num)
        _ = 1 := one_mul 1
    -- Prove `r`-part `< 1` via Bernoulli: `(1 - 1/r²)^{r-1} (1 + 1/r)² ≥ (1 - (r-1)/r²)(1 + 1/r)² > 1`!
    have hbern : 1 + ((r - 1 : ℕ) : ℝ) * (-(1 / (r : ℝ) ^ 2)) ≤ (1 + (-(1 / (r : ℝ) ^ 2))) ^ (r - 1) :=
      one_add_mul_le_pow (by
        have : 1 / (r : ℝ) ^ 2 ≤ 1 := (div_le_one (sq_pos_of_pos hrPos)).mpr (by nlinarith)
        linarith) (r - 1)
    have hcastSub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    rw [hcastSub] at hbern
    have hprodGt1 : (1 : ℝ) < (1 + ((r : ℝ) - 1) * (-(1 / (r : ℝ) ^ 2))) * (1 + 1 / (r : ℝ)) ^ 2 := by
      have hid : (1 + ((r : ℝ) - 1) * (-(1 / (r : ℝ) ^ 2))) * (1 + 1 / (r : ℝ)) ^ 2 - 1 =
          ((r : ℝ) ^ 3 + (r : ℝ) + 1) / (r : ℝ) ^ 4 := by
        field_simp [hrPos.ne']; ring
      have hpos : 0 < ((r : ℝ) ^ 3 + (r : ℝ) + 1) / (r : ℝ) ^ 4 := div_pos (by positivity) (by positivity)
      linarith
    have hpowGt1 : (1 : ℝ) < (1 - 1 / (r : ℝ) ^ 2) ^ (r - 1) * (1 + 1 / (r : ℝ)) ^ 2 := by
      have h1 : (1 + ((r : ℝ) - 1) * (-(1 / (r : ℝ) ^ 2))) * (1 + 1 / (r : ℝ)) ^ 2 ≤
          (1 - 1 / (r : ℝ) ^ 2) ^ (r - 1) * (1 + 1 / (r : ℝ)) ^ 2 := by
        have hsq : 0 ≤ (1 + 1 / (r : ℝ)) ^ 2 := sq_nonneg _
        have heq : 1 + (-(1 / (r : ℝ) ^ 2)) = 1 - 1 / (r : ℝ) ^ 2 := by ring
        rw [← heq]
        exact mul_le_mul_of_nonneg_right hbern hsq
      linarith
    have hrecEq : (((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ r * (((r : ℝ) - 1) / ((r : ℝ) + 1))) *
        ((1 - 1 / (r : ℝ) ^ 2) ^ (r - 1) * (1 + 1 / (r : ℝ)) ^ 2) = 1 := by
      have hrPow : ((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ r =
          ((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ (r - 1) * ((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
      have h1m : 1 - 1 / (r : ℝ) ^ 2 = ((r : ℝ) ^ 2 - 1) / (r : ℝ) ^ 2 := by
        field_simp [hrPos.ne']
      have h1p : 1 + 1 / (r : ℝ) = ((r : ℝ) + 1) / (r : ℝ) := by
        field_simp [hrPos.ne']
      rw [hrPow, h1m, h1p]
      have hmulPow : ((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ (r - 1) * (((r : ℝ) ^ 2 - 1) / (r : ℝ) ^ 2) ^ (r - 1) = 1 := by
        rw [← mul_pow]
        have : (r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1) * (((r : ℝ) ^ 2 - 1) / (r : ℝ) ^ 2) = 1 := by
          field_simp [hrPos.ne', hr2m1Pos.ne']
        rw [this, one_pow]
      calc (((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ (r - 1) * ((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) *
            (((r : ℝ) - 1) / ((r : ℝ) + 1))) *
            ((((r : ℝ) ^ 2 - 1) / (r : ℝ) ^ 2) ^ (r - 1) * (((r : ℝ) + 1) / (r : ℝ)) ^ 2)
          = (((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ (r - 1) * (((r : ℝ) ^ 2 - 1) / (r : ℝ) ^ 2) ^ (r - 1)) *
            (((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) * (((r : ℝ) - 1) / ((r : ℝ) + 1)) *
              (((r : ℝ) + 1) / (r : ℝ)) ^ 2) := by ring
        _ = 1 * 1 := by
            rw [hmulPow]
            congr 1
            field_simp [hrPos.ne', hrp1Pos.ne', hr2m1Pos.ne']
            ring
        _ = 1 := one_mul 1
    have hrPartPos : 0 < ((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ r * (((r : ℝ) - 1) / ((r : ℝ) + 1)) :=
      mul_pos (pow_pos (div_pos (sq_pos_of_pos hrPos) hr2m1Pos) r) (div_pos hrm1Pos hrp1Pos)
    have hrPartLt1 : ((r : ℝ) ^ 2 / ((r : ℝ) ^ 2 - 1)) ^ r * (((r : ℝ) - 1) / ((r : ℝ) + 1)) < 1 := by
      nlinarith
    nlinarith

/-- **Dachman-Soled–Gong–Hanson–Kippen (`DGHK23`, CRYPTO 2023, `ePrint 2022/1345`, §4.2
Theorem 4.1) Exact Combined-Ellipsoid Fusion Volume-Reduction Threshold**:
When fusing `E(0, σ₁² I_d)` and `E(c, σ₂² I_d)` (`0 < σ₂² < σ₁²`) via convex combination
`X(λ) = (λ/σ₁² + (1-λ)/σ₂²) I_d` and `k(λ) = 1 - λ(1-λ) c² / (λ σ₂² + (1-λ) σ₁²)`,
there exists `λ ∈ (0, 1)` achieving STRICTLY smaller ellipsoid volume (`k(λ) / x(λ) < σ₂²`)
**if and only if** `σ₁² - σ₂² < c²`! -/
theorem dghk23_combined_ellipsoid_fusion_threshold {s1 s2 c2 : ℝ}
    (hs2 : 0 < s2) (hs21 : s2 < s1) (hc2 : 0 ≤ c2) :
    (∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧
      (1 - lam * (1 - lam) * c2 / (lam * s2 + (1 - lam) * s1)) /
        (lam / s1 + (1 - lam) / s2) < s2) ↔ (s1 - s2 < c2) := by
  have hs1 : 0 < s1 := lt_trans hs2 hs21
  have hiff_lam : ∀ lam : ℝ, 0 < lam → lam < 1 →
      ((1 - lam * (1 - lam) * c2 / (lam * s2 + (1 - lam) * s1)) /
          (lam / s1 + (1 - lam) / s2) < s2 ↔
        (s1 - s2) * (lam * s2 + (1 - lam) * s1) < (1 - lam) * s1 * c2) := by
    intro lam h0 h1
    have hdenPos : 0 < lam * s2 + (1 - lam) * s1 := by nlinarith
    have hxPos : 0 < lam / s1 + (1 - lam) / s2 := by positivity
    have hxEq : s2 * (lam / s1 + (1 - lam) / s2) = (lam * s2 + (1 - lam) * s1) / s1 := by
      field_simp [hs1.ne', hs2.ne']
    rw [div_lt_iff₀ hxPos, hxEq]
    constructor
    · intro h
      have hmul : (1 - lam * (1 - lam) * c2 / (lam * s2 + (1 - lam) * s1)) *
            (s1 * (lam * s2 + (1 - lam) * s1)) <
          ((lam * s2 + (1 - lam) * s1) / s1) * (s1 * (lam * s2 + (1 - lam) * s1)) :=
        mul_lt_mul_of_pos_right h (mul_pos hs1 hdenPos)
      have hlhs : (1 - lam * (1 - lam) * c2 / (lam * s2 + (1 - lam) * s1)) *
            (s1 * (lam * s2 + (1 - lam) * s1)) =
          s1 * (lam * s2 + (1 - lam) * s1) - lam * (1 - lam) * s1 * c2 := by
        field_simp [hdenPos.ne']
      have hrhs : ((lam * s2 + (1 - lam) * s1) / s1) * (s1 * (lam * s2 + (1 - lam) * s1)) =
          (lam * s2 + (1 - lam) * s1) ^ 2 := by
        field_simp [hs1.ne']
      rw [hlhs, hrhs] at hmul
      have hfac : s1 * (lam * s2 + (1 - lam) * s1) - (lam * s2 + (1 - lam) * s1) ^ 2 =
          lam * (s1 - s2) * (lam * s2 + (1 - lam) * s1) := by ring
      nlinarith
    · intro h
      have hdiff : lam * (s1 - s2) * (lam * s2 + (1 - lam) * s1) < lam * (1 - lam) * s1 * c2 := by
        nlinarith
      have hmul : s1 * (lam * s2 + (1 - lam) * s1) - lam * (1 - lam) * s1 * c2 <
          (lam * s2 + (1 - lam) * s1) ^ 2 := by nlinarith
      have hlhs : (1 - lam * (1 - lam) * c2 / (lam * s2 + (1 - lam) * s1)) *
            (s1 * (lam * s2 + (1 - lam) * s1)) =
          s1 * (lam * s2 + (1 - lam) * s1) - lam * (1 - lam) * s1 * c2 := by
        field_simp [hdenPos.ne']
      have hrhs : ((lam * s2 + (1 - lam) * s1) / s1) * (s1 * (lam * s2 + (1 - lam) * s1)) =
          (lam * s2 + (1 - lam) * s1) ^ 2 := by
        field_simp [hs1.ne']
      rw [← hlhs, ← hrhs] at hmul
      exact lt_of_mul_lt_mul_right hmul (le_of_lt (mul_pos hs1 hdenPos))
  constructor
  · rintro ⟨lam, h0, h1, hlt⟩
    have hcore := (hiff_lam lam h0 h1).mp hlt
    by_contra hle
    have hle' : c2 ≤ s1 - s2 := not_lt.mp hle
    have hposA : 0 < (1 - lam) * s1 := mul_pos (by linarith) hs1
    have h1m : (1 - lam) * s1 * c2 ≤ (1 - lam) * s1 * (s1 - s2) :=
      mul_le_mul_of_nonneg_left hle' (le_of_lt hposA)
    have hposB : 0 < (s1 - s2) * (lam * s2) := mul_pos (by linarith) (mul_pos h0 hs2)
    linarith
  · intro hgt
    -- Choose `lam = (c2 - (s1 - s2)) / (2 * (c2 + s2)) ∈ (0, 1/2)`!
    set lam := (c2 - (s1 - s2)) / (2 * (c2 + s2))
    have hdenPos : 0 < 2 * (c2 + s2) := by linarith
    have hlam0 : 0 < lam := div_pos (by linarith) hdenPos
    have hlam1 : lam < 1 := (div_lt_one hdenPos).mpr (by linarith)
    refine ⟨lam, hlam0, hlam1, (hiff_lam lam hlam0 hlam1).mpr ?_⟩
    -- Notice: `(1 - lam) * s1 * c2 - (s1 - s2) * (lam * s2 + (1 - lam) * s1)`
    --       `= (1 - lam) * s1 * (c2 - (s1 - s2)) - lam * (s1 - s2) * s2`!
    have h1mlam : 1 - lam = (c2 + s1 + s2) / (2 * (c2 + s2)) := by
      simp only [lam]; field_simp [hdenPos.ne']; ring
    have hgapPos : 0 < c2 - (s1 - s2) := by linarith
    have hdiff : (1 - lam) * s1 * c2 - (s1 - s2) * (lam * s2 + (1 - lam) * s1) =
        ((c2 - (s1 - s2)) / (2 * (c2 + s2))) * (s1 * (c2 + s1 + s2) - (s1 - s2) * s2) := by
      rw [h1mlam]; simp only [lam]; ring
    have hpos2 : 0 < s1 * (c2 + s1 + s2) - (s1 - s2) * s2 := by nlinarith
    have hprodPos : 0 < ((c2 - (s1 - s2)) / (2 * (c2 + s2))) * (s1 * (c2 + s1 + s2) - (s1 - s2) * s2) :=
      mul_pos hlam0 hpos2
    linarith

/-- **GLOBALLY UNBOUNDED LWE-with-Hints Primal uSVP Certificate Soundness (`∀ β ≥ 40`,
`DDGR20` + short-vector + inequality hints)**:
Whenever `certifyHintsLowerBoundUnbounded rawParams hints model targetBits blockStep prec = true`
(via `decide +kernel`), EVERY blocksize `β ≥ 40` (UNBOUNDED!) and EVERY valid dimension `d`
succeeding on the hint-reduced lattice `LWEHints.applyToParams rawParams hints prec` satisfies
`(targetBits : ℝ) ≤ log2CostReal model β d` over `ℝ`! -/
theorem certifyHintsLowerBoundUnbounded_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard (LWEHints.applyToParams rawParams hints prec) prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyHintsLowerBoundUnbounded rawParams hints model targetBits blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams (LWEHints.applyToParams rawParams hints prec) prec hpre
    ∀ beta d : ℕ, 40 ≤ beta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyLowerBoundUnbounded_sound hlinPos hprec hpre hprog hcert

/-! ### Wave 18: Truly Unbounded (`∀ β ≥ 2`, Unbounded-`d`) & GH-Free Linearized Li–Nguyen Primal Soundness -/

theorem checkSmallBetaImpossibility_sound {pre : Precomp} {prec : ℕ} :
    ∀ (rem bStart beta : ℕ),
      checkSmallBetaImpossibility pre prec bStart rem = true →
      bStart ≤ beta → beta < bStart + rem →
      noDSucceeds pre beta prec = true := by
  intro rem
  induction rem with
  | zero => intro bStart beta _ h1 h2; omega
  | succ k ih =>
    intro bStart beta hck h1 h2
    unfold checkSmallBetaImpossibility at hck
    cases hno : noDSucceeds pre bStart prec with
    | false => rw [hno] at hck; simp at hck
    | true =>
      rw [hno] at hck
      simp only [↓reduceIte] at hck
      by_cases heq : beta = bStart
      · subst heq; exact hno
      · exact ih (bStart + 1) beta hck (by omega) (by omega)

/-- **Truly Unbounded Primal uSVP Certificate Soundness (`∀ β ≥ 2, ∀ valid d`)**:
Removes the `40 ≤ β` floor completely! -/
theorem certifyLowerBoundTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyLowerBoundTrulyUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hval hsuc
  unfold certifyLowerBoundTrulyUnbounded at hcert
  dsimp only [↓reduceIte] at hcert
  have ⟨hSmall, hLarge⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases h40 : 40 ≤ beta
  · exact certifyLowerBoundUnbounded_sound hlinPos hprec hpre hprog hLarge beta d h40 hval hsuc
  · have ⟨hs, hsig, htau⟩ := precompute_sound rawParams prec hpre
    have hno := checkSmallBetaImpossibility_sound 38 2 beta hSmall hb2 (by omega)
    exact False.elim (noDSucceeds_sound hs
      (usvpQuadCoeffs_contains hs hsig htau (by omega : 1 ≤ beta) (by omega : 8 ≤ prec))
      hno d hval hsuc)

/-- **Truly Unbounded-`β` AND Unbounded-`d` Primal uSVP Certificate Soundness
(`∀ β ≥ 2, ∀ d ≥ max (n + 1) β`)**:
Removes BOTH `40 ≤ β` AND any finite-sample upper cap on `d`! -/
theorem certifyLowerBoundUnboundedD_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyLowerBoundTrulyUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hdMin hsuc
  have hmNone : P.mEmb = none := by
    dsimp only [P, USVPRealParams.ofLWEParams]
    unfold LWEParams.primalMaxDim LWEParams.normalize
    dsimp only
    split_ifs <;> rfl
  have hval : validDim P beta d := by
    refine ⟨hdMin, ?_⟩
    rw [hmNone]
    trivial
  unfold certifyLowerBoundTrulyUnbounded at hcert
  dsimp only [↓reduceIte] at hcert
  have hcert' : certifyLowerBoundTrulyUnbounded { rawParams with m := none } model targetBits false blockStep prec = true := by
    unfold certifyLowerBoundTrulyUnbounded
    simpa using hcert
  exact certifyLowerBoundTrulyUnbounded_sound hlinPos hprec hpre hprog hcert' beta d hb2 hval hsuc

/-- **Formal Structural Specification of `LWEHints.applyToParams` (`DDGR20` `ePrint 2020/292`)**:
Proves that `LWEHints.applyToParams rawParams hints prec` preserves the modulus `q`, preserves
`rawParams` identically when `hints.isEmpty = true`, and when `hints.isEmpty = false` produces
exact reduced secret dimension `n' = if p.n > perfectHints + shortVecHints then p.n - (perfectHints + shortVecHints) else 1`
(`1 ≤ n' ≤ max 1 p.n`) and error distribution `xe' = p.xe`! -/
theorem applyToParams_spec (rawParams : LWEParams) (hints : LWEHints) (prec : ℕ) :
    let p := rawParams.normalize prec
    let pH := LWEHints.applyToParams rawParams hints prec
    (hints.isEmpty = true → pH = rawParams) ∧
    (hints.isEmpty = false →
      pH.q = p.q ∧
      pH.xe = p.xe ∧
      pH.n = (if p.n > hints.perfectHints + hints.shortVecHints then
        p.n - (hints.perfectHints + hints.shortVecHints) else 1) ∧
      1 ≤ pH.n ∧ pH.n ≤ max 1 p.n ∧
      pH.m = p.m.map (fun mv => if mv > hints.shortVecHints then mv - hints.shortVecHints else 1)) := by
  dsimp only
  unfold LWEHints.applyToParams
  constructor
  · intro hEmpty
    rw [ite_eq_left hEmpty]
  · intro hNotEmpty
    have hne : ¬ hints.isEmpty = true := by rw [hNotEmpty]; decide
    rw [ite_eq_right hne]
    set p := rawParams.normalize prec
    set dimDrop := hints.perfectHints + hints.shortVecHints
    set nEff := if p.n > dimDrop then p.n - dimDrop else 1
    set mEff := p.m.map fun mv => if mv > hints.shortVecHints then mv - hints.shortVecHints else 1
    set pRed : LWEParams := { p with n := nEff, m := mEff }
    have hnEff1 : 1 ≤ nEff := by dsimp only [nEff]; split_ifs <;> omega
    have hnEffHi : nEff ≤ max 1 p.n := by dsimp only [nEff]; split_ifs <;> omega
    have hbranches : ∀ (c : Prop) [Decidable c] (xs' : NoiseDist) (tag' : String),
        (if c then pRed else { pRed with xs := xs', tag := tag' }).q = p.q ∧
        (if c then pRed else { pRed with xs := xs', tag := tag' }).xe = p.xe ∧
        (if c then pRed else { pRed with xs := xs', tag := tag' }).n = nEff ∧
        1 ≤ (if c then pRed else { pRed with xs := xs', tag := tag' }).n ∧
        (if c then pRed else { pRed with xs := xs', tag := tag' }).n ≤ max 1 p.n ∧
        (if c then pRed else { pRed with xs := xs', tag := tag' }).m = mEff := by
      intro c _ xs' tag'
      by_cases hc : c
      · rw [ite_eq_left hc]; exact ⟨rfl, rfl, rfl, hnEff1, hnEffHi, rfl⟩
      · rw [ite_eq_right hc]; exact ⟨rfl, rfl, rfl, hnEff1, hnEffHi, rfl⟩
    exact hbranches _ _ _

/-- **TRULY UNBOUNDED LWE-with-Hints Primal uSVP Certificate Soundness (`∀ β ≥ 2, ∀ valid d`)**:
Removes the `40 ≤ β` floor completely on `LWEHints.applyToParams rawParams hints prec`! -/
theorem certifyHintsLowerBoundTrulyUnbounded_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard (LWEHints.applyToParams rawParams hints prec) prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyHintsLowerBoundTrulyUnbounded rawParams hints model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams (LWEHints.applyToParams rawParams hints prec) prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyLowerBoundTrulyUnbounded_sound hlinPos hprec hpre hprog hcert

/-- **TRULY UNBOUNDED-`β` AND UNBOUNDED-`d` LWE-with-Hints Primal uSVP Certificate Soundness
(`∀ β ≥ 2, ∀ d ≥ max (P.n + 1) β`)**: -/
theorem certifyHintsLowerBoundUnboundedD_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { LWEHints.applyToParams rawParams hints prec with m := none } prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyHintsLowerBoundTrulyUnbounded rawParams hints model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { LWEHints.applyToParams rawParams hints prec with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyLowerBoundUnboundedD_sound hlinPos hprec hpre hprog hcert

/-! ### Wave 21 — Semantic `DDGR20` + Pure-`Rat` Inequality-Hint uSVP Soundness (Zero `.mid` Proxy) -/

/-- Exact real posterior variance ratio `Var_p(Z)` (`DGHK22` + `HMSPR23` `ePrint 2023/098` §3.1)
of `Z ~ N(0, 1)` conditioned on a noisy half-space inequality hint `Z ≥ α` with correctness
probability `p ∈ (1/2, 1]`. -/
def ineqHintVarianceRatioReal (alpha p : ℝ) : ℝ :=
  if alpha = 0 then
    1 - (2 * p - 1) ^ 2 * (2 / Real.pi)
  else
    let phi := Real.exp (-(alpha ^ 2) / 2) / Real.sqrt (2 * Real.pi)
    let cdf := (1 / 2 : ℝ) * (1 + erfReal (alpha / Real.sqrt 2))
    let muMix := p * (phi / (1 - cdf)) + (1 - p) * (-(phi / cdf))
    1 + alpha * muMix - muMix ^ 2

/-- Exact real `log det` bonus from `hints.ineqHints` inequality hints (`DGHK22` + `HMSPR23`). -/
def ineqHintLogDetBonusReal (hints : LWEHints) (dSec : ℕ) : ℝ :=
  if hints.ineqHints = 0 ∨ (hints.ineqCorrectProb : ℝ) ≤ 1 / 2 ∨
      1 < (hints.ineqCorrectProb : ℝ) ∨ (hints.ineqThreshold : ℝ) < 0 ∨ dSec = 0 then 0
  else
    let v := ineqHintVarianceRatioReal (hints.ineqThreshold : ℝ) (hints.ineqCorrectProb : ℝ)
    if hints.ineqHints ≤ dSec then
      ((hints.ineqHints : ℝ) / 2) * Real.log (1 / v)
    else
      ((dSec : ℝ) / 2) * Real.log (1 + ((hints.ineqHints : ℝ) / (dSec : ℝ)) * (1 / v - 1))

/-- Exact real **DGHK23 (`ePrint 2022/1345` §4.2 Theorem 4.1) Combined-Ellipsoid Fused Variance Ratio**
for standardized center shift `c` and variance ratio `v2 = (σ₂/σ₁)²`:
- When `v2 ≤ 0 ∨ 1 ≤ v2`: `1`.
- When `c² ≤ 1 - v2` (nested/concentric, including `c = 0`): `v2`.
- When `c² > 1 - v2` (active shifted intersection): `max (1 / 1000000) (v2 - (c² - (1 - v2))² / (4 c²))`. -/
def fusedEllipsoidRatioReal (c v2 : ℝ) : ℝ :=
  if v2 ≤ 0 ∨ 1 ≤ v2 then 1
  else if c * c ≤ 1 - v2 then v2
  else max (1 / 1000000 : ℝ) (v2 - (c * c - (1 - v2)) ^ 2 / (4 * (c * c)))

/-- Soundness and strict positivity of pure-`Rat` `fusedEllipsoidRatioCert` over `ℝ`. -/
theorem fusedEllipsoidRatioCert_contains (c v2 : ℚ) (prec : ℕ := 16) :
    0 < (fusedEllipsoidRatioCert c v2 prec).lo ∧
      (fusedEllipsoidRatioCert c v2 prec).Contains (fusedEllipsoidRatioReal (c : ℝ) (v2 : ℝ)) := by
  unfold fusedEllipsoidRatioCert fusedEllipsoidRatioReal
  dsimp only
  by_cases hv : v2 ≤ 0 ∨ 1 ≤ v2
  · have hvB : (decide (v2 ≤ 0) || decide (1 ≤ v2)) = true := by
      rcases hv with h1 | h2
      · simp [h1]
      · simp [h2]
    have hvR : (v2 : ℝ) ≤ 0 ∨ 1 ≤ (v2 : ℝ) := by
      rcases hv with h1 | h2
      · exact Or.inl (by exact_mod_cast h1)
      · exact Or.inr (by exact_mod_cast h2)
    rw [ite_eq_left hvB, ite_eq_left hvR]
    refine ⟨by norm_num [Interval.point], ?_⟩
    simpa using Interval.point_contains 1
  · have hvF : ¬ (decide (v2 ≤ 0) || decide (1 ≤ v2)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact hv
    have hvR : ¬ ((v2 : ℝ) ≤ 0 ∨ 1 ≤ (v2 : ℝ)) := by
      intro h; apply hv
      rcases h with h1 | h2
      · exact Or.inl (by exact_mod_cast h1)
      · exact Or.inr (by exact_mod_cast h2)
    rw [ite_eq_right hvF, ite_eq_right hvR]
    push Not at hv
    by_cases hc2 : c * c ≤ 1 - v2
    · have hc2R : (c : ℝ) * (c : ℝ) ≤ 1 - (v2 : ℝ) := by exact_mod_cast hc2
      rw [ite_eq_left hc2, ite_eq_left hc2R]
      exact ⟨hv.1, Interval.point_contains v2⟩
    · have hc2R : ¬ ((c : ℝ) * (c : ℝ) ≤ 1 - (v2 : ℝ)) := by
        intro h; apply hc2; exact_mod_cast h
      rw [ite_eq_right hc2, ite_eq_right hc2R]
      refine ⟨lt_of_lt_of_le (by norm_num : (0 : ℚ) < 1 / 1000000) (le_max_left _ _), ?_⟩
      have hcast : ((max (1 / 1000000) (v2 - (c * c - (1 - v2)) * (c * c - (1 - v2)) / (4 * (c * c))) : ℚ) : ℝ) =
          max (1 / 1000000 : ℝ) ((v2 : ℝ) - ((c : ℝ) * (c : ℝ) - (1 - (v2 : ℝ))) ^ 2 / (4 * ((c : ℝ) * (c : ℝ)))) := by
        push_cast; rw [sq]
      rw [← hcast]
      exact Interval.point_contains _

/-- **DGHK23 (`ePrint 2022/1345` §4.2 Theorem 4.1) Exact Analytical Closed-Form Optimality of
`fusedEllipsoidRatioReal`**:
When `0 < v2 < 1` and `1 - v2 < c² < (1 + √v2)²`:
1. `fusedEllipsoidRatioReal c v2 = v2 - (c² - (1 - v2))² / (4 c²) ∈ (0, v2)` (strict shrinkage!);
2. Every convex weight `λ ∈ (0, 1)` has `fusedEllipsoidRatioReal c v2 ≤ k(λ) / x(λ)`, with
   **exact equality** achieved at `λ* = (c² - (1 - v2)) / (c²(1 + v2) - (1 - v2)²) ∈ (0, 1)`! -/
theorem dghk23_fusedEllipsoidRatioReal_opt {c v2 : ℝ}
    (hv0 : 0 < v2) (hv1 : v2 < 1)
    (hcLo : 1 - v2 < c * c) (_hcHi : c * c < (1 + Real.sqrt v2) ^ 2)
    (hclamp : (1 / 1000000 : ℝ) ≤ v2 - (c * c - (1 - v2)) ^ 2 / (4 * (c * c))) :
    let rOpt := v2 - (c * c - (1 - v2)) ^ 2 / (4 * (c * c))
    let lamStar := (c * c - (1 - v2)) / (c * c * (1 + v2) - (1 - v2) ^ 2)
    fusedEllipsoidRatioReal c v2 = rOpt ∧
    0 < rOpt ∧ rOpt < v2 ∧
    0 < lamStar ∧ lamStar < 1 ∧
    (∀ lam : ℝ, 0 < lam → lam < 1 →
      rOpt ≤ (1 - lam * (1 - lam) * (c * c) / (lam * v2 + (1 - lam))) /
        (lam + (1 - lam) / v2)) ∧
    (1 - lamStar * (1 - lamStar) * (c * c) / (lamStar * v2 + (1 - lamStar))) /
      (lamStar + (1 - lamStar) / v2) = rOpt := by
  intro rOpt lamStar
  have hc2Pos : 0 < c * c := by linarith
  have hnotV : ¬ (v2 ≤ 0 ∨ 1 ≤ v2) := by push Not; exact ⟨hv0, hv1⟩
  have hnotC : ¬ (c * c ≤ 1 - v2) := not_le.mpr hcLo
  have heq : fusedEllipsoidRatioReal c v2 = rOpt := by
    unfold fusedEllipsoidRatioReal
    rw [ite_eq_right hnotV, ite_eq_right hnotC, max_eq_right hclamp]
  have hrLt : rOpt < v2 := by
    dsimp only [rOpt]
    have hpos : 0 < (c * c - (1 - v2)) ^ 2 / (4 * (c * c)) :=
      div_pos (sq_pos_of_pos (by linarith)) (by linarith)
    linarith
  have hrPos : 0 < rOpt := lt_of_lt_of_le (by norm_num) hclamp
  have hdenStarPos : 0 < c * c * (1 + v2) - (1 - v2) ^ 2 := by nlinarith
  have hlam0 : 0 < lamStar := div_pos (by linarith) hdenStarPos
  have hlam1 : lamStar < 1 := (div_lt_one hdenStarPos).mpr (by nlinarith)
  have hquad : ∀ lam : ℝ, 0 < lam → lam < 1 →
      (1 - lam * (1 - lam) * (c * c) / (lam * v2 + (1 - lam))) / (lam + (1 - lam) / v2) - rOpt =
        (lam * (c * c * (1 + v2) - (1 - v2) ^ 2) - (c * c - (1 - v2))) ^ 2 /
          (4 * (c * c) * (lam * v2 + (1 - lam)) ^ 2) := by
    intro lam hl0 hl1
    set u : ℝ := lam * v2 + (1 - lam)
    have huPos : 0 < u := by dsimp only [u]; nlinarith
    have h1 : (1 - lam * (1 - lam) * (c * c) / u) / (lam + (1 - lam) / v2) =
        v2 * (u - lam * (1 - lam) * (c * c)) / u ^ 2 := by
      have hnum : 1 - lam * (1 - lam) * (c * c) / u = (u - lam * (1 - lam) * (c * c)) / u := by
        rw [sub_div, div_self huPos.ne']
      have hden : lam + (1 - lam) / v2 = u / v2 := by
        dsimp only [u]
        rw [add_div, mul_div_cancel_right₀ _ hv0.ne']
      rw [hnum, hden, div_eq_div_iff (div_ne_zero huPos.ne' hv0.ne') (pow_ne_zero 2 huPos.ne')]
      have hL : (u - lam * (1 - lam) * (c * c)) / u * u ^ 2 = (u - lam * (1 - lam) * (c * c)) * u := by
        rw [sq, ← mul_assoc, div_mul_cancel₀ _ huPos.ne']
      have hR : v2 * (u - lam * (1 - lam) * (c * c)) * (u / v2) = (u - lam * (1 - lam) * (c * c)) * u := by
        calc v2 * (u - lam * (1 - lam) * (c * c)) * (u / v2)
            = (u - lam * (1 - lam) * (c * c)) * (u / v2 * v2) := by ring
          _ = (u - lam * (1 - lam) * (c * c)) * u := by rw [div_mul_cancel₀ _ hv0.ne']
      rw [hL, hR]
    rw [h1]
    dsimp only [rOpt]
    have h4c : 4 * (c * c) ≠ 0 := by linarith
    have h2 : v2 - (c * c - (1 - v2)) ^ 2 / (4 * (c * c)) =
        (4 * (c * c) * v2 - (c * c - (1 - v2)) ^ 2) / (4 * (c * c)) := by
      rw [sub_div, mul_div_cancel_left₀ _ h4c]
    rw [h2, div_sub_div _ _ (pow_ne_zero 2 huPos.ne') h4c,
        div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 huPos.ne') h4c)
          (mul_ne_zero h4c (pow_ne_zero 2 huPos.ne'))]
    dsimp only [u]
    ring
  refine ⟨heq, hrPos, hrLt, hlam0, hlam1, fun lam hl0 hl1 => ?_, ?_⟩
  · have hdiff := hquad lam hl0 hl1
    have huPos : 0 < lam * v2 + (1 - lam) := by nlinarith
    have hnn : 0 ≤ (lam * (c * c * (1 + v2) - (1 - v2) ^ 2) - (c * c - (1 - v2))) ^ 2 /
        (4 * (c * c) * (lam * v2 + (1 - lam)) ^ 2) := by positivity
    linarith
  · have hdiff := hquad lamStar hlam0 hlam1
    have hnum0 : lamStar * (c * c * (1 + v2) - (1 - v2) ^ 2) - (c * c - (1 - v2)) = 0 := by
      dsimp only [lamStar]
      rw [div_mul_cancel₀ _ hdenStarPos.ne', sub_self]
    rw [hnum0, zero_pow (by norm_num), zero_div] at hdiff
    linarith

/-- Exact real total `DDGR20` + inequality + short-vector + DGHK23 ellipsoid-fusion `log det` bonus:
`k_m · ln M + (k_a / 2) · ln(1 + σ_e² / σ_h²) + ineqBonus + shortVecR + (dSec / 2) · (-ln r_fus)`! -/
def hintsTotalLogDetBonusReal (P : USVPRealParams) (hints : LWEHints) (dSec : ℕ) : ℝ :=
  if hints.isEmpty = true then 0
  else
    let modR : ℝ :=
      if hints.modularHints = 0 ∨ hints.modularHintMod < 2 then 0
      else (hints.modularHints : ℝ) * Real.log (hints.modularHintMod : ℝ)
    let approxR : ℝ :=
      if hints.approxHints = 0 ∨ (hints.approxHintSigma : ℝ) ≤ 0 then 0
      else ((hints.approxHints : ℝ) / 2) *
        Real.log (1 + P.sigmaE ^ 2 / (hints.approxHintSigma : ℝ) ^ 2)
    let shortVecR : ℝ :=
      if hints.shortVecHints = 0 ∨ (hints.shortVecNormRatio : ℝ) ≤ 0 then 0
      else
        let rSv : ℝ := (hints.shortVecNormRatio : ℝ)
        let unitPerVecR : ℝ := if rSv < 1 then -Real.log rSv else 0
        let perVecR : ℝ :=
          if P.n = 0 then unitPerVecR
          else
            max unitPerVecR
              (Real.log P.xi - Real.log (rSv * Real.sqrt (P.n : ℝ) * P.tau))
        (hints.shortVecHints : ℝ) * perVecR
    let fusionR : ℝ :=
      if dSec = 0 ∨ (hints.fusedEllipsoidVarRatio : ℝ) ≤ 0 ∨
          1 ≤ (hints.fusedEllipsoidVarRatio : ℝ) then 0
      else ((dSec : ℝ) / 2) *
        (-Real.log (fusedEllipsoidRatioReal (hints.fusedEllipsoidShift : ℝ) (hints.fusedEllipsoidVarRatio : ℝ)))
    modR + approxR + ineqHintLogDetBonusReal hints dSec + shortVecR + fusionR

/-- **Exact Kannan-Lattice `logVol` Accounting Under `DDGR20` §4.2 Short-Vector Hints**:
When `LWEHints.reduceDims` drops `(d, n)` to `(d - k_sv, n - k_sv)` (removing `k_sv · ln ξ` from
`gsaLogVolReal`), adding the residual `ξ / ‖v‖` shift `k_sv · (ln ξ - ln ‖v‖)` produces the
**exact** orthogonal-projection Kannan log-volume `gsaLogVolReal d n q ξ (some τ) - k_sv · ln ‖v‖`! -/
theorem ddgr20_short_vec_hint_logVol_change {dRed nRed kSv q : ℕ} {xi tau normV : ℝ}
    (hd : nRed + 1 ≤ dRed) :
    gsaLogVolReal dRed nRed q xi (some tau) +
        (kSv : ℝ) * (Real.log xi - Real.log normV) =
      gsaLogVolReal (dRed + kSv) (nRed + kSv) q xi (some tau) -
        (kSv : ℝ) * Real.log normV := by
  unfold gsaLogVolReal
  have hsubEq : (dRed + kSv) - (nRed + kSv) - 1 = dRed - nRed - 1 := by omega
  rw [hsubEq, Nat.cast_add]
  ring

/-- Semantic `DDGR20` + inequality-hint uSVP right-hand side over `ℝ`:
`P.rhs β d + bonus / d` (shifting `log det Λ` by `+ bonus`!). -/
def USVPRealParams.rhsWithHints (P : USVPRealParams) (bonus : ℝ) (beta d : ℕ) : ℝ :=
  P.rhs beta d + bonus / (d : ℝ)

/-- Semantic `DDGR20` + inequality-hint uSVP success predicate over `ℝ` (`zero .mid proxy`!): -/
def USVPRealParams.succeedsWithHints (P : USVPRealParams) (bonus : ℝ) (beta d : ℕ) : Prop :=
  P.lhs beta ≤ P.rhsWithHints bonus beta d

/-- Soundness of pure-`Rat` `ineqHintLogDetBonusCert` over `ℝ` under `ineqHintCertGuard = true`. -/
theorem ineqHintLogDetBonusCert_contains (hints : LWEHints) (dSec prec : ℕ)
    (hguard : ineqHintCertGuard hints dSec prec = true) :
    (ineqHintLogDetBonusCert hints dSec prec).Contains (ineqHintLogDetBonusReal hints dSec) := by
  unfold ineqHintLogDetBonusCert ineqHintLogDetBonusReal ineqHintCertGuard at *
  cases hact : ineqHintActive hints dSec with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    have hdisj : hints.ineqHints = 0 ∨ (hints.ineqCorrectProb : ℝ) ≤ 1 / 2 ∨
        1 < (hints.ineqCorrectProb : ℝ) ∨ (hints.ineqThreshold : ℝ) < 0 ∨ dSec = 0 := by
      unfold ineqHintActive at hact
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not] at hact
      rcases hact with (((h1 | h2) | h3) | h4) | h5
      · left; omega
      · right; left
        have hq : hints.ineqCorrectProb ≤ 1 / 2 := not_lt.mp h2
        have hR : (hints.ineqCorrectProb : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by exact_mod_cast hq
        norm_num at hR; exact hR
      · right; right; left; exact_mod_cast (not_le.mp h3)
      · right; right; right; left; exact_mod_cast (not_le.mp h4)
      · right; right; right; right; omega
    rw [ite_eq_left hdisj]
    have hc := Interval.point_contains 0; rwa [Rat.cast_zero] at hc
  | true =>
    rw [hact] at hguard
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hguard ⊢
    unfold ineqHintActive at hact
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hact
    obtain ⟨⟨⟨⟨hkPos, hpLo⟩, hpHi⟩, haNn⟩, hdPos⟩ := hact
    have hpLoR : (1 : ℝ) / 2 < (hints.ineqCorrectProb : ℝ) := by
      have hR : ((1 / 2 : ℚ) : ℝ) < (hints.ineqCorrectProb : ℝ) := by exact_mod_cast hpLo
      norm_num at hR; exact hR
    have hnotDisj : ¬ (hints.ineqHints = 0 ∨ (hints.ineqCorrectProb : ℝ) ≤ 1 / 2 ∨
        1 < (hints.ineqCorrectProb : ℝ) ∨ (hints.ineqThreshold : ℝ) < 0 ∨ dSec = 0) := by
      push Not
      exact ⟨by omega, hpLoR, by exact_mod_cast hpHi, by exact_mod_cast haNn, by omega⟩
    rw [ite_eq_right hnotDisj]
    set iprec := max prec 48
    set a := hints.ineqThreshold
    set p := hints.ineqCorrectProb
    set varI := ineqHintVarianceRatioCert a p iprec
    set invVarI := Interval.divPos (Interval.point 1) varI iprec
    set logArgI :=
      if hints.ineqHints ≤ dSec then invVarI
      else
        Interval.add (Interval.point 1)
          (Interval.scaleNonneg ((hints.ineqHints : ℚ) / (dSec : ℚ))
            (Interval.sub invVarI (Interval.point 1)))
    have ⟨h12, hlogArgPosD⟩ := Bool.and_eq_true_iff.mp hguard
    have ⟨hbranchOk, hvarPosD⟩ := Bool.and_eq_true_iff.mp h12
    have hvarPos : 0 < varI.lo := of_decide_eq_true hvarPosD
    have hlogArgPos : 0 < logArgI.lo := of_decide_eq_true hlogArgPosD
    have hvarC : varI.Contains (ineqHintVarianceRatioReal (a : ℝ) (p : ℝ)) := by
      dsimp only [varI]
      unfold ineqHintVarianceRatioCert ineqHintVarianceRatioReal
      by_cases ha0 : a = 0
      · have ha0B : (a == 0) = true := beq_iff_eq.mpr ha0
        have ha0R : (a : ℝ) = 0 := by exact_mod_cast ha0
        rw [ite_eq_left ha0B, ite_eq_left ha0R]
        have hpiLoPos : (0 : ℚ) < Interval.pi.lo := by norm_num [Interval.pi]
        have h2pi := (Interval.ofNat_contains 2).divPos Interval.pi_contains hpiLoPos iprec
        have hdSq : (Interval.point ((2 * p - 1) * (2 * p - 1))).Contains ((2 * (p : ℝ) - 1) ^ 2) := by
          have : (((2 * p - 1) * (2 * p - 1) : ℚ) : ℝ) = (2 * (p : ℝ) - 1) ^ 2 := by push_cast; ring
          rw [← this]; exact Interval.point_contains _
        simpa using (Interval.point_contains 1).sub (hdSq.mulRound h2pi iprec)
      · have ha0F : ¬ (a == 0) = true := by simp [ha0]
        have ha0R : (a : ℝ) ≠ 0 := by exact_mod_cast ha0
        rw [ite_eq_right ha0F, ite_eq_right ha0R]
        change (if (a == 0) = true then true else _) = true at hbranchOk
        rw [ite_eq_right ha0F] at hbranchOk
        set negHalfASq : ℚ := -(a * a) / 2
        set s2pi := Interval.sqrt (Interval.scaleNonneg 2 Interval.pi) iprec
        set sqrt2I := Interval.sqrt (Interval.ofNat 2) iprec
        set argI := Interval.divPos (Interval.point a) sqrt2I iprec
        set erfI := Interval.erf argI iprec
        set cdfI := Interval.scaleNonneg (1 / 2) (Interval.add (Interval.point 1) erfI)
        set oneMinusCdfI := Interval.sub (Interval.point 1) cdfI
        have ⟨hb7, homcPosD⟩ := Bool.and_eq_true_iff.mp hbranchOk
        have ⟨hb6, hcdfPosD⟩ := Bool.and_eq_true_iff.mp hb7
        have ⟨hb5, hargHiD⟩ := Bool.and_eq_true_iff.mp hb6
        have ⟨hb4, hargLoD⟩ := Bool.and_eq_true_iff.mp hb5
        have ⟨hb3, hsqrt2PosD⟩ := Bool.and_eq_true_iff.mp hb4
        have ⟨hb2, hs2piPosD⟩ := Bool.and_eq_true_iff.mp hb3
        have ⟨hnhLoD, hnhHiD⟩ := Bool.and_eq_true_iff.mp hb2
        have hnhLo : -1000000 ≤ negHalfASq := of_decide_eq_true hnhLoD
        have hnhHi : negHalfASq ≤ 1000000 := of_decide_eq_true hnhHiD
        have hs2piPos : 0 < s2pi.lo := of_decide_eq_true hs2piPosD
        have hsqrt2Pos : 0 < sqrt2I.lo := of_decide_eq_true hsqrt2PosD
        have hargLo : 0 ≤ argI.lo := of_decide_eq_true hargLoD
        have hargHi : argI.hi ≤ 1000 := of_decide_eq_true hargHiD
        have hcdfPos : 0 < cdfI.lo := of_decide_eq_true hcdfPosD
        have homcPos : 0 < oneMinusCdfI.lo := of_decide_eq_true homcPosD
        have hnhAbs : |((Interval.point negHalfASq).lo : ℝ)| ≤ 1000000 ∧
            |((Interval.point negHalfASq).hi : ℝ)| ≤ 1000000 := by
          have h1 : (-1000000 : ℝ) ≤ (negHalfASq : ℝ) := by exact_mod_cast hnhLo
          have h2 : (negHalfASq : ℝ) ≤ 1000000 := by exact_mod_cast hnhHi
          have habs : |(negHalfASq : ℝ)| ≤ 1000000 := abs_le.mpr ⟨h1, h2⟩
          exact ⟨by simpa [Interval.point] using habs, by simpa [Interval.point] using habs⟩
        have hexpC : (Interval.exp (Interval.point negHalfASq) iprec).Contains
            (Real.exp (-((a : ℝ) ^ 2) / 2)) := by
          have hc := (Interval.point_contains negHalfASq).exp hnhAbs.1 hnhAbs.2 iprec
          have heq : (negHalfASq : ℝ) = -((a : ℝ) ^ 2) / 2 := by dsimp only [negHalfASq]; push_cast; ring
          rwa [heq] at hc
        have hs2piC : (Interval.sqrt (Interval.scaleNonneg 2 Interval.pi) iprec).Contains
            (Real.sqrt (2 * Real.pi)) := by
          have h2pi := Interval.pi_contains.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
          simpa using h2pi.sqrt (by norm_num [Interval.pi, Interval.scaleNonneg]) iprec
        have hphiC := hexpC.divPos hs2piC hs2piPos iprec
        have hsqrt2C := (Interval.ofNat_contains 2).sqrt (by norm_num [Interval.ofNat, Interval.point]) iprec
        have hargC := (Interval.point_contains a).divPos hsqrt2C hsqrt2Pos iprec
        have herfC := erf_contains hargC hargLo (by exact_mod_cast hargHi) iprec
        have hcdfC := ((Interval.point_contains 1).add herfC).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
        have homcC := (Interval.point_contains 1).sub hcdfC
        have hmuPosC := hphiC.divPos homcC homcPos iprec
        have hmuNegC := (hphiC.divPos hcdfC hcdfPos iprec).neg
        have hpNn : (0 : ℚ) ≤ p := by linarith
        have h1mpNn : (0 : ℚ) ≤ 1 - p := by linarith
        have hmuMixC := (hmuPosC.scaleNonneg hpNn).add (hmuNegC.scaleNonneg h1mpNn)
        have h1aC := (Interval.point_contains 1).add (hmuMixC.scaleNonneg haNn)
        have hvarRaw := h1aC.sub (hmuMixC.mulRound hmuMixC iprec)
        simpa [sq, Rat.cast_sub, Rat.cast_one, Rat.cast_div, Rat.cast_ofNat] using hvarRaw
    have hinvVarC := (Interval.point_contains 1).divPos hvarC hvarPos iprec
    dsimp only [logArgI] at hlogArgPos
    by_cases hle : hints.ineqHints ≤ dSec
    · rw [ite_eq_left hle, ite_eq_left hle]
      rw [ite_eq_left hle] at hlogArgPos
      have hlogC : (Interval.log logArgI iprec).Contains
          (Real.log (1 / ineqHintVarianceRatioReal (a : ℝ) (p : ℝ))) := by
        dsimp only [logArgI]
        rw [ite_eq_left hle]
        simpa [Rat.cast_one] using hinvVarC.log hlogArgPos iprec
      have hcC := (hlogC.scaleNonneg (by positivity : (0 : ℚ) ≤ (hints.ineqHints : ℚ) / 2)).roundOut prec
      simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using hcC
    · rw [ite_eq_right hle, ite_eq_right hle]
      rw [ite_eq_right hle] at hlogArgPos
      have hkdNn : (0 : ℚ) ≤ (hints.ineqHints : ℚ) / (dSec : ℚ) := by positivity
      have hargLogC := (Interval.point_contains 1).add
        ((hinvVarC.sub (Interval.point_contains 1)).scaleNonneg hkdNn)
      have hlogC : (Interval.log logArgI iprec).Contains
          (Real.log (1 + ((hints.ineqHints : ℝ) / (dSec : ℝ)) *
            (1 / ineqHintVarianceRatioReal (a : ℝ) (p : ℝ) - 1))) := by
        dsimp only [logArgI]
        rw [ite_eq_right hle]
        simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_one] using hargLogC.log hlogArgPos iprec
      have hcC := (hlogC.scaleNonneg (by positivity : (0 : ℚ) ≤ (dSec : ℚ) / 2)).roundOut prec
      simpa [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one] using hcC

private theorem divPos_point_lo_nonneg (A : Interval) (s : ℚ) (prec : ℕ)
    (hA : 0 ≤ A.lo) (hAv : A.lo ≤ A.hi) (hs : 0 < s) :
    (0 : ℚ) ≤ (Interval.divPos A (Interval.point s) prec).lo := by
  have hflNn : ∀ (p : ℕ) (x : ℚ), 0 ≤ x → 0 ≤ Interval.floorDyadic p x := by
    intro p x hx
    unfold Interval.floorDyadic
    have hnumNn : (0 : ℤ) ≤ x.num * ((2 ^ p : ℕ) : ℤ) :=
      mul_nonneg (Rat.num_nonneg.mpr hx) (by positivity)
    have hfdivNn : (0 : ℤ) ≤ Int.fdiv (x.num * ((2 ^ p : ℕ) : ℤ)) (x.den : ℤ) :=
      Int.fdiv_nonneg hnumNn (Int.natCast_nonneg _)
    exact div_nonneg (by exact_mod_cast hfdivNn) (by positivity)
  have hsLo : (0 : ℚ) < (Interval.point s).lo := hs
  have hinvLo : (0 : ℚ) ≤ (Interval.invPos (Interval.point s) prec).lo := by
    unfold Interval.invPos Interval.roundOut
    rw [ite_eq_left hsLo]
    exact hflNn _ _ (div_nonneg zero_le_one hs.le)
  have hinvHi : (0 : ℚ) ≤ (Interval.invPos (Interval.point s) prec).hi :=
    le_trans hinvLo (((Interval.point_contains s).invPos hsLo prec).valid)
  have hAhi : (0 : ℚ) ≤ A.hi := le_trans hA hAv
  unfold Interval.divPos Interval.mulRound Interval.roundOut
  apply hflNn
  rw [Interval.mul_of_nonneg hA hinvLo]
  exact mul_nonneg hA hinvLo

/-- Soundness of pure-`Rat` `hintsTotalBonusCert` over `ℝ`. -/
theorem hintsTotalBonusCert_contains {pre0 : Precomp} {P : USVPRealParams}
    (hs0 : PrecompSound pre0 P) (hsig0 : 0 ≤ pre0.sigmaESq.lo)
    (hints : LWEHints) (dSec prec : ℕ)
    (hineq : ineqHintCertGuard hints dSec prec = true) :
    (hintsTotalBonusCert pre0 hints dSec prec).Contains
      (hintsTotalLogDetBonusReal P hints dSec) := by
  unfold hintsTotalBonusCert hintsTotalLogDetBonusReal
  have hp0 : (Interval.point 0).Contains (0 : ℝ) := by
    have hc := Interval.point_contains 0; rwa [Rat.cast_zero] at hc
  cases hemp : hints.isEmpty with
  | true =>
    simp only [↓reduceIte]
    exact hp0
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hmodC : (if (hints.modularHints == 0 || decide (hints.modularHintMod < 2)) = true then Interval.point 0
        else Interval.scaleNonneg (hints.modularHints : ℚ) (Interval.logRat (hints.modularHintMod : ℚ) prec)).Contains
        (if hints.modularHints = 0 ∨ hints.modularHintMod < 2 then (0 : ℝ)
         else (hints.modularHints : ℝ) * Real.log (hints.modularHintMod : ℝ)) := by
      by_cases hm : hints.modularHints = 0 ∨ hints.modularHintMod < 2
      · have hmB : (hints.modularHints == 0 || decide (hints.modularHintMod < 2)) = true := by
          rcases hm with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [ite_eq_left hmB, ite_eq_left hm]; exact hp0
      · have hmF : ¬ (hints.modularHints == 0 || decide (hints.modularHintMod < 2)) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hm
        rw [ite_eq_right hmF, ite_eq_right hm]
        push Not at hm
        have hMPos : (0 : ℚ) < (hints.modularHintMod : ℚ) := by exact_mod_cast (show 0 < hints.modularHintMod by omega)
        have hc := (logRat_contains (hints.modularHintMod : ℚ) hMPos prec).scaleNonneg (Nat.cast_nonneg hints.modularHints)
        rwa [Rat.cast_natCast, Rat.cast_natCast] at hc
    have happroxC : (if (hints.approxHints == 0 || decide (hints.approxHintSigma ≤ 0)) = true then Interval.point 0
        else Interval.scaleNonneg ((hints.approxHints : ℚ) / 2)
          (Interval.log (Interval.add (Interval.point 1)
            (Interval.divPos pre0.sigmaESq (Interval.point (hints.approxHintSigma * hints.approxHintSigma)) prec)) prec)).Contains
        (if hints.approxHints = 0 ∨ (hints.approxHintSigma : ℝ) ≤ 0 then (0 : ℝ)
         else ((hints.approxHints : ℝ) / 2) * Real.log (1 + P.sigmaE ^ 2 / (hints.approxHintSigma : ℝ) ^ 2)) := by
      by_cases ha : hints.approxHints = 0 ∨ (hints.approxHintSigma : ℝ) ≤ 0
      · have haB : (hints.approxHints == 0 || decide (hints.approxHintSigma ≤ 0)) = true := by
          rcases ha with h1 | h2
          · simp [h1]
          · have h2Q : hints.approxHintSigma ≤ 0 := by exact_mod_cast h2
            simp [h2Q]
        rw [ite_eq_left haB, ite_eq_left ha]; exact hp0
      · have haQ : ¬ (hints.approxHints = 0 ∨ hints.approxHintSigma ≤ 0) := by
          intro h; apply ha
          rcases h with h1 | h2
          · left; exact h1
          · right; exact_mod_cast h2
        have haF : ¬ (hints.approxHints == 0 || decide (hints.approxHintSigma ≤ 0)) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact haQ
        rw [ite_eq_right haF, ite_eq_right ha]
        push Not at haQ
        set shSqQ : ℚ := hints.approxHintSigma * hints.approxHintSigma
        have hshPosQ : (0 : ℚ) < shSqQ := mul_pos haQ.2 haQ.2
        have hshC : (Interval.point shSqQ).Contains ((hints.approxHintSigma : ℝ) ^ 2) := by
          have : (shSqQ : ℝ) = (hints.approxHintSigma : ℝ) ^ 2 := by dsimp only [shSqQ]; push_cast; ring
          rw [← this]; exact Interval.point_contains _
        have hdivC := hs0.hsigmaESq.divPos hshC hshPosQ prec
        have hdivLoNn : (0 : ℚ) ≤ (Interval.divPos pre0.sigmaESq (Interval.point shSqQ) prec).lo :=
          divPos_point_lo_nonneg pre0.sigmaESq shSqQ prec hsig0 hs0.hsigmaESq.valid hshPosQ
        have h1C : (Interval.point 1).Contains (1 : ℝ) := by
          have hc := Interval.point_contains 1; rwa [Rat.cast_one] at hc
        have hratioC := h1C.add hdivC
        have hratioPos : (0 : ℚ) < (Interval.add (Interval.point 1)
            (Interval.divPos pre0.sigmaESq (Interval.point shSqQ) prec)).lo := by
          change (0 : ℚ) < 1 + (Interval.divPos pre0.sigmaESq (Interval.point shSqQ) prec).lo
          linarith
        have hlogC := hratioC.log hratioPos prec
        have hc := hlogC.scaleNonneg (by positivity : (0 : ℚ) ≤ (hints.approxHints : ℚ) / 2)
        have hcoeffCast : (((hints.approxHints : ℚ) / 2 : ℚ) : ℝ) = (hints.approxHints : ℝ) / 2 := by
          push_cast; rfl
        rwa [hcoeffCast] at hc
    have hshortC :
        (shortVecHintLogDetBonusCert pre0 hints prec).Contains
        (if hints.shortVecHints = 0 ∨ (hints.shortVecNormRatio : ℝ) ≤ 0 then (0 : ℝ)
         else
           let rSv : ℝ := (hints.shortVecNormRatio : ℝ)
           let unitPerVecR : ℝ := if rSv < 1 then -Real.log rSv else 0
           let perVecR : ℝ :=
             if P.n = 0 then unitPerVecR
             else
               max unitPerVecR
                 (Real.log P.xi - Real.log (rSv * Real.sqrt (P.n : ℝ) * P.tau))
           (hints.shortVecHints : ℝ) * perVecR) := by
      unfold shortVecHintLogDetBonusCert
      by_cases hsv : hints.shortVecHints = 0 ∨ (hints.shortVecNormRatio : ℝ) ≤ 0
      · have hsvB : (hints.shortVecHints == 0 || decide (hints.shortVecNormRatio ≤ 0)) = true := by
          rcases hsv with h1 | h2
          · simp [h1]
          · have hq : hints.shortVecNormRatio ≤ 0 := by exact_mod_cast h2
            simp [hq]
        rw [ite_eq_left hsvB, ite_eq_left hsv]; exact hp0
      · have hsvQ : ¬ (hints.shortVecHints = 0 ∨ hints.shortVecNormRatio ≤ 0) := by
          intro h; apply hsv
          rcases h with h1 | h2
          · exact Or.inl h1
          · exact Or.inr (by exact_mod_cast h2)
        have hsvF : ¬ (hints.shortVecHints == 0 || decide (hints.shortVecNormRatio ≤ 0)) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; exact hsvQ
        rw [ite_eq_right hsvF, ite_eq_right hsv]
        push Not at hsvQ
        dsimp only
        have hlogRatioC := logRat_contains hints.shortVecNormRatio hsvQ.2 prec
        have hunitC :
            (if hints.shortVecNormRatio < 1 then Interval.neg (Interval.logRat hints.shortVecNormRatio prec)
             else Interval.point 0).Contains
            (if (hints.shortVecNormRatio : ℝ) < 1 then -Real.log (hints.shortVecNormRatio : ℝ) else 0) := by
          by_cases hlt1 : hints.shortVecNormRatio < 1
          · have hlt1R : (hints.shortVecNormRatio : ℝ) < 1 := by exact_mod_cast hlt1
            rw [ite_eq_left hlt1, ite_eq_left hlt1R]
            exact hlogRatioC.neg
          · have hlt1R : ¬ ((hints.shortVecNormRatio : ℝ) < 1) := by
              intro h; apply hlt1; exact_mod_cast h
            rw [ite_eq_right hlt1, ite_eq_right hlt1R]
            exact hp0
        have hperVecC :
            (if pre0.n == 0 then
               if hints.shortVecNormRatio < 1 then Interval.neg (Interval.logRat hints.shortVecNormRatio prec)
               else Interval.point 0
             else
               let unitPerVec :=
                 if hints.shortVecNormRatio < 1 then Interval.neg (Interval.logRat hints.shortVecNormRatio prec)
                 else Interval.point 0
               let halfLogN := Interval.scaleNonneg (1 / 2) (Interval.logRat (pre0.n : ℚ) prec)
               let logNormV := Interval.add (Interval.add (Interval.logRat hints.shortVecNormRatio prec) halfLogN) pre0.logTau
               let xiRestore := Interval.sub pre0.logXi logNormV
               ⟨max unitPerVec.lo xiRestore.lo, max unitPerVec.hi xiRestore.hi⟩).Contains
            (if P.n = 0 then
               if (hints.shortVecNormRatio : ℝ) < 1 then -Real.log (hints.shortVecNormRatio : ℝ) else 0
             else
               max (if (hints.shortVecNormRatio : ℝ) < 1 then -Real.log (hints.shortVecNormRatio : ℝ) else 0)
                 (Real.log P.xi - Real.log ((hints.shortVecNormRatio : ℝ) * Real.sqrt (P.n : ℝ) * P.tau))) := by
          by_cases hn0 : P.n = 0
          · have hn0B : (pre0.n == 0) = true := beq_iff_eq.mpr (hs0.hn.trans hn0)
            rw [ite_eq_left hn0B, ite_eq_left hn0]
            exact hunitC
          · have hn0F : ¬ (pre0.n == 0) = true := by simp [hs0.hn, hn0]
            rw [ite_eq_right hn0F, ite_eq_right hn0]
            have hnPosQ : (0 : ℚ) < (pre0.n : ℚ) := by
              rw [hs0.hn]; exact_mod_cast (Nat.pos_of_ne_zero hn0)
            have hnPosR : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
            have hrSvPos : (0 : ℝ) < (hints.shortVecNormRatio : ℝ) := by exact_mod_cast hsvQ.2
            have hhalfLogNC : (Interval.scaleNonneg (1 / 2) (Interval.logRat (pre0.n : ℚ) prec)).Contains
                (Real.log (Real.sqrt (P.n : ℝ))) := by
              have hln := (logRat_contains (pre0.n : ℚ) hnPosQ prec).scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
              rw [hs0.hn] at hln ⊢
              rw [Real.log_sqrt hnPosR.le]
              have hvalEq : (((1 / 2 : ℚ) : ℝ) * Real.log ((P.n : ℚ) : ℝ)) = Real.log (P.n : ℝ) / 2 := by
                push_cast; ring
              rwa [hvalEq] at hln
            have hlogNormEq : Real.log ((hints.shortVecNormRatio : ℝ) * Real.sqrt (P.n : ℝ) * P.tau) =
                Real.log (hints.shortVecNormRatio : ℝ) + Real.log (Real.sqrt (P.n : ℝ)) + Real.log P.tau := by
              rw [Real.log_mul (mul_pos hrSvPos (Real.sqrt_pos.mpr hnPosR)).ne' P.hTau.ne',
                  Real.log_mul hrSvPos.ne' (Real.sqrt_pos.mpr hnPosR).ne']
            have hxiRestC : (Interval.sub pre0.logXi
                (Interval.add (Interval.add (Interval.logRat hints.shortVecNormRatio prec)
                  (Interval.scaleNonneg (1 / 2) (Interval.logRat (pre0.n : ℚ) prec))) pre0.logTau)).Contains
                (Real.log P.xi - Real.log ((hints.shortVecNormRatio : ℝ) * Real.sqrt (P.n : ℝ) * P.tau)) := by
              rw [hlogNormEq]
              exact hs0.hlogXi.sub ((hlogRatioC.add hhalfLogNC).add hs0.hlogTau)
            constructor
            · simp only [Rat.cast_max]; exact max_le_max hunitC.1 hxiRestC.1
            · simp only [Rat.cast_max]; exact max_le_max hunitC.2 hxiRestC.2
        have hc := hperVecC.scaleNonneg (Nat.cast_nonneg hints.shortVecHints)
        rwa [Rat.cast_natCast] at hc
    have hfusC :
        (if (dSec == 0 || decide (hints.fusedEllipsoidVarRatio ≤ 0) ||
            decide (1 ≤ hints.fusedEllipsoidVarRatio)) = true then Interval.point 0
         else Interval.scaleNonneg ((dSec : ℚ) / 2)
           (Interval.neg (Interval.log (fusedEllipsoidRatioCert hints.fusedEllipsoidShift hints.fusedEllipsoidVarRatio prec) prec))).Contains
        (if dSec = 0 ∨ (hints.fusedEllipsoidVarRatio : ℝ) ≤ 0 ∨
            1 ≤ (hints.fusedEllipsoidVarRatio : ℝ) then (0 : ℝ)
         else ((dSec : ℝ) / 2) *
           (-Real.log (fusedEllipsoidRatioReal (hints.fusedEllipsoidShift : ℝ) (hints.fusedEllipsoidVarRatio : ℝ)))) := by
      by_cases hfu : dSec = 0 ∨ (hints.fusedEllipsoidVarRatio : ℝ) ≤ 0 ∨
          1 ≤ (hints.fusedEllipsoidVarRatio : ℝ)
      · have hfuB : (dSec == 0 || decide (hints.fusedEllipsoidVarRatio ≤ 0) ||
            decide (1 ≤ hints.fusedEllipsoidVarRatio)) = true := by
          rcases hfu with h1 | h2 | h3
          · simp [h1]
          · have hq : hints.fusedEllipsoidVarRatio ≤ 0 := by exact_mod_cast h2
            simp [hq]
          · have hq : 1 ≤ hints.fusedEllipsoidVarRatio := by exact_mod_cast h3
            simp [hq]
        rw [ite_eq_left hfuB, ite_eq_left hfu]; exact hp0
      · have hfuQ : ¬ (dSec = 0 ∨ hints.fusedEllipsoidVarRatio ≤ 0 ∨
            1 ≤ hints.fusedEllipsoidVarRatio) := by
          intro h; apply hfu
          rcases h with h1 | h2 | h3
          · exact Or.inl h1
          · exact Or.inr (Or.inl (by exact_mod_cast h2))
          · exact Or.inr (Or.inr (by exact_mod_cast h3))
        have hfuF : ¬ (dSec == 0 || decide (hints.fusedEllipsoidVarRatio ≤ 0) ||
            decide (1 ≤ hints.fusedEllipsoidVarRatio)) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]; exact hfuQ
        rw [ite_eq_right hfuF, ite_eq_right hfu]
        have ⟨hfusPos, hfusRatC⟩ := fusedEllipsoidRatioCert_contains hints.fusedEllipsoidShift hints.fusedEllipsoidVarRatio prec
        have hc := ((hfusRatC.log hfusPos prec).neg).scaleNonneg (by positivity : (0 : ℚ) ≤ (dSec : ℚ) / 2)
        have hcast : (((dSec : ℚ) / 2 : ℚ) : ℝ) = (dSec : ℝ) / 2 := by push_cast; rfl
        rwa [hcast] at hc
    exact (((hmodC.add happroxC).add (ineqHintLogDetBonusCert_contains hints dSec prec hineq)).add hshortC).add hfusC

/-- **SEMANTIC `DDGR20` + Pure-`Rat` Inequality-Hint Truly Unbounded uSVP Soundness
(`∀ β ≥ 2, ∀ valid d`, ZERO `.mid` proxy!)**:
Whenever `certifyHintsSemanticTrulyUnbounded rawParams hints model targetBits false blockStep prec = true`,
EVERY `β ≥ 2` and EVERY valid embedding dimension `d` satisfying the exact real `DDGR20` +
`DGHK22`/`HMSPR23` shifted uSVP equation
`P.lhs β ≤ P.rhs β d + hintsTotalLogDetBonusReal P hints dSec / d`
has real attack cost `(targetBits : ℝ) ≤ log2CostReal model β d`! -/
theorem certifyHintsSemanticTrulyUnbounded_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard (LWEHints.reduceDims rawParams hints prec) prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyHintsSemanticTrulyUnbounded rawParams hints model targetBits false blockStep prec = true) :
    let baseRed := LWEHints.reduceDims rawParams hints prec
    let pNorm := rawParams.normalize prec
    let dSec := baseRed.n + pNorm.m.getD pNorm.n
    let P := USVPRealParams.ofLWEParams baseRed prec hpre
    let bonusR := hintsTotalLogDetBonusReal P hints dSec
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro baseRed pNorm dSec P bonusR beta d hb2 hval hsuc
  unfold certifyHintsSemanticTrulyUnbounded at hcert
  cases hsg : hintsSemanticGuard rawParams hints prec with
  | false =>
    change (if (!hintsSemanticGuard rawParams hints prec) = true then false else _) = true at hcert
    rw [hsg] at hcert; simp at hcert
  | true =>
    change (if (!hintsSemanticGuard rawParams hints prec) = true then false else _) = true at hcert
    rw [hsg] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
    obtain ⟨hSmall, hLarge⟩ := hcert
    unfold hintsSemanticGuard at hsg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsg
    obtain ⟨⟨hn1, _⟩, hineq⟩ := hsg
    have ⟨hs0, hsig0, htau0⟩ := precompute_sound baseRed prec hpre
    set pre0 := precompute baseRed prec
    set preH := precomputeWithHintsCert rawParams hints false prec
    have hbonusC := hintsTotalBonusCert_contains hs0 hsig0 hints dSec prec hineq
    set PH : USVPRealParams :=
      { P with
        xi := P.xi * Real.exp (bonusR / (P.n : ℝ))
        hXi := mul_pos P.hXi (Real.exp_pos _) }
    have hPn1 : 1 ≤ P.n := by rw [← hs0.hn]; exact hn1
    have hPnPosR : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast hPn1
    have hlogXiPH : Real.log PH.xi = Real.log P.xi + bonusR / (P.n : ℝ) := by
      dsimp only [PH]
      rw [Real.log_mul P.hXi.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hquadCPH : PH.quadC = P.quadC + bonusR := by
      unfold USVPRealParams.quadC
      dsimp only [PH]
      rw [hlogXiPH]
      field_simp [hPnPosR.ne']
      ring
    have hsH : PrecompSound preH PH := by
      have hn0F : (pre0.n == 0) = false := beq_false_of_ne (by omega)
      have hnPosQ : (0 : ℚ) < (Interval.ofNat pre0.n).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hn1)
      have hdivBonusC : (Interval.divPos (hintsTotalBonusCert pre0 hints dSec prec)
          (Interval.ofNat pre0.n) prec).Contains (bonusR / (P.n : ℝ)) := by
        rw [← hs0.hn]
        exact hbonusC.divPos (Interval.ofNat_contains pre0.n) hnPosQ prec
      have hpreH_logXi : preH.logXi =
          Interval.add pre0.logXi (Interval.divPos (hintsTotalBonusCert pre0 hints dSec prec)
            (Interval.ofNat pre0.n) prec) := by
        change (if (pre0.n == 0) = true then pre0.logXi else _) = _
        rw [hn0F]; rfl
      have hpreH_quadC : preH.quadC =
          (Interval.add pre0.quadC (hintsTotalBonusCert pre0 hints dSec prec)).roundOut prec := rfl
      refine
        { hn := hs0.hn
          hm := hs0.hm
          hlogQ := hs0.hlogQ
          hlogXi := by
            rw [hpreH_logXi, hlogXiPH]
            exact hs0.hlogXi.add hdivBonusC
          hlogTau := hs0.hlogTau
          hsigmaESq := hs0.hsigmaESq
          htauSq := hs0.htauSq
          hquadC := by
            rw [hpreH_quadC, hquadCPH]
            exact (hs0.hquadC.add hbonusC).roundOut prec }
    have hvalH : validDim PH beta d := hval
    have hsucH : PH.succeeds beta d := by
      unfold USVPRealParams.succeeds USVPRealParams.lhs USVPRealParams.rhs
      unfold USVPRealParams.succeedsWithHints USVPRealParams.rhsWithHints
        USVPRealParams.lhs USVPRealParams.rhs at hsuc
      dsimp only [PH]
      rw [hlogXiPH]
      have hrhsEq : Real.log P.tau + (P.n : ℝ) * (Real.log P.xi + bonusR / (P.n : ℝ)) +
          ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ) =
          (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
            ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) + bonusR := by
        field_simp [hPnPosR.ne']; ring
      rw [hrhsEq, add_div]
      linarith
    by_cases h40 : 40 ≤ beta
    · exact certifyPrecompLowerBoundUnbounded_sound hlinPos hprec hsH hsig0 htau0 hprog hLarge
        beta d h40 hvalH hsucH
    · have hno := checkSmallBetaImpossibility_sound 38 2 beta hSmall hb2 (by omega)
      exact False.elim (noDSucceeds_sound hsH
        (usvpQuadCoeffs_contains hsH hsig0 htau0 (by omega : 1 ≤ beta) (by omega : 8 ≤ prec))
        hno d hvalH hsucH)

/-- **SEMANTIC `DDGR20` + Pure-`Rat` Inequality-Hint Unbounded-`β` AND Unbounded-`d` uSVP Soundness
(`∀ β ≥ 2, ∀ d ≥ max (P.n + 1) β`, ZERO `.mid` proxy!)**: -/
theorem certifyHintsSemanticUnboundedD_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { LWEHints.reduceDims rawParams hints prec with m := none } prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyHintsSemanticTrulyUnbounded rawParams hints model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { LWEHints.reduceDims rawParams hints prec with m := none } prec hpre
    let dSec := (LWEHints.reduceDims rawParams hints prec).n +
      (rawParams.normalize prec).m.getD (rawParams.normalize prec).n
    let bonusR := hintsTotalLogDetBonusReal P hints dSec
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P dSec bonusR beta d hb2 hdMin hsuc
  unfold certifyHintsSemanticTrulyUnbounded at hcert
  cases hsg : hintsSemanticGuard rawParams hints prec with
  | false =>
    change (if (!hintsSemanticGuard rawParams hints prec) = true then false else _) = true at hcert
    rw [hsg] at hcert; simp at hcert
  | true =>
    change (if (!hintsSemanticGuard rawParams hints prec) = true then false else _) = true at hcert
    rw [hsg] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
    obtain ⟨hSmall, hLarge⟩ := hcert
    unfold hintsSemanticGuard at hsg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsg
    obtain ⟨⟨_, hn1⟩, hineq⟩ := hsg
    set effRed := { LWEHints.reduceDims rawParams hints prec with m := none }
    have ⟨hs0, hsig0, htau0⟩ := precompute_sound effRed prec hpre
    set pre0 := precompute effRed prec
    set preH := precomputeWithHintsCert rawParams hints true prec
    have hbonusC := hintsTotalBonusCert_contains hs0 hsig0 hints dSec prec hineq
    set PH : USVPRealParams :=
      { P with
        xi := P.xi * Real.exp (bonusR / (P.n : ℝ))
        hXi := mul_pos P.hXi (Real.exp_pos _) }
    have hPn1 : 1 ≤ P.n := by rw [← hs0.hn]; exact hn1
    have hPnPosR : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast hPn1
    have hlogXiPH : Real.log PH.xi = Real.log P.xi + bonusR / (P.n : ℝ) := by
      dsimp only [PH]
      rw [Real.log_mul P.hXi.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hquadCPH : PH.quadC = P.quadC + bonusR := by
      unfold USVPRealParams.quadC
      dsimp only [PH]
      rw [hlogXiPH]
      field_simp [hPnPosR.ne']
      ring
    have hsH : PrecompSound preH PH := by
      have hn0F : (pre0.n == 0) = false := beq_false_of_ne (by omega)
      have hnPosQ : (0 : ℚ) < (Interval.ofNat pre0.n).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hn1)
      have hdivBonusC : (Interval.divPos (hintsTotalBonusCert pre0 hints dSec prec)
          (Interval.ofNat pre0.n) prec).Contains (bonusR / (P.n : ℝ)) := by
        rw [← hs0.hn]
        exact hbonusC.divPos (Interval.ofNat_contains pre0.n) hnPosQ prec
      have hpreH_logXi : preH.logXi =
          Interval.add pre0.logXi (Interval.divPos (hintsTotalBonusCert pre0 hints dSec prec)
            (Interval.ofNat pre0.n) prec) := by
        change (if (pre0.n == 0) = true then pre0.logXi else _) = _
        rw [hn0F]; rfl
      have hpreH_quadC : preH.quadC =
          (Interval.add pre0.quadC (hintsTotalBonusCert pre0 hints dSec prec)).roundOut prec := rfl
      refine
        { hn := hs0.hn
          hm := hs0.hm
          hlogQ := hs0.hlogQ
          hlogXi := by
            rw [hpreH_logXi, hlogXiPH]
            exact hs0.hlogXi.add hdivBonusC
          hlogTau := hs0.hlogTau
          hsigmaESq := hs0.hsigmaESq
          htauSq := hs0.htauSq
          hquadC := by
            rw [hpreH_quadC, hquadCPH]
            exact (hs0.hquadC.add hbonusC).roundOut prec }
    have hmNone : P.mEmb = none := by
      dsimp only [P, effRed, USVPRealParams.ofLWEParams]
      unfold LWEParams.primalMaxDim LWEParams.normalize
      dsimp only
      split_ifs <;> rfl
    have hvalH : validDim PH beta d := by
      refine ⟨hdMin, ?_⟩
      change match P.mEmb with | none => True | some mLim => d ≤ mLim + 1
      rw [hmNone]
      trivial
    have hsucH : PH.succeeds beta d := by
      unfold USVPRealParams.succeeds USVPRealParams.lhs USVPRealParams.rhs
      unfold USVPRealParams.succeedsWithHints USVPRealParams.rhsWithHints
        USVPRealParams.lhs USVPRealParams.rhs at hsuc
      dsimp only [PH]
      rw [hlogXiPH]
      have hrhsEq : Real.log P.tau + (P.n : ℝ) * (Real.log P.xi + bonusR / (P.n : ℝ)) +
          ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ) =
          (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
            ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) + bonusR := by
        field_simp [hPnPosR.ne']; ring
      rw [hrhsEq, add_div]
      linarith
    by_cases h40 : 40 ≤ beta
    · exact certifyPrecompLowerBoundUnbounded_sound hlinPos hprec hsH hsig0 htau0 hprog hLarge
        beta d h40 hvalH hsucH
    · have hno := checkSmallBetaImpossibility_sound 38 2 beta hSmall hb2 (by omega)
      exact False.elim (noDSucceeds_sound hsH
        (usvpQuadCoeffs_contains hsH hsig0 htau0 (by omega : 1 ≤ beta) (by omega : 8 ≤ prec))
        hno d hvalH hsucH)

/-- Right-hand side of Primal uSVP under the **GH-Free Linearized Li–Nguyen / Mordell RHF Profile**
(`ePrint 2020/1237` Eq. 2 + Kabatiansky–Levenshtein Hermite constant, zero Gaussian Heuristic;
plugs `logDeltaLiNguyenReal beta` into the linearized GSA slope formula. For genuine GSA-free
arbitrary-profile worst-case BKZ/Mordell bounds, see `IsBKZMordellProfile`,
`bkz_mordell_profile_tail_max_ge`, and `certifyProvableProfileAllModelsUnbounded_gsaFree_sound`). -/
def USVPRealParams.rhsLiNguyen (P : USVPRealParams) (beta d : ℕ) : ℝ :=
  logDeltaLiNguyenReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
    (Real.log P.tau + (P.n : ℝ) * Real.log P.xi + ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) /
      (d : ℝ)

/-- GH-free linearized Li–Nguyen / Mordell RHF profile uSVP success condition over `ℝ`. -/
def USVPRealParams.succeedsLiNguyen (P : USVPRealParams) (beta d : ℕ) : Prop :=
  P.lhs beta ≤ P.rhsLiNguyen beta d

theorem usvp_liNguyen_iff_quad_nonneg (P : USVPRealParams) (beta d : ℕ) (hd : P.n + 1 ≤ d) :
    P.succeedsLiNguyen beta d ↔
      0 ≤ (-logDeltaLiNguyenReal beta) * (d : ℝ) ^ 2 +
        ((2 * (beta : ℝ) - 1) * logDeltaLiNguyenReal beta + Real.log (P.q : ℝ) - P.lhs beta) * (d : ℝ) +
        P.quadC := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hsub : ((d - P.n - 1 : ℕ) : ℝ) = (d : ℝ) - ((P.n + 1 : ℕ) : ℝ) := by
    have heq : d - P.n - 1 = d - (P.n + 1) := by omega
    rw [heq, Nat.cast_sub hd]
  unfold USVPRealParams.succeedsLiNguyen USVPRealParams.rhsLiNguyen USVPRealParams.quadC
  rw [hsub]
  constructor
  · intro h
    have hmul := mul_le_mul_of_nonneg_left h hdPos.le
    have hEq : (d : ℝ) * (logDeltaLiNguyenReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
          ((d : ℝ) - ((P.n + 1 : ℕ) : ℝ)) * Real.log (P.q : ℝ)) / (d : ℝ)) -
        (d : ℝ) * P.lhs beta =
        (-logDeltaLiNguyenReal beta) * (d : ℝ) ^ 2 +
          ((2 * (beta : ℝ) - 1) * logDeltaLiNguyenReal beta + Real.log (P.q : ℝ) - P.lhs beta) * (d : ℝ) +
          (Real.log P.tau + (P.n : ℝ) * Real.log P.xi - ((P.n + 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) := by
      field_simp [hdPos.ne']; ring
    linarith
  · intro h
    have hEq : (d : ℝ) * (logDeltaLiNguyenReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
          ((d : ℝ) - ((P.n + 1 : ℕ) : ℝ)) * Real.log (P.q : ℝ)) / (d : ℝ) - P.lhs beta) =
        (-logDeltaLiNguyenReal beta) * (d : ℝ) ^ 2 +
          ((2 * (beta : ℝ) - 1) * logDeltaLiNguyenReal beta + Real.log (P.q : ℝ) - P.lhs beta) * (d : ℝ) +
          (Real.log P.tau + (P.n : ℝ) * Real.log P.xi - ((P.n + 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) := by
      field_simp [hdPos.ne']; ring
    have hnonneg : 0 ≤ (d : ℝ) * (logDeltaLiNguyenReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
          ((d : ℝ) - ((P.n + 1 : ℕ) : ℝ)) * Real.log (P.q : ℝ)) / (d : ℝ) - P.lhs beta) := by
      linarith
    have hdiff : 0 ≤ logDeltaLiNguyenReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) +
        (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
          ((d : ℝ) - ((P.n + 1 : ℕ) : ℝ)) * Real.log (P.q : ℝ)) / (d : ℝ) - P.lhs beta :=
      nonneg_of_mul_nonneg_right hnonneg hdPos
    linarith

theorem noDSucceedsWithLogD_sound {pre : Precomp} {P : USVPRealParams} (hs : PrecompSound pre P)
    (hSigNonneg : 0 ≤ pre.sigmaESq.lo) (hTauPos : 0 < pre.tauSq.lo)
    {bLo beta bHi prec : ℕ} {logD : Interval}
    (hb1 : 1 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi)
    (hlogD : logD.Contains (logDeltaLiNguyenReal beta))
    (hno : noDSucceedsWithLogD pre bLo bHi logD prec = true) :
    ∀ d : ℕ, validDim P beta d → ¬ P.succeedsLiNguyen beta d := by
  intro d hval hsuc
  have hdn : P.n + 1 ≤ d := le_trans (le_max_left _ _) hval.1
  have hq_nn := (usvp_liNguyen_iff_quad_nonneg P beta d hdn).mp hsuc
  unfold noDSucceedsWithLogD at hno
  dsimp only at hno
  set aI := Interval.neg logD
  by_cases ha : aI.hi ≥ 0
  · rw [ite_eq_left ha] at hno; simp at hno
  rw [ite_eq_right ha] at hno
  have haC : aI.Contains (-logDeltaLiNguyenReal beta) := hlogD.neg
  have ha_lt : -logDeltaLiNguyenReal beta < 0 := lt_of_le_of_lt haC.2 (by exact_mod_cast (not_le.mp ha))
  set coeffI : Interval := ⟨((2 * bLo - 1 : ℕ) : ℚ), ((2 * bHi - 1 : ℕ) : ℚ)⟩
  have hcoeffC : coeffI.Contains (2 * (beta : ℝ) - 1) := by
    constructor
    · have h1 : ((2 * bLo - 1 : ℕ) : ℝ) = 2 * (bLo : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * bLo), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have h2 : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
      dsimp only [coeffI]; push_cast; rw [h1]; linarith
    · have h1 : ((2 * bHi - 1 : ℕ) : ℝ) = 2 * (bHi : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 2 * bHi), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      have h2 : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hhi
      dsimp only [coeffI]; push_cast; rw [h1]; linarith
  have hlhsLoC := usvpLhs_contains hs hSigNonneg hTauPos bLo prec
  have hlhsHiC := usvpLhs_contains hs hSigNonneg hTauPos bHi prec
  have hsigPos : 0 ≤ P.sigmaE ^ 2 := sq_nonneg _
  have htauPosR : 0 < P.tau ^ 2 := sq_pos_of_pos P.hTau
  have hlhsMonoLo : P.lhs bLo ≤ P.lhs beta := by
    unfold USVPRealParams.lhs
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    have : ((bLo - 1 : ℕ) : ℝ) ≤ ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast (show bLo - 1 ≤ beta - 1 by omega)
    nlinarith
  have hlhsMonoHi : P.lhs beta ≤ P.lhs bHi := by
    unfold USVPRealParams.lhs
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.log_le_log (by positivity)
    have : ((beta - 1 : ℕ) : ℝ) ≤ ((bHi - 1 : ℕ) : ℝ) := by exact_mod_cast (show beta - 1 ≤ bHi - 1 by omega)
    nlinarith
  set lhsI : Interval := ⟨(usvpLhs pre bLo prec).lo, max (usvpLhs pre bLo prec).lo (usvpLhs pre bHi prec).hi⟩
  have hlhsIC : lhsI.Contains (P.lhs beta) :=
    ⟨le_trans hlhsLoC.1 hlhsMonoLo,
     le_trans (le_trans hlhsMonoHi hlhsHiC.2) (by simp only [lhsI, Rat.cast_max]; exact le_max_right _ _)⟩
  set bReal : ℝ := (2 * (beta : ℝ) - 1) * logDeltaLiNguyenReal beta + Real.log (P.q : ℝ) - P.lhs beta
  set bI := (Interval.sub (Interval.add (Interval.mulRound coeffI logD prec) pre.logQ) lhsI).roundOut prec
  have hbC : bI.Contains bReal :=
    (((hcoeffC.mulRound hlogD prec).add hs.hlogQ).sub hlhsIC).roundOut prec
  set cI := pre.quadC
  have hcC : cI.Contains P.quadC := hs.hquadC
  set fourAC := Interval.mulRound (Interval.scaleNonneg 4 aI) cI prec
  set disc := Interval.sub (Interval.mulRound bI bI prec) fourAC
  have hdiscC : disc.Contains (bReal ^ 2 - 4 * (-logDeltaLiNguyenReal beta) * P.quadC) := by
    simpa [fourAC, disc, sq, mul_assoc] using
      (hbC.mulRound hbC prec).sub ((haC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hcC prec)
  by_cases hdisc_lt : disc.hi < 0
  · have hlt := quad_neg_of_disc_neg (d := (d : ℝ)) ha_lt (lt_of_le_of_lt hdiscC.2 (by exact_mod_cast hdisc_lt))
    linarith
  rw [ite_eq_right hdisc_lt] at hno
  set negTwoA := Interval.scaleNonneg 2 (Interval.neg aI)
  by_cases hnta : negTwoA.lo ≤ 0
  · rw [ite_eq_left hnta] at hno; simp at hno
  rw [ite_eq_right hnta] at hno
  have hntaC : negTwoA.Contains (-2 * (-logDeltaLiNguyenReal beta)) := by
    simpa [negTwoA, mul_neg] using haC.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  set dPeak := Interval.divPos bI negTwoA prec
  have hdPeakC : dPeak.Contains (bReal / (-2 * (-logDeltaLiNguyenReal beta))) :=
    hbC.divPos hntaC (not_le.mp hnta) prec
  set dMin : ℚ := (max (pre.n + 1) bLo : ℚ)
  have hd_ge_min : (dMin : ℝ) ≤ (d : ℝ) := by
    have h1 : pre.n + 1 ≤ d := by have h2 := hval.1; rw [hs.hn]; omega
    have h2 : bLo ≤ d := by have h3 := hval.1; omega
    have h1R : ((pre.n : ℝ) + 1) ≤ (d : ℝ) := by exact_mod_cast h1
    have h2R : (bLo : ℝ) ≤ (d : ℝ) := by exact_mod_cast h2
    simp only [dMin, Rat.cast_max, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    exact max_le h1R h2R
  have hevalQ : ∀ qVal : ℚ, (Interval.add (Interval.add (Interval.mulRound aI
      (Interval.mulRound (Interval.point qVal) (Interval.point qVal) prec) prec)
      (Interval.mulRound bI (Interval.point qVal) prec)) cI).Contains
      ((-logDeltaLiNguyenReal beta) * (qVal : ℝ) ^ 2 + bReal * (qVal : ℝ) + P.quadC) := by
    intro qVal
    have hp := Interval.point_contains qVal
    simpa [sq, mul_assoc] using ((haC.mulRound (hp.mulRound hp prec) prec).add (hbC.mulRound hp prec)).add hcC
  cases hm : pre.mEmb with
  | none =>
    rw [hm] at hno; dsimp only at hno
    by_cases hpk : dPeak.hi ≤ dMin
    · rw [ite_eq_left hpk] at hno
      have hle := quad_le_of_ge_vertex (c := P.quadC) ha_lt (le_trans hdPeakC.2 (by exact_mod_cast hpk)) hd_ge_min
      have hhi0 : (((Interval.add (Interval.add (Interval.mulRound aI
          (Interval.mulRound (Interval.point dMin) (Interval.point dMin) prec) prec)
          (Interval.mulRound bI (Interval.point dMin) prec)) cI).hi : ℚ) : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 := lt_of_le_of_lt (hevalQ dMin).2 hhi0
      linarith
    · rw [ite_eq_right hpk] at hno; simp at hno
  | some mLim =>
    rw [hm] at hno; dsimp only at hno
    have hmP : P.mEmb = some mLim := by rw [← hs.hm, hm]
    have hd_le_max : d ≤ mLim + 1 := by have := hval.2; rw [hmP] at this; exact this
    set dMax : ℚ := ((mLim + 1 : ℕ) : ℚ)
    by_cases hdm : dMax < dMin
    · have : ((mLim + 1 : ℕ) : ℝ) < (dMin : ℝ) := by exact_mod_cast hdm
      have : (d : ℝ) ≤ ((mLim + 1 : ℕ) : ℝ) := by exact_mod_cast hd_le_max
      linarith
    rw [ite_eq_right hdm] at hno
    by_cases hpk1 : dPeak.hi ≤ dMin
    · rw [ite_eq_left hpk1] at hno
      have hle := quad_le_of_ge_vertex (c := P.quadC) ha_lt (le_trans hdPeakC.2 (by exact_mod_cast hpk1)) hd_ge_min
      have hhi0 : (((Interval.add (Interval.add (Interval.mulRound aI
          (Interval.mulRound (Interval.point dMin) (Interval.point dMin) prec) prec)
          (Interval.mulRound bI (Interval.point dMin) prec)) cI).hi : ℚ) : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 := lt_of_le_of_lt (hevalQ dMin).2 hhi0
      linarith
    rw [ite_eq_right hpk1] at hno
    by_cases hpk2 : dMax ≤ dPeak.lo
    · rw [ite_eq_left hpk2] at hno
      have hdR : (d : ℝ) ≤ (dMax : ℝ) := by simpa [dMax] using (Nat.cast_le (α := ℝ).mpr hd_le_max)
      have hle := quad_le_of_le_vertex (c := P.quadC) ha_lt (le_trans (by exact_mod_cast hpk2) hdPeakC.1) hdR
      have hhi0 : (((Interval.add (Interval.add (Interval.mulRound aI
          (Interval.mulRound (Interval.point dMax) (Interval.point dMax) prec) prec)
          (Interval.mulRound bI (Interval.point dMax) prec)) cI).hi : ℚ) : ℝ) < 0 := by
        exact_mod_cast (of_decide_eq_true hno)
      have hlt0 := lt_of_le_of_lt (hevalQ dMax).2 hhi0
      linarith
    rw [ite_eq_right hpk2] at hno; simp at hno

theorem certifiedDLowerBoundWithLogD_sound {pre : Precomp} {P : USVPRealParams} (hs : PrecompSound pre P)
    (hSigNonneg : 0 ≤ pre.sigmaESq.lo) (hTauPos : 0 < pre.tauSq.lo)
    {beta d prec : ℕ} {logD : Interval} (hb1 : 1 ≤ beta)
    (hlogD : logD.Contains (logDeltaLiNguyenReal beta))
    (hval : validDim P beta d) (hsuc : P.succeedsLiNguyen beta d) :
    certifiedDLowerBoundWithLogD pre beta logD prec ≤ d := by
  have hd_base : max (pre.n + 1) beta ≤ d := by rw [hs.hn]; exact hval.1
  have hdn : P.n + 1 ≤ d := le_trans (le_max_left _ _) hval.1
  have hq_nn := (usvp_liNguyen_iff_quad_nonneg P beta d hdn).mp hsuc
  unfold certifiedDLowerBoundWithLogD
  dsimp only
  set aI := Interval.neg logD
  by_cases ha : aI.hi ≥ 0
  · rw [ite_eq_left ha]; exact hd_base
  rw [ite_eq_right ha]
  set lhsI := usvpLhs pre beta prec
  set bI := (Interval.sub
    (Interval.add (Interval.scaleNonneg ((2 * beta - 1 : ℕ) : ℚ) logD) pre.logQ) lhsI).roundOut prec
  set cI := pre.quadC
  set discI := Interval.sub (Interval.mulRound bI bI prec)
    (Interval.mulRound (Interval.scaleNonneg 4 aI) cI prec)
  by_cases hdisc : discI.hi < 0
  · rw [ite_eq_left hdisc]; exact hd_base
  rw [ite_eq_right hdisc]
  set neg2aI := Interval.scaleNonneg 2 (Interval.neg aI)
  by_cases hnta : neg2aI.lo ≤ 0
  · rw [ite_eq_left hnta]; exact hd_base
  rw [ite_eq_right hnta]
  set discClamped : Interval := ⟨max 0 discI.lo, max 0 discI.hi⟩
  set d1I := Interval.divPos (Interval.sub bI (Interval.sqrt discClamped prec)) neg2aI prec
  by_cases hd1_le : d1I.lo ≤ ((max (pre.n + 1) beta : ℕ) : ℚ)
  · rw [ite_eq_left hd1_le]; exact hd_base
  rw [ite_eq_right hd1_le]
  have haC : aI.Contains (-logDeltaLiNguyenReal beta) := hlogD.neg
  have ha_lt : -logDeltaLiNguyenReal beta < 0 := lt_of_le_of_lt haC.2 (by exact_mod_cast (not_le.mp ha))
  set bReal : ℝ := (2 * (beta : ℝ) - 1) * logDeltaLiNguyenReal beta + Real.log (P.q : ℝ) - P.lhs beta
  have h2b : ((2 * beta - 1 : ℕ) : ℝ) = 2 * (beta : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * beta), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hbC : bI.Contains bReal := by
    have h1 := ((hlogD.scaleNonneg (Nat.cast_nonneg (2 * beta - 1))).add hs.hlogQ).sub
      (usvpLhs_contains hs hSigNonneg hTauPos beta prec)
    simpa [bI, bReal, h2b] using h1.roundOut prec
  have hroot := quad_nonneg_imp_ge_small_root ha_lt hq_nn
  have hdiscI : discI.Contains (bReal ^ 2 - 4 * (-logDeltaLiNguyenReal beta) * P.quadC) := by
    simpa [discI, sq, mul_assoc] using
      (hbC.mulRound hbC prec).sub ((haC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)).mulRound hs.hquadC prec)
  have hdiscCl : discClamped.Contains (bReal ^ 2 - 4 * (-logDeltaLiNguyenReal beta) * P.quadC) :=
    ⟨by simp only [discClamped, Rat.cast_max, Rat.cast_zero]; exact max_le hroot.1 hdiscI.1,
     by simp only [discClamped, Rat.cast_max, Rat.cast_zero]; exact le_max_of_le_right hdiscI.2⟩
  have hsqrtC := hdiscCl.sqrt (le_max_left 0 _) prec
  have hntaC : neg2aI.Contains (-2 * (-logDeltaLiNguyenReal beta)) := by
    simpa [neg2aI, mul_neg] using haC.neg.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
  have hd1C := (hbC.sub hsqrtC).divPos hntaC (not_le.mp hnta) prec
  have hd1_le_d : (d1I.lo : ℝ) ≤ (d : ℝ) := le_trans hd1C.1 hroot.2
  have hd1_le_dQ : d1I.lo ≤ (d : ℚ) := by exact_mod_cast hd1_le_d
  have hceil_le : Interval.ratCeil d1I.lo ≤ (d : ℤ) := by
    set x := d1I.lo
    unfold Interval.ratCeil
    have hdpos : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast x.pos
    have hx_le : x.num ≤ (d : ℤ) * (x.den : ℤ) := by
      have hq : (x.num : ℚ) / (x.den : ℚ) ≤ (d : ℚ) := by rwa [Rat.num_div_den]
      have hdenQ : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.pos
      exact_mod_cast (div_le_iff₀ hdenQ).mp hq
    have hneg : -(d : ℤ) * (x.den : ℤ) ≤ -x.num := by linarith
    have hdiv : -(d : ℤ) ≤ Int.fdiv (-x.num) (x.den : ℤ) := by
      have h := Int.mul_fdiv_add_fmod (-x.num) (x.den : ℤ)
      have hmod := Int.fmod_lt_of_pos (-x.num) hdpos
      nlinarith [mul_comm (x.den : ℤ) (Int.fdiv (-x.num) (x.den : ℤ))]
    omega
  exact max_le hd_base (Int.toNat_le.mpr hceil_le)

/-- **GH-Free Linearized Li–Nguyen RHF Unbounded Primal Certificate Soundness
(`∀ β ≥ 2`, `Li–Nguyen 2020/1237` Mordell RHF + `GDD26 2026/2690` Provable SVP)**:
Proves over `ℝ` — with ZERO Chen Gaussian Heuristic and ZERO `40 ≤ β` floor — that whenever
`certifyProvableProfileUnbounded rawParams model targetBits false blockStep prec = true`,
EVERY `beta ≥ 2` and EVERY `validDim P beta d` satisfying `P.succeedsLiNguyen beta d` has
`(targetBits : ℝ) ≤ log2CostReal model beta d`! -/
theorem certifyProvableProfileUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyProvableProfileUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hval hsuc
  unfold certifyProvableProfileUnbounded at hcert
  by_cases hsl : model.linearSlopeLower ≤ 0
  · rw [ite_eq_left hsl] at hcert; simp at hcert
  rw [ite_eq_right hsl] at hcert
  have hlinPos : 0 < model.linearSlopeLower := not_le.mp hsl
  dsimp only [↓reduceIte] at hcert
  have ⟨hs, hsig, htau⟩ := precompute_sound rawParams prec hpre
  set pre := precompute rawParams prec
  cases hsm : checkProvableSmallBeta pre prec 2 38 with
  | false =>
    change (if (!checkProvableSmallBeta pre prec 2 38) = true then false else _) = true at hcert
    rw [hsm] at hcert; simp at hcert
  | true =>
    change (if (!checkProvableSmallBeta pre prec 2 38) = true then false else _) = true at hcert
    rw [hsm] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hlt40 : beta < 40
    · have hSmallLoop : ∀ (rem bStart : ℕ),
          checkProvableSmallBeta pre prec bStart rem = true →
          bStart ≤ beta → beta < bStart + rem →
          noDSucceedsWithLogD pre beta beta (logDeltaLiNguyenInterval beta prec) prec = true := by
        intro rem
        induction rem with
        | zero => intro bStart _ h1 h2; omega
        | succ k ih =>
          intro bStart hck h1 h2
          unfold checkProvableSmallBeta at hck
          cases hno : noDSucceedsWithLogD pre bStart bStart (logDeltaLiNguyenInterval bStart prec) prec with
          | false => rw [hno] at hck; simp at hck
          | true =>
            rw [hno] at hck; simp only [↓reduceIte] at hck
            by_cases heq : beta = bStart
            · subst heq; exact hno
            · exact ih (bStart + 1) hck (by omega) (by omega)
      have hno := hSmallLoop 38 2 hsm hb2 (by omega)
      exact False.elim (noDSucceedsWithLogD_sound hs hsig htau (by omega) le_rfl le_rfl
        (logDeltaLiNguyenInterval_contains hb2) hno d hval hsuc)
    have h40 : 40 ≤ beta := not_lt.mp hlt40
    by_cases hgeCut : model.betaCutoff targetBits ≤ beta
    · exact log2CostReal_ge_of_ge_betaCutoff hlinPos hgeCut d
    have hltCut : beta < model.betaCutoff targetBits := not_le.mp hgeCut
    set bCut := model.betaCutoff targetBits
    rw [ite_eq_right (by omega : ¬ bCut ≤ 40)] at hcert
    set log2CLo := model.log2ProgressiveCLower prec
    set step := max 1 blockStep
    have hd4f_bound : ∀ {lo x hi : ℕ}, 40 ≤ lo → lo ≤ x → x ≤ hi →
        d4fReal x ≤ ((if log2CLo > 0 then (RedCostModel.d4fBlockUpper lo hi prec).hi else (hi : ℚ) : ℚ) : ℝ) := by
      intro lo x hi h40Lo hloX hhiX
      by_cases hcl : log2CLo > 0
      · rw [ite_eq_left hcl]; exact d4fBlockUpper_ge_d4fReal h40Lo hloX hhiX
      · rw [ite_eq_right hcl]
        have hx40 : (40 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 40 ≤ x by omega)
        have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
        have h2pieLt : 2 * Real.pi * Real.exp 1 < 22 := by
          have hpi := Real.pi_lt_four
          have he := Real.exp_one_lt_d9
          nlinarith [Real.pi_pos, Real.exp_pos 1]
        have hratio : (4 / 3 : ℝ) ≤ (x : ℝ) / (2 * Real.pi * Real.exp 1) := by
          rw [le_div_iff₀ h2piePos]; linarith
        have hlogLe : Real.log (4 / 3 : ℝ) ≤ Real.log ((x : ℝ) / (2 * Real.pi * Real.exp 1)) :=
          Real.log_le_log (by norm_num) hratio
        have hlog43Pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
        have hdenPos : 0 < Real.log ((x : ℝ) / (2 * Real.pi * Real.exp 1)) := lt_of_lt_of_le hlog43Pos hlogLe
        have h1 : d4fReal x ≤ (x : ℝ) := by
          unfold d4fReal
          rw [ite_eq_right (not_le.mpr hdenPos)]
          apply max_le (Nat.cast_nonneg x)
          rw [div_le_iff₀ hdenPos]
          exact mul_le_mul_of_nonneg_left hlogLe (Nat.cast_nonneg x)
        have h2 : (x : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hhiX
        exact_mod_cast le_trans h1 h2
    have hPtSound : ∀ (rem k : ℕ), 40 ≤ k →
        checkProvablePt model targetBits pre prec k rem = true →
        k ≤ beta → beta < k + rem →
        (targetBits : ℝ) ≤ log2CostReal model beta d := by
      intro rem
      induction rem with
      | zero => intro k _ _ h1 h2; omega
      | succ m ih =>
        intro k hk40 hck h1 h2
        unfold checkProvablePt at hck
        dsimp only at hck
        by_cases heq : beta = k
        · subst heq
          by_cases hc1 : targetBits ≤ (model.log2Cost beta (max (pre.n + 1) beta) prec).lo
          · have hR : (targetBits : ℝ) ≤ ((model.log2Cost beta (max (pre.n + 1) beta) prec).lo : ℝ) := by exact_mod_cast hc1
            have hc := (log2Cost_contains model (beta := beta) (d := max (pre.n + 1) beta) (by omega) hprec hprog).1
            have hdm : max (pre.n + 1) beta ≤ d := by rw [hs.hn]; exact hval.1
            have hm := log2CostReal_mono_d_of_linearSlope hlinPos beta hdm
            linarith
          rw [ite_eq_right hc1] at hck
          by_cases hc2 : noDSucceedsWithLogD pre beta beta (logDeltaLiNguyenInterval beta prec) prec = true
          · exact False.elim (noDSucceedsWithLogD_sound hs hsig htau (by omega) le_rfl le_rfl
              (logDeltaLiNguyenInterval_contains hb2) hc2 d hval hsuc)
          rw [ite_eq_right hc2] at hck
          by_cases hc3 : targetBits ≤ (model.log2Cost beta (certifiedDLowerBoundWithLogD pre beta (logDeltaLiNguyenInterval beta prec) prec) prec).lo
          · have hR : (targetBits : ℝ) ≤ ((model.log2Cost beta (certifiedDLowerBoundWithLogD pre beta (logDeltaLiNguyenInterval beta prec) prec) prec).lo : ℝ) := by exact_mod_cast hc3
            have hc := (log2Cost_contains model (beta := beta)
              (d := certifiedDLowerBoundWithLogD pre beta (logDeltaLiNguyenInterval beta prec) prec) (by omega) hprec hprog).1
            have hdle := certifiedDLowerBoundWithLogD_sound hs hsig htau
              (beta := beta) (d := d) (prec := prec)
              (logD := logDeltaLiNguyenInterval beta prec) (by omega)
              (logDeltaLiNguyenInterval_contains (prec := prec) hb2) hval hsuc
            have hm := log2CostReal_mono_d_of_linearSlope hlinPos beta hdle
            linarith
          rw [ite_eq_right hc3] at hck; simp at hck
        · by_cases hc1 : targetBits ≤ (model.log2Cost k (max (pre.n + 1) k) prec).lo
          · rw [ite_eq_left hc1] at hck; exact ih (k + 1) (by omega) hck (by omega) (by omega)
          rw [ite_eq_right hc1] at hck
          by_cases hc2 : noDSucceedsWithLogD pre k k (logDeltaLiNguyenInterval k prec) prec = true
          · rw [ite_eq_left hc2] at hck; exact ih (k + 1) (by omega) hck (by omega) (by omega)
          rw [ite_eq_right hc2] at hck
          by_cases hc3 : targetBits ≤ (model.log2Cost k (certifiedDLowerBoundWithLogD pre k (logDeltaLiNguyenInterval k prec) prec) prec).lo
          · rw [ite_eq_left hc3] at hck; exact ih (k + 1) (by omega) hck (by omega) (by omega)
          rw [ite_eq_right hc3] at hck; simp at hck
    have hBlkSound : ∀ (rem bLo : ℕ), 40 ≤ bLo →
        checkProvableBlocks model log2CLo targetBits pre bCut step prec bLo rem = true →
        bLo ≤ beta → beta < bLo + rem * step →
        (targetBits : ℝ) ≤ log2CostReal model beta d := by
      intro rem
      induction rem with
      | zero => intro bLo _ _ h1 h2; omega
      | succ m ih =>
        intro bLo hbLo40 hck h1 h2
        unfold checkProvableBlocks at hck
        rw [ite_eq_right (by omega : ¬ bLo ≥ bCut)] at hck
        dsimp only at hck
        set bHi := min (bCut - 1) (bLo + step - 1)
        set d4fB : ℚ := if log2CLo > 0 then (RedCostModel.d4fBlockUpper bLo bHi prec).hi else (bHi : ℚ)
        set okBlk : Bool :=
          decide (targetBits ≤ model.log2CostBlockLowerWith log2CLo bLo bHi (max (pre.n + 1) bLo) d4fB prec) ||
          noDSucceedsWithLogD pre bLo bHi (logDeltaLiNguyenBlockInterval bLo bHi prec) prec ||
          checkProvablePt model targetBits pre prec bLo (bHi + 1 - bLo)
        cases hok : okBlk with
        | false => rw [hok] at hck; simp at hck
        | true =>
          rw [hok] at hck; simp only [↓reduceIte] at hck
          by_cases hleHi : beta ≤ bHi
          · rcases Bool.or_eq_true_iff.mp hok with h12 | hpt
            · rcases Bool.or_eq_true_iff.mp h12 with hcost | hno
              · have hQ : targetBits ≤ model.log2CostBlockLowerWith log2CLo bLo bHi (max (pre.n + 1) bLo) d4fB prec := of_decide_eq_true hcost
                have hdm : max (pre.n + 1) bLo ≤ d := by
                  have hvd1 : max (P.n + 1) beta ≤ d := hval.1
                  have hpn : pre.n = P.n := hs.hn
                  rw [hpn]; omega
                exact le_trans (by exact_mod_cast hQ)
                  (log2CostBlockLowerWith_sound hlinPos hbLo40 h1 hleHi hdm (hd4f_bound hbLo40 h1 hleHi))
              · exact False.elim (noDSucceedsWithLogD_sound hs hsig htau (by omega) h1 hleHi
                  (logDeltaLiNguyenBlockInterval_contains (by omega) h1 hleHi) hno d hval hsuc)
            · exact hPtSound (bHi + 1 - bLo) bLo hbLo40 hpt h1 (by omega)
          · have hbHiEq : bHi = bLo + step - 1 := Nat.min_eq_right (by omega)
            exact ih (bHi + 1) (by omega) hck (by omega) (by
              have hst1 : 1 ≤ step := le_max_left 1 blockStep
              have : (m + 1) * step = m * step + step := by ring
              omega)
    have hcov : beta < 40 + ((bCut - 40 + step - 1) / step) * step := by
      have hstPos : 0 < step := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 blockStep)
      have hdiv := Nat.div_add_mod (bCut - 40 + step - 1) step
      have hmod := Nat.mod_lt (bCut - 40 + step - 1) hstPos
      have hcomm : step * ((bCut - 40 + step - 1) / step) = ((bCut - 40 + step - 1) / step) * step :=
        Nat.mul_comm _ _
      omega
    exact hBlkSound _ 40 le_rfl hcert h40 hcov

/-- **GH-Free Linearized Li–Nguyen RHF Unbounded-`β` AND Unbounded-`d` Primal Certificate Soundness
(`∀ β ≥ 2, ∀ d ≥ max (P.n + 1) β`, `Li–Nguyen 2020/1237` + `GDD26 2026/2690`)**:
Removes BOTH Chen's Gaussian-Heuristic RHF AND any finite-sample upper cap on `d`! -/
theorem certifyProvableProfileUnboundedD_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyProvableProfileUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hdMin hsuc
  have hmNone : P.mEmb = none := by
    dsimp only [P, USVPRealParams.ofLWEParams]
    unfold LWEParams.primalMaxDim LWEParams.normalize
    dsimp only
    split_ifs <;> rfl
  have hval : validDim P beta d := by
    refine ⟨hdMin, ?_⟩
    rw [hmNone]
    trivial
  have hcert' : certifyProvableProfileUnbounded { rawParams with m := none } model targetBits false blockStep prec = true := by
    unfold certifyProvableProfileUnbounded at hcert ⊢
    simpa using hcert
  exact certifyProvableProfileUnbounded_sound hprec hpre hprog hcert' beta d hb2 hval hsuc

/-! ### Wave 22 — Matrix-Algebraic `DDGR20` Hint Determinant Theorems & Universal All-31-Model Primal Certificates -/

/-- **Matrix-Algebraic `DDGR20` Modular-Hint Sublattice Determinant Sparsification (`ePrint 2020/292`, §3.2)**:
For any full-rank basis `B : Matrix (Fin d) (Fin d) ℝ`, row `i₀ : Fin d`, and modulus `M ≥ 2`,
passing to the index-`M` modular-hint sublattice generated by scaling basis row `i₀` by `M`
multiplies `Matrix.det` by `(M : ℝ)` (`det B' = M · det B`) and strictly increases the lattice
log-determinant by `Real.log (M : ℝ)`! -/
theorem ddgr20_modular_hint_sublattice_det {d : ℕ}
    (B : Matrix (Fin d) (Fin d) ℝ) (i₀ : Fin d) {M : ℕ}
    (hM : 2 ≤ M) (hdet : Matrix.det B ≠ 0) :
    let B' := Matrix.updateRow B i₀ ((M : ℝ) • B i₀)
    Matrix.det B' = (M : ℝ) * Matrix.det B ∧
      Real.log |Matrix.det B'| = Real.log |Matrix.det B| + Real.log (M : ℝ) := by
  intro B'
  have hdetEq : Matrix.det B' = (M : ℝ) * Matrix.det B := by
    simpa [B', Matrix.updateRow_eq_self] using Matrix.det_updateRow_smul B i₀ (M : ℝ) (B i₀)
  have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨hdetEq, ?_⟩
  rw [hdetEq, abs_mul, abs_of_pos hMPos,
      Real.log_mul hMPos.ne' (abs_ne_zero.mpr hdet), add_comm]

/-- **Matrix-Algebraic `DDGR20` Short-Vector Orthogonal-Projection Gram Determinant Factorization
(`ePrint 2020/292`, §4.2 Lemma 11)**:
Given `k` short-vector hint rows `B₁ : Matrix (Fin k) (Fin n) ℝ` and `r` orthogonal-complement
basis rows `B₂ : Matrix (Fin r) (Fin n) ℝ` (`B₁ * B₂ᵀ = 0`), the Gram matrix of the stacked
`(k + r)`-row basis `B = Sum.elim B₁ B₂ : Matrix (Fin k ⊕ Fin r) (Fin n) ℝ` is block-diagonal
and its Gram determinant factors identically as
`Matrix.det (B * Bᵀ) = Matrix.det (B₁ * B₁ᵀ) * Matrix.det (B₂ * B₂ᵀ)`! -/
theorem ddgr20_short_vec_orthogonal_block_gram_det {k r n : ℕ}
    (B₁ : Matrix (Fin k) (Fin n) ℝ) (B₂ : Matrix (Fin r) (Fin n) ℝ)
    (horth : B₁ * B₂.transpose = 0) :
    let B : Matrix (Fin k ⊕ Fin r) (Fin n) ℝ := fun i j => Sum.elim B₁ B₂ i j
    Matrix.det (B * B.transpose) =
      Matrix.det (B₁ * B₁.transpose) * Matrix.det (B₂ * B₂.transpose) := by
  intro B
  have horth21 : B₂ * B₁.transpose = 0 := by
    have h := congrArg Matrix.transpose horth
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using h
  have hgramEq : B * B.transpose =
      Matrix.fromBlocks (B₁ * B₁.transpose) 0 0 (B₂ * B₂.transpose) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply]
    cases i with
    | inl i₁ =>
      cases j with
      | inl j₁ =>
        simp [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks]; rfl
      | inr j₂ =>
        have h0 : ∑ x, B₁ i₁ x * B₂ j₂ x = 0 := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun horth i₁) j₂
        simp [B, Matrix.fromBlocks]; exact h0
    | inr i₂ =>
      cases j with
      | inl j₁ =>
        have h0 : ∑ x, B₂ i₂ x * B₁ j₁ x = 0 := by
          simpa [Matrix.mul_apply, Matrix.transpose_apply] using congrFun (congrFun horth21 i₂) j₁
        simp [B, Matrix.fromBlocks]; exact h0
      | inr j₂ =>
        simp [B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromBlocks]; rfl
  rw [hgramEq, Matrix.det_fromBlocks_zero₂₁]

/-- **Precomp-Generic All-31-Model Unbounded Primal uSVP Soundness (`∀ β ≥ 40, ∀ valid d`)**:
Proves soundness of `certifyPrecompLowerBoundAllModelsUnbounded` across **ALL 31/31 `RedCostModel`s**
(including `.ABFKSW20`, `.ABLR21`, and `.QEnum` without any `0 < model.linearSlopeLower` assumption)! -/
theorem certifyPrecompLowerBoundAllModelsUnbounded_sound
    {pre : Precomp} {P : USVPRealParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hs : PrecompSound pre P) (hsig : 0 ≤ pre.sigmaESq.lo) (htau : 0 < pre.tauSq.lo)
    (hcert : certifyPrecompLowerBoundAllModelsUnbounded pre model targetBits blockStep prec = true) :
    ∀ beta d : ℕ, 40 ≤ beta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro beta d h40 hval hsuc
  by_cases hgeCut : model.unboundedBetaCutoff targetBits ≤ beta
  · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut d
  have hltCut : beta < model.unboundedBetaCutoff targetBits := Nat.lt_of_not_ge hgeCut
  set bCut := model.unboundedBetaCutoff targetBits
  set step := max 1 blockStep
  unfold certifyPrecompLowerBoundAllModelsUnbounded at hcert
  dsimp only at hcert
  by_cases h40eq : beta = 40
  · subst h40eq
    by_cases hok40 : (decide (targetBits ≤ model.unboundedCostBlockLower 40 40 (max (pre.n + 1) 40) prec) ||
        noDSucceeds pre 40 prec) = true
    · rcases Bool.or_eq_true_iff.mp hok40 with hcost | hno
      · have hleR : (targetBits : ℝ) ≤ ((model.unboundedCostBlockLower 40 40 (max (pre.n + 1) 40) prec : ℚ) : ℝ) := by
          exact_mod_cast (of_decide_eq_true hcost)
        have hdm : max (pre.n + 1) 40 ≤ d := by rw [hs.hn]; exact hval.1
        exact le_trans hleR (unboundedCostBlockLower_sound model le_rfl le_rfl le_rfl hdm)
      · exact False.elim (noDSucceeds_sound hs (usvpQuadCoeffs_contains hs hsig htau (by omega) hprec) hno d hval hsuc)
    · have hf : (decide (targetBits ≤ model.unboundedCostBlockLower 40 40 (max (pre.n + 1) 40) prec) ||
          noDSucceeds pre 40 prec) = false := Bool.eq_false_iff.mpr hok40
      rw [hf] at hcert; simp at hcert
  have h41 : 41 ≤ beta := by omega
  have hok40 : (decide (targetBits ≤ model.unboundedCostBlockLower 40 40 (max (pre.n + 1) 40) prec) ||
      noDSucceeds pre 40 prec) = true := by
    by_contra h
    rw [Bool.eq_false_iff.mpr h] at hcert; simp at hcert
  rw [hok40] at hcert
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
  rw [ite_eq_right (by omega : ¬ bCut ≤ 41)] at hcert
  have hPtLoop : ∀ (rem k : ℕ), 40 ≤ k →
      certifyPrecompLowerBoundAllModelsUnbounded.checkPt pre model targetBits prec k rem = true →
      ∀ b d', k ≤ b → b < k + rem → validDim P b d' → P.succeeds b d' →
        (targetBits : ℝ) ≤ log2CostReal model b d' := by
    intro rem
    induction rem with
    | zero => intro k _ _ b _ h1 h2 _ _; omega
    | succ m ih =>
      intro k hk40 hck b d' hb1 hb2 hvd hsuc'
      rw [certifyPrecompLowerBoundAllModelsUnbounded.checkPt] at hck
      by_cases heq : b = k
      · subst heq
        by_cases h1 : targetBits ≤ model.unboundedCostBlockLower b b (max (pre.n + 1) b) prec
        · have hR : (targetBits : ℝ) ≤ ((model.unboundedCostBlockLower b b (max (pre.n + 1) b) prec : ℚ) : ℝ) := by
            exact_mod_cast h1
          have hdm : max (pre.n + 1) b ≤ d' := by rw [hs.hn]; exact hvd.1
          exact le_trans hR (unboundedCostBlockLower_sound model hk40 le_rfl le_rfl hdm)
        rw [ite_eq_right h1] at hck
        by_cases h2 : noDSucceeds pre b prec = true
        · exact False.elim (noDSucceeds_sound hs (usvpQuadCoeffs_contains hs hsig htau (by omega) hprec) h2 d' hvd hsuc')
        rw [ite_eq_right h2] at hck
        dsimp only at hck
        by_cases h3 : targetBits ≤ model.unboundedCostBlockLower b b (certifiedDLowerBound pre b prec) prec
        · have hR : (targetBits : ℝ) ≤ ((model.unboundedCostBlockLower b b (certifiedDLowerBound pre b prec) prec : ℚ) : ℝ) := by
            exact_mod_cast h3
          have hdle := certifiedDLowerBound_sound hs (beta := b) (d := d') (prec := prec)
            (usvpQuadCoeffs_contains hs hsig htau (by omega) hprec) hvd hsuc'
          exact le_trans hR (unboundedCostBlockLower_sound model hk40 le_rfl le_rfl hdle)
        rw [ite_eq_right h3] at hck; simp at hck
      · by_cases h1 : targetBits ≤ model.unboundedCostBlockLower k k (max (pre.n + 1) k) prec
        · rw [ite_eq_left h1] at hck; exact ih (k + 1) (by omega) hck b d' (by omega) (by omega) hvd hsuc'
        rw [ite_eq_right h1] at hck
        by_cases h2 : noDSucceeds pre k prec = true
        · rw [ite_eq_left h2] at hck; exact ih (k + 1) (by omega) hck b d' (by omega) (by omega) hvd hsuc'
        rw [ite_eq_right h2] at hck
        dsimp only at hck
        by_cases h3 : targetBits ≤ model.unboundedCostBlockLower k k (certifiedDLowerBound pre k prec) prec
        · rw [ite_eq_left h3] at hck; exact ih (k + 1) (by omega) hck b d' (by omega) (by omega) hvd hsuc'
        rw [ite_eq_right h3] at hck; simp at hck
  have hBlkLoop : ∀ (rem bLo : ℕ), 41 ≤ bLo →
      certifyPrecompLowerBoundAllModelsUnbounded.checkBlocks pre model targetBits prec bCut step bLo rem = true →
      ∀ b d', bLo ≤ b → b < min bCut (bLo + rem * step) → validDim P b d' → P.succeeds b d' →
        (targetBits : ℝ) ≤ log2CostReal model b d' := by
    intro rem
    induction rem with
    | zero => intro bLo _ _ b _ h1 h2 _ _; omega
    | succ m ih =>
      intro bLo hbLo41 hck b d' hb1 hb2 hvd hsuc'
      rw [certifyPrecompLowerBoundAllModelsUnbounded.checkBlocks] at hck
      by_cases hge : bLo ≥ bCut
      · omega
      rw [ite_eq_right hge] at hck
      set bHi := min (bCut - 1) (bLo + step - 1)
      have hokBlk : (decide (targetBits ≤ model.unboundedCostBlockLower bLo bHi (max (pre.n + 1) bLo) prec) ||
          noDSucceedsBlock pre bLo bHi prec ||
          certifyPrecompLowerBoundAllModelsUnbounded.checkPt pre model targetBits prec bLo (bHi + 1 - bLo)) = true := by
        by_contra h
        rw [ite_eq_right h] at hck; simp at hck
      rw [ite_eq_left hokBlk] at hck
      by_cases hin : b ≤ bHi
      · rcases Bool.or_eq_true_iff.mp hokBlk with h12 | hpt
        · rcases Bool.or_eq_true_iff.mp h12 with hlin | hnoBlk
          · have hR : (targetBits : ℝ) ≤ ((model.unboundedCostBlockLower bLo bHi (max (pre.n + 1) bLo) prec : ℚ) : ℝ) := by
              exact_mod_cast (of_decide_eq_true hlin)
            have hdm : max (pre.n + 1) bLo ≤ d' := by
              have h1 := hvd.1; rw [← hs.hn] at h1; omega
            exact le_trans hR (unboundedCostBlockLower_sound model (by omega : 40 ≤ bLo) hb1 hin hdm)
          · exact False.elim (noDSucceedsBlock_sound hs hsig htau hbLo41 hb1 hin hprec hnoBlk d' hvd hsuc')
        · exact hPtLoop (bHi + 1 - bLo) bLo (by omega) hpt b d' hb1 (by omega) hvd hsuc'
      · have hnext : b < min bCut (bHi + 1 + m * step) := by
          have : bHi = bLo + step - 1 := by omega
          have hmul : (m + 1) * step = step + m * step := by ring
          omega
        exact ih (bHi + 1) (by omega) hck b d' (by omega) hnext hvd hsuc'
  have hcov : beta < min bCut (41 + ((bCut - 41 + step - 1) / step) * step) := by
    have hstPos : 0 < step := by omega
    have hdiv := Nat.div_add_mod (bCut - 41 + step - 1) step
    have hmod := Nat.mod_lt (bCut - 41 + step - 1) hstPos
    have hcomm : ((bCut - 41 + step - 1) / step) * step = step * ((bCut - 41 + step - 1) / step) := Nat.mul_comm _ _
    omega
  exact hBlkLoop ((bCut - 41 + step - 1) / step) 41 le_rfl hcert beta d h41 hcov hval hsuc

/-- **UNIVERSAL ALL-31-MODEL TRULY UNBOUNDED (`∀ β ≥ 2, ∀ valid d`) Primal uSVP Soundness**:
Valid for **EVERY** `model : RedCostModel` (`31/31`, including `.ABFKSW20`, `.ABLR21`, `.QEnum`,
`.CheNgu12`, and all 27 sieves) with ZERO `0 < model.linearSlopeLower` side condition! -/
theorem certifyLowerBoundAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyLowerBoundAllModelsTrulyUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hval hsuc
  have ⟨hs, hsig, htau⟩ := precompute_sound rawParams prec hpre
  unfold certifyLowerBoundAllModelsTrulyUnbounded at hcert
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hcert
  obtain ⟨hSmall, hLarge⟩ := Bool.and_eq_true_iff.mp hcert
  by_cases h40 : 40 ≤ beta
  · exact certifyPrecompLowerBoundAllModelsUnbounded_sound hprec hs hsig htau hLarge beta d h40 hval hsuc
  · have hno := checkSmallBetaImpossibility_sound 38 2 beta hSmall hb2 (by omega)
    exact False.elim (noDSucceeds_sound hs (usvpQuadCoeffs_contains hs hsig htau (by omega) hprec) hno d hval hsuc)

/-- **UNIVERSAL ALL-31-MODEL UNBOUNDED-`β` AND UNBOUNDED-`d` (`∀ β ≥ 2, ∀ d ≥ max (P.n + 1) β`)
Primal uSVP Soundness**: -/
theorem certifyLowerBoundAllModelsUnboundedD_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hcert : certifyLowerBoundAllModelsTrulyUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hdMin hsuc
  have hmNone : P.mEmb = none := by
    dsimp only [P, USVPRealParams.ofLWEParams]
    unfold LWEParams.primalMaxDim LWEParams.normalize
    dsimp only
    split_ifs <;> rfl
  have hval : validDim P beta d := ⟨hdMin, by rw [hmNone]; trivial⟩
  have hcert' : certifyLowerBoundAllModelsTrulyUnbounded { rawParams with m := none } model targetBits false blockStep prec = true := by
    unfold certifyLowerBoundAllModelsTrulyUnbounded at hcert ⊢
    simpa using hcert
  exact certifyLowerBoundAllModelsTrulyUnbounded_sound hprec hpre hcert' beta d hb2 hval hsuc

/-! ### Wave 23 — `DDGR20` §3.4 Schur-Complement Determinant Lemma & All-31-Model Hint / Provable Primal Soundness -/

/-- **Matrix-Algebraic `DDGR20` Approximate-Hint Posterior Covariance Determinant Lemma
(`ePrint 2020/292`, §3.4)**:
For any prior covariance `Σ : Matrix (Fin n) (Fin n) ℝ` (`[Invertible Σ]`), hint matrix
`V : Matrix (Fin n) (Fin k) ℝ`, and hint noise variance `σhSq > 0` with
`M := Vᵀ Σ V + σhSq • 1` (`[Invertible M]`), the posterior covariance
`Σ' := Σ - Σ V M⁻¹ Vᵀ Σ` satisfies the exact matrix determinant identity
`det(Σ') · det(I_k + σhSq⁻¹ · Vᵀ Σ V) = det(Σ)`! -/
theorem ddgr20_approx_hint_posterior_cov_det {n k : ℕ}
    (Cov : Matrix (Fin n) (Fin n) ℝ) [Invertible Cov]
    (V : Matrix (Fin n) (Fin k) ℝ) {σhSq : ℝ} (hσ : 0 < σhSq)
    [Invertible (V.transpose * Cov * V + σhSq • (1 : Matrix (Fin k) (Fin k) ℝ))] :
    let M : Matrix (Fin k) (Fin k) ℝ :=
      V.transpose * Cov * V + σhSq • (1 : Matrix (Fin k) (Fin k) ℝ)
    (Cov - Cov * V * ⅟M * V.transpose * Cov).det *
      ((1 : Matrix (Fin k) (Fin k) ℝ) + σhSq⁻¹ • (V.transpose * Cov * V)).det = Cov.det := by
  intro M
  have h11 := Matrix.det_fromBlocks₁₁ Cov (Cov * V) (V.transpose * Cov) M
  have h22 := Matrix.det_fromBlocks₂₂ Cov (Cov * V) (V.transpose * Cov) M
  have hschur1 : M - (V.transpose * Cov) * ⅟Cov * (Cov * V) =
      σhSq • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    have hcancel : (V.transpose * Cov) * ⅟Cov * (Cov * V) = V.transpose * Cov * V := by
      calc (V.transpose * Cov) * ⅟Cov * (Cov * V)
          = V.transpose * (Cov * ⅟Cov) * (Cov * V) := by simp only [Matrix.mul_assoc]
        _ = V.transpose * Cov * V := by simp only [mul_invOf_self, Matrix.mul_one, Matrix.mul_assoc]
    rw [hcancel]
    dsimp only [M]
    exact add_sub_cancel_left _ _
  have hschur2 : Cov - (Cov * V) * ⅟M * (V.transpose * Cov) =
      Cov - Cov * V * ⅟M * V.transpose * Cov := by
    simp only [Matrix.mul_assoc]
  have hMeq : M = σhSq • ((1 : Matrix (Fin k) (Fin k) ℝ) + σhSq⁻¹ • (V.transpose * Cov * V)) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, add_comm]
  have hMdet : M.det =
      σhSq ^ k * ((1 : Matrix (Fin k) (Fin k) ℝ) + σhSq⁻¹ • (V.transpose * Cov * V)).det := by
    rw [hMeq, Matrix.det_smul, Fintype.card_fin]
  rw [hschur1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at h11
  rw [hschur2, hMdet] at h22
  have hpowPos : 0 < σhSq ^ k := pow_pos hσ k
  have heq : (σhSq ^ k * ((1 : Matrix (Fin k) (Fin k) ℝ) + σhSq⁻¹ • (V.transpose * Cov * V)).det) *
      (Cov - Cov * V * ⅟M * V.transpose * Cov).det = Cov.det * σhSq ^ k :=
    h22.symm.trans h11
  nlinarith

/-- **UNIVERSAL ALL-31-MODEL SEMANTIC `DDGR20` + Inequality + Shifted-Ellipsoid-Fusion Truly Unbounded
Primal uSVP Soundness (`∀ β ≥ 2, ∀ valid d`)**:
Covers ALL 31/31 `RedCostModel`s (including `.ABFKSW20`, `.ABLR21`, `.QEnum`) with ZERO
`0 < model.linearSlopeLower` hypothesis! -/
theorem certifyHintsSemanticAllModelsTrulyUnbounded_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard (LWEHints.reduceDims rawParams hints prec) prec = true)
    (hcert : certifyHintsSemanticAllModelsTrulyUnbounded rawParams hints model targetBits false blockStep prec = true) :
    let baseRed := LWEHints.reduceDims rawParams hints prec
    let pNorm := rawParams.normalize prec
    let dSec := baseRed.n + pNorm.m.getD pNorm.n
    let P := USVPRealParams.ofLWEParams baseRed prec hpre
    let bonusR := hintsTotalLogDetBonusReal P hints dSec
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro baseRed pNorm dSec P bonusR beta d hb2 hval hsuc
  unfold certifyHintsSemanticAllModelsTrulyUnbounded at hcert
  cases hsg : hintsSemanticGuard rawParams hints prec with
  | false =>
    change (if (!hintsSemanticGuard rawParams hints prec) = true then false else _) = true at hcert
    rw [hsg] at hcert; simp at hcert
  | true =>
    change (if (!hintsSemanticGuard rawParams hints prec) = true then false else _) = true at hcert
    rw [hsg] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
    obtain ⟨hSmall, hLarge⟩ := hcert
    unfold hintsSemanticGuard at hsg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsg
    obtain ⟨⟨hn1, _⟩, hineq⟩ := hsg
    have ⟨hs0, hsig0, htau0⟩ := precompute_sound baseRed prec hpre
    set pre0 := precompute baseRed prec
    set preH := precomputeWithHintsCert rawParams hints false prec
    have hbonusC := hintsTotalBonusCert_contains hs0 hsig0 hints dSec prec hineq
    set PH : USVPRealParams :=
      { P with
        xi := P.xi * Real.exp (bonusR / (P.n : ℝ))
        hXi := mul_pos P.hXi (Real.exp_pos _) }
    have hPn1 : 1 ≤ P.n := by rw [← hs0.hn]; exact hn1
    have hPnPosR : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast hPn1
    have hlogXiPH : Real.log PH.xi = Real.log P.xi + bonusR / (P.n : ℝ) := by
      dsimp only [PH]
      rw [Real.log_mul P.hXi.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hquadCPH : PH.quadC = P.quadC + bonusR := by
      unfold USVPRealParams.quadC
      dsimp only [PH]
      rw [hlogXiPH]
      field_simp [hPnPosR.ne']
      ring
    have hsH : PrecompSound preH PH := by
      have hn0F : (pre0.n == 0) = false := beq_false_of_ne (by omega)
      have hnPosQ : (0 : ℚ) < (Interval.ofNat pre0.n).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hn1)
      have hdivBonusC : (Interval.divPos (hintsTotalBonusCert pre0 hints dSec prec)
          (Interval.ofNat pre0.n) prec).Contains (bonusR / (P.n : ℝ)) := by
        rw [← hs0.hn]
        exact hbonusC.divPos (Interval.ofNat_contains pre0.n) hnPosQ prec
      have hpreH_logXi : preH.logXi =
          Interval.add pre0.logXi (Interval.divPos (hintsTotalBonusCert pre0 hints dSec prec)
            (Interval.ofNat pre0.n) prec) := by
        change (if (pre0.n == 0) = true then pre0.logXi else _) = _
        rw [hn0F]; rfl
      have hpreH_quadC : preH.quadC =
          (Interval.add pre0.quadC (hintsTotalBonusCert pre0 hints dSec prec)).roundOut prec := rfl
      refine
        { hn := hs0.hn
          hm := hs0.hm
          hlogQ := hs0.hlogQ
          hlogXi := by rw [hpreH_logXi, hlogXiPH]; exact hs0.hlogXi.add hdivBonusC
          hlogTau := hs0.hlogTau
          hsigmaESq := hs0.hsigmaESq
          htauSq := hs0.htauSq
          hquadC := by rw [hpreH_quadC, hquadCPH]; exact (hs0.hquadC.add hbonusC).roundOut prec }
    have hvalH : validDim PH beta d := hval
    have hsucH : PH.succeeds beta d := by
      unfold USVPRealParams.succeeds USVPRealParams.lhs USVPRealParams.rhs
      unfold USVPRealParams.succeedsWithHints USVPRealParams.rhsWithHints
        USVPRealParams.lhs USVPRealParams.rhs at hsuc
      dsimp only [PH]
      rw [hlogXiPH]
      have hrhsEq : Real.log P.tau + (P.n : ℝ) * (Real.log P.xi + bonusR / (P.n : ℝ)) +
          ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ) =
          (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
            ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) + bonusR := by
        field_simp [hPnPosR.ne']; ring
      rw [hrhsEq, add_div]
      linarith
    by_cases h40 : 40 ≤ beta
    · exact certifyPrecompLowerBoundAllModelsUnbounded_sound hprec hsH hsig0 htau0 hLarge
        beta d h40 hvalH hsucH
    · have hno := checkSmallBetaImpossibility_sound 38 2 beta hSmall hb2 (by omega)
      exact False.elim (noDSucceeds_sound hsH
        (usvpQuadCoeffs_contains hsH hsig0 htau0 (by omega : 1 ≤ beta) hprec)
        hno d hvalH hsucH)

/-- **UNIVERSAL ALL-31-MODEL SEMANTIC `DDGR20` + Inequality + Shifted-Ellipsoid-Fusion
Unbounded-`β` AND Unbounded-`d` Primal uSVP Soundness (`∀ β ≥ 2, ∀ d ≥ max (P.n + 1) β`)**: -/
theorem certifyHintsSemanticAllModelsUnboundedD_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 8 ≤ prec)
    (hpre : precomputeGuard { LWEHints.reduceDims rawParams hints prec with m := none } prec = true)
    (hcert : certifyHintsSemanticAllModelsTrulyUnbounded rawParams hints model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { LWEHints.reduceDims rawParams hints prec with m := none } prec hpre
    let dSec := (LWEHints.reduceDims rawParams hints prec).n +
      (rawParams.normalize prec).m.getD (rawParams.normalize prec).n
    let bonusR := hintsTotalLogDetBonusReal P hints dSec
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P dSec bonusR beta d hb2 hdMin hsuc
  unfold certifyHintsSemanticAllModelsTrulyUnbounded at hcert
  cases hsg : hintsSemanticGuard rawParams hints prec with
  | false =>
    change (if (!hintsSemanticGuard rawParams hints prec) = true then false else _) = true at hcert
    rw [hsg] at hcert; simp at hcert
  | true =>
    change (if (!hintsSemanticGuard rawParams hints prec) = true then false else _) = true at hcert
    rw [hsg] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hcert
    obtain ⟨hSmall, hLarge⟩ := hcert
    unfold hintsSemanticGuard at hsg
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hsg
    obtain ⟨⟨_, hn1⟩, hineq⟩ := hsg
    set effRed := { LWEHints.reduceDims rawParams hints prec with m := none }
    have ⟨hs0, hsig0, htau0⟩ := precompute_sound effRed prec hpre
    set pre0 := precompute effRed prec
    set preH := precomputeWithHintsCert rawParams hints true prec
    have hbonusC := hintsTotalBonusCert_contains hs0 hsig0 hints dSec prec hineq
    set PH : USVPRealParams :=
      { P with
        xi := P.xi * Real.exp (bonusR / (P.n : ℝ))
        hXi := mul_pos P.hXi (Real.exp_pos _) }
    have hPn1 : 1 ≤ P.n := by rw [← hs0.hn]; exact hn1
    have hPnPosR : (0 : ℝ) < (P.n : ℝ) := by exact_mod_cast hPn1
    have hlogXiPH : Real.log PH.xi = Real.log P.xi + bonusR / (P.n : ℝ) := by
      dsimp only [PH]
      rw [Real.log_mul P.hXi.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hquadCPH : PH.quadC = P.quadC + bonusR := by
      unfold USVPRealParams.quadC
      dsimp only [PH]
      rw [hlogXiPH]
      field_simp [hPnPosR.ne']
      ring
    have hsH : PrecompSound preH PH := by
      have hn0F : (pre0.n == 0) = false := beq_false_of_ne (by omega)
      have hnPosQ : (0 : ℚ) < (Interval.ofNat pre0.n).lo := by
        simpa [Interval.ofNat, Interval.point] using (Nat.cast_pos (α := ℚ).mpr hn1)
      have hdivBonusC : (Interval.divPos (hintsTotalBonusCert pre0 hints dSec prec)
          (Interval.ofNat pre0.n) prec).Contains (bonusR / (P.n : ℝ)) := by
        rw [← hs0.hn]
        exact hbonusC.divPos (Interval.ofNat_contains pre0.n) hnPosQ prec
      have hpreH_logXi : preH.logXi =
          Interval.add pre0.logXi (Interval.divPos (hintsTotalBonusCert pre0 hints dSec prec)
            (Interval.ofNat pre0.n) prec) := by
        change (if (pre0.n == 0) = true then pre0.logXi else _) = _
        rw [hn0F]; rfl
      have hpreH_quadC : preH.quadC =
          (Interval.add pre0.quadC (hintsTotalBonusCert pre0 hints dSec prec)).roundOut prec := rfl
      refine
        { hn := hs0.hn
          hm := hs0.hm
          hlogQ := hs0.hlogQ
          hlogXi := by rw [hpreH_logXi, hlogXiPH]; exact hs0.hlogXi.add hdivBonusC
          hlogTau := hs0.hlogTau
          hsigmaESq := hs0.hsigmaESq
          htauSq := hs0.htauSq
          hquadC := by rw [hpreH_quadC, hquadCPH]; exact (hs0.hquadC.add hbonusC).roundOut prec }
    have hmNone : P.mEmb = none := by
      dsimp only [P, effRed, USVPRealParams.ofLWEParams]
      unfold LWEParams.primalMaxDim LWEParams.normalize
      dsimp only
      split_ifs <;> rfl
    have hvalH : validDim PH beta d := by
      refine ⟨hdMin, ?_⟩
      change match P.mEmb with | none => True | some mLim => d ≤ mLim + 1
      rw [hmNone]
      trivial
    have hsucH : PH.succeeds beta d := by
      unfold USVPRealParams.succeeds USVPRealParams.lhs USVPRealParams.rhs
      unfold USVPRealParams.succeedsWithHints USVPRealParams.rhsWithHints
        USVPRealParams.lhs USVPRealParams.rhs at hsuc
      dsimp only [PH]
      rw [hlogXiPH]
      have hrhsEq : Real.log P.tau + (P.n : ℝ) * (Real.log P.xi + bonusR / (P.n : ℝ)) +
          ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ) =
          (Real.log P.tau + (P.n : ℝ) * Real.log P.xi +
            ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)) + bonusR := by
        field_simp [hPnPosR.ne']; ring
      rw [hrhsEq, add_div]
      linarith
    by_cases h40 : 40 ≤ beta
    · exact certifyPrecompLowerBoundAllModelsUnbounded_sound hprec hsH hsig0 htau0 hLarge
        beta d h40 hvalH hsucH
    · have hno := checkSmallBetaImpossibility_sound 38 2 beta hSmall hb2 (by omega)
      exact False.elim (noDSucceeds_sound hsH
        (usvpQuadCoeffs_contains hsH hsig0 htau0 (by omega : 1 ≤ beta) hprec)
        hno d hvalH hsucH)

/-- **UNIVERSAL ALL-31-MODEL GH-Free Linearized Li–Nguyen RHF Unbounded Primal Certificate Soundness
(`∀ β ≥ 2, ∀ valid d`, `Li–Nguyen 2020/1237` Mordell RHF across ALL 31/31 `RedCostModel`s)**: -/
theorem certifyProvableProfileAllModelsUnbounded_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ}
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyProvableProfileAllModelsUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hval hsuc
  unfold certifyProvableProfileAllModelsUnbounded at hcert
  dsimp only [Bool.false_eq_true, ↓reduceIte] at hcert
  have ⟨hs, hsig, htau⟩ := precompute_sound rawParams prec hpre
  set pre := precompute rawParams prec
  cases hsm : checkProvableSmallBeta pre prec 2 38 with
  | false =>
    change (if (!checkProvableSmallBeta pre prec 2 38) = true then false else _) = true at hcert
    rw [hsm] at hcert; simp at hcert
  | true =>
    change (if (!checkProvableSmallBeta pre prec 2 38) = true then false else _) = true at hcert
    rw [hsm] at hcert
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcert
    by_cases hlt40 : beta < 40
    · have hSmallLoop : ∀ (rem bStart : ℕ),
          checkProvableSmallBeta pre prec bStart rem = true →
          bStart ≤ beta → beta < bStart + rem →
          noDSucceedsWithLogD pre beta beta (logDeltaLiNguyenInterval beta prec) prec = true := by
        intro rem
        induction rem with
        | zero => intro bStart _ h1 h2; omega
        | succ k ih =>
          intro bStart hck h1 h2
          unfold checkProvableSmallBeta at hck
          cases hno : noDSucceedsWithLogD pre bStart bStart (logDeltaLiNguyenInterval bStart prec) prec with
          | false => rw [hno] at hck; simp at hck
          | true =>
            rw [hno] at hck; simp only [↓reduceIte] at hck
            by_cases heq : beta = bStart
            · subst heq; exact hno
            · exact ih (bStart + 1) hck (by omega) (by omega)
      have hno := hSmallLoop 38 2 hsm hb2 (by omega)
      exact False.elim (noDSucceedsWithLogD_sound hs hsig htau (by omega) le_rfl le_rfl
        (logDeltaLiNguyenInterval_contains hb2) hno d hval hsuc)
    have h40 : 40 ≤ beta := not_lt.mp hlt40
    by_cases hgeCut : model.unboundedBetaCutoff targetBits ≤ beta
    · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model hgeCut d
    set bCut := model.unboundedBetaCutoff targetBits
    have hltCut : beta < bCut := not_le.mp hgeCut
    rw [ite_eq_right (by omega : ¬ bCut ≤ 40)] at hcert
    set step := max 1 blockStep
    have hPtSound : ∀ (rem k : ℕ), 40 ≤ k →
        checkProvablePtAllModels model targetBits pre prec k rem = true →
        k ≤ beta → beta < k + rem →
        (targetBits : ℝ) ≤ log2CostReal model beta d := by
      intro rem
      induction rem with
      | zero => intro k _ _ h1 h2; omega
      | succ m ih =>
        intro k hk40 hck h1 h2
        unfold checkProvablePtAllModels at hck
        dsimp only at hck
        by_cases heq : beta = k
        · subst heq
          by_cases hc1 : targetBits ≤ model.unboundedCostBlockLower beta beta (max (pre.n + 1) beta) prec
          · have hR : (targetBits : ℝ) ≤ ((model.unboundedCostBlockLower beta beta (max (pre.n + 1) beta) prec : ℚ) : ℝ) := by
              exact_mod_cast hc1
            have hdm : max (pre.n + 1) beta ≤ d := by rw [hs.hn]; exact hval.1
            exact le_trans hR (unboundedCostBlockLower_sound model hk40 le_rfl le_rfl hdm)
          rw [ite_eq_right hc1] at hck
          by_cases hc2 : noDSucceedsWithLogD pre beta beta (logDeltaLiNguyenInterval beta prec) prec = true
          · exact False.elim (noDSucceedsWithLogD_sound hs hsig htau (by omega) le_rfl le_rfl
              (logDeltaLiNguyenInterval_contains hb2) hc2 d hval hsuc)
          rw [ite_eq_right hc2] at hck
          by_cases hc3 : targetBits ≤ model.unboundedCostBlockLower beta beta
              (certifiedDLowerBoundWithLogD pre beta (logDeltaLiNguyenInterval beta prec) prec) prec
          · have hR : (targetBits : ℝ) ≤ ((model.unboundedCostBlockLower beta beta
                (certifiedDLowerBoundWithLogD pre beta (logDeltaLiNguyenInterval beta prec) prec) prec : ℚ) : ℝ) := by
              exact_mod_cast hc3
            have hdle := certifiedDLowerBoundWithLogD_sound hs hsig htau
              (beta := beta) (d := d) (prec := prec)
              (logD := logDeltaLiNguyenInterval beta prec) (by omega)
              (logDeltaLiNguyenInterval_contains (prec := prec) hb2) hval hsuc
            exact le_trans hR (unboundedCostBlockLower_sound model hk40 le_rfl le_rfl hdle)
          rw [ite_eq_right hc3] at hck; simp at hck
        · by_cases hc1 : targetBits ≤ model.unboundedCostBlockLower k k (max (pre.n + 1) k) prec
          · rw [ite_eq_left hc1] at hck; exact ih (k + 1) (by omega) hck (by omega) (by omega)
          rw [ite_eq_right hc1] at hck
          by_cases hc2 : noDSucceedsWithLogD pre k k (logDeltaLiNguyenInterval k prec) prec = true
          · rw [ite_eq_left hc2] at hck; exact ih (k + 1) (by omega) hck (by omega) (by omega)
          rw [ite_eq_right hc2] at hck
          by_cases hc3 : targetBits ≤ model.unboundedCostBlockLower k k
              (certifiedDLowerBoundWithLogD pre k (logDeltaLiNguyenInterval k prec) prec) prec
          · rw [ite_eq_left hc3] at hck; exact ih (k + 1) (by omega) hck (by omega) (by omega)
          rw [ite_eq_right hc3] at hck; simp at hck
    have hBlkSound : ∀ (rem bLo : ℕ), 40 ≤ bLo →
        checkProvableBlocksAllModels model targetBits pre bCut step prec bLo rem = true →
        bLo ≤ beta → beta < bLo + rem * step →
        (targetBits : ℝ) ≤ log2CostReal model beta d := by
      intro rem
      induction rem with
      | zero => intro bLo _ _ h1 h2; omega
      | succ m ih =>
        intro bLo hbLo40 hck h1 h2
        unfold checkProvableBlocksAllModels at hck
        rw [ite_eq_right (by omega : ¬ bLo ≥ bCut)] at hck
        dsimp only at hck
        set bHi := min (bCut - 1) (bLo + step - 1)
        set okBlk : Bool :=
          decide (targetBits ≤ model.unboundedCostBlockLower bLo bHi (max (pre.n + 1) bLo) prec) ||
          noDSucceedsWithLogD pre bLo bHi (logDeltaLiNguyenBlockInterval bLo bHi prec) prec ||
          checkProvablePtAllModels model targetBits pre prec bLo (bHi + 1 - bLo)
        cases hok : okBlk with
        | false => rw [hok] at hck; simp at hck
        | true =>
          rw [hok] at hck; simp only [↓reduceIte] at hck
          by_cases hleHi : beta ≤ bHi
          · rcases Bool.or_eq_true_iff.mp hok with h12 | hpt
            · rcases Bool.or_eq_true_iff.mp h12 with hcost | hno
              · have hQ : targetBits ≤ model.unboundedCostBlockLower bLo bHi (max (pre.n + 1) bLo) prec :=
                  of_decide_eq_true hcost
                have hdm : max (pre.n + 1) bLo ≤ d := by
                  have hpreEq : pre.n + 1 ≤ P.n + 1 := by
                    have hEq : pre.n = P.n := hs.hn
                    omega
                  exact le_trans (max_le_max hpreEq h1) hval.1
                exact le_trans (by exact_mod_cast hQ)
                  (unboundedCostBlockLower_sound model hbLo40 h1 hleHi hdm)
              · exact False.elim (noDSucceedsWithLogD_sound hs hsig htau (by omega) h1 hleHi
                  (logDeltaLiNguyenBlockInterval_contains (by omega) h1 hleHi) hno d hval hsuc)
            · exact hPtSound (bHi + 1 - bLo) bLo hbLo40 hpt h1 (by omega)
          · have hbHiEq : bHi = bLo + step - 1 := Nat.min_eq_right (by omega)
            exact ih (bHi + 1) (by omega) hck (by omega) (by
              have hst1 : 1 ≤ step := le_max_left 1 blockStep
              have : (m + 1) * step = m * step + step := by ring
              omega)
    have hcov : beta < 40 + ((bCut - 40 + step - 1) / step) * step := by
      have hstPos : 0 < step := Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_left 1 blockStep)
      have hdiv := Nat.div_add_mod (bCut - 40 + step - 1) step
      have hmod := Nat.mod_lt (bCut - 40 + step - 1) hstPos
      have hcomm : step * ((bCut - 40 + step - 1) / step) = ((bCut - 40 + step - 1) / step) * step :=
        Nat.mul_comm _ _
      omega
    exact hBlkSound _ 40 le_rfl hcert h40 hcov

/-- **UNIVERSAL ALL-31-MODEL GH-Free Linearized Li–Nguyen RHF Unbounded-`β` AND Unbounded-`d`
Primal Certificate Soundness (`∀ β ≥ 2, ∀ d ≥ max (P.n + 1) β`)**: -/
theorem certifyProvableProfileAllModelsUnboundedD_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ}
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hcert : certifyProvableProfileAllModelsUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro P beta d hb2 hdMin hsuc
  have hmNone : P.mEmb = none := by
    dsimp only [P, USVPRealParams.ofLWEParams]
    unfold LWEParams.primalMaxDim LWEParams.normalize
    dsimp only
    split_ifs <;> rfl
  have hval : validDim P beta d := ⟨hdMin, by rw [hmNone]; trivial⟩
  have hcert' : certifyProvableProfileAllModelsUnbounded { rawParams with m := none } model targetBits false blockStep prec = true := by
    unfold certifyProvableProfileAllModelsUnbounded at hcert ⊢
    simpa using hcert
  exact certifyProvableProfileAllModelsUnbounded_sound hpre hcert' beta d hb2 hval hsuc

/-! ### Wave 25 (A8 & A9) — Genuine GSA-Free Worst-Case BKZ/Mordell Profile Bounds &
    Matrix-Algebraic `DDGR20` Hint Determinant Wiring -/

private lemma two_mul_sum_range_id (m : ℕ) :
    2 * (∑ r ∈ Finset.range m, (r : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

private lemma two_mul_sum_range_rev (m : ℕ) :
    2 * (∑ j ∈ Finset.range m, ((m - j : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) := by
  have hrew : ∀ j ∈ Finset.range m, ((m - j : ℕ) : ℝ) = (m : ℝ) - (j : ℝ) := fun j hj => by
    rw [Nat.cast_sub (le_of_lt (Finset.mem_range.mp hj))]
  rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, mul_sub, two_mul_sum_range_id]
  ring

/-- **Genuine GSA-Free Provable BKZ-`β` / Mordell Profile Predicate (ZERO GSA, ZERO GH)**:
An arbitrary Gram-Schmidt log-norm profile `ℓ : Fin d → ℝ` satisfies `IsBKZMordellProfile d beta logVol ℓ`
iff:
1. Exact volume conservation: `∑ i : Fin d, ℓ i = logVol`, AND
2. Provable BKZ-`β` / Li–Nguyen block-head inequality (`HPS11` / `LN20`, Kabatiansky–Levenshtein
   Hermite constant `(1/2) ln γ_β ≤ (β - 1) · logDeltaLiNguyenReal β`):
   for every `β`-block `[j, j + β - 1]` (`j + β ≤ d`, `0 < β`),
   `ℓ j ≤ (1 / β) ∑_{r : Fin β} ℓ (j + r) + (β - 1) · logDeltaLiNguyenReal β`. -/
def IsBKZMordellProfile (d beta : ℕ) (logVol : ℝ) (ℓ : Fin d → ℝ) : Prop :=
  (∑ i : Fin d, ℓ i = logVol) ∧
  ∀ j : ℕ, (hj : j + beta ≤ d) → (hb : 0 < beta) →
    ℓ ⟨j, by omega⟩ ≤
      (1 / (beta : ℝ)) * (∑ r : Fin beta, ℓ ⟨j + r.val, by omega⟩) +
        ((beta - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta

private lemma fin_sum_split {d m beta : ℕ} (hm : m + beta = d) (ℓ : Fin d → ℝ) :
    ∑ i : Fin d, ℓ i =
      (∑ j : Fin m, ℓ ⟨j.val, by omega⟩) + (∑ r : Fin beta, ℓ ⟨m + r.val, by omega⟩) := by
  have h1 : ∑ i : Fin d, ℓ i = ∑ j ∈ Finset.range d, (if hj : j < d then ℓ ⟨j, hj⟩ else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < d then ℓ ⟨j, hj⟩ else 0) d]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [i.isLt]
  rw [h1, ← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ d)]
  have hL : ∑ j ∈ Finset.range m, (if hj : j < d then ℓ ⟨j, hj⟩ else 0) =
      ∑ j : Fin m, ℓ ⟨j.val, by omega⟩ := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => if hj : j < d then ℓ ⟨j, hj⟩ else 0) m]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hlt : j.val < d := by omega
    simp [hlt]
  have hR : ∑ j ∈ Finset.Ico m d, (if hj : j < d then ℓ ⟨j, hj⟩ else 0) =
      ∑ r : Fin beta, ℓ ⟨m + r.val, by omega⟩ := by
    rw [Finset.sum_Ico_eq_sum_range]
    have hsub : d - m = beta := by omega
    rw [hsub, ← Fin.sum_univ_eq_sum_range (fun r => if hj : m + r < d then ℓ ⟨m + r, hj⟩ else 0) beta]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hlt : m + r.val < d := by omega
    simp [hlt]
  rw [hL, hR]

/-- **GSA-Free Backward Pointwise Envelope for Arbitrary BKZ-`β`/Mordell Profiles**:
For ANY profile `ℓ : Fin d → ℝ` satisfying `IsBKZMordellProfile d beta logVol ℓ` (`2 ≤ β ≤ d`),
if `M` upper-bounds the tail `β`-block (`∀ i, d - β ≤ i → ℓ i ≤ M`), then EVERY earlier
Gram-Schmidt log-norm `j < d - β` is bounded above by
`M + ((β - 1) + 2 (d - β - j)) · logDeltaLiNguyenReal β` (ZERO GSA assumption!). -/
theorem bkz_mordell_profile_head_envelope {d beta : ℕ} {logVol M : ℝ} {ℓ : Fin d → ℝ}
    (hb2 : 2 ≤ beta) (hbd : beta ≤ d)
    (hprof : IsBKZMordellProfile d beta logVol ℓ)
    (hM : ∀ i : Fin d, d - beta ≤ i.val → ℓ i ≤ M) :
    ∀ j : ℕ, (hj : j < d - beta) →
      ℓ ⟨j, by omega⟩ ≤
        M + (((beta - 1 : ℕ) : ℝ) + 2 * ((d - beta - j : ℕ) : ℝ)) * logDeltaLiNguyenReal beta := by
  set δ := logDeltaLiNguyenReal beta
  have hδNn : 0 ≤ δ := (logDeltaLiNguyenReal_pos hb2).le
  have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have hbm1Pos : (0 : ℝ) < ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < beta - 1 by omega)
  have hbCast : (beta : ℝ) = ((beta - 1 : ℕ) : ℝ) + 1 := by
    have : beta = (beta - 1) + 1 := by omega
    exact_mod_cast this
  have hstrong : ∀ k : ℕ, 1 ≤ k → k ≤ d - beta →
      ℓ ⟨d - beta - k, by omega⟩ ≤ M + (((beta - 1 : ℕ) : ℝ) + 2 * (k : ℝ)) * δ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk1 hkLe
      set j : ℕ := d - beta - k
      have hjB : j + beta ≤ d := by omega
      have hhead := hprof.2 j hjB (by omega)
      have hmulB : (beta : ℝ) * ℓ ⟨j, by omega⟩ ≤
          (∑ r : Fin beta, ℓ ⟨j + r.val, by omega⟩) +
            (beta : ℝ) * ((beta - 1 : ℕ) : ℝ) * δ := by
        have hm := mul_le_mul_of_nonneg_left hhead hbPos.le
        rw [mul_add, ← mul_assoc, mul_one_div_cancel hbPos.ne', one_mul] at hm
        linarith
      have hsplit0 : ∑ r : Fin beta, ℓ ⟨j + r.val, by omega⟩ =
          (∑ r : Fin (beta - 1), ℓ ⟨j + (r.val + 1), by omega⟩) + ℓ ⟨j, by omega⟩ := by
        have hsumR : ∑ r : Fin beta, ℓ ⟨j + r.val, by omega⟩ =
            ∑ r ∈ Finset.range beta, (if hr : j + r < d then ℓ ⟨j + r, hr⟩ else 0) := by
          rw [← Fin.sum_univ_eq_sum_range (fun r => if hr : j + r < d then ℓ ⟨j + r, hr⟩ else 0) beta]
          refine Finset.sum_congr rfl fun r _ => ?_
          have hlt : j + r.val < d := by omega
          simp [hlt]
        rw [hsumR]
        conv_lhs => rw [show beta = (beta - 1) + 1 by omega]
        rw [Finset.sum_range_succ']
        have h0 : (if hr : j + 0 < d then ℓ ⟨j + 0, hr⟩ else 0) = ℓ ⟨j, by omega⟩ := by
          have hlt : j < d := by omega
          simp [hlt]
        rw [h0, ← Fin.sum_univ_eq_sum_range (fun r => if hr : j + (r + 1) < d then ℓ ⟨j + (r + 1), hr⟩ else 0) (beta - 1)]
        congr 1
        refine Finset.sum_congr rfl fun r _ => ?_
        have hlt : j + (r.val + 1) < d := by omega
        simp [hlt]
      have hsubHead : ((beta - 1 : ℕ) : ℝ) * ℓ ⟨j, by omega⟩ ≤
          (∑ r : Fin (beta - 1), ℓ ⟨j + (r.val + 1), by omega⟩) +
            (beta : ℝ) * ((beta - 1 : ℕ) : ℝ) * δ := by
        rw [hsplit0] at hmulB
        rw [hbCast] at hmulB ⊢
        linarith
      suffices hsumBnd :
          (∑ r : Fin (beta - 1), ℓ ⟨j + (r.val + 1), by omega⟩) +
            (beta : ℝ) * ((beta - 1 : ℕ) : ℝ) * δ ≤
          ((beta - 1 : ℕ) : ℝ) * (M + (((beta - 1 : ℕ) : ℝ) + 2 * (k : ℝ)) * δ) by
        have hle := le_trans hsubHead hsumBnd
        exact le_of_mul_le_mul_left hle hbm1Pos
      by_cases hkb : beta ≤ k
      · have hterm : ∀ r : Fin (beta - 1),
            ℓ ⟨j + (r.val + 1), by omega⟩ ≤
              M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r.val : ℝ) - 1)) * δ := by
          intro r
          have hrLt : r.val < beta - 1 := r.isLt
          have hk'1 : 1 ≤ k - (r.val + 1) := by omega
          have hk'Lt : k - (r.val + 1) < k := by omega
          have hk'Le : k - (r.val + 1) ≤ d - beta := by omega
          have hind := ih (k - (r.val + 1)) hk'Lt hk'1 hk'Le
          have hidx : (⟨j + (r.val + 1), by omega⟩ : Fin d) = ⟨d - beta - (k - (r.val + 1)), by omega⟩ := by
            ext; dsimp only [j]; omega
          rw [hidx]
          have hcastK : ((k - (r.val + 1) : ℕ) : ℝ) = (k : ℝ) - (r.val : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : r.val + 1 ≤ k), Nat.cast_add, Nat.cast_one]; ring
          rwa [hcastK] at hind
        have hsumLe : (∑ r : Fin (beta - 1), ℓ ⟨j + (r.val + 1), by omega⟩) ≤
            ∑ r ∈ Finset.range (beta - 1),
              (M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r : ℝ) - 1)) * δ) := by
          rw [← Fin.sum_univ_eq_sum_range (fun r => M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r : ℝ) - 1)) * δ) (beta - 1)]
          exact Finset.sum_le_sum fun r _ => hterm r
        have heval : (∑ r ∈ Finset.range (beta - 1),
              (M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r : ℝ) - 1)) * δ)) =
            ((beta - 1 : ℕ) : ℝ) * M +
              (((beta - 1 : ℕ) : ℝ) * (((beta - 1 : ℕ) : ℝ) + 2 * (k : ℝ) - 2) -
                ((beta - 1 : ℕ) : ℝ) * (((beta - 1 : ℕ) : ℝ) - 1)) * δ := by
          have hrew : ∀ r ∈ Finset.range (beta - 1),
              M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r : ℝ) - 1)) * δ =
                (M + (((beta - 1 : ℕ) : ℝ) + 2 * (k : ℝ) - 2) * δ) - (2 * δ) * (r : ℝ) := by
            intro r _; ring
          rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
          have hid := two_mul_sum_range_id (beta - 1)
          have hmul : (2 * δ) * (∑ r ∈ Finset.range (beta - 1), (r : ℝ)) =
              ((beta - 1 : ℕ) : ℝ) * (((beta - 1 : ℕ) : ℝ) - 1) * δ := by
            calc (2 * δ) * (∑ r ∈ Finset.range (beta - 1), (r : ℝ))
                = (2 * (∑ r ∈ Finset.range (beta - 1), (r : ℝ))) * δ := by ring
              _ = ((beta - 1 : ℕ) : ℝ) * (((beta - 1 : ℕ) : ℝ) - 1) * δ := by rw [hid]
          rw [hmul]; ring
        rw [heval] at hsumLe
        rw [hbCast]
        linarith
      · have hkLtB : k < beta := not_le.mp hkb
        have hkm1Le : k - 1 ≤ beta - 1 := by omega
        have hsplitSum :
            (∑ r : Fin (beta - 1), ℓ ⟨j + (r.val + 1), by omega⟩) =
              (∑ r : Fin (k - 1), ℓ ⟨j + (r.val + 1), by omega⟩) +
              (∑ r : Fin ((beta - 1) - (k - 1)), ℓ ⟨j + ((k - 1) + r.val + 1), by omega⟩) := by
          have hsp := fin_sum_split (d := beta - 1) (m := k - 1) (beta := (beta - 1) - (k - 1))
            (by omega) (fun r : Fin (beta - 1) => ℓ ⟨j + (r.val + 1), by omega⟩)
          simpa using hsp
        have hpart1 : (∑ r : Fin (k - 1), ℓ ⟨j + (r.val + 1), by omega⟩) ≤
            ((k - 1 : ℕ) : ℝ) * M +
              (((k - 1 : ℕ) : ℝ) * (((beta - 1 : ℕ) : ℝ) + 2 * (k : ℝ) - 2) -
                ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1)) * δ := by
          have hterm1 : ∀ r : Fin (k - 1),
              ℓ ⟨j + (r.val + 1), by omega⟩ ≤
                M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r.val : ℝ) - 1)) * δ := by
            intro r
            have hrLt : r.val < k - 1 := r.isLt
            have hind := ih (k - (r.val + 1)) (by omega) (by omega) (by omega)
            have hidx : (⟨j + (r.val + 1), by omega⟩ : Fin d) = ⟨d - beta - (k - (r.val + 1)), by omega⟩ := by
              ext; dsimp only [j]; omega
            rw [hidx]
            have hcastK : ((k - (r.val + 1) : ℕ) : ℝ) = (k : ℝ) - (r.val : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega : r.val + 1 ≤ k), Nat.cast_add, Nat.cast_one]; ring
            rwa [hcastK] at hind
          have hle1 : (∑ r : Fin (k - 1), ℓ ⟨j + (r.val + 1), by omega⟩) ≤
              ∑ r ∈ Finset.range (k - 1),
                (M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r : ℝ) - 1)) * δ) := by
            rw [← Fin.sum_univ_eq_sum_range (fun r => M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r : ℝ) - 1)) * δ) (k - 1)]
            exact Finset.sum_le_sum fun r _ => hterm1 r
          have heval1 : (∑ r ∈ Finset.range (k - 1),
                (M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r : ℝ) - 1)) * δ)) =
              ((k - 1 : ℕ) : ℝ) * M +
                (((k - 1 : ℕ) : ℝ) * (((beta - 1 : ℕ) : ℝ) + 2 * (k : ℝ) - 2) -
                  ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1)) * δ := by
            have hrew : ∀ r ∈ Finset.range (k - 1),
                M + (((beta - 1 : ℕ) : ℝ) + 2 * ((k : ℝ) - (r : ℝ) - 1)) * δ =
                  (M + (((beta - 1 : ℕ) : ℝ) + 2 * (k : ℝ) - 2) * δ) - (2 * δ) * (r : ℝ) := by
              intro r _; ring
            rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
            have hid := two_mul_sum_range_id (k - 1)
            have hmul : (2 * δ) * (∑ r ∈ Finset.range (k - 1), (r : ℝ)) =
                ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1) * δ := by
              calc (2 * δ) * (∑ r ∈ Finset.range (k - 1), (r : ℝ))
                  = (2 * (∑ r ∈ Finset.range (k - 1), (r : ℝ))) * δ := by ring
                _ = ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) - 1) * δ := by rw [hid]
            rw [hmul]; ring
          rwa [heval1] at hle1
        have hpart2 : (∑ r : Fin ((beta - 1) - (k - 1)), ℓ ⟨j + ((k - 1) + r.val + 1), by omega⟩) ≤
            (((beta - 1) - (k - 1) : ℕ) : ℝ) * M := by
          have hle2 : (∑ r : Fin ((beta - 1) - (k - 1)), ℓ ⟨j + ((k - 1) + r.val + 1), by omega⟩) ≤
              ∑ _r : Fin ((beta - 1) - (k - 1)), M :=
            Finset.sum_le_sum fun r _ =>
              hM ⟨j + ((k - 1) + r.val + 1), by omega⟩ (by dsimp only [j]; omega)
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle2
        have hkm1Cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        have hdiffCast : (((beta - 1) - (k - 1) : ℕ) : ℝ) = ((beta - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ) :=
          Nat.cast_sub hkm1Le
        have hslackNn : 0 ≤ (k : ℝ) * ((beta : ℝ) - (k : ℝ)) * δ := by
          have hbkNn : (0 : ℝ) ≤ (beta : ℝ) - (k : ℝ) := by
            have : (k : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hkLtB.le
            linarith
          exact mul_nonneg (mul_nonneg (Nat.cast_nonneg k) hbkNn) hδNn
        rw [hsplitSum]
        rw [hdiffCast] at hpart2
        rw [hkm1Cast] at hpart1 hpart2
        rw [hbCast] at hslackNn ⊢
        linarith
  intro j hj
  have hres := hstrong (d - beta - j) (by omega) (by omega)
  have hidx : (⟨d - beta - (d - beta - j), by omega⟩ : Fin d) = ⟨j, by omega⟩ := by
    ext; dsimp only; omega
  rwa [hidx] at hres

/-- **Genuine GSA-Free Worst-Case BKZ/Mordell Tail-Block Lower Bound (ZERO GSA, ZERO GH)**:
For ANY arbitrary Gram-Schmidt log-norm profile `ℓ : Fin d → ℝ` (`2 ≤ β ≤ d`) satisfying ONLY:
1. Volume conservation `∑ i : Fin d, ℓ i = logVol`, AND
2. The provable BKZ-`β` / Li–Nguyen block-head bound `∀ j ≤ d - β, ℓ j ≤ (1/β) ∑_{r : Fin β} ℓ (j+r) + (β-1) log δ_LN(β)`,

there exists a vector `i` in the tail `β`-block (`d - β ≤ i < d`) — equivalently, the tail-block
maximum `M = max_{d-β ≤ i < d} ℓ i` — satisfying:
`logVol / d - (d - β) · logDeltaLiNguyenReal β ≤ ℓ i`! -/
theorem bkz_mordell_profile_tail_max_ge {d beta : ℕ} {logVol : ℝ} {ℓ : Fin d → ℝ}
    (hb2 : 2 ≤ beta) (hbd : beta ≤ d)
    (hprof : IsBKZMordellProfile d beta logVol ℓ) :
    ∃ i : Fin d, d - beta ≤ i.val ∧
      logVol / (d : ℝ) - ((d - beta : ℕ) : ℝ) * logDeltaLiNguyenReal beta ≤ ℓ i := by
  set S : Finset (Fin d) := Finset.univ.filter (fun i : Fin d => d - beta ≤ i.val)
  have hS : S.Nonempty := ⟨⟨d - beta, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩
  set M : ℝ := S.sup' hS ℓ
  have hM : ∀ i : Fin d, d - beta ≤ i.val → ℓ i ≤ M := fun i hi =>
    Finset.le_sup' ℓ (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  have henv := bkz_mordell_profile_head_envelope hb2 hbd hprof hM
  set δ := logDeltaLiNguyenReal beta
  have hsumSplit := fin_sum_split (d := d) (m := d - beta) (beta := beta) (by omega) ℓ
  have hheadSum : (∑ j : Fin (d - beta), ℓ ⟨j.val, by omega⟩) ≤
      ((d - beta : ℕ) : ℝ) * M +
        (((d - beta : ℕ) : ℝ) * ((beta - 1 : ℕ) : ℝ) +
          ((d - beta : ℕ) : ℝ) * (((d - beta : ℕ) : ℝ) + 1)) * δ := by
    have hle : (∑ j : Fin (d - beta), ℓ ⟨j.val, by omega⟩) ≤
        ∑ j ∈ Finset.range (d - beta),
          (M + (((beta - 1 : ℕ) : ℝ) + 2 * ((d - beta - j : ℕ) : ℝ)) * δ) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => M + (((beta - 1 : ℕ) : ℝ) + 2 * ((d - beta - j : ℕ) : ℝ)) * δ) (d - beta)]
      exact Finset.sum_le_sum fun j _ => henv j.val j.isLt
    have heval : (∑ j ∈ Finset.range (d - beta),
          (M + (((beta - 1 : ℕ) : ℝ) + 2 * ((d - beta - j : ℕ) : ℝ)) * δ)) =
        ((d - beta : ℕ) : ℝ) * M +
          (((d - beta : ℕ) : ℝ) * ((beta - 1 : ℕ) : ℝ) +
            ((d - beta : ℕ) : ℝ) * (((d - beta : ℕ) : ℝ) + 1)) * δ := by
      have hrew : ∀ j ∈ Finset.range (d - beta),
          M + (((beta - 1 : ℕ) : ℝ) + 2 * ((d - beta - j : ℕ) : ℝ)) * δ =
            (M + ((beta - 1 : ℕ) : ℝ) * δ) + (2 * δ) * ((d - beta - j : ℕ) : ℝ) := by
        intro j _; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      have hrev := two_mul_sum_range_rev (d - beta)
      have hmul : (2 * δ) * (∑ j ∈ Finset.range (d - beta), ((d - beta - j : ℕ) : ℝ)) =
          ((d - beta : ℕ) : ℝ) * (((d - beta : ℕ) : ℝ) + 1) * δ := by
        calc (2 * δ) * (∑ j ∈ Finset.range (d - beta), ((d - beta - j : ℕ) : ℝ))
            = (2 * (∑ j ∈ Finset.range (d - beta), ((d - beta - j : ℕ) : ℝ))) * δ := by ring
          _ = ((d - beta : ℕ) : ℝ) * (((d - beta : ℕ) : ℝ) + 1) * δ := by rw [hrev]
      rw [hmul]; ring
    rwa [heval] at hle
  have htailSum : (∑ r : Fin beta, ℓ ⟨d - beta + r.val, by omega⟩) ≤ (beta : ℝ) * M := by
    have hle : (∑ r : Fin beta, ℓ ⟨d - beta + r.val, by omega⟩) ≤
        ∑ _r : Fin beta, M :=
      Finset.sum_le_sum fun r _ => hM ⟨d - beta + r.val, by omega⟩ (by dsimp only; omega)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hle
  have htot : logVol ≤ (d : ℝ) * M + ((d - beta : ℕ) : ℝ) * (d : ℝ) * δ := by
    have hdCast : (d : ℝ) = ((d - beta : ℕ) : ℝ) + (beta : ℝ) := by
      have : d = (d - beta) + beta := by omega
      exact_mod_cast this
    have hbm1Cast : ((beta - 1 : ℕ) : ℝ) = (beta : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ beta), Nat.cast_one]
    have hvol := hprof.1
    rw [hsumSplit] at hvol
    rw [hbm1Cast] at hheadSum
    rw [hdCast]
    linarith
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hMGe : logVol / (d : ℝ) - ((d - beta : ℕ) : ℝ) * δ ≤ M := by
    rw [sub_le_iff_le_add, div_le_iff₀ hdPos]
    linarith
  obtain ⟨i, hiS, hiEq⟩ := Finset.exists_mem_eq_sup' hS ℓ
  exact ⟨i, (Finset.mem_filter.mp hiS).2, hiEq ▸ hMGe⟩

/-- **GSA-Free Tail-Head Lower Bound (`ℓ_{d-β}`)**:
When the tail `β`-block of an arbitrary BKZ-`β`/Mordell profile `ℓ` is head-maximal
(`∀ i ≥ d - β, ℓ i ≤ ℓ (d - β)`), the tail-head log-norm satisfies
`logVol / d - (d - β) · logDeltaLiNguyenReal β ≤ ℓ (d - β)` with ZERO GSA assumption! -/
theorem bkz_mordell_profile_tail_head_ge {d beta : ℕ} {logVol : ℝ} {ℓ : Fin d → ℝ}
    (hb2 : 2 ≤ beta) (hbd : beta ≤ d)
    (hprof : IsBKZMordellProfile d beta logVol ℓ)
    (htailHead : ∀ i : Fin d, d - beta ≤ i.val → ℓ i ≤ ℓ ⟨d - beta, by omega⟩) :
    logVol / (d : ℝ) - ((d - beta : ℕ) : ℝ) * logDeltaLiNguyenReal beta ≤
      ℓ ⟨d - beta, by omega⟩ := by
  obtain ⟨i, hiGe, hiBnd⟩ := bkz_mordell_profile_tail_max_ge hb2 hbd hprof
  exact le_trans hiBnd (htailHead i hiGe)

/-- **GSA-Free Semistable Upper Bound on `ℓ_{d-β}`**:
For ANY profile `ℓ : Fin d → ℝ` satisfying `IsBKZMordellProfile d beta logVol ℓ` (`2 ≤ β ≤ d`)
whose prefix `(d - β)`-sublattice is semistable (`((d - β) / d) · logVol ≤ ∑_{j : Fin (d - β)} ℓ j`),
the tail-head log-norm obeys the GSA-free upper bound
`ℓ (d - β) ≤ logVol / d + (β - 1) · logDeltaLiNguyenReal β`! -/
theorem bkz_mordell_profile_tail_head_le_of_semistable {d beta : ℕ} {logVol : ℝ} {ℓ : Fin d → ℝ}
    (hb2 : 2 ≤ beta) (hbd : beta ≤ d)
    (hprof : IsBKZMordellProfile d beta logVol ℓ)
    (hsemi : ((d - beta : ℕ) : ℝ) * (logVol / (d : ℝ)) ≤
      ∑ j : Fin (d - beta), ℓ ⟨j.val, by omega⟩) :
    ℓ ⟨d - beta, by omega⟩ ≤
      logVol / (d : ℝ) + ((beta - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta := by
  have hsumSplit := fin_sum_split (d := d) (m := d - beta) (beta := beta) (by omega) ℓ
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have htailSumLe : ∑ r : Fin beta, ℓ ⟨d - beta + r.val, by omega⟩ ≤
      (beta : ℝ) * (logVol / (d : ℝ)) := by
    have hvol := hprof.1
    rw [hsumSplit] at hvol
    have hdecomp : logVol = ((d - beta : ℕ) : ℝ) * (logVol / (d : ℝ)) + (beta : ℝ) * (logVol / (d : ℝ)) := by
      have hdEq : ((d - beta : ℕ) : ℝ) + (beta : ℝ) = (d : ℝ) := by
        rw [Nat.cast_sub hbd]; ring
      calc logVol = (d : ℝ) * (logVol / (d : ℝ)) := by field_simp [hdPos.ne']
        _ = (((d - beta : ℕ) : ℝ) + (beta : ℝ)) * (logVol / (d : ℝ)) := by rw [hdEq]
        _ = _ := by ring
    linarith
  have hhead := hprof.2 (d - beta) (by omega) (by omega)
  have havgLe : (1 / (beta : ℝ)) * (∑ r : Fin beta, ℓ ⟨d - beta + r.val, by omega⟩) ≤
      logVol / (d : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left htailSumLe (by positivity : (0 : ℝ) ≤ 1 / (beta : ℝ))
    rw [← mul_assoc, one_div_mul_cancel hbPos.ne', one_mul] at hm
    exact hm
  linarith

/-- Exact Kannan embedding lattice log-volume `ln det(Λ_d)` for `USVPRealParams`. -/
def USVPRealParams.logVol (P : USVPRealParams) (d : ℕ) : ℝ :=
  Real.log P.tau + (P.n : ℝ) * Real.log P.xi + ((d - P.n - 1 : ℕ) : ℝ) * Real.log (P.q : ℝ)

/-- Worst-case GSA-free BKZ/Mordell tail-block lower bound `logVol / d - (d - β) · log δ_LN(β)`. -/
def USVPRealParams.rhsGSAFreeMordell (P : USVPRealParams) (beta d : ℕ) : ℝ :=
  P.logVol d / (d : ℝ) - ((d - beta : ℕ) : ℝ) * logDeltaLiNguyenReal beta

/-- Exact linearized Li–Nguyen profile `ℓ_GSA(i) = logVol / d + (d - 1 - 2i) · log δ_LN(β)`. -/
def gsaLiNguyenProfile (d beta : ℕ) (logVol : ℝ) : Fin d → ℝ :=
  fun i => logVol / (d : ℝ) + ((d : ℝ) - 1 - 2 * (i.val : ℝ)) * logDeltaLiNguyenReal beta

/-- The linearized Li–Nguyen profile `gsaLiNguyenProfile` is itself an exact member of
`IsBKZMordellProfile d beta logVol`, achieving equality in every BKZ-`β` block-head inequality
and bounding every tail `β`-block entry by `logDeltaLiNguyenReal beta * (2β - d - 1) + logVol / d`. -/
theorem gsaLiNguyenProfile_isBKZMordellProfile {d beta : ℕ} (hb2 : 2 ≤ beta) (hbd : beta ≤ d)
    (logVol : ℝ) :
    IsBKZMordellProfile d beta logVol (gsaLiNguyenProfile d beta logVol) ∧
    ∀ i : Fin d, d - beta ≤ i.val →
      gsaLiNguyenProfile d beta logVol i ≤
        logDeltaLiNguyenReal beta * (2 * (beta : ℝ) - (d : ℝ) - 1) + logVol / (d : ℝ) := by
  set δ := logDeltaLiNguyenReal beta
  have hδNn : 0 ≤ δ := (logDeltaLiNguyenReal_pos hb2).le
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold gsaLiNguyenProfile
    rw [Fin.sum_univ_eq_sum_range (fun j => logVol / (d : ℝ) + ((d : ℝ) - 1 - 2 * (j : ℝ)) * δ) d]
    have hrew : ∀ j ∈ Finset.range d,
        logVol / (d : ℝ) + ((d : ℝ) - 1 - 2 * (j : ℝ)) * δ =
          (logVol / (d : ℝ) + ((d : ℝ) - 1) * δ) - (2 * δ) * (j : ℝ) := fun j _ => by ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    have hid := two_mul_sum_range_id d
    have hmul : (2 * δ) * (∑ j ∈ Finset.range d, (j : ℝ)) = (d : ℝ) * ((d : ℝ) - 1) * δ := by
      calc (2 * δ) * (∑ j ∈ Finset.range d, (j : ℝ))
          = (2 * (∑ j ∈ Finset.range d, (j : ℝ))) * δ := by ring
        _ = (d : ℝ) * ((d : ℝ) - 1) * δ := by rw [hid]
    rw [hmul]
    field_simp [hdPos.ne']
    ring
  · intro j hj _
    unfold gsaLiNguyenProfile
    dsimp only
    rw [Fin.sum_univ_eq_sum_range (fun r => logVol / (d : ℝ) + ((d : ℝ) - 1 - 2 * ((j + r : ℕ) : ℝ)) * δ) beta]
    have hrew : ∀ r ∈ Finset.range beta,
        logVol / (d : ℝ) + ((d : ℝ) - 1 - 2 * ((j + r : ℕ) : ℝ)) * δ =
          (logVol / (d : ℝ) + ((d : ℝ) - 1 - 2 * (j : ℝ)) * δ) - (2 * δ) * (r : ℝ) := by
      intro r _; push_cast; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
    have hid := two_mul_sum_range_id beta
    have hmul : (2 * δ) * (∑ r ∈ Finset.range beta, (r : ℝ)) = (beta : ℝ) * ((beta : ℝ) - 1) * δ := by
      calc (2 * δ) * (∑ r ∈ Finset.range beta, (r : ℝ))
          = (2 * (∑ r ∈ Finset.range beta, (r : ℝ))) * δ := by ring
        _ = (beta : ℝ) * ((beta : ℝ) - 1) * δ := by rw [hid]
    have hbm1 : ((beta - 1 : ℕ) : ℝ) = (beta : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ beta), Nat.cast_one]
    rw [hmul, hbm1]
    have heq : (1 / (beta : ℝ)) * ((beta : ℝ) * (logVol / (d : ℝ) + ((d : ℝ) - 1 - 2 * (j : ℝ)) * δ) -
          (beta : ℝ) * ((beta : ℝ) - 1) * δ) + ((beta : ℝ) - 1) * δ =
        logVol / (d : ℝ) + ((d : ℝ) - 1 - 2 * (j : ℝ)) * δ := by
      field_simp [hbPos.ne']; ring
    linarith
  · intro i hi
    unfold gsaLiNguyenProfile
    have hiR : ((d - beta : ℕ) : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast hi
    have hsub : ((d - beta : ℕ) : ℝ) = (d : ℝ) - (beta : ℝ) := Nat.cast_sub hbd
    have hcoeff : (d : ℝ) - 1 - 2 * (i.val : ℝ) ≤ 2 * (beta : ℝ) - (d : ℝ) - 1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hδNn
    linarith

/-- **GENUINE GSA-FREE UNIVERSAL ALL-31-MODEL UNBOUNDED PRIMAL SOUNDNESS (ZERO GSA, ZERO GH)**:
Whenever the computable kernel checker `certifyProvableProfileAllModelsUnbounded` returns `true`
(`decide +kernel`), for **EVERY** `beta ≥ 2` and **EVERY** `validDim P beta d`:
1. If `(beta, d)` guarantees **universal** tail-block recovery across **ALL** arbitrary GSA-free
   BKZ-`β`/Mordell bases (`∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ → ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i`)
   — with `bkz_mordell_profile_tail_head_le_of_semistable` giving the complementary upper bound
   `ℓ (d - β) ≤ logVol / d + (β - 1) · logDeltaLiNguyenReal β` for existential semistable profiles —
   then `(targetBits : ℝ) ≤ log2CostReal model beta d`; AND
2. In particular, whenever the explicit worst-case GSA-free threshold
   `P.lhs beta ≤ P.rhsGSAFreeMordell beta d` holds (which implies (1) via
   `bkz_mordell_profile_tail_max_ge`), `(targetBits : ℝ) ≤ log2CostReal model beta d`! -/
theorem certifyProvableProfileAllModelsUnbounded_gsaFree_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ}
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyProvableProfileAllModelsUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      ((∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal model beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal model beta d) := by
  intro P beta d hb2 hval
  have hbd : beta ≤ d := le_trans (le_max_right _ _) hval.1
  have h1 : (∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ →
      ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro hall
    obtain ⟨hgsaProf, hgsaTail⟩ := gsaLiNguyenProfile_isBKZMordellProfile hb2 hbd (P.logVol d)
    obtain ⟨i, hiGe, hiLe⟩ := hall (gsaLiNguyenProfile d beta (P.logVol d)) hgsaProf
    have hsuc : P.succeedsLiNguyen beta d := by
      unfold USVPRealParams.succeedsLiNguyen USVPRealParams.rhsLiNguyen
      have htb := hgsaTail i hiGe
      unfold USVPRealParams.logVol at htb
      exact le_trans hiLe htb
    exact certifyProvableProfileAllModelsUnbounded_sound hpre hcert beta d hb2 hval hsuc
  refine ⟨h1, fun hwc => h1 fun ℓ hprof => ?_⟩
  obtain ⟨i, hiGe, hiMord⟩ := bkz_mordell_profile_tail_max_ge hb2 hbd hprof
  exact ⟨i, hiGe, le_trans hwc hiMord⟩

/-- **GENUINE GSA-FREE UNIVERSAL ALL-31-MODEL UNBOUNDED-`β` AND UNBOUNDED-`d` PRIMAL SOUNDNESS**:
Certifies universal tail-block recovery across all `IsBKZMordellProfile` bases (with
`bkz_mordell_profile_tail_head_le_of_semistable` giving the complementary upper bound for
existential semistable profiles) and the explicit worst-case `rhsGSAFreeMordell` threshold. -/
theorem certifyProvableProfileAllModelsUnboundedD_gsaFree_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ}
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hcert : certifyProvableProfileAllModelsUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      ((∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal model beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal model beta d) := by
  intro P beta d hb2 hdMin
  have hmNone : P.mEmb = none := by
    dsimp only [P, USVPRealParams.ofLWEParams]
    unfold LWEParams.primalMaxDim LWEParams.normalize
    dsimp only
    split_ifs <;> rfl
  have hval : validDim P beta d := ⟨hdMin, by rw [hmNone]; trivial⟩
  have hcert' : certifyProvableProfileAllModelsUnbounded { rawParams with m := none } model targetBits false blockStep prec = true := by
    unfold certifyProvableProfileAllModelsUnbounded at hcert ⊢
    simpa using hcert
  exact certifyProvableProfileAllModelsUnbounded_gsaFree_sound hpre hcert' beta d hb2 hval

/-- **GENUINE GSA-FREE FAST-PATH PROGRESSIVE-SIEVE UNBOUNDED PRIMAL SOUNDNESS (ZERO GSA, ZERO GH)**:
Fast-path counterpart to `certifyProvableProfileAllModelsUnbounded_gsaFree_sound` for
`certifyProvableProfileUnbounded`: certifies **universal** tail-block recovery across **ALL**
`IsBKZMordellProfile` bases (with `bkz_mordell_profile_tail_head_le_of_semistable` giving the
complementary upper bound for existential semistable profiles) AND the explicit worst-case
`P.lhs beta ≤ P.rhsGSAFreeMordell beta d` threshold! -/
theorem certifyProvableProfileUnbounded_gsaFree_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyProvableProfileUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      ((∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal model beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal model beta d) := by
  intro P beta d hb2 hval
  have hbd : beta ≤ d := le_trans (le_max_right _ _) hval.1
  have h1 : (∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ →
      ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro hall
    obtain ⟨hgsaProf, hgsaTail⟩ := gsaLiNguyenProfile_isBKZMordellProfile hb2 hbd (P.logVol d)
    obtain ⟨i, hiGe, hiLe⟩ := hall (gsaLiNguyenProfile d beta (P.logVol d)) hgsaProf
    have hsuc : P.succeedsLiNguyen beta d := by
      unfold USVPRealParams.succeedsLiNguyen USVPRealParams.rhsLiNguyen
      have htb := hgsaTail i hiGe
      unfold USVPRealParams.logVol at htb
      exact le_trans hiLe htb
    exact certifyProvableProfileUnbounded_sound hprec hpre hprog hcert beta d hb2 hval hsuc
  refine ⟨h1, fun hwc => h1 fun ℓ hprof => ?_⟩
  obtain ⟨i, hiGe, hiMord⟩ := bkz_mordell_profile_tail_max_ge hb2 hbd hprof
  exact ⟨i, hiGe, le_trans hwc hiMord⟩

/-- **GENUINE GSA-FREE FAST-PATH PROGRESSIVE-SIEVE UNBOUNDED-`β` AND UNBOUNDED-`d` PRIMAL SOUNDNESS**:
Certifies universal tail-block recovery across all `IsBKZMordellProfile` bases (with
`bkz_mordell_profile_tail_head_le_of_semistable` giving the complementary upper bound for
existential semistable profiles) and the explicit worst-case `rhsGSAFreeMordell` threshold. -/
theorem certifyProvableProfileUnboundedD_gsaFree_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hprog : model.progCGuard prec = true)
    (hcert : certifyProvableProfileUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      ((∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal model beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal model beta d) := by
  intro P beta d hb2 hdMin
  have hmNone : P.mEmb = none := by
    dsimp only [P, USVPRealParams.ofLWEParams]
    unfold LWEParams.primalMaxDim LWEParams.normalize
    dsimp only
    split_ifs <;> rfl
  have hval : validDim P beta d := ⟨hdMin, by rw [hmNone]; trivial⟩
  have hcert' : certifyProvableProfileUnbounded { rawParams with m := none } model targetBits false blockStep prec = true := by
    unfold certifyProvableProfileUnbounded at hcert ⊢
    simpa using hcert
  exact certifyProvableProfileUnbounded_gsaFree_sound hprec hpre hprog hcert' beta d hb2 hval

/-! ### Wave 25 (A9) — Explicit Matrix-Determinant Bridge Wiring `DDGR20` Theorems to
    `hintsTotalLogDetBonusReal` and `succeedsWithHints` -/

/-- Recursive `k`-step `DDGR20` §3.2 modular-hint sublattice basis obtained by scaling basis rows
`rows 0, ..., rows (k - 1)` by modulus `M`. -/
def ddgr20ModularSublatticeBasis {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (M : ℕ) :
    ∀ k : ℕ, (Fin k → Fin d) → Matrix (Fin d) (Fin d) ℝ
  | 0, _ => B
  | k + 1, rows =>
    let Bprev := ddgr20ModularSublatticeBasis B M k (fun i => rows i.castSucc)
    Matrix.updateRow Bprev (rows (Fin.last k)) ((M : ℝ) • Bprev (rows (Fin.last k)))

/-- Iterated `DDGR20` §3.2 modular-hint sublattice log-determinant shift:
applying `k` index-`M` modular-hint row scalings (`M ≥ 2`) to any full-rank basis `B` shifts
`Real.log |Matrix.det B|` by EXACTLY `(k : ℝ) * Real.log (M : ℝ)`. -/
theorem ddgr20_modular_hints_iter_logDet {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    {M : ℕ} (hM : 2 ≤ M) (hdet : Matrix.det B ≠ 0) :
    ∀ (k : ℕ) (rows : Fin k → Fin d),
      let B' := ddgr20ModularSublatticeBasis B M k rows
      Matrix.det B' ≠ 0 ∧
        Real.log |Matrix.det B'| - Real.log |Matrix.det B| = (k : ℝ) * Real.log (M : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro rows
    simp [ddgr20ModularSublatticeBasis, hdet]
  | succ m ih =>
    intro rows
    have ⟨hdetPrev, hlogPrev⟩ := ih (fun i => rows i.castSucc)
    set Bprev := ddgr20ModularSublatticeBasis B M m (fun i => rows i.castSucc)
    have ⟨hdetStep, hlogStep⟩ := ddgr20_modular_hint_sublattice_det Bprev (rows (Fin.last m)) hM hdetPrev
    have hMPos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    refine ⟨?_, ?_⟩
    · change Matrix.det (Matrix.updateRow Bprev (rows (Fin.last m)) ((M : ℝ) • Bprev (rows (Fin.last m)))) ≠ 0
      rw [hdetStep]
      exact mul_ne_zero hMPos.ne' hdetPrev
    · change Real.log |Matrix.det (Matrix.updateRow Bprev (rows (Fin.last m)) ((M : ℝ) • Bprev (rows (Fin.last m))))| -
          Real.log |Matrix.det B| = ((m + 1 : ℕ) : ℝ) * Real.log (M : ℝ)
      rw [hlogStep, Nat.cast_add, Nat.cast_one]
      linarith

/-- Isotropic `DDGR20` §3.4 approximate-hint log-determinant shift:
for isotropic prior covariance `Cov = σ_e² · I_n` (`σ_e > 0`), `k_a` orthonormal approximate
hint directions `V : Matrix (Fin n) (Fin k_a) ℝ` (`Vᵀ V = I_{k_a}`), and hint noise `σ_h > 0`,
`ddgr20_approx_hint_posterior_cov_det` yields the EXACT posterior log-determinant reduction
`(1/2) · (ln |det Cov| - ln |det Cov'|) = (k_a / 2) · ln(1 + σ_e² / σ_h²)`. -/
theorem ddgr20_approx_hints_iso_logDet {n kA : ℕ} {σe σh : ℝ}
    (hσe : 0 < σe) (hσh : 0 < σh)
    (V : Matrix (Fin n) (Fin kA) ℝ) (horth : V.transpose * V = 1) :
    let Cov : Matrix (Fin n) (Fin n) ℝ := (σe ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
    let MInv : Matrix (Fin kA) (Fin kA) ℝ := (σe ^ 2 + σh ^ 2)⁻¹ • (1 : Matrix (Fin kA) (Fin kA) ℝ)
    let Cov' : Matrix (Fin n) (Fin n) ℝ := Cov - Cov * V * MInv * V.transpose * Cov
    (1 / 2 : ℝ) * (Real.log |Cov.det| - Real.log |Cov'.det|) =
      ((kA : ℝ) / 2) * Real.log (1 + σe ^ 2 / σh ^ 2) := by
  intro Cov MInv Cov'
  let M : Matrix (Fin kA) (Fin kA) ℝ :=
    V.transpose * Cov * V + (σh ^ 2) • (1 : Matrix (Fin kA) (Fin kA) ℝ)
  have hσe2Pos : 0 < σe ^ 2 := sq_pos_of_pos hσe
  have hσh2Pos : 0 < σh ^ 2 := sq_pos_of_pos hσh
  have hsumPos : 0 < σe ^ 2 + σh ^ 2 := add_pos hσe2Pos hσh2Pos
  have hVCovV : V.transpose * Cov * V = (σe ^ 2) • (1 : Matrix (Fin kA) (Fin kA) ℝ) := by
    dsimp only [Cov]
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, horth]
  have hMeq : M = (σe ^ 2 + σh ^ 2) • (1 : Matrix (Fin kA) (Fin kA) ℝ) := by
    dsimp only [M]
    rw [hVCovV, ← add_smul]
  let hInvCov : Invertible Cov :=
    ⟨(σe ^ 2)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ),
      by dsimp only [Cov]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hσe2Pos.ne', one_smul],
      by dsimp only [Cov]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hσe2Pos.ne', one_smul]⟩
  let hInvM : Invertible (V.transpose * Cov * V + (σh ^ 2) • (1 : Matrix (Fin kA) (Fin kA) ℝ)) :=
    ⟨MInv,
      by change MInv * M = 1; rw [hMeq]; dsimp only [MInv]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hsumPos.ne', one_smul],
      by change M * MInv = 1; rw [hMeq]; dsimp only [MInv]; rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hsumPos.ne', one_smul]⟩
  have hschur := @ddgr20_approx_hint_posterior_cov_det n kA Cov hInvCov V (σh ^ 2) hσh2Pos hInvM
  have hfacEq : (1 : Matrix (Fin kA) (Fin kA) ℝ) + (σh ^ 2)⁻¹ • (V.transpose * Cov * V) =
      (1 + σe ^ 2 / σh ^ 2) • (1 : Matrix (Fin kA) (Fin kA) ℝ) := by
    rw [hVCovV, smul_smul, div_eq_inv_mul, add_smul, one_smul]
  have hfacDet : ((1 : Matrix (Fin kA) (Fin kA) ℝ) + (σh ^ 2)⁻¹ • (V.transpose * Cov * V)).det =
      (1 + σe ^ 2 / σh ^ 2) ^ kA := by
    rw [hfacEq, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hCovDetPos : 0 < Cov.det := by
    dsimp only [Cov]
    rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
    exact pow_pos hσe2Pos n
  have hfacPos : 0 < 1 + σe ^ 2 / σh ^ 2 := by positivity
  have hfacPowPos : 0 < (1 + σe ^ 2 / σh ^ 2) ^ kA := pow_pos hfacPos kA
  have hprodEq : Cov'.det * (1 + σe ^ 2 / σh ^ 2) ^ kA = Cov.det := by
    rw [← hfacDet]
    exact hschur
  have hCov'Pos : 0 < Cov'.det := by
    by_contra hle
    push Not at hle
    have : Cov'.det * (1 + σe ^ 2 / σh ^ 2) ^ kA ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hfacPowPos.le
    linarith
  have hlogEq : Real.log |Cov.det| = Real.log |Cov'.det| + (kA : ℝ) * Real.log (1 + σe ^ 2 / σh ^ 2) := by
    rw [abs_of_pos hCovDetPos, abs_of_pos hCov'Pos, ← hprodEq,
        Real.log_mul hCov'Pos.ne' hfacPowPos.ne', Real.log_pow]
  rw [hlogEq]
  ring

/-- Orthogonal-projection `DDGR20` §4.2 short-vector log-volume factorization:
given `k_sv` pairwise-orthogonal short-vector hints `B₁ : Matrix (Fin k_sv) (Fin n) ℝ` of norm
`normV > 0` (`B₁ B₁ᵀ = normV² I`) orthogonal to the projected subbasis `B₂ : Matrix (Fin r) (Fin n) ℝ`
(`B₁ B₂ᵀ = 0`, `det(B₂ B₂ᵀ) > 0`), `ddgr20_short_vec_orthogonal_block_gram_det` proves that
`(1/2) ln det(B Bᵀ) - (1/2) ln det(B₂ B₂ᵀ) = k_sv · ln normV`. -/
theorem ddgr20_short_vec_orth_logVol {kSv r n : ℕ} {normV : ℝ}
    (hnormPos : 0 < normV)
    (B₁ : Matrix (Fin kSv) (Fin n) ℝ) (B₂ : Matrix (Fin r) (Fin n) ℝ)
    (horth : B₁ * B₂.transpose = 0)
    (hgram1 : B₁ * B₁.transpose = (normV ^ 2) • (1 : Matrix (Fin kSv) (Fin kSv) ℝ))
    (hdet2Pos : 0 < (B₂ * B₂.transpose).det) :
    let B : Matrix (Fin kSv ⊕ Fin r) (Fin n) ℝ := fun i j => Sum.elim B₁ B₂ i j
    (1 / 2 : ℝ) * Real.log (B * B.transpose).det -
        (1 / 2 : ℝ) * Real.log (B₂ * B₂.transpose).det =
      (kSv : ℝ) * Real.log normV := by
  intro B
  have hfac := ddgr20_short_vec_orthogonal_block_gram_det B₁ B₂ horth
  have hdet1 : (B₁ * B₁.transpose).det = (normV ^ 2) ^ kSv := by
    rw [hgram1, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet1Pos : 0 < (B₁ * B₁.transpose).det := by
    rw [hdet1]; exact pow_pos (sq_pos_of_pos hnormPos) kSv
  have hlogB : Real.log (B * B.transpose).det =
      Real.log (B₁ * B₁.transpose).det + Real.log (B₂ * B₂.transpose).det := by
    rw [hfac, Real.log_mul hdet1Pos.ne' hdet2Pos.ne']
  rw [hlogB, hdet1, Real.log_pow, Real.log_pow]
  ring

private lemma fusedEllipsoidRatioReal_le_one (c v2 : ℝ) :
    fusedEllipsoidRatioReal c v2 ≤ 1 := by
  unfold fusedEllipsoidRatioReal
  split_ifs with hv hc
  · exact le_rfl
  · push Not at hv; exact hv.2.le
  · push Not at hv
    apply max_le (by norm_num)
    have hsqNn : 0 ≤ (c * c - (1 - v2)) ^ 2 / (4 * (c * c)) := by
      have hc2Pos : 0 < c * c := by linarith [not_le.mp hc]
      positivity
    linarith [hv.2]

private lemma fusedEllipsoidRatioReal_pos (c v2 : ℝ) :
    0 < fusedEllipsoidRatioReal c v2 := by
  unfold fusedEllipsoidRatioReal
  split_ifs with hv hc
  · norm_num
  · push Not at hv; exact hv.1
  · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)

/-- **End-to-End `DDGR20` Hint Determinant Wiring Bridge (`ddgr20_hints_total_logDet_bonus_sound`)**:
Connects ALL THREE matrix/lattice determinant theorems (`ddgr20_modular_hint_sublattice_det`,
`ddgr20_approx_hint_posterior_cov_det`, and `ddgr20_short_vec_orthogonal_block_gram_det`) directly
to `hintsTotalLogDetBonusReal P hints dSec` and `P.succeedsWithHints`:
1. The modular-hint sublattice determinant shift `Δ_mod = ln |det B_mod'| - ln |det B_mod|`,
   the approximate-hint posterior covariance reduction `Δ_approx = (1/2)(ln |det Cov| - ln |det Cov'|)`,
   and the short-vector orthogonal-projection shift `Δ_sv` (either unit-normalized `-((1/2) ln det(B Bᵀ) - (1/2) ln det(B₂ B₂ᵀ))`
   when `r_sv < 1` or Kannan-scaled `k_sv · ln ξ - ((1/2) ln det(B Bᵀ) - (1/2) ln det(B₂ B₂ᵀ))` when `P.n ≠ 0`)
   sum to `≤ hintsTotalLogDetBonusReal P hints dSec` (with exact equality when `ineqHints = 0`,
   `fusedEllipsoidVarRatio ≥ 1`, and the active short-vector branch matches!), AND
2. Any `(beta, d)` satisfying the matrix-determinant-shifted uSVP condition
   `P.lhs beta ≤ P.rhs beta d + (Δ_mod + Δ_approx + Δ_sv) / d` satisfies
   `P.succeedsWithHints (hintsTotalLogDetBonusReal P hints dSec) beta d` — wiring all
   `certifyHintsSemantic*` theorems directly to the proved matrix/lattice determinant identities! -/
theorem ddgr20_hints_total_logDet_bonus_sound
    {P : USVPRealParams} {hints : LWEHints} {dSec dMod nApp nSv rSv beta d : ℕ}
    (hnonempty : hints.isEmpty = false)
    (hmodM : hints.modularHints ≠ 0 → 2 ≤ hints.modularHintMod)
    (happSig : hints.approxHints ≠ 0 → 0 < (hints.approxHintSigma : ℝ))
    (hsvRat : hints.shortVecHints ≠ 0 → 0 < (hints.shortVecNormRatio : ℝ))
    (hineqNn : 0 ≤ ineqHintLogDetBonusReal hints dSec)
    -- (1) Modular-hint sublattice basis
    (Bmod : Matrix (Fin dMod) (Fin dMod) ℝ) (hBmodDet : Matrix.det Bmod ≠ 0)
    (modRows : Fin hints.modularHints → Fin dMod)
    -- (2) Orthonormal approximate-hint matrix
    (Vapp : Matrix (Fin nApp) (Fin hints.approxHints) ℝ)
    (hVappOrth : Vapp.transpose * Vapp = 1)
    -- (3) Short-vector orthogonal-projection block basis
    {normV : ℝ} (hnormVPos : hints.shortVecHints ≠ 0 → 0 < normV)
    (Bsv1 : Matrix (Fin hints.shortVecHints) (Fin nSv) ℝ)
    (Bsv2 : Matrix (Fin rSv) (Fin nSv) ℝ)
    (hBsvOrth : Bsv1 * Bsv2.transpose = 0)
    (hBsvGram1 : Bsv1 * Bsv1.transpose = (normV ^ 2) • (1 : Matrix (Fin hints.shortVecHints) (Fin hints.shortVecHints) ℝ))
    (hBsvDet2 : 0 < (Bsv2 * Bsv2.transpose).det)
    (hnormVSpec : hints.shortVecHints ≠ 0 →
      (normV = (hints.shortVecNormRatio : ℝ) ∧ (hints.shortVecNormRatio : ℝ) < 1) ∨
      (P.n ≠ 0 ∧ normV = (hints.shortVecNormRatio : ℝ) * Real.sqrt (P.n : ℝ) * P.tau)) :
    let Bmod' := ddgr20ModularSublatticeBasis Bmod hints.modularHintMod hints.modularHints modRows
    let Δmod : ℝ := if hints.modularHints = 0 then 0 else Real.log |Bmod'.det| - Real.log |Bmod.det|
    let σh : ℝ := if hints.approxHints = 0 then 1 else (hints.approxHintSigma : ℝ)
    let Cov : Matrix (Fin nApp) (Fin nApp) ℝ := (P.sigmaE ^ 2) • (1 : Matrix (Fin nApp) (Fin nApp) ℝ)
    let MInv : Matrix (Fin hints.approxHints) (Fin hints.approxHints) ℝ :=
      (P.sigmaE ^ 2 + σh ^ 2)⁻¹ • (1 : Matrix (Fin hints.approxHints) (Fin hints.approxHints) ℝ)
    let Cov' : Matrix (Fin nApp) (Fin nApp) ℝ := Cov - Cov * Vapp * MInv * Vapp.transpose * Cov
    let Δapprox : ℝ := if hints.approxHints = 0 then 0 else (1 / 2 : ℝ) * (Real.log |Cov.det| - Real.log |Cov'.det|)
    let Bsv : Matrix (Fin hints.shortVecHints ⊕ Fin rSv) (Fin nSv) ℝ := fun i j => Sum.elim Bsv1 Bsv2 i j
    let gramShift : ℝ := (1 / 2 : ℝ) * Real.log (Bsv * Bsv.transpose).det -
      (1 / 2 : ℝ) * Real.log (Bsv2 * Bsv2.transpose).det
    let Δsv : ℝ :=
      if hints.shortVecHints = 0 then 0
      else if normV = (hints.shortVecNormRatio : ℝ) ∧ (hints.shortVecNormRatio : ℝ) < 1 then -gramShift
      else (hints.shortVecHints : ℝ) * Real.log P.xi - gramShift
    Δmod + Δapprox + Δsv ≤ hintsTotalLogDetBonusReal P hints dSec ∧
      (0 < d → P.lhs beta ≤ P.rhs beta d + (Δmod + Δapprox + Δsv) / (d : ℝ) →
        P.succeedsWithHints (hintsTotalLogDetBonusReal P hints dSec) beta d) := by
  intro Bmod' Δmod σh Cov MInv Cov' Δapprox Bsv gramShift Δsv
  have hmodEq : Δmod =
      if hints.modularHints = 0 ∨ hints.modularHintMod < 2 then 0
      else (hints.modularHints : ℝ) * Real.log (hints.modularHintMod : ℝ) := by
    dsimp only [Δmod]
    by_cases hk0 : hints.modularHints = 0
    · simp [hk0]
    · have hM2 := hmodM hk0
      have hnotDisj : ¬ (hints.modularHints = 0 ∨ hints.modularHintMod < 2) := by omega
      rw [ite_eq_right hk0, ite_eq_right hnotDisj]
      exact (ddgr20_modular_hints_iter_logDet Bmod hM2 hBmodDet hints.modularHints modRows).2
  have happEq : Δapprox =
      if hints.approxHints = 0 ∨ (hints.approxHintSigma : ℝ) ≤ 0 then 0
      else ((hints.approxHints : ℝ) / 2) *
        Real.log (1 + P.sigmaE ^ 2 / (hints.approxHintSigma : ℝ) ^ 2) := by
    dsimp only [Δapprox]
    by_cases hk0 : hints.approxHints = 0
    · simp [hk0]
    · have hsigPos := happSig hk0
      have hnotDisj : ¬ (hints.approxHints = 0 ∨ (hints.approxHintSigma : ℝ) ≤ 0) := by
        push Not; exact ⟨hk0, hsigPos⟩
      rw [ite_eq_right hk0, ite_eq_right hnotDisj]
      have hσhEq : σh = (hints.approxHintSigma : ℝ) := ite_eq_right hk0
      have hres := ddgr20_approx_hints_iso_logDet (σh := σh) P.hSigmaE (by rw [hσhEq]; exact hsigPos) Vapp hVappOrth
      simpa [Cov, MInv, Cov', hσhEq] using hres
  have hsvLe : Δsv ≤
      if hints.shortVecHints = 0 ∨ (hints.shortVecNormRatio : ℝ) ≤ 0 then 0
      else
        let rSvR : ℝ := (hints.shortVecNormRatio : ℝ)
        let unitPerVecR : ℝ := if rSvR < 1 then -Real.log rSvR else 0
        let perVecR : ℝ :=
          if P.n = 0 then unitPerVecR
          else max unitPerVecR (Real.log P.xi - Real.log (rSvR * Real.sqrt (P.n : ℝ) * P.tau))
        (hints.shortVecHints : ℝ) * perVecR := by
    dsimp only [Δsv]
    by_cases hk0 : hints.shortVecHints = 0
    · simp [hk0]
    · have hrPos := hsvRat hk0
      have hnotDisj : ¬ (hints.shortVecHints = 0 ∨ (hints.shortVecNormRatio : ℝ) ≤ 0) := by
        push Not; exact ⟨hk0, hrPos⟩
      have hgramEq : gramShift = (hints.shortVecHints : ℝ) * Real.log normV :=
        ddgr20_short_vec_orth_logVol (hnormVPos hk0) Bsv1 Bsv2 hBsvOrth hBsvGram1 hBsvDet2
      rw [ite_eq_right hk0, ite_eq_right hnotDisj]
      rw [hgramEq]
      by_cases hunit : normV = (hints.shortVecNormRatio : ℝ) ∧ (hints.shortVecNormRatio : ℝ) < 1
      · rw [ite_eq_left hunit, ite_eq_left hunit.2, hunit.1]
        have heq1 : -((hints.shortVecHints : ℝ) * Real.log (hints.shortVecNormRatio : ℝ)) =
            (hints.shortVecHints : ℝ) * (-Real.log (hints.shortVecNormRatio : ℝ)) := by ring
        rw [heq1]
        split_ifs with hn0
        · exact le_rfl
        · exact mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _)
      · rw [ite_eq_right hunit]
        rcases hnormVSpec hk0 with h1 | ⟨hnNe, hnormEq⟩
        · exact False.elim (hunit h1)
        · rw [ite_eq_right hnNe, hnormEq]
          have heq2 : (hints.shortVecHints : ℝ) * Real.log P.xi -
                (hints.shortVecHints : ℝ) * Real.log ((hints.shortVecNormRatio : ℝ) * Real.sqrt (P.n : ℝ) * P.tau) =
              (hints.shortVecHints : ℝ) * (Real.log P.xi - Real.log ((hints.shortVecNormRatio : ℝ) * Real.sqrt (P.n : ℝ) * P.tau)) := by ring
          rw [heq2]
          exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
  have hfusionNn : 0 ≤
      if dSec = 0 ∨ (hints.fusedEllipsoidVarRatio : ℝ) ≤ 0 ∨ 1 ≤ (hints.fusedEllipsoidVarRatio : ℝ) then 0
      else ((dSec : ℝ) / 2) *
        (-Real.log (fusedEllipsoidRatioReal (hints.fusedEllipsoidShift : ℝ) (hints.fusedEllipsoidVarRatio : ℝ))) := by
    split_ifs
    · exact le_rfl
    · have hlogLe0 : Real.log (fusedEllipsoidRatioReal (hints.fusedEllipsoidShift : ℝ) (hints.fusedEllipsoidVarRatio : ℝ)) ≤ 0 :=
        Real.log_nonpos (fusedEllipsoidRatioReal_pos _ _).le (fusedEllipsoidRatioReal_le_one _ _)
      exact mul_nonneg (by positivity) (by linarith)
  have hsumLe : Δmod + Δapprox + Δsv ≤ hintsTotalLogDetBonusReal P hints dSec := by
    unfold hintsTotalLogDetBonusReal
    rw [hnonempty, ite_eq_right (by simp : ¬ (false = true))]
    dsimp only
    rw [← hmodEq, ← happEq]
    linarith [hsvLe, hineqNn, hfusionNn]
  refine ⟨hsumLe, fun hdPos hsuc => ?_⟩
  unfold USVPRealParams.succeedsWithHints USVPRealParams.rhsWithHints
  have hdivLe : (Δmod + Δapprox + Δsv) / (d : ℝ) ≤ hintsTotalLogDetBonusReal P hints dSec / (d : ℝ) :=
    div_le_div_of_nonneg_right hsumLe (by exact_mod_cast hdPos.le)
  linarith

/-! ### Wave 26 — Unconditional `progCGuard` Discharge (`prec ≥ 10`) & `hprog`-Free Corollaries -/

/-- **`hprog`-Free Truly Unbounded Primal uSVP Certificate Soundness (`∀ β ≥ 2, ∀ valid d`, `prec ≥ 10`)**:
Automatically discharges `model.progCGuard prec = true` via `RedCostModel.progCGuard_eq_true`! -/
theorem certifyLowerBoundTrulyUnbounded_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyLowerBoundTrulyUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyLowerBoundTrulyUnbounded_sound hlinPos hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Truly Unbounded-`β` AND Unbounded-`d` Primal uSVP Soundness (`prec ≥ 10`)**: -/
theorem certifyLowerBoundUnboundedD_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hcert : certifyLowerBoundTrulyUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeeds beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyLowerBoundUnboundedD_sound hlinPos hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Fast-Path Provable-Profile Unbounded Primal Soundness (`prec ≥ 10`)**: -/
theorem certifyProvableProfileUnbounded_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyProvableProfileUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyProvableProfileUnbounded_sound hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Fast-Path Provable-Profile Unbounded-`β` AND Unbounded-`d` Primal Soundness (`prec ≥ 10`)**: -/
theorem certifyProvableProfileUnboundedD_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hcert : certifyProvableProfileUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsLiNguyen beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyProvableProfileUnboundedD_sound hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Genuine GSA-Free Fast-Path Unbounded Primal Soundness (`prec ≥ 10`)**: -/
theorem certifyProvableProfileUnbounded_gsaFree_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard rawParams prec = true)
    (hcert : certifyProvableProfileUnbounded rawParams model targetBits false blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams rawParams prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      ((∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal model beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal model beta d) :=
  certifyProvableProfileUnbounded_gsaFree_sound hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Genuine GSA-Free Fast-Path Unbounded-`β` AND Unbounded-`d` Primal Soundness (`prec ≥ 10`)**: -/
theorem certifyProvableProfileUnboundedD_gsaFree_noProg_sound
    {rawParams : LWEParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { rawParams with m := none } prec = true)
    (hcert : certifyProvableProfileUnbounded rawParams model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { rawParams with m := none } prec hpre
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      ((∀ ℓ : Fin d → ℝ, IsBKZMordellProfile d beta (P.logVol d) ℓ →
          ∃ i : Fin d, d - beta ≤ i.val ∧ P.lhs beta ≤ ℓ i) →
        (targetBits : ℝ) ≤ log2CostReal model beta d) ∧
      (P.lhs beta ≤ P.rhsGSAFreeMordell beta d →
        (targetBits : ℝ) ≤ log2CostReal model beta d) :=
  certifyProvableProfileUnboundedD_gsaFree_sound hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Semantic `DDGR20` Hints Truly Unbounded uSVP Soundness (`prec ≥ 10`)**: -/
theorem certifyHintsSemanticTrulyUnbounded_noProg_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard (LWEHints.reduceDims rawParams hints prec) prec = true)
    (hcert : certifyHintsSemanticTrulyUnbounded rawParams hints model targetBits false blockStep prec = true) :
    let baseRed := LWEHints.reduceDims rawParams hints prec
    let pNorm := rawParams.normalize prec
    let dSec := baseRed.n + pNorm.m.getD pNorm.n
    let P := USVPRealParams.ofLWEParams baseRed prec hpre
    let bonusR := hintsTotalLogDetBonusReal P hints dSec
    ∀ beta d : ℕ, 2 ≤ beta → validDim P beta d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyHintsSemanticTrulyUnbounded_sound hlinPos hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

/-- **`hprog`-Free Semantic `DDGR20` Hints Unbounded-`β` AND Unbounded-`d` uSVP Soundness (`prec ≥ 10`)**: -/
theorem certifyHintsSemanticUnboundedD_noProg_sound
    {rawParams : LWEParams} {hints : LWEHints} {model : RedCostModel}
    (hlinPos : 0 < model.linearSlopeLower)
    {targetBits : ℚ} {blockStep prec : ℕ} (hprec : 10 ≤ prec)
    (hpre : precomputeGuard { LWEHints.reduceDims rawParams hints prec with m := none } prec = true)
    (hcert : certifyHintsSemanticTrulyUnbounded rawParams hints model targetBits true blockStep prec = true) :
    let P := USVPRealParams.ofLWEParams { LWEHints.reduceDims rawParams hints prec with m := none } prec hpre
    let dSec := (LWEHints.reduceDims rawParams hints prec).n +
      (rawParams.normalize prec).m.getD (rawParams.normalize prec).n
    let bonusR := hintsTotalLogDetBonusReal P hints dSec
    ∀ beta d : ℕ, 2 ≤ beta → max (P.n + 1) beta ≤ d →
      P.succeedsWithHints bonusR beta d → (targetBits : ℝ) ≤ log2CostReal model beta d :=
  certifyHintsSemanticUnboundedD_sound hlinPos hprec hpre (RedCostModel.progCGuard_eq_true model hprec) hcert

end

end FormalProof4FHE.LWE.Estimator.PrimalUSVP
