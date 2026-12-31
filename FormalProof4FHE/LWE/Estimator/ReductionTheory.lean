/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Reduction
public import FormalProof4FHE.LWE.Estimator.IntervalSoundness
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

/-!
# Formal Lattice Reduction Geometry and Cost-Model Soundness

This module formalizes over `ℝ`:
1. Chen (2013) root-Hermite factor `deltaReal` and `logDeltaReal`, proving that
   `logDeltaInterval` and `deltaInterval` soundly enclose them.
2. Exact GSA basis geometry:
   - **Volume conservation**: `∑_{i=0}^{d-1} gsaLogNormReal d n q β ξ τ i = gsaLogVolReal d n q ξ τ`
   - **Self-duality**: reflecting and negating the GSA log-norm profile produces the
     dual GSA log-norm profile with negated log-volume.
3. Exact real reduction cost models (`log2CostReal`) and soundness + monotonicity in `d`
   for `log2Cost`.
-/

namespace FormalProof4FHE.LWE.Estimator

open FormalProof4FHE.LWE.Estimator.Interval

noncomputable section

/-- Exact real natural logarithm of Chen's root-Hermite factor `δ(β)`. -/
def logDeltaReal (beta : ℕ) : ℝ :=
  if beta ≤ 40 then
    Real.log (deltaSmall beta : ℝ)
  else
    (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
      Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ)) / (2 * ((beta - 1 : ℕ) : ℝ))

/-- Exact real root-Hermite factor `δ(β)`. -/
def deltaReal (beta : ℕ) : ℝ :=
  if beta ≤ 40 then
    (deltaSmall beta : ℝ)
  else
    Real.exp (logDeltaReal beta)

/-- **GSA-Free Provable Non-Asymptotic Root-Hermite Factor (`Blichfeldt 1914` + `Robbins–Stirling`)**:
For `β ≥ 2`,
`log δ_BS(β) = (ln((β + 2) / (π e)) + ln(π (β + 2)³ / (4 e²)) / β + 1 / (3 β (β + 2))) / (2(β - 1))`,
strictly upper-bounding Blichfeldt's exact Hermite constant bound
`γ_β ≤ (2 / π) Γ(2 + β / 2)^{2 / β}` for ALL `β ≥ 2` (see `blichfeldt_hermite_le_exp_two_mul_logDeltaLiNguyen`). -/
def logDeltaLiNguyenReal (beta : ℕ) : ℝ :=
  if beta < 2 then 0
  else
    (Real.log (((beta : ℝ) + 2) / (Real.pi * Real.exp 1)) +
      Real.log (Real.pi * ((beta : ℝ) + 2) ^ 3 / (4 * (Real.exp 1) ^ 2)) / (beta : ℝ) +
      1 / (3 * (beta : ℝ) * ((beta : ℝ) + 2))) /
    (2 * ((beta - 1 : ℕ) : ℝ))

theorem deltaSmall_pos (beta : ℕ) : 0 < deltaSmall beta := by
  unfold deltaSmall
  split_ifs <;> norm_num

theorem deltaSmall_gt_one (beta : ℕ) : (1 : ℚ) < deltaSmall beta := by
  unfold deltaSmall
  split_ifs <;> norm_num

theorem logDeltaReal_pos_of_gt40 {beta : ℕ} (hb : 40 < beta) : 0 < logDeltaReal beta := by
  unfold logDeltaReal
  rw [ite_eq_right (not_le.mpr hb)]
  have hpi : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d6
  have hpi' : Real.pi < 3.2 := lt_trans Real.pi_lt_d6 (by norm_num)
  have he : Real.exp 1 < 2.8 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbR : (41 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hb
  have h2pie : 2 * Real.pi * Real.exp 1 < 18 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
  have h1 : 1 < (beta : ℝ) / (2 * Real.pi * Real.exp 1) := by
    rw [one_lt_div (by positivity)]; linarith
  have h2 : 1 < Real.pi * (beta : ℝ) := by nlinarith
  have hl1 : 0 < Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) := Real.log_pos h1
  have hl2 : 0 < Real.log (Real.pi * (beta : ℝ)) := Real.log_pos h2
  have hden : (0 : ℝ) < 2 * ((beta - 1 : ℕ) : ℝ) := by
    have : (1 : ℕ) ≤ beta - 1 := by omega
    positivity
  positivity

theorem logDeltaReal_pos (beta : ℕ) : 0 < logDeltaReal beta := by
  by_cases h : beta ≤ 40
  · unfold logDeltaReal
    rw [ite_eq_left h]
    exact Real.log_pos (by exact_mod_cast deltaSmall_gt_one beta)
  · exact logDeltaReal_pos_of_gt40 (Nat.lt_of_not_ge h)

/-- Helper: `q - 1 / 2^prec < floorDyadic prec q`. -/
private theorem sub_two_pow_lt_floorDyadic (prec : ℕ) (q : ℚ) :
    q - 1 / ((2 ^ prec : ℕ) : ℚ) < floorDyadic prec q := by
  unfold floorDyadic
  dsimp only
  have hs : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := by positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hdiv := Int.mul_fdiv_add_fmod (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ)
  have hmod := Int.fmod_lt_of_pos (q.num * ((2 ^ prec : ℕ) : ℤ)) (Int.natCast_pos.mpr q.pos)
  have hlt : q.num * ((2 ^ prec : ℕ) : ℤ) - (q.den : ℤ) <
      Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) * (q.den : ℤ) := by
    linarith [mul_comm (q.den : ℤ) (Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ))]
  have hltQ : (q.num : ℚ) * ((2 ^ prec : ℕ) : ℚ) - (q.den : ℚ) <
      (Int.fdiv (q.num * ((2 ^ prec : ℕ) : ℤ)) (q.den : ℤ) : ℚ) * (q.den : ℚ) := by
    exact_mod_cast hlt
  conv_lhs => rw [← Rat.num_div_den q]
  have hdiv' := (div_lt_div_iff_of_pos_right hs).mpr hltQ
  have hdiv'' := (div_lt_div_iff_of_pos_right hd).mpr hdiv'
  field_simp [hs.ne', hd.ne'] at hdiv'' ⊢
  linarith

/-- Helper: `ceilDyadic prec q < q + 1 / 2^prec`. -/
private theorem ceilDyadic_lt_add_two_pow (prec : ℕ) (q : ℚ) :
    ceilDyadic prec q < q + 1 / ((2 ^ prec : ℕ) : ℚ) := by
  unfold ceilDyadic
  dsimp only
  have hs : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := by positivity
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  have hdiv := Int.mul_fdiv_add_fmod (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ)
  have hmod := Int.fmod_lt_of_pos (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (Int.natCast_pos.mpr q.pos)
  have hlt : -(q.num * ((2 ^ prec : ℕ) : ℤ)) - (q.den : ℤ) <
      Int.fdiv (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ) * (q.den : ℤ) := by
    linarith [mul_comm (q.den : ℤ) (Int.fdiv (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ))]
  have hltQ : -((q.num : ℚ) * ((2 ^ prec : ℕ) : ℚ)) - (q.den : ℚ) <
      (Int.fdiv (-(q.num * ((2 ^ prec : ℕ) : ℤ))) (q.den : ℤ) : ℚ) * (q.den : ℚ) := by
    exact_mod_cast hlt
  conv_rhs => rw [← Rat.num_div_den q]
  have hdiv' := (div_lt_div_iff_of_pos_right hs).mpr hltQ
  have hdiv'' := (div_lt_div_iff_of_pos_right hd).mpr hdiv'
  field_simp [hs.ne', hd.ne'] at hdiv'' ⊢
  linarith

theorem twoPiE_bounds : 0 < twoPiE.lo ∧ twoPiE.hi < 18 := by
  have hpow : (256 : ℚ) ≤ ((2 ^ defaultPrec : ℕ) : ℚ) := by
    have : 2 ^ 8 ≤ 2 ^ defaultPrec := Nat.pow_le_pow_right (by omega) (by decide)
    exact_mod_cast this
  have hinv : 1 / ((2 ^ defaultPrec : ℕ) : ℚ) ≤ 1 / 256 := by
    rw [one_div_le_one_div (by positivity) (by norm_num)]
    exact hpow
  set twoPi := mulRound (ofNat 2) pi
  have h2piValid : twoPi.lo ≤ twoPi.hi :=
    ((ofNat_contains 2).mulRound pi_contains defaultPrec).valid
  have h2piRawLo : (628 / 100 : ℚ) < (mul (ofNat 2) pi).lo := by
    norm_num [mul, ofNat, point, pi]
  have h2piRawHi : (mul (ofNat 2) pi).hi < (629 / 100 : ℚ) := by
    norm_num [mul, ofNat, point, pi]
  have h2piLo : (62 / 10 : ℚ) < twoPi.lo := by
    have hf := sub_two_pow_lt_floorDyadic defaultPrec (mul (ofNat 2) pi).lo
    dsimp only [twoPi, mulRound, roundOut]
    linarith
  have h2piHi : twoPi.hi < (63 / 10 : ℚ) := by
    have hc := ceilDyadic_lt_add_two_pow defaultPrec (mul (ofNat 2) pi).hi
    dsimp only [twoPi, mulRound, roundOut]
    linarith
  have heValid : eConst.lo ≤ eConst.hi := eConst_contains.valid
  have heLo : (27 / 10 : ℚ) < eConst.lo := by norm_num [eConst]
  have heHi : eConst.hi < (272 / 100 : ℚ) := by norm_num [eConst]
  have hmulLo : (16 : ℚ) < (mul twoPi eConst).lo := by
    rw [mul_of_nonneg (by linarith) (by linarith)]
    dsimp only
    nlinarith
  have hmulHi : (mul twoPi eConst).hi < (175 / 10 : ℚ) := by
    rw [mul_of_nonneg (by linarith) (by linarith)]
    dsimp only
    nlinarith
  constructor
  · have hf := sub_two_pow_lt_floorDyadic defaultPrec (mul twoPi eConst).lo
    change 0 < floorDyadic defaultPrec (mul twoPi eConst).lo
    linarith
  · have hc := ceilDyadic_lt_add_two_pow defaultPrec (mul twoPi eConst).hi
    change ceilDyadic defaultPrec (mul twoPi eConst).hi < 18
    linarith

theorem logDeltaInterval_contains (beta : ℕ) (prec : ℕ := defaultPrec) (hprec : 8 ≤ prec := by omega) :
    (logDeltaInterval beta prec).Contains (logDeltaReal beta) := by
  unfold logDeltaInterval logDeltaReal
  split_ifs with h
  · exact logRat_contains (deltaSmall beta) (deltaSmall_pos beta) prec
  · push Not at h
    have hbPos : 0 < beta := by omega
    have hpow256 : (256 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by
      have : 2 ^ 8 ≤ 2 ^ prec := Nat.pow_le_pow_right (by omega) hprec
      exact_mod_cast this
    have hinv256 : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 / 256 := by
      rw [one_div_le_one_div (by positivity) (by norm_num)]
      exact hpow256
    have htwoPiEPos : 0 < twoPiE.lo := twoPiE_bounds.1
    have htwoPiEHi : twoPiE.hi < 18 := twoPiE_bounds.2
    have hdiv := (ofNat_contains beta).divPos twoPiE_contains htwoPiEPos prec
    have hdivPos : 0 < (divPos (ofNat beta) twoPiE prec).lo := by
      -- `invPos twoPiE prec` has `lo > 1/18 - 1/256 > 1/20`.
      have hinvRaw : (1 / 18 : ℚ) < 1 / twoPiE.hi := by
        rw [one_div_lt_one_div (by norm_num) (lt_of_lt_of_le htwoPiEPos twoPiE_contains.valid)]
        exact htwoPiEHi
      have hinvLo : (1 / 20 : ℚ) < (invPos twoPiE prec).lo := by
        unfold Interval.invPos
        rw [ite_eq_left htwoPiEPos]
        dsimp only [roundOut]
        set effPrec : ℕ := if 0 < frexpExp twoPiE.hi then prec + (frexpExp twoPiE.hi).toNat else prec
        have heff : prec ≤ effPrec := by dsimp only [effPrec]; split_ifs <;> omega
        have hpowEff : ((2 ^ prec : ℕ) : ℚ) ≤ ((2 ^ effPrec : ℕ) : ℚ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega) heff
        have hinvEff : 1 / ((2 ^ effPrec : ℕ) : ℚ) ≤ 1 / ((2 ^ prec : ℕ) : ℚ) :=
          one_div_le_one_div_of_le (by positivity) hpowEff
        have hf := sub_two_pow_lt_floorDyadic effPrec (1 / twoPiE.hi)
        linarith
      -- `mul (ofNat beta) (invPos twoPiE prec)` has `lo = beta * inv.lo > 41 / 20 > 2`.
      have hb41 : (41 : ℚ) ≤ (beta : ℚ) := by exact_mod_cast h
      have hinvHi : (invPos twoPiE prec).lo ≤ (invPos twoPiE prec).hi :=
        (twoPiE_contains.invPos htwoPiEPos prec).valid
      have hmulLo : (2 : ℚ) < (mul (ofNat beta) (invPos twoPiE prec)).lo := by
        rw [mul_of_nonneg (by dsimp [ofNat, point]; linarith) (by linarith)]
        dsimp only [ofNat, point]
        nlinarith
      unfold divPos mulRound
      dsimp only [roundOut]
      have hf := sub_two_pow_lt_floorDyadic prec (mul (ofNat beta) (invPos twoPiE prec)).lo
      linarith
    have hterm1 := hdiv.log hdivPos prec
    have hpiB := pi_contains.mulRound (ofNat_contains beta) prec
    have hpiBPos : 0 < (mulRound pi (ofNat beta) prec).lo := by
      have hpiLo : (3 : ℚ) < pi.lo := by norm_num [pi]
      have hpiHi : pi.lo ≤ pi.hi := pi_contains.valid
      have hb41 : (41 : ℚ) ≤ (beta : ℚ) := by exact_mod_cast h
      have hmulLo : (100 : ℚ) < (mul pi (ofNat beta)).lo := by
        rw [mul_of_nonneg (by linarith) (by dsimp [ofNat, point]; linarith)]
        dsimp only [ofNat, point]
        nlinarith
      unfold mulRound
      dsimp only [roundOut]
      have hf := sub_two_pow_lt_floorDyadic prec (mul pi (ofNat beta)).lo
      linarith
    have hlogPiB := hpiB.log hpiBPos prec
    have hbLoPos : 0 < (ofNat beta).lo := by
      simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hbPos)
    have hterm2 := hlogPiB.divPos (ofNat_contains beta) hbLoPos prec
    have hnum := hterm1.add hterm2
    have hdenPos : 0 < (ofNat (2 * (beta - 1))).lo := by
      simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < 2 * (beta - 1) by omega))
    have hres := hnum.divPos (ofNat_contains (2 * (beta - 1))) hdenPos prec
    simpa [Nat.cast_mul, Nat.cast_ofNat] using hres

theorem deltaInterval_contains (beta : ℕ) (prec : ℕ := defaultPrec) (hprec : 8 ≤ prec := by omega)
    (hlo : |((logDeltaInterval beta prec).lo : ℝ)| ≤ 1000000)
    (hhi : |((logDeltaInterval beta prec).hi : ℝ)| ≤ 1000000) :
    (deltaInterval beta prec).Contains (deltaReal beta) := by
  unfold deltaInterval deltaReal
  split_ifs with h
  · exact point_contains (deltaSmall beta)
  · exact (logDeltaInterval_contains beta prec hprec).exp hlo hhi prec

/-- For every `beta ≤ 40`, `deltaSmall 40 ≤ deltaSmall beta`, hence `logDeltaReal 40 ≤ logDeltaReal beta`!
This allows any `beta = 40` dual-sigma lower bound or primal-BDD non-existence witness to discharge
ALL `2 ≤ beta < 40` simultaneously in `O(1)`! -/
theorem logDeltaReal_40_le_of_le40 {beta : ℕ} (h : beta ≤ 40) :
    logDeltaReal 40 ≤ logDeltaReal beta := by
  unfold logDeltaReal
  rw [ite_eq_left (le_refl 40), ite_eq_left h]
  apply Real.log_le_log (by exact_mod_cast deltaSmall_pos 40)
  have hQ : deltaSmall 40 ≤ deltaSmall beta := by
    interval_cases beta <;> norm_num [deltaSmall]
  exact_mod_cast hQ

theorem logDeltaReal_le_2_of_le40 {beta : ℕ} (h : beta ≤ 40) :
    logDeltaReal beta ≤ logDeltaReal 2 := by
  unfold logDeltaReal
  rw [ite_eq_left h, ite_eq_left (by omega : 2 ≤ 40)]
  apply Real.log_le_log (by exact_mod_cast deltaSmall_pos beta)
  have hQ : deltaSmall beta ≤ deltaSmall 2 := by
    interval_cases beta <;> norm_num [deltaSmall]
  exact_mod_cast hQ

/-- Soundness of the `O(1)` hull `⟨(logDeltaInterval 40 prec).lo, max ... (logDeltaInterval 2 prec).hi⟩`
across EVERY `beta ≤ 40` (`0 ≤ beta ≤ 40`). -/
theorem logDeltaSmallHull_contains {beta prec : ℕ} (h : beta ≤ 40) (hprec : 8 ≤ prec := by omega) :
    (⟨(logDeltaInterval 40 prec).lo,
      max (logDeltaInterval 40 prec).lo (logDeltaInterval 2 prec).hi⟩ : Interval).Contains
      (logDeltaReal beta) := by
  have h40 := logDeltaInterval_contains 40 prec hprec
  have h2 := logDeltaInterval_contains 2 prec hprec
  refine ⟨le_trans h40.1 (logDeltaReal_40_le_of_le40 h), ?_⟩
  simp only [Rat.cast_max]
  exact le_trans (le_trans (logDeltaReal_le_2_of_le40 h) h2.2) (le_max_right _ _)

/-! ### Non-Asymptotic Blichfeldt–Stirling Hermite Constant Bound & Soundness -/

private lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ 2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2)) := by
  let g : ℝ → ℝ := fun t => 2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) - Real.log ((1 + t) / (1 - t))
  have hg0 : g 0 = 0 := by simp [g]
  suffices hge : g 0 ≤ g u by rw [hg0] at hge; dsimp only [g] at hge; linarith
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
    intro t ht
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
    have ht0 : 0 ≤ t := ht.1
    have h1pt : (0 : ℝ) < 1 + t := by linarith
    have h1mt : (0 : ℝ) < 1 - t := by linarith
    have h1mt2 : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul (2 : ℝ)
    have hd2a : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (6 * t ^ 2) t := by
      have := (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
      convert this using 1; ring
    have hd2b : HasDerivAt (fun x : ℝ => 3 * (1 - x ^ 2)) (-6 * t) t := by
      have hsq : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
        have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
        convert this using 1; ring
      have := hsq.const_mul (3 : ℝ)
      convert this using 1; ring
    have hd2 := hd2a.div hd2b (by positivity)
    have hd3a : HasDerivAt (fun x : ℝ => 1 + x) 1 t := by
      have := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)
      convert this using 1; ring
    have hd3b : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
      have := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)
      convert this using 1; ring
    have hd3 := (hd3a.div hd3b h1mt.ne').log (div_pos h1pt h1mt).ne'
    have hcomb := (hd1.add hd2).sub hd3
    convert hcomb using 1
    simp only [Pi.div_apply]
    field_simp [h1pt.ne', h1mt.ne', h1mt2.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 0 u) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        positivity)
  exact hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0

private noncomputable def gammaStirling (x : ℝ) : ℝ :=
  Real.Gamma (x + 1) / (Real.sqrt (2 * x) * (x / Real.exp 1) ^ x)

private lemma gammaStirling_pos {x : ℝ} (hx : 0 < x) : 0 < gammaStirling x := by
  unfold gammaStirling
  have hG : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h1 : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (by linarith)
  have h2 : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (div_pos hx (Real.exp_pos 1)) x
  exact div_pos hG (mul_pos h1 h2)

private lemma log_gammaStirling_sub_succ_le {x : ℝ} (hx : 0 < x) :
    Real.log (gammaStirling x) - Real.log (gammaStirling (x + 1)) ≤
      1 / (12 * x) - 1 / (12 * (x + 1)) := by
  have hx1 : 0 < x + 1 := by linarith
  have hG : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos hx1
  have hG1 : Real.Gamma (x + 1 + 1) = (x + 1) * Real.Gamma (x + 1) := Real.Gamma_add_one hx1.ne'
  have hlog : ∀ y : ℝ, 0 < y →
      Real.log (gammaStirling y) =
        Real.log (Real.Gamma (y + 1)) - (1 / 2 : ℝ) * Real.log (2 * y) -
          y * (Real.log y - 1) := by
    intro y hy
    unfold gammaStirling
    have hyG : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hsq : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.mpr (by linarith)
    have hrp : 0 < (y / Real.exp 1) ^ y := Real.rpow_pos_of_pos (div_pos hy (Real.exp_pos 1)) y
    rw [Real.log_div hyG.ne' (mul_pos hsq hrp).ne', Real.log_mul hsq.ne' hrp.ne',
        Real.log_sqrt (by linarith), Real.log_rpow (div_pos hy (Real.exp_pos 1)),
        Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  have hdiff :
      Real.log (gammaStirling x) - Real.log (gammaStirling (x + 1)) =
        (x + 1 / 2) * Real.log ((x + 1) / x) - 1 := by
    rw [hlog x hx, hlog (x + 1) hx1, hG1, Real.log_mul hx1.ne' hG.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx.ne',
        Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hx1.ne',
        Real.log_div hx1.ne' hx.ne']
    ring
  rw [hdiff]
  set u : ℝ := 1 / (2 * x + 1)
  have h2xp1 : 0 < 2 * x + 1 := by linarith
  have hu0 : 0 < u := one_div_pos.mpr h2xp1
  have hu1 : u < 1 := (div_lt_one h2xp1).mpr (by linarith)
  have hratio : (x + 1) / x = (1 + u) / (1 - u) := by
    dsimp only [u]; field_simp [hx.ne', h2xp1.ne']; ring
  have hbound := log_one_add_div_one_sub_le hu0.le hu1
  rw [← hratio] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (by linarith : (0 : ℝ) ≤ x + 1 / 2)
  have hrhsEq : (x + 1 / 2) * (2 * u + 2 * u ^ 3 / (3 * (1 - u ^ 2))) - 1 =
      1 / (12 * x) - 1 / (12 * (x + 1)) := by
    have h1mu2 : 1 - u ^ 2 = 4 * x * (x + 1) / (2 * x + 1) ^ 2 := by
      dsimp only [u]; field_simp [h2xp1.ne']; ring
    rw [h1mu2]
    dsimp only [u]
    field_simp [hx.ne', hx1.ne', h2xp1.ne']
    ring
  linarith

private lemma log_gammaStirling_sub_inv_le_add_nat {x : ℝ} (hx : 0 < x) :
    ∀ m : ℕ, Real.log (gammaStirling x) - 1 / (12 * x) ≤
      Real.log (gammaStirling (x + (m : ℝ))) := by
  intro m
  induction m with
  | zero =>
    have : 0 ≤ 1 / (12 * x) := by positivity
    simp; linarith
  | succ k ih =>
    have hxk : 0 < x + (k : ℝ) := by positivity
    have hstep := log_gammaStirling_sub_succ_le hxk
    have hcast : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
    rw [hcast]
    have h1 : 0 ≤ 1 / (12 * (x + (k : ℝ) + 1)) := by positivity
    have hmono : ∀ n : ℕ,
        Real.log (gammaStirling x) - 1 / (12 * x) ≤
          Real.log (gammaStirling (x + (n : ℝ))) - 1 / (12 * (x + (n : ℝ))) := by
      intro n
      induction n with
      | zero => simp
      | succ j ihj =>
        have hxj : 0 < x + (j : ℝ) := by positivity
        have hs := log_gammaStirling_sub_succ_le hxj
        have hc : x + ((j + 1 : ℕ) : ℝ) = (x + (j : ℝ)) + 1 := by push_cast; ring
        rw [hc]
        linarith
    have hm := hmono (k + 1)
    rw [hcast] at hm
    linarith

private lemma gammaStirling_nat_eq (n : ℕ) :
    gammaStirling (n : ℝ) = Stirling.stirlingSeq n := by
  unfold gammaStirling Stirling.stirlingSeq
  rw [Real.Gamma_nat_eq_factorial, Real.rpow_natCast]

private lemma gammaStirling_nat_add_half_eq (m : ℕ) (hm : 1 ≤ m) :
    gammaStirling ((m : ℝ) + 1 / 2) =
      (Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m) * Real.sqrt Real.pi *
        Real.exp (1 / 2) / (1 + (1 / 2 : ℝ) / (m : ℝ)) ^ m := by
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm1Pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmHalfPos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hm1Pos
  have h2s : 2 * ((m : ℝ) + 1) = ((2 * m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hG1 : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial m
  have hG2 : Real.Gamma (2 * ((m : ℝ) + 1)) = ((2 * m + 1).factorial : ℝ) := by
    rw [h2s, Real.Gamma_nat_eq_factorial]
  have hfacmPos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hGhalf : Real.Gamma ((m : ℝ) + 1 / 2 + 1) =
      ((m : ℝ) + 1 / 2) * (((2 * m).factorial : ℝ) / ((m.factorial : ℝ) * (4 : ℝ) ^ m)) *
        Real.sqrt Real.pi := by
    have hadd : (m : ℝ) + 1 / 2 + 1 = (m : ℝ) + 1 + 1 / 2 := by ring
    rw [hadd]
    have heq : Real.Gamma ((m : ℝ) + 1 + 1 / 2) =
        Real.Gamma (2 * ((m : ℝ) + 1)) * (2 : ℝ) ^ (1 - 2 * ((m : ℝ) + 1)) * Real.sqrt Real.pi /
          Real.Gamma ((m : ℝ) + 1) := by
      rw [eq_div_iff (by rw [hG1]; exact hfacmPos.ne'), mul_comm _ (Real.Gamma ((m : ℝ) + 1))]
      exact hdup
    rw [heq, hG1, hG2, Nat.factorial_succ]
    have hpow : (2 : ℝ) ^ (1 - 2 * ((m : ℝ) + 1)) = 1 / (2 * (4 : ℝ) ^ m) := by
      have hexp : 1 - 2 * ((m : ℝ) + 1) = -(((2 * m + 1 : ℕ) : ℝ)) := by push_cast; ring
      rw [hexp, Real.rpow_neg (by norm_num), Real.rpow_natCast, pow_succ, pow_mul]
      norm_num
      ring
    rw [hpow]
    push_cast
    field_simp [hfacmPos.ne']
  unfold gammaStirling Stirling.stirlingSeq
  rw [hGhalf]
  have hstPos : 0 < Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by positivity
  have hst2Pos : 0 < Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) * (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) := by
    positivity
  have hsqrtRatio : Real.sqrt (2 * ((2 * m : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (2 * (m : ℝ)) := by
    have : (2 : ℝ) * ((2 * m : ℕ) : ℝ) = 2 * (2 * (m : ℝ)) := by push_cast; ring
    rw [this, Real.sqrt_mul (by norm_num)]
  have hrpowSplit :
      (((m : ℝ) + 1 / 2) / Real.exp 1) ^ ((m : ℝ) + 1 / 2) =
        (((m : ℝ) + 1 / 2) / Real.exp 1) ^ m *
          Real.sqrt (((m : ℝ) + 1 / 2) / Real.exp 1) := by
    rw [Real.rpow_add (div_pos hmHalfPos (Real.exp_pos 1)), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  rw [hrpowSplit]
  have hsqrtProd :
      Real.sqrt (2 * ((m : ℝ) + 1 / 2)) * Real.sqrt (((m : ℝ) + 1 / 2) / Real.exp 1) =
        Real.sqrt 2 * ((m : ℝ) + 1 / 2) / Real.exp (1 / 2) := by
    rw [← Real.sqrt_mul (by linarith)]
    have h1 : 2 * ((m : ℝ) + 1 / 2) * (((m : ℝ) + 1 / 2) / Real.exp 1) =
        2 * (((m : ℝ) + 1 / 2) / Real.exp (1 / 2)) ^ 2 := by
      rw [div_pow, ← Real.exp_nat_mul]
      norm_num
      ring
    rw [h1, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity)]
    ring
  have hpow2m : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ (2 * m) =
      (4 : ℝ) ^ m * (((m : ℝ) / Real.exp 1) ^ m) ^ 2 := by
    rw [pow_mul]
    have : (((2 * m : ℕ) : ℝ) / Real.exp 1) ^ 2 = 4 * ((m : ℝ) / Real.exp 1) ^ 2 := by
      push_cast; ring
    rw [this, mul_pow, ← pow_mul, mul_comm 2 m, pow_mul]
  have hbase : ((m : ℝ) + 1 / 2) / Real.exp 1 =
      ((m : ℝ) / Real.exp 1) * (1 + (1 / 2 : ℝ) / (m : ℝ)) := by
    field_simp [hmPos.ne', (Real.exp_pos 1).ne']
  have hrpowBase :
      (((m : ℝ) + 1 / 2) / Real.exp 1) ^ m =
        ((m : ℝ) / Real.exp 1) ^ m * (1 + (1 / 2 : ℝ) / (m : ℝ)) ^ m := by
    rw [hbase, mul_pow]
  rw [hrpowBase]
  have hmulAssoc :
      Real.sqrt (2 * ((m : ℝ) + 1 / 2)) *
        (((m : ℝ) / Real.exp 1) ^ m * (1 + 1 / 2 / (m : ℝ)) ^ m *
          Real.sqrt (((m : ℝ) + 1 / 2) / Real.exp 1)) =
      (Real.sqrt (2 * ((m : ℝ) + 1 / 2)) * Real.sqrt (((m : ℝ) + 1 / 2) / Real.exp 1)) *
        (((m : ℝ) / Real.exp 1) ^ m * (1 + 1 / 2 / (m : ℝ)) ^ m) := by ring
  rw [hmulAssoc, hsqrtProd, hsqrtRatio, hpow2m]
  have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
  have hsq2ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsq2mne : Real.sqrt (2 * (m : ℝ)) ≠ 0 := by positivity
  have hmeNe : ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  have h1pNe : (1 + (1 / 2 : ℝ) / (m : ℝ)) ^ m ≠ 0 := by positivity
  have hexpHalfNe : Real.exp (1 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have h2mFacNe : ((2 * m).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos (2 * m)).ne'
  field_simp [hfacmPos.ne', h4ne, hsq2ne, hsq2mne, hmeNe, h1pNe, hexpHalfNe, hmHalfPos.ne', h2mFacNe]

private lemma gammaStirling_le_sqrt_pi_mul_exp {beta : ℕ} (hb : 2 ≤ beta) :
    let x : ℝ := 1 + (beta : ℝ) / 2
    Real.Gamma (x + 1) ≤ Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x * Real.exp (1 / (12 * x)) := by
  intro x
  have hxPos : 0 < x := by dsimp only [x]; positivity
  have hlogLe : Real.log (gammaStirling x) - 1 / (12 * x) ≤ Real.log (Real.sqrt Real.pi) := by
    have htend : Filter.Tendsto (fun m : ℕ => Real.log (gammaStirling (x + (m : ℝ))))
        Filter.atTop (nhds (Real.log (Real.sqrt Real.pi))) := by
      have hsqPiPos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      refine (Real.continuousAt_log hsqPiPos.ne').tendsto.comp ?_
      have htendAdd : ∀ c : ℕ, Filter.Tendsto (fun m : ℕ => c + m) Filter.atTop Filter.atTop := by
        intro c
        exact Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by omega⟩
      have htendMul2 : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by omega⟩
      rcases Nat.even_or_odd beta with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hxEq : x = ((k + 1 : ℕ) : ℝ) := by dsimp only [x]; push_cast; ring
        have hcomp : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (k + 1 + m))
            Filter.atTop (nhds (Real.sqrt Real.pi)) :=
          Stirling.tendsto_stirlingSeq_sqrt_pi.comp (htendAdd (k + 1))
        refine hcomp.congr' (Filter.Eventually.of_forall fun m => ?_)
        dsimp only
        have hadd : x + (m : ℝ) = ((k + 1 + m : ℕ) : ℝ) := by rw [hxEq]; push_cast; ring
        rw [hadd, gammaStirling_nat_eq (k + 1 + m)]
      · have hxEq : x = ((k + 1 : ℕ) : ℝ) + 1 / 2 := by dsimp only [x]; push_cast; ring
        have hst1 : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (k + 1 + m))
            Filter.atTop (nhds (Real.sqrt Real.pi)) :=
          Stirling.tendsto_stirlingSeq_sqrt_pi.comp (htendAdd (k + 1))
        have hst2 : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * (k + 1 + m)))
            Filter.atTop (nhds (Real.sqrt Real.pi)) :=
          Stirling.tendsto_stirlingSeq_sqrt_pi.comp (htendMul2.comp (htendAdd (k + 1)))
        have hexpBase : Filter.Tendsto
            (fun n : ℕ => (1 + (1 / 2 : ℝ) / (n : ℝ)) ^ n)
            Filter.atTop (nhds (Real.exp (1 / 2))) := by
          have hlogLim : Filter.Tendsto
              (fun n : ℕ => (n : ℝ) * Real.log (1 + (1 / 2 : ℝ) / (n : ℝ)))
              Filter.atTop (nhds (1 / 2 : ℝ)) := by
            have hloLim : Filter.Tendsto (fun n : ℕ => 1 / (2 + 1 / (n : ℝ)))
                Filter.atTop (nhds (1 / 2 : ℝ)) := by
              have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
                (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr (fun n => by simp [one_div])
              have hden : Filter.Tendsto (fun n : ℕ => (2 : ℝ) + 1 / (n : ℝ)) Filter.atTop (nhds (2 + 0)) :=
                tendsto_const_nhds.add hinv
              have hdiv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((2 : ℝ) + 1 / (n : ℝ)))
                  Filter.atTop (nhds ((1 : ℝ) / (2 + 0))) :=
                tendsto_const_nhds.div hden (by norm_num)
              simpa using hdiv
            refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hloLim tendsto_const_nhds ?_ ?_
            · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
              have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
              have htPos : 0 < 1 + (1 / 2 : ℝ) / (n : ℝ) := by positivity
              have h1 := Real.one_sub_inv_le_log_of_pos htPos
              have hmul := mul_le_mul_of_nonneg_left h1 hnPos.le
              have hlhsEq : (n : ℝ) * (1 - (1 + (1 / 2 : ℝ) / (n : ℝ))⁻¹) = 1 / (2 + 1 / (n : ℝ)) := by
                field_simp [hnPos.ne', htPos.ne']
                ring
              linarith
            · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
              have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
              have htPos : 0 < 1 + (1 / 2 : ℝ) / (n : ℝ) := by positivity
              have h1 := Real.log_le_sub_one_of_pos htPos
              have hmul := mul_le_mul_of_nonneg_left h1 hnPos.le
              have hrhsEq : (n : ℝ) * (1 + (1 / 2 : ℝ) / (n : ℝ) - 1) = 1 / 2 := by
                field_simp [hnPos.ne']; ring
              linarith
          have hexpLog := (Real.continuous_exp.continuousAt.tendsto).comp hlogLim
          refine hexpLog.congr' ?_
          filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
          have htPos : 0 < 1 + (1 / 2 : ℝ) / (n : ℝ) := by positivity
          dsimp only [Function.comp_apply]
          rw [Real.exp_nat_mul, Real.exp_log htPos]
        have hexp : Filter.Tendsto
            (fun m : ℕ => (1 + (1 / 2 : ℝ) / ((k + 1 + m : ℕ) : ℝ)) ^ (k + 1 + m))
            Filter.atTop (nhds (Real.exp (1 / 2))) :=
          hexpBase.comp (htendAdd (k + 1))
        have hcomb : Filter.Tendsto
            (fun m : ℕ =>
              (Stirling.stirlingSeq (2 * (k + 1 + m)) / Stirling.stirlingSeq (k + 1 + m)) *
                Real.sqrt Real.pi * Real.exp (1 / 2) /
                (1 + (1 / 2 : ℝ) / ((k + 1 + m : ℕ) : ℝ)) ^ (k + 1 + m))
            Filter.atTop
            (nhds (((Real.sqrt Real.pi / Real.sqrt Real.pi) * Real.sqrt Real.pi *
              Real.exp (1 / 2)) / Real.exp (1 / 2))) :=
          (((hst2.div hst1 hsqPiPos.ne').mul_const _).mul_const _).div hexp (Real.exp_pos _).ne'
        have hlim : (((Real.sqrt Real.pi / Real.sqrt Real.pi) * Real.sqrt Real.pi *
            Real.exp (1 / 2)) / Real.exp (1 / 2)) = Real.sqrt Real.pi := by
          field_simp [hsqPiPos.ne', (Real.exp_pos _).ne']
        rw [hlim] at hcomb
        refine hcomb.congr' (Filter.Eventually.of_forall fun m => ?_)
        dsimp only
        have hadd : x + (m : ℝ) = ((k + 1 + m : ℕ) : ℝ) + 1 / 2 := by rw [hxEq]; push_cast; ring
        rw [hadd, gammaStirling_nat_add_half_eq (k + 1 + m) (by omega)]
    exact ge_of_tendsto htend (Filter.Eventually.of_forall (log_gammaStirling_sub_inv_le_add_nat hxPos))
  have hGS := (Real.log_le_iff_le_exp (gammaStirling_pos hxPos)).mp
    (show Real.log (gammaStirling x) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * x) by linarith)
  rw [Real.exp_add, Real.exp_log (Real.sqrt_pos.mpr Real.pi_pos)] at hGS
  unfold gammaStirling at hGS
  have hdenPos : 0 < Real.sqrt (2 * x) * (x / Real.exp 1) ^ x := by
    exact mul_pos (Real.sqrt_pos.mpr (by linarith))
      (Real.rpow_pos_of_pos (div_pos hxPos (Real.exp_pos 1)) x)
  have hmul := (div_le_iff₀ hdenPos).mp hGS
  have hsq : Real.sqrt (2 * Real.pi * x) = Real.sqrt Real.pi * Real.sqrt (2 * x) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    congr 1; ring
  rw [hsq]
  linarith

/-- **Mathematical Justification of `logDeltaLiNguyenReal` (Non-Asymptotic Blichfeldt–Stirling Theorem)**:
For EVERY blocksize `β ≥ 2`, Blichfeldt's exact Hermite constant upper bound
`(2 / π) · Γ(2 + β / 2)^{2 / β}` is bounded above by `exp(2 (β - 1) · logDeltaLiNguyenReal β)`!
In particular, unlike the asymptotic `1 + 1.744 β / (2πe)` formula (which fails on `E_8`, `Λ_{24}`,
and `P_{48p}`), `logDeltaLiNguyenReal β` holds unconditionally for ALL lattices of EVERY rank `β ≥ 2`. -/
theorem blichfeldt_hermite_le_exp_two_mul_logDeltaLiNguyen {beta : ℕ} (hb : 2 ≤ beta) :
    (2 / Real.pi) * (Real.Gamma (2 + (beta : ℝ) / 2)) ^ (2 / (beta : ℝ)) ≤
      Real.exp (2 * ((beta - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta) := by
  have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have hbm1Pos : (0 : ℝ) < ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < beta - 1 by omega)
  set x : ℝ := 1 + (beta : ℝ) / 2
  have hxPos : 0 < x := by dsimp only [x]; positivity
  have hx1 : 2 + (beta : ℝ) / 2 = x + 1 := by dsimp only [x]; ring
  have hst := gammaStirling_le_sqrt_pi_mul_exp hb
  have hGpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  rw [hx1]
  have hlhsPos : 0 < (2 / Real.pi) * (Real.Gamma (x + 1)) ^ (2 / (beta : ℝ)) :=
    mul_pos (div_pos (by norm_num) Real.pi_pos) (Real.rpow_pos_of_pos hGpos _)
  rw [← Real.log_le_iff_le_exp hlhsPos]
  have hlogLhsLe :
      Real.log ((2 / Real.pi) * (Real.Gamma (x + 1)) ^ (2 / (beta : ℝ))) ≤
        Real.log (2 / Real.pi) +
          (2 / (beta : ℝ)) * Real.log (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x *
            Real.exp (1 / (12 * x))) := by
    rw [Real.log_mul (div_pos (by norm_num) Real.pi_pos).ne' (Real.rpow_pos_of_pos hGpos _).ne',
        Real.log_rpow hGpos]
    gcongr
  have hlogRhsEq :
      Real.log (2 / Real.pi) +
        (2 / (beta : ℝ)) * Real.log (Real.sqrt (2 * Real.pi * x) * (x / Real.exp 1) ^ x *
          Real.exp (1 / (12 * x))) =
      2 * ((beta - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta := by
    unfold logDeltaLiNguyenReal
    rw [ite_eq_right (by omega : ¬ beta < 2)]
    have h2bm1Ne : 2 * ((beta - 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel₀ _ h2bm1Ne]
    have hsqPos : 0 < Real.sqrt (2 * Real.pi * x) := Real.sqrt_pos.mpr (by positivity)
    have hrpPos : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (div_pos hxPos (Real.exp_pos 1)) x
    have hexpPos : 0 < Real.exp (1 / (12 * x)) := Real.exp_pos _
    rw [Real.log_mul (mul_pos hsqPos hrpPos).ne' hexpPos.ne',
        Real.log_mul hsqPos.ne' hrpPos.ne',
        Real.log_sqrt (by positivity),
        Real.log_rpow (div_pos hxPos (Real.exp_pos 1)),
        Real.log_exp]
    have hbp2 : (0 : ℝ) < (beta : ℝ) + 2 := by positivity
    have hxEq : x = ((beta : ℝ) + 2) / 2 := by dsimp only [x]; ring
    have h2pix : 2 * Real.pi * x = Real.pi * ((beta : ℝ) + 2) := by rw [hxEq]; ring
    have hxDivE : x / Real.exp 1 = ((beta : ℝ) + 2) / (2 * Real.exp 1) := by rw [hxEq]; ring
    rw [h2pix, hxDivE]
    have hlog1 :
        Real.log (((beta : ℝ) + 2) / (Real.pi * Real.exp 1)) =
          Real.log ((beta : ℝ) + 2) - Real.log Real.pi - 1 := by
      rw [Real.log_div hbp2.ne' (mul_pos Real.pi_pos (Real.exp_pos 1)).ne',
          Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne', Real.log_exp]
      ring
    have hlog2 :
        Real.log (Real.pi * ((beta : ℝ) + 2) ^ 3 / (4 * (Real.exp 1) ^ 2)) =
          Real.log Real.pi + 3 * Real.log ((beta : ℝ) + 2) - 2 * Real.log 2 - 2 := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [Real.log_div (by positivity) (by positivity),
          Real.log_mul Real.pi_pos.ne' (by positivity),
          Real.log_mul (by norm_num) (by positivity),
          h4, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
      push_cast; ring
    have hlog3 :
        Real.log (2 / Real.pi) = Real.log 2 - Real.log Real.pi :=
      Real.log_div (by norm_num) Real.pi_pos.ne'
    have hlog4 :
        Real.log (Real.pi * ((beta : ℝ) + 2)) = Real.log Real.pi + Real.log ((beta : ℝ) + 2) :=
      Real.log_mul Real.pi_pos.ne' hbp2.ne'
    have hlog5 :
        Real.log (((beta : ℝ) + 2) / (2 * Real.exp 1)) =
          Real.log ((beta : ℝ) + 2) - Real.log 2 - 1 := by
      rw [Real.log_div hbp2.ne' (by positivity),
          Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
      ring
    rw [hlog1, hlog2, hlog3, hlog4, hlog5, hxEq]
    field_simp [hbPos.ne', hbp2.ne']
    ring
  linarith

private lemma ln_pi_bounds :
    (1144 / 1000 : ℝ) < Real.log Real.pi ∧ Real.log Real.pi < (1145 / 1000 : ℝ) := by
  have hpiLo : (314159 / 100000 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d6
  have hpiHi : Real.pi < (314160 / 100000 : ℝ) := lt_trans Real.pi_lt_d6 (by norm_num)
  have hloC := logRat_contains (314159 / 100000) (by norm_num) 16
  have hhiC := logRat_contains (314160 / 100000) (by norm_num) 16
  have hloQ : (1144 / 1000 : ℚ) < (logRat (314159 / 100000) 16).lo := by decide +kernel
  have hhiQ : (logRat (314160 / 100000) 16).hi < (1145 / 1000 : ℚ) := by decide +kernel
  constructor
  · have h1 : (1144 / 1000 : ℝ) < ((logRat (314159 / 100000) 16).lo : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr hloQ; push_cast at h; exact h
    have h2 : Real.log ((314159 / 100000 : ℚ) : ℝ) ≤ Real.log Real.pi :=
      Real.log_le_log (by norm_num) (by push_cast; exact hpiLo.le)
    linarith [hloC.1]
  · have h1 : ((logRat (314160 / 100000) 16).hi : ℝ) < (1145 / 1000 : ℝ) := by
      have h := Rat.cast_lt (K := ℝ).mpr hhiQ; push_cast at h; exact h
    have h2 : Real.log Real.pi ≤ Real.log ((314160 / 100000 : ℚ) : ℝ) :=
      Real.log_le_log Real.pi_pos (by push_cast; exact hpiHi.le)
    linarith [hhiC.2]

private lemma log_ge_two_mul_sub_div_add {y : ℝ} (hy : 1 ≤ y) :
    2 * (y - 1) / (y + 1) ≤ Real.log y := by
  let g : ℝ → ℝ := fun t => Real.log t - 2 * (t - 1) / (t + 1)
  have hg1 : g 1 = 0 := by simp [g]
  suffices hge : g 1 ≤ g y by rw [hg1] at hge; dsimp only [g] at hge; linarith
  have hderiv : ∀ t ∈ Set.Icc (1 : ℝ) y,
      HasDerivAt g ((t - 1) ^ 2 / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have htPos : 0 < t := lt_of_lt_of_le zero_lt_one ht.1
    have htp1 : 0 < t + 1 := by linarith
    have hd1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log htPos.ne'
    have hd2a : HasDerivAt (fun x : ℝ => 2 * (x - 1)) 2 t := by
      have hsub : HasDerivAt (fun x : ℝ => x - 1) 1 t := by
        have := (hasDerivAt_id' t).sub (hasDerivAt_const t (1 : ℝ))
        convert this using 1; ring
      have := hsub.const_mul (2 : ℝ)
      convert this using 1; ring
    have hd2b : HasDerivAt (fun x : ℝ => x + 1) 1 t := by
      have := (hasDerivAt_id' t).add (hasDerivAt_const t (1 : ℝ))
      convert this using 1; ring
    have hd2 := hd2a.div hd2b htp1.ne'
    convert hd1.sub hd2 using 1
    field_simp [htPos.ne', htp1.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc 1 y) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 1 y)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [(hderiv t (interior_subset ht)).deriv]
        have htPos : 0 < t := lt_of_lt_of_le zero_lt_one (interior_subset ht).1
        positivity)
  exact hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy

private lemma blichStirling_num_pos {beta : ℕ} (hb : 2 ≤ beta) :
    0 < Real.log (((beta : ℝ) + 2) / (Real.pi * Real.exp 1)) +
      Real.log (Real.pi * ((beta : ℝ) + 2) ^ 3 / (4 * (Real.exp 1) ^ 2)) / (beta : ℝ) +
      1 / (3 * (beta : ℝ) * ((beta : ℝ) + 2)) := by
  have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have hbp2 : (0 : ℝ) < (beta : ℝ) + 2 := by positivity
  have hlnPi := ln_pi_bounds
  have hln2Lo : (6931 / 10000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hln2Hi : Real.log 2 < (6932 / 10000 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hrew :
      Real.log (((beta : ℝ) + 2) / (Real.pi * Real.exp 1)) +
        Real.log (Real.pi * ((beta : ℝ) + 2) ^ 3 / (4 * (Real.exp 1) ^ 2)) / (beta : ℝ) =
      (1 + 3 / (beta : ℝ)) * Real.log ((beta : ℝ) + 2) - (Real.log Real.pi + 1) +
        (Real.log Real.pi - 2 * Real.log 2 - 2) / (beta : ℝ) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [Real.log_div hbp2.ne' (mul_pos Real.pi_pos (Real.exp_pos 1)).ne',
        Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne',
        Real.log_div (by positivity) (by positivity),
        Real.log_mul Real.pi_pos.ne' (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        h4, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    field_simp [hbPos.ne']
    ring
  have hlb : 2 * Real.log 2 + 2 * ((beta : ℝ) - 2) / ((beta : ℝ) + 6) ≤ Real.log ((beta : ℝ) + 2) := by
    have hb2R : (2 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hb
    have hy : (1 : ℝ) ≤ ((beta : ℝ) + 2) / 4 := by linarith
    have h1 := log_ge_two_mul_sub_div_add hy
    have hlogSplit : Real.log ((beta : ℝ) + 2) = 2 * Real.log 2 + Real.log (((beta : ℝ) + 2) / 4) := by
      have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [Real.log_div hbp2.ne' (by norm_num), h4, Real.log_pow]
      push_cast; ring
    have hfrac : 2 * (((beta : ℝ) + 2) / 4 - 1) / (((beta : ℝ) + 2) / 4 + 1) =
        2 * ((beta : ℝ) - 2) / ((beta : ℝ) + 6) := by
      have hden : (beta : ℝ) + 6 ≠ 0 := by linarith
      field_simp [hden]; ring
    linarith
  have hterm3 : 0 < 1 / (3 * (beta : ℝ) * ((beta : ℝ) + 2)) := by positivity
  rw [hrew]
  set t : ℝ := (beta : ℝ) - 2
  have hb2R : (2 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hb
  have ht : 0 ≤ t := by dsimp only [t]; linarith
  have hbEq : (beta : ℝ) = t + 2 := by dsimp only [t]; ring
  have hmain : 0 < (1 + 3 / (beta : ℝ)) * (1386 / 1000 + 2 * t / (t + 8)) - 2145 / 1000 -
      2243 / 1000 / (beta : ℝ) := by
    rw [hbEq]
    have heq : (1 + 3 / (t + 2)) * (1386 / 1000 + 2 * t / (t + 8)) - 2145 / 1000 -
        2243 / 1000 / (t + 2) =
      (1241 * t ^ 2 + 4325 * t + 3176) / (1000 * (t + 2) * (t + 8)) := by
      field_simp [(show t + 2 ≠ 0 by linarith), (show t + 8 ≠ 0 by linarith)]
      ring
    rw [heq]
    positivity
  have hcoefPos : 0 < 1 + 3 / (beta : ℝ) := by positivity
  have hlogGe : (1386 / 1000 : ℝ) + 2 * t / (t + 8) ≤ Real.log ((beta : ℝ) + 2) := by
    have h6 : (beta : ℝ) + 6 = t + 8 := by dsimp only [t]; ring
    rw [h6] at hlb
    linarith
  have hc0 : Real.log Real.pi + 1 ≤ 2145 / 1000 := by linarith [hlnPi.2]
  have hc1 : -(2243 / 1000 : ℝ) ≤ Real.log Real.pi - 2 * Real.log 2 - 2 := by linarith [hlnPi.1, hln2Hi]
  have hc1div : -(2243 / 1000 : ℝ) / (beta : ℝ) ≤ (Real.log Real.pi - 2 * Real.log 2 - 2) / (beta : ℝ) :=
    div_le_div_of_nonneg_right hc1 hbPos.le
  rw [neg_div] at hc1div
  have hmulGe := mul_le_mul_of_nonneg_left hlogGe hcoefPos.le
  linarith

theorem logDeltaLiNguyenReal_pos {beta : ℕ} (hb : 2 ≤ beta) :
    0 < logDeltaLiNguyenReal beta := by
  unfold logDeltaLiNguyenReal
  rw [ite_eq_right (by omega : ¬ beta < 2)]
  have hdenPos : (0 : ℝ) < 2 * ((beta - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < beta - 1 by omega)
    linarith
  exact div_pos (blichStirling_num_pos hb) hdenPos

theorem logDeltaLiNguyenReal_nonneg (beta : ℕ) : 0 ≤ logDeltaLiNguyenReal beta := by
  by_cases hb : beta < 2
  · unfold logDeltaLiNguyenReal; rw [ite_eq_left hb]
  · exact (logDeltaLiNguyenReal_pos (by omega)).le

/-- **Antitonicity of `logDeltaLiNguyenReal`**: for all `2 ≤ a ≤ b`,
`logDeltaLiNguyenReal b ≤ logDeltaLiNguyenReal a`. -/
theorem logDeltaLiNguyenReal_antitone {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    logDeltaLiNguyenReal b ≤ logDeltaLiNguyenReal a := by
  let N : ℝ → ℝ := fun x =>
    Real.log ((x + 2) / (Real.pi * Real.exp 1)) +
      Real.log (Real.pi * (x + 2) ^ 3 / (4 * (Real.exp 1) ^ 2)) / x +
      1 / (3 * x * (x + 2))
  let L : ℝ → ℝ := fun x => N x / (2 * (x - 1))
  have hLeq : ∀ n : ℕ, 2 ≤ n → logDeltaLiNguyenReal n = L (n : ℝ) := by
    intro n hn
    unfold logDeltaLiNguyenReal
    rw [ite_eq_right (by omega : ¬ n < 2)]
    dsimp only [L, N]
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hLeq a ha, hLeq b (le_trans ha hab)]
  have hlnPi := ln_pi_bounds
  have hln2Lo : (6931 / 10000 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hln2Hi : Real.log 2 < (6932 / 10000 : ℝ) := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hNrew : ∀ x : ℝ, 2 ≤ x →
      N x = (1 + 3 / x) * Real.log (x + 2) - (Real.log Real.pi + 1) +
        (Real.log Real.pi - 2 * Real.log 2 - 2) / x + 1 / (3 * x * (x + 2)) := by
    intro x hx
    dsimp only [N]
    have hxPos : 0 < x := by linarith
    have hxp2 : 0 < x + 2 := by linarith
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [Real.log_div hxp2.ne' (mul_pos Real.pi_pos (Real.exp_pos 1)).ne',
        Real.log_mul Real.pi_pos.ne' (Real.exp_pos 1).ne',
        Real.log_div (by positivity) (by positivity),
        Real.log_mul Real.pi_pos.ne' (by positivity),
        Real.log_mul (by norm_num) (by positivity),
        h4, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_exp]
    push_cast
    field_simp [hxPos.ne']
    ring
  set c0 : ℝ := Real.log Real.pi + 1
  set c1 : ℝ := Real.log Real.pi - 2 * Real.log 2 - 2
  let N' : ℝ → ℝ := fun x =>
    (1 + 3 / x) * Real.log (x + 2) - c0 + c1 / x + 1 / (3 * x * (x + 2))
  let L' : ℝ → ℝ := fun x => N' x / (2 * (x - 1))
  have hL_eq_L' : ∀ x : ℝ, 2 ≤ x → L x = L' x := by
    intro x hx; dsimp only [L, L', N']; rw [hNrew x hx]
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hbR : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (le_trans ha hab)
  rw [hL_eq_L' (a : ℝ) haR, hL_eq_L' (b : ℝ) hbR]
  have hderiv : ∀ x ∈ Set.Icc (2 : ℝ) (b : ℝ),
      HasDerivAt L'
        (((x - 1) * ((x + 3) / (x * (x + 2)) - (3 * Real.log (x + 2) + c1) / x ^ 2 -
            (2 * x + 2) / (3 * x ^ 2 * (x + 2) ^ 2)) - N' x) / (2 * (x - 1) ^ 2)) x := by
    intro x hx
    have hx2 : 2 ≤ x := hx.1
    have hxPos : 0 < x := by linarith
    have hxm1 : 0 < x - 1 := by linarith
    have hxp2 : 0 < x + 2 := by linarith
    have hd_inv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hxPos.ne'
    have hd_coef : HasDerivAt (fun t : ℝ => 1 + 3 / t) (-3 / x ^ 2) x := by
      have h1 : (fun t : ℝ => 1 + 3 / t) = (fun t : ℝ => 1 + 3 * t⁻¹) := by ext t; rw [div_eq_mul_inv]
      rw [h1]
      have := (hasDerivAt_const x (1 : ℝ)).add (hd_inv.const_mul (3 : ℝ))
      convert this using 1; field_simp [hxPos.ne']; ring
    have hd_log : HasDerivAt (fun t : ℝ => Real.log (t + 2)) (1 / (x + 2)) x := by
      have hadd : HasDerivAt (fun t : ℝ => t + 2) 1 x := by
        have := (hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ))
        convert this using 1; ring
      have := hadd.log hxp2.ne'
      convert this using 1
    have hd_t1 := hd_coef.mul hd_log
    have hd_t2 : HasDerivAt (fun t : ℝ => c1 / t) (-c1 / x ^ 2) x := by
      have h1 : (fun t : ℝ => c1 / t) = (fun t : ℝ => c1 * t⁻¹) := by ext t; rw [div_eq_mul_inv]
      rw [h1]
      have := hd_inv.const_mul c1
      convert this using 1; field_simp [hxPos.ne']
    have hd_t3 : HasDerivAt (fun t : ℝ => 1 / (3 * t * (t + 2))) (-(2 * x + 2) / (3 * x ^ 2 * (x + 2) ^ 2)) x := by
      have hden : HasDerivAt (fun t : ℝ => 3 * t * (t + 2)) (3 * (2 * x + 2)) x := by
        have h1 : HasDerivAt (fun t : ℝ => 3 * t) 3 x := by simpa using (hasDerivAt_id' x).const_mul (3 : ℝ)
        have h2 : HasDerivAt (fun t : ℝ => t + 2) 1 x := by
          have := (hasDerivAt_id' x).add (hasDerivAt_const x (2 : ℝ))
          convert this using 1; ring
        convert h1.mul h2 using 1; ring
      have := (hasDerivAt_const x (1 : ℝ)).div hden (by positivity)
      convert this using 1; field_simp [hxPos.ne', hxp2.ne']; ring
    have hd_N' : HasDerivAt N'
        ((x + 3) / (x * (x + 2)) - (3 * Real.log (x + 2) + c1) / x ^ 2 -
          (2 * x + 2) / (3 * x ^ 2 * (x + 2) ^ 2)) x := by
      have hcomb := ((hd_t1.sub (hasDerivAt_const x c0)).add hd_t2).add hd_t3
      convert hcomb using 1
      field_simp [hxPos.ne', hxp2.ne']
      ring
    have hd_den : HasDerivAt (fun t : ℝ => 2 * (t - 1)) 2 x := by
      have hsub : HasDerivAt (fun t : ℝ => t - 1) 1 x := by
        have := (hasDerivAt_id' x).sub (hasDerivAt_const x (1 : ℝ))
        convert this using 1; ring
      have := hsub.const_mul (2 : ℝ)
      convert this using 1; ring
    have hd_L' := hd_N'.div hd_den (by linarith)
    convert hd_L' using 1
    field_simp [hxm1.ne']
  have hderivNonpos : ∀ x ∈ interior (Set.Icc (2 : ℝ) (b : ℝ)), deriv L' x ≤ 0 := by
    intro x hx
    have hxIcc := interior_subset hx
    rw [(hderiv x hxIcc).deriv]
    have hx2 : 2 ≤ x := hxIcc.1
    have hxPos : 0 < x := by linarith
    have hxm1 : 0 < x - 1 := by linarith
    have hxp2 : 0 < x + 2 := by linarith
    refine div_nonpos_of_nonpos_of_nonneg ?_ (by positivity)
    set t : ℝ := x - 2
    have ht : 0 ≤ t := by dsimp only [t]; linarith
    have hxEq : x = t + 2 := by dsimp only [t]; ring
    have hlb : (1386 / 1000 : ℝ) + 2 * t / (t + 8) ≤ Real.log (x + 2) := by
      have hy : (1 : ℝ) ≤ (x + 2) / 4 := by linarith
      have h1 := log_ge_two_mul_sub_div_add hy
      have hlogSplit : Real.log (x + 2) = 2 * Real.log 2 + Real.log ((x + 2) / 4) := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        rw [Real.log_div hxp2.ne' (by norm_num), h4, Real.log_pow]
        push_cast; ring
      have hfrac : 2 * ((x + 2) / 4 - 1) / ((x + 2) / 4 + 1) = 2 * t / (t + 8) := by
        rw [hxEq]; field_simp [(show t + 8 ≠ 0 by linarith)]; ring
      linarith
    have hdrop : (x - 1) * ((x + 3) / (x * (x + 2)) - (3 * Real.log (x + 2) + c1) / x ^ 2 -
          (2 * x + 2) / (3 * x ^ 2 * (x + 2) ^ 2)) - N' x ≤
        -(1 + 6 / x - 3 / x ^ 2) * Real.log (x + 2) + c0 - c1 * (2 * x - 1) / x ^ 2 +
          (x - 1) * (x + 3) / (x * (x + 2)) := by
      dsimp only [N']
      have hneg1 : 0 ≤ 1 / (3 * x * (x + 2)) := by positivity
      have hneg2 : 0 ≤ (x - 1) * ((2 * x + 2) / (3 * x ^ 2 * (x + 2) ^ 2)) := by positivity
      have halg :
          (x - 1) * ((x + 3) / (x * (x + 2)) - (3 * Real.log (x + 2) + c1) / x ^ 2) -
            ((1 + 3 / x) * Real.log (x + 2) - c0 + c1 / x) =
          -(1 + 6 / x - 3 / x ^ 2) * Real.log (x + 2) + c0 - c1 * (2 * x - 1) / x ^ 2 +
            (x - 1) * (x + 3) / (x * (x + 2)) := by
        field_simp [hxPos.ne', hxp2.ne']; ring
      linarith
    have hcoefLogPos : 0 ≤ 1 + 6 / x - 3 / x ^ 2 := by
      rw [show 1 + 6 / x - 3 / x ^ 2 = (x ^ 2 + 6 * x - 3) / x ^ 2 by field_simp [hxPos.ne']]
      exact div_nonneg (by nlinarith) (sq_nonneg x)
    have hc0Ub : c0 ≤ 2145 / 1000 := by dsimp only [c0]; linarith [hlnPi.2]
    have hc1Lb : -(2243 / 1000 : ℝ) ≤ c1 := by dsimp only [c1]; linarith [hlnPi.1, hln2Hi]
    have h2xm1Pos : 0 ≤ (2 * x - 1) / x ^ 2 := div_nonneg (by linarith) (sq_nonneg x)
    have hc1Term : -c1 * (2 * x - 1) / x ^ 2 ≤ (2243 / 1000 : ℝ) * ((2 * x - 1) / x ^ 2) := by
      have hrew : -c1 * (2 * x - 1) / x ^ 2 = (-c1) * ((2 * x - 1) / x ^ 2) := by ring
      rw [hrew]
      exact mul_le_mul_of_nonneg_right (by linarith) h2xm1Pos
    have hlogTerm := mul_le_mul_of_nonneg_left hlb hcoefLogPos
    have hnegLogTerm :
        -(1 + 6 / x - 3 / x ^ 2) * Real.log (x + 2) ≤
          -(1 + 6 / x - 3 / x ^ 2) * (1386 / 1000 + 2 * t / (t + 8)) := by
      have h1 : -(1 + 6 / x - 3 / x ^ 2) * Real.log (x + 2) = -((1 + 6 / x - 3 / x ^ 2) * Real.log (x + 2)) := by ring
      have h2 : -(1 + 6 / x - 3 / x ^ 2) * (1386 / 1000 + 2 * t / (t + 8)) =
          -((1 + 6 / x - 3 / x ^ 2) * (1386 / 1000 + 2 * t / (t + 8))) := by ring
      linarith
    have hpolyNeg :
        -(1 + 6 / x - 3 / x ^ 2) * (1386 / 1000 + 2 * t / (t + 8)) + 2145 / 1000 +
          (2243 / 1000) * ((2 * x - 1) / x ^ 2) + (x - 1) * (x + 3) / (x * (x + 2)) ≤ 0 := by
      rw [hxEq]
      have hrew :
          -(1 + 6 / (t + 2) - 3 / (t + 2) ^ 2) * (1386 / 1000 + 2 * t / (t + 8)) +
            2145 / 1000 + 2243 / 1000 * ((2 * (t + 2) - 1) / (t + 2) ^ 2) +
            (t + 2 - 1) * (t + 2 + 3) / ((t + 2) * (t + 2 + 2)) =
          -(241 * t ^ 4 + 3686 * t ^ 3 + 12949 * t ^ 2 + 15916 * t + 6688) /
            (1000 * (t + 2) ^ 2 * (t + 4) * (t + 8)) := by
        field_simp [(show t + 2 ≠ 0 by linarith), (show t + 4 ≠ 0 by linarith),
          (show t + 8 ≠ 0 by linarith)]
        ring
      rw [hrew]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
    have hrewC1 : c0 - c1 * (2 * x - 1) / x ^ 2 = c0 + (-c1 * (2 * x - 1) / x ^ 2) := by ring
    linarith
  have hanti : AntitoneOn L' (Set.Icc (2 : ℝ) (b : ℝ)) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 2 (b : ℝ))
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      hderivNonpos
  exact hanti ⟨haR, by exact_mod_cast hab⟩ ⟨hbR, le_rfl⟩ (by exact_mod_cast hab)

/-- **Soundness of `logDeltaLiNguyenPoint` for EVERY `β ≥ 2` and ANY `prec : ℕ`**: -/
theorem logDeltaLiNguyenPoint_contains {beta prec : ℕ} (hb2 : 2 ≤ beta) :
    (logDeltaLiNguyenPoint beta prec).Contains (logDeltaLiNguyenReal beta) := by
  unfold logDeltaLiNguyenPoint logDeltaLiNguyenReal
  have h2pie := twoPiE_bounds
  have h2pieC := twoPiE_contains
  have hpiC := pi_contains
  have heC := eConst_contains
  have h2pieHiPosQ : (0 : ℚ) < Interval.twoPiE.hi := lt_of_lt_of_le h2pie.1 h2pieC.valid
  have hpiLoPosQ : (0 : ℚ) < Interval.pi.lo := by norm_num [Interval.pi]
  have hpiHiPosQ : (0 : ℚ) < Interval.pi.hi := lt_of_lt_of_le hpiLoPosQ hpiC.valid
  have heLoPosQ : (0 : ℚ) < Interval.eConst.lo := by norm_num [Interval.eConst]
  have heHiPosQ : (0 : ℚ) < Interval.eConst.hi := lt_of_lt_of_le heLoPosQ heC.valid
  have hcond : ¬ (beta < 2 || decide (Interval.twoPiE.lo ≤ 0) || decide (Interval.twoPiE.hi ≤ 0) ||
      decide (Interval.pi.lo ≤ 0) || decide (Interval.pi.hi ≤ 0) ||
      decide (Interval.eConst.lo ≤ 0) || decide (Interval.eConst.hi ≤ 0)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt, not_le]
    exact ⟨⟨⟨⟨⟨⟨hb2, h2pie.1⟩, h2pieHiPosQ⟩, hpiLoPosQ⟩, hpiHiPosQ⟩, heLoPosQ⟩, heHiPosQ⟩
  change (if (beta < 2 || decide (Interval.twoPiE.lo ≤ 0) || decide (Interval.twoPiE.hi ≤ 0) ||
      decide (Interval.pi.lo ≤ 0) || decide (Interval.pi.hi ≤ 0) ||
      decide (Interval.eConst.lo ≤ 0) || decide (Interval.eConst.hi ≤ 0)) = true
      then Interval.point 0 else _).Contains _
  rw [ite_eq_right hcond, ite_eq_right (by omega : ¬ beta < 2)]
  dsimp only
  apply Contains.roundOut
  set bp2Q : ℚ := ((beta + 2 : ℕ) : ℚ)
  set bp2CubQ : ℚ := bp2Q * bp2Q * bp2Q
  set loArg1 : ℚ := (2 * bp2Q) / Interval.twoPiE.hi
  set hiArg1 : ℚ := (2 * bp2Q) / Interval.twoPiE.lo
  set loArg2 : ℚ := (Interval.pi.lo * bp2CubQ) / (4 * Interval.eConst.hi * Interval.eConst.hi)
  set hiArg2 : ℚ := (Interval.pi.hi * bp2CubQ) / (4 * Interval.eConst.lo * Interval.eConst.lo)
  have hbp2PosQ : (0 : ℚ) < bp2Q := by dsimp only [bp2Q]; positivity
  have hloArg1PosQ : (0 : ℚ) < loArg1 := div_pos (by positivity) h2pieHiPosQ
  have hhiArg1PosQ : (0 : ℚ) < hiArg1 := div_pos (by positivity) h2pie.1
  have hloArg2PosQ : (0 : ℚ) < loArg2 := div_pos (by positivity) (by positivity)
  have hhiArg2PosQ : (0 : ℚ) < hiArg2 := div_pos (by positivity) (by positivity)
  have hbp2Cast : (bp2Q : ℝ) = (beta : ℝ) + 2 := by dsimp only [bp2Q]; push_cast; rfl
  have hbp2CubCast : (bp2CubQ : ℝ) = ((beta : ℝ) + 2) ^ 3 := by
    dsimp only [bp2CubQ]; push_cast; rw [hbp2Cast]; ring
  set arg1R : ℝ := ((beta : ℝ) + 2) / (Real.pi * Real.exp 1)
  set arg2R : ℝ := Real.pi * ((beta : ℝ) + 2) ^ 3 / (4 * (Real.exp 1) ^ 2)
  have harg1Eq : arg1R = (2 * ((beta : ℝ) + 2)) / (2 * Real.pi * Real.exp 1) := by
    dsimp only [arg1R]; field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
  have harg1Lo : (loArg1 : ℝ) ≤ arg1R := by
    rw [harg1Eq]; dsimp only [loArg1]; push_cast; rw [hbp2Cast]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2pieC.2
  have harg1Hi : arg1R ≤ (hiArg1 : ℝ) := by
    rw [harg1Eq]; dsimp only [hiArg1]; push_cast; rw [hbp2Cast]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast h2pie.1) h2pieC.1
  have harg2Lo : (loArg2 : ℝ) ≤ arg2R := by
    dsimp only [loArg2, arg2R]; push_cast; rw [hbp2CubCast]
    have hnum : (Interval.pi.lo : ℝ) * ((beta : ℝ) + 2) ^ 3 ≤ Real.pi * ((beta : ℝ) + 2) ^ 3 :=
      mul_le_mul_of_nonneg_right hpiC.1 (by positivity)
    have hden : 4 * (Real.exp 1) ^ 2 ≤ 4 * (Interval.eConst.hi : ℝ) * (Interval.eConst.hi : ℝ) := by
      have : (Real.exp 1) ^ 2 ≤ (Interval.eConst.hi : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le heC.2 2
      nlinarith
    exact le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
      (div_le_div_of_nonneg_right hnum (by positivity))
  have harg2Hi : arg2R ≤ (hiArg2 : ℝ) := by
    dsimp only [hiArg2, arg2R]; push_cast; rw [hbp2CubCast]
    have hnum : Real.pi * ((beta : ℝ) + 2) ^ 3 ≤ (Interval.pi.hi : ℝ) * ((beta : ℝ) + 2) ^ 3 :=
      mul_le_mul_of_nonneg_right hpiC.2 (by positivity)
    have hden : 4 * (Interval.eConst.lo : ℝ) * (Interval.eConst.lo : ℝ) ≤ 4 * (Real.exp 1) ^ 2 := by
      have : (Interval.eConst.lo : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 :=
        pow_le_pow_left₀ (by exact_mod_cast heLoPosQ.le) heC.1 2
      nlinarith
    have h4eLoPos : (0 : ℝ) < 4 * (Interval.eConst.lo : ℝ) * (Interval.eConst.lo : ℝ) := by
      have heLoPosR : (0 : ℝ) < (Interval.eConst.lo : ℝ) := by
        have h := Rat.cast_lt (K := ℝ).mpr heLoPosQ; simpa using h
      positivity
    exact le_trans (div_le_div_of_nonneg_right hnum (by positivity))
      (div_le_div_of_nonneg_left (by positivity) h4eLoPos hden)
  have hlog1Lo := (logRat_contains loArg1 hloArg1PosQ prec).1
  have hlog1Hi := (logRat_contains hiArg1 hhiArg1PosQ prec).2
  have hlog2Lo := (logRat_contains loArg2 hloArg2PosQ prec).1
  have hlog2Hi := (logRat_contains hiArg2 hhiArg2PosQ prec).2
  have hl1Lo : ((Interval.logRat loArg1 prec).lo : ℝ) ≤ Real.log arg1R :=
    le_trans hlog1Lo (Real.log_le_log (by exact_mod_cast hloArg1PosQ) harg1Lo)
  have hl1Hi : Real.log arg1R ≤ ((Interval.logRat hiArg1 prec).hi : ℝ) :=
    le_trans (Real.log_le_log (by dsimp only [arg1R]; positivity) harg1Hi) hlog1Hi
  have hl2Lo : ((Interval.logRat loArg2 prec).lo : ℝ) ≤ Real.log arg2R :=
    le_trans hlog2Lo (Real.log_le_log (by exact_mod_cast hloArg2PosQ) harg2Lo)
  have hl2Hi : Real.log arg2R ≤ ((Interval.logRat hiArg2 prec).hi : ℝ) :=
    le_trans (Real.log_le_log (by dsimp only [arg2R]; positivity) harg2Hi) hlog2Hi
  have hbPosR : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have ht2Lo : ((Interval.logRat loArg2 prec).lo / (beta : ℚ) : ℚ) ≤ Real.log arg2R / (beta : ℝ) := by
    push_cast; exact div_le_div_of_nonneg_right hl2Lo hbPosR.le
  have ht2Hi : Real.log arg2R / (beta : ℝ) ≤ ((Interval.logRat hiArg2 prec).hi / (beta : ℚ) : ℚ) := by
    push_cast; exact div_le_div_of_nonneg_right hl2Hi hbPosR.le
  have ht3Eq : ((1 / ((3 * beta * (beta + 2) : ℕ) : ℚ) : ℚ) : ℝ) =
      1 / (3 * (beta : ℝ) * ((beta : ℝ) + 2)) := by
    push_cast; ring
  have hnumPos := blichStirling_num_pos hb2
  have hdenPosR : (0 : ℝ) < 2 * ((beta - 1 : ℕ) : ℝ) := by
    have : (0 : ℝ) < ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < beta - 1 by omega)
    linarith
  have hdenCast : (((2 * (beta - 1) : ℕ) : ℚ) : ℝ) = 2 * ((beta - 1 : ℕ) : ℝ) := by
    push_cast; rfl
  constructor
  · rw [Rat.cast_div, hdenCast]
    apply div_le_div_of_nonneg_right _ hdenPosR.le
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_add, ht3Eq]
    exact max_le hnumPos.le (by linarith)
  · simp only [Rat.cast_max]
    refine le_trans ?_ (le_max_right _ _)
    rw [Rat.cast_div, hdenCast]
    apply div_le_div_of_nonneg_right _ hdenPosR.le
    simp only [Rat.cast_max, Rat.cast_zero, Rat.cast_add, ht3Eq]
    exact le_trans (by linarith) (le_max_right _ _)

/-- **Soundness of `logDeltaLiNguyenBlockInterval` over ALL `2 ≤ bLo ≤ beta ≤ bHi`**: -/
theorem logDeltaLiNguyenBlockInterval_contains {bLo beta bHi prec : ℕ}
    (hb2 : 2 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) :
    (logDeltaLiNguyenBlockInterval bLo bHi prec).Contains (logDeltaLiNguyenReal beta) := by
  unfold logDeltaLiNguyenBlockInterval
  have hcond : ¬ (bLo < 2 || bHi < bLo) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt]; omega
  rw [ite_eq_right hcond]
  by_cases heq : (bLo == bHi) = true
  · rw [ite_eq_left heq]
    have hEqNat : bLo = bHi := beq_iff_eq.mp heq
    have hBetaEq : beta = bLo := by omega
    subst hBetaEq
    exact logDeltaLiNguyenPoint_contains hb2
  · rw [ite_eq_right heq]
    have hPtHi := logDeltaLiNguyenPoint_contains (prec := prec) (le_trans hb2 (le_trans hlo hhi))
    have hPtLo := logDeltaLiNguyenPoint_contains (prec := prec) hb2
    have hAnti1 := logDeltaLiNguyenReal_antitone (le_trans hb2 hlo) hhi
    have hAnti2 := logDeltaLiNguyenReal_antitone hb2 hlo
    refine ⟨le_trans hPtHi.1 hAnti1, ?_⟩
    simp only [Rat.cast_max]
    exact le_trans (le_trans hAnti2 hPtLo.2) (le_max_right _ _)

theorem logDeltaLiNguyenInterval_contains {beta prec : ℕ} (hb2 : 2 ≤ beta) :
    (logDeltaLiNguyenInterval beta prec).Contains (logDeltaLiNguyenReal beta) :=
  logDeltaLiNguyenBlockInterval_contains hb2 le_rfl le_rfl

/-! ### Exact GSA Basis Geometry -/

/-- Exact real log-volume of the Bai-Galbraith / Kannan embedding lattice. -/
def gsaLogVolReal (d n q : ℕ) (xi : ℝ) (tau : Option ℝ) : ℝ :=
  match tau with
  | none => ((d - n : ℕ) : ℝ) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi
  | some t => ((d - n - 1 : ℕ) : ℝ) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi + Real.log t

/-- Exact real natural log of the `i`-th Gram-Schmidt norm `log ‖b_i*‖` under GSA. -/
def gsaLogNormReal (d n q beta : ℕ) (xi : ℝ) (tau : Option ℝ) (i : ℕ) : ℝ :=
  ((d : ℝ) - 1 - 2 * (i : ℝ)) * logDeltaReal beta + gsaLogVolReal d n q xi tau / (d : ℝ)

/-- **GSA Volume Conservation Theorem**:
The sum of the `d` GSA log-norms `∑_{i=0}^{d-1} log ‖b_i*‖` equals `log Vol(Λ)` identically! -/
theorem gsa_volume_conservation (d n q beta : ℕ) (hd : 0 < d) (xi : ℝ) (tau : Option ℝ) :
    ∑ i ∈ Finset.range d, gsaLogNormReal d n q beta xi tau i = gsaLogVolReal d n q xi tau := by
  unfold gsaLogNormReal
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have hsum_zero : ∑ i ∈ Finset.range d, ((d : ℝ) - 1 - 2 * (i : ℝ)) = 0 := by
    have hlin : ∑ i ∈ Finset.range d, ((d : ℝ) - 1 - 2 * (i : ℝ)) =
        (d : ℝ) * ((d : ℝ) - 1) - 2 * ∑ i ∈ Finset.range d, (i : ℝ) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum]
    have harith : 2 * ∑ i ∈ Finset.range d, (i : ℝ) = (d : ℝ) * ((d : ℝ) - 1) := by
      have hnat : ∀ m : ℕ, 2 * ∑ i ∈ Finset.range m, i = m * (m - 1) := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          cases k with
          | zero => simp
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            ring
      have hr : ((2 * ∑ i ∈ Finset.range d, i : ℕ) : ℝ) = ((d * (d - 1) : ℕ) : ℝ) := by
        exact_mod_cast hnat d
      simp only [Nat.cast_mul, Nat.cast_sum, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one] at hr
      exact hr
    linarith
  rw [hsum_zero, zero_mul, zero_add, mul_div_cancel₀ _ hdR]

/-- **GSA Self-Duality Theorem**:
Reflecting and negating the GSA log-norm profile (`i ↦ -log ‖b_{d-1-i}*‖`) produces the exact
GSA log-norm profile with negated log-volume (i.e. the dual lattice profile)! -/
theorem gsa_self_duality (d beta i : ℕ) (hi : i < d) (logVol : ℝ) :
    -(((d : ℝ) - 1 - 2 * ((d - 1 - i : ℕ) : ℝ)) * logDeltaReal beta + logVol / (d : ℝ)) =
      ((d : ℝ) - 1 - 2 * (i : ℝ)) * logDeltaReal beta + (-logVol) / (d : ℝ) := by
  have hsub : ((d - 1 - i : ℕ) : ℝ) = (d : ℝ) - 1 - (i : ℝ) := by
    have h1 : i ≤ d - 1 := by omega
    have h2 : 1 ≤ d := by omega
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]
  rw [hsub]
  ring

/-! ### Exact Real Reduction Cost Models -/

/-- Exact real `log₂(2^a + 2^b)`. -/
def log2AddReal (a b : ℝ) : ℝ :=
  Real.log ((2 : ℝ) ^ a + (2 : ℝ) ^ b) / Real.log 2

/-- Exact real `d4f(β) = max(0, β * log(4/3) / log(β / (2πe)))`. -/
def d4fReal (beta : ℕ) : ℝ :=
  let den := Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1))
  if den ≤ 0 then 0
  else max 0 ((beta : ℝ) * Real.log (4 / 3 : ℝ) / den)

/-- Exact real `log₂(cost(beta, d))` for a `RedCostModel`. -/
def log2CostReal (model : RedCostModel) (beta d : ℕ) : ℝ :=
  match model with
  | .ADPS16 .classical => (2920 / 10000 : ℝ) * (beta : ℝ)
  | .ADPS16 .quantum => (2650 / 10000 : ℝ) * (beta : ℝ)
  | .ADPS16 .paranoid => (2075 / 10000 : ℝ) * (beta : ℝ)
  | .ChaLoy21 => (2570 / 10000 : ℝ) * (beta : ℝ)
  | .BCSS23 => (2563 / 10000 : ℝ) * (beta : ℝ)
  | .BDGL16 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (292 / 1000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .LaaMosPol14 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (265 / 1000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .HK3Sieve =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (3588 / 10000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .HK4Sieve =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (3962 / 10000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .CL23_C3 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (3240 / 10000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .CL23_C4 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (3520 / 10000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .Q3Sieve =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (2846 / 10000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .CL23_Q4_opt =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (3120 / 10000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .CL23_Q4 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (3276 / 10000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .GDD26 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (4130 / 10000 : ℝ) * (beta : ℝ) + (164 / 10 : ℝ) +
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .Kyber | .GJ21 | .MATZOV | .BGJ15_Stream | .G6K | .Jaq24_3D | .Jaq24_2D | .Duc22 | .ChaLoy21_d4f | .BCSS23_d4f | .AGPS20_G | .AGPS20_GE19 =>
    let (a, b) := model.nnParams
    let log2C := -(Real.log (1 - (2 : ℝ) ^ (-(a : ℝ))) / Real.log 2)
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let calls := max (d - beta) 1
    let log2Calls := log2C + Real.log (calls : ℝ) / Real.log 2
    let betaEff := (beta : ℝ) - d4fReal beta
    let log2Gate := log2C + ((a : ℝ) * betaEff + (b : ℝ))
    log2AddReal lll (log2Calls + log2Gate)
  | .SubSieve =>
    let (a, b) := RedCostModel.SubSieve.nnParams
    let log2C := -(Real.log (1 - (2 : ℝ) ^ (-(a : ℝ))) / Real.log 2)
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let calls := max (d - beta) 1
    let log2Calls := log2C + Real.log (calls : ℝ) / Real.log 2
    let betaEff := (beta : ℝ) - (d4fReal beta + (RedCostModel.subSieveExtraLift beta : ℝ))
    let log2Gate := log2C + ((a : ℝ) * betaEff + (b : ℝ))
    log2AddReal lll (log2Calls + log2Gate)
  | .CheNgu12 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let svp := (270188776350190 / 1000000000000000 : ℝ) * (beta : ℝ) * Real.log (beta : ℝ)
      - (10192050451318417 / 10000000000000000 : ℝ) * (beta : ℝ)
      + (1610253135200765 / 100000000000000 : ℝ)
      + Real.log (100 : ℝ) / Real.log 2
      + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2
    log2AddReal lll svp
  | .ABFKSW20 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let bLog2B := (beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)
    let base :=
      if 3 * beta ≥ 2 * d ∨ beta ≤ 92 then
        (1839 / 10000 : ℝ) * bLog2B - (995 / 1000 : ℝ) * (beta : ℝ) + (1625 / 100 : ℝ) + 6
      else
        (125 / 1000 : ℝ) * bLog2B - (547 / 1000 : ℝ) * (beta : ℝ) + (104 / 10 : ℝ) + 6
    log2AddReal lll (base + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2)
  | .ABLR21 =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let bLog2B := (beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)
    let base :=
      if 3 * beta ≥ 2 * d ∨ beta ≤ 97 then
        (1839 / 10000 : ℝ) * bLog2B - (1077 / 1000 : ℝ) * (beta : ℝ) + (2912 / 100 : ℝ) + 6
      else
        (1250 / 10000 : ℝ) * bLog2B - (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ) + 6
    log2AddReal lll (base + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2)
  | .QEnum maxDepthOpt =>
    let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
    let log2B := Real.log (beta : ℝ) / Real.log 2
    let bLog2B := (beta : ℝ) * log2B
    let log2Tree :=
      if 3 * beta ≥ 2 * d ∨ beta ≤ 97 then
        (1839 / 10000 : ℝ) * bLog2B - (1077 / 1000 : ℝ) * (beta : ℝ) + (2912 / 100 : ℝ)
      else
        (1250 / 10000 : ℝ) * bLog2B - (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ)
    let log2TreeB := log2Tree + log2B
    let halfTB := (1 / 2 : ℝ) * log2TreeB
    let qCore := match maxDepthOpt with
      | none => halfTB
      | some dLim => max halfTB (log2TreeB - (dLim : ℝ))
    log2AddReal lll (qCore + 12 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2)

theorem log2AddReal_mono {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    log2AddReal a₁ b₁ ≤ log2AddReal a₂ b₂ := by
  unfold log2AddReal
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  apply Real.log_le_log (by positivity)
  have h1 : (2 : ℝ) ^ a₁ ≤ (2 : ℝ) ^ a₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha
  have h2 : (2 : ℝ) ^ b₁ ≤ (2 : ℝ) ^ b₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hb
  linarith

theorem svpRepeat_mono_d (beta : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    svpRepeat beta d₁ ≤ svpRepeat beta d₂ := by
  unfold svpRepeat
  split_ifs <;> omega

/-- **Cost Monotonicity in Lattice Dimension `d`**:
For all standard sieve/Core-SVP cost models (`ADPS16`, `ChaLoy21`, `BDGL16`, `LaaMosPol14`,
`Kyber`, `GJ21`, `MATZOV`), increasing the lattice dimension `d` never decreases the
reduction cost! (This justifies certifying a lower bound for all `d ≥ dMin` by evaluating
at `dMin`.) -/
theorem log2CostReal_mono_d_sieve (model : RedCostModel)
    (hmodel : model = .ADPS16 .classical ∨ model = .ADPS16 .quantum ∨
      model = .ADPS16 .paranoid ∨ model = .ChaLoy21 ∨ model = .BDGL16 ∨
      model = .LaaMosPol14 ∨ model = .Kyber ∨ model = .GJ21 ∨ model = .MATZOV)
    (beta : ℕ) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    log2CostReal model beta d₁ ≤ log2CostReal model beta d₂ := by
  have hlll : 3 * (Real.log ((max d₁ 1 : ℕ) : ℝ) / Real.log 2) ≤
      3 * (Real.log ((max d₂ 1 : ℕ) : ℝ) / Real.log 2) := by
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show max d₁ 1 ≤ max d₂ 1 by omega)
  have hrep : Real.log ((svpRepeat beta d₁ : ℕ) : ℝ) / Real.log 2 ≤
      Real.log ((svpRepeat beta d₂ : ℕ) : ℝ) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    apply Real.log_le_log (by
      exact_mod_cast (show 0 < svpRepeat beta d₁ by unfold svpRepeat; split_ifs <;> omega))
    exact_mod_cast svpRepeat_mono_d beta hd
  have hcalls : Real.log ((max (d₁ - beta) 1 : ℕ) : ℝ) / Real.log 2 ≤
      Real.log ((max (d₂ - beta) 1 : ℕ) : ℝ) / Real.log 2 := by
    apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show max (d₁ - beta) 1 ≤ max (d₂ - beta) 1 by omega)
  rcases hmodel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact le_rfl
  · exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  · exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  · exact log2AddReal_mono hlll (add_le_add (add_le_add le_rfl hcalls) le_rfl)
  · exact log2AddReal_mono hlll (add_le_add (add_le_add le_rfl hcalls) le_rfl)
  · exact log2AddReal_mono hlll (add_le_add (add_le_add le_rfl hcalls) le_rfl)

/-- Exact interval soundness of `RedCostModel.log2Cost` for all Core-SVP models
(`ADPS16 classical / quantum / paranoid` and `ChaLoy21`). -/
theorem log2Cost_coreSVP_contains (model : RedCostModel)
    (hmodel : model = .ADPS16 .classical ∨ model = .ADPS16 .quantum ∨
      model = .ADPS16 .paranoid ∨ model = .ChaLoy21 ∨ model = .BCSS23)
    (beta d : ℕ) (prec : ℕ := defaultPrec) :
    (model.log2Cost beta d prec).Contains (log2CostReal model beta d) := by
  rcases hmodel with rfl | rfl | rfl | rfl | rfl
  · simpa [RedCostModel.log2Cost, log2CostReal] using
      point_contains ((2920 / 10000 : ℚ) * (beta : ℚ))
  · simpa [RedCostModel.log2Cost, log2CostReal] using
      point_contains ((2650 / 10000 : ℚ) * (beta : ℚ))
  · simpa [RedCostModel.log2Cost, log2CostReal] using
      point_contains ((2075 / 10000 : ℚ) * (beta : ℚ))
  · simpa [RedCostModel.log2Cost, log2CostReal] using
      point_contains ((2570 / 10000 : ℚ) * (beta : ℚ))
  · simpa [RedCostModel.log2Cost, log2CostReal] using
      point_contains ((2563 / 10000 : ℚ) * (beta : ℚ))

/-! ### Full Soundness of ALL 10 Reduction Cost Models (`log2Add`, `d4f`, `BDGL16`, `MATZOV`, etc.) -/

private theorem log2AddReal_eq_max (a b : ℝ) :
    log2AddReal a b = max a b + Real.log (1 + (2 : ℝ) ^ (min a b - max a b)) / Real.log 2 := by
  unfold log2AddReal
  have hln2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsum : (2 : ℝ) ^ a + (2 : ℝ) ^ b = (2 : ℝ) ^ (max a b) * (1 + (2 : ℝ) ^ (min a b - max a b)) := by
    rw [mul_add, mul_one, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  rw [hsum, Real.log_mul (by positivity) (by positivity), Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
  field_simp [hln2]

theorem le_log2AddReal_fst (a b : ℝ) : a ≤ log2AddReal a b := by
  rw [log2AddReal_eq_max]
  have hrp : 0 < (2 : ℝ) ^ (min a b - max a b) := Real.rpow_pos_of_pos (by norm_num) _
  have hnn : 0 ≤ Real.log (1 + (2 : ℝ) ^ (min a b - max a b)) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
  exact le_trans (le_max_left a b) (by linarith)

/-- For EVERY sieve/Core-SVP model (`0 < model.linearSlopeLower`) and EVERY `beta, d : ℕ`
(including `0 ≤ beta < 40`!), `0 ≤ log2CostReal model beta d`! -/
theorem log2CostReal_nonneg {model : RedCostModel}
    (_hlin : 0 < model.linearSlopeLower) (beta d : ℕ) :
    0 ≤ log2CostReal model beta d := by
  have hlll : 0 ≤ 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2) :=
    mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right d 1)))
      (Real.log_nonneg (by norm_num)))
  cases model with
  | ADPS16 mode => cases mode <;> (unfold log2CostReal; positivity)
  | ChaLoy21 | BCSS23 => unfold log2CostReal; positivity
  | _ =>
    unfold log2CostReal
    dsimp only
    exact le_trans hlll (le_log2AddReal_fst _ _)

/-- Universal non-negativity `0 ≤ log2CostReal model beta d` across **ALL 31/31** `RedCostModel`s
(both sieving and super-exponential enumeration models) for all `beta, d : ℕ`! -/
theorem log2CostReal_nonneg_all (model : RedCostModel) (beta d : ℕ) :
    0 ≤ log2CostReal model beta d := by
  have hlll : 0 ≤ 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2) :=
    mul_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right d 1)))
      (Real.log_nonneg (by norm_num)))
  cases model with
  | ADPS16 mode => cases mode <;> (unfold log2CostReal; positivity)
  | ChaLoy21 | BCSS23 => unfold log2CostReal; positivity
  | _ =>
    unfold log2CostReal
    dsimp only
    exact le_trans hlll (le_log2AddReal_fst _ _)

private theorem mulRound_point_ln2_abs_le {x : ℚ} (hx : |(x : ℝ)| ≤ 100) (prec : ℕ) :
    |((mulRound (point x) ln2 prec).lo : ℝ)| ≤ 1000000 ∧
    |((mulRound (point x) ln2 prec).hi : ℝ)| ≤ 1000000 := by
  have hln2_lo : (ln2.lo : ℝ) = 6931471803 / 10000000000 := by norm_num [ln2]
  have hln2_hi : (ln2.hi : ℝ) = 6931471808 / 10000000000 := by norm_num [ln2]
  have hxabs := abs_le.mp hx
  have hpow : (1 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by exact_mod_cast Nat.one_le_two_pow
  have hinv : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 := (div_le_one (by positivity)).mpr hpow
  have hraw : -(100 : ℝ) ≤ ((mul (point x) ln2).lo : ℝ) ∧ ((mul (point x) ln2).hi : ℝ) ≤ 100 := by
    have hlnPos : (0 : ℚ) ≤ ln2.lo := by norm_num [ln2]
    by_cases hx0 : 0 ≤ x
    · rw [mul_of_nonneg (by simpa [point] using hx0) hlnPos]
      dsimp only [point]; push_cast; constructor <;> nlinarith
    · have hle0 : (point x).hi ≤ 0 := by dsimp [point]; linarith
      unfold mul
      rw [ite_eq_right (show ¬ 0 ≤ (point x).lo by simpa [point] using hx0),
          ite_eq_left hle0, ite_eq_left hlnPos]
      dsimp only [point]; push_cast; constructor <;> nlinarith
  have hlo1 : ((mul (point x) ln2).lo : ℝ) - 1 ≤ ((mulRound (point x) ln2 prec).lo : ℝ) := by
    have hf := sub_two_pow_lt_floorDyadic prec (mul (point x) ln2).lo
    have h2 : (mul (point x) ln2).lo - 1 ≤ floorDyadic prec (mul (point x) ln2).lo := by linarith
    exact_mod_cast h2
  have hhi1 : ((mulRound (point x) ln2 prec).hi : ℝ) ≤ ((mul (point x) ln2).hi : ℝ) + 1 := by
    have hc := ceilDyadic_lt_add_two_pow prec (mul (point x) ln2).hi
    have h2 : ceilDyadic prec (mul (point x) ln2).hi ≤ (mul (point x) ln2).hi + 1 := by linarith
    exact_mod_cast h2
  have hvalid : ((mulRound (point x) ln2 prec).lo : ℝ) ≤ ((mulRound (point x) ln2 prec).hi : ℝ) := by
    exact_mod_cast ((point_contains x).mulRound ln2_contains prec).valid
  constructor
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- **Exact Interval Soundness of `RedCostModel.log2Add`**:
For ANY intervals `A ∋ a` and `B ∋ b` (with arbitrarily large exponents!),
`RedCostModel.log2Add A B prec` soundly encloses `log₂(2^a + 2^b)`. -/
theorem log2Add_contains {A B : Interval} {a b : ℝ}
    (hA : A.Contains a) (hB : B.Contains b) (prec : ℕ := defaultPrec) :
    (RedCostModel.log2Add A B prec).Contains (log2AddReal a b) := by
  have hloMax : max (A.lo : ℝ) (B.lo : ℝ) ≤ max a b := max_le_max hA.1 hB.1
  have hhiMax : max a b ≤ max (A.hi : ℝ) (B.hi : ℝ) := max_le_max hA.2 hB.2
  have hloMin : min (A.lo : ℝ) (B.lo : ℝ) ≤ min a b := min_le_min hA.1 hB.1
  have hhiMin : min a b ≤ min (A.hi : ℝ) (B.hi : ℝ) := min_le_min hA.2 hB.2
  have hlo_le : log2AddReal (A.lo : ℝ) (B.lo : ℝ) ≤ log2AddReal a b :=
    log2AddReal_mono hA.1 hB.1
  have hhi_le : log2AddReal a b ≤ log2AddReal (A.hi : ℝ) (B.hi : ℝ) :=
    log2AddReal_mono hA.2 hB.2
  unfold RedCostModel.log2Add
  apply Contains.roundOut
  constructor
  · -- Lower bound: `loMax + bumpLo ≤ log2AddReal A.lo B.lo ≤ log2AddReal a b`
    dsimp only
    rw [Rat.cast_add, Rat.cast_max]
    refine le_trans ?_ hlo_le
    rw [log2AddReal_eq_max]
    apply add_le_add le_rfl
    set diffLo : ℚ := min A.lo B.lo - max A.lo B.lo
    have hdiff_le0 : diffLo ≤ 0 := sub_nonpos.mpr (min_le_max)
    split_ifs with h80
    · rw [Rat.cast_zero]
      have hrp : 0 < (2 : ℝ) ^ (min (A.lo : ℝ) (B.lo : ℝ) - max (A.lo : ℝ) (B.lo : ℝ)) :=
        Real.rpow_pos_of_pos (by norm_num) _
      exact div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by norm_num))
    · have hdiff_abs : |(diffLo : ℝ)| ≤ 100 := by
        have hgt : -(80 : ℝ) < (diffLo : ℝ) := by exact_mod_cast (lt_of_not_ge h80)
        have hle : (diffLo : ℝ) ≤ 0 := by exact_mod_cast hdiff_le0
        rw [abs_le]; constructor <;> linarith
      have hmb := mulRound_point_ln2_abs_le hdiff_abs prec
      have hp2 := (point_contains diffLo).pow2 prec hmb.1 hmb.2
      have h1p2 := (point_contains 1).add hp2
      have h1p2Pos : 0 < (add (point 1) (pow2 (point diffLo) prec)).lo := by
        have hnn := pow2_lo_nonneg (point diffLo) prec
        change 0 < (point 1).lo + (pow2 (point diffLo) prec).lo
        rw [show (point 1).lo = 1 from rfl]; linarith
      have hlog := h1p2.log2 h1p2Pos prec
      simpa [diffLo, Rat.cast_sub, Rat.cast_min, Rat.cast_max, Rat.cast_one] using hlog.1
  · -- Upper bound: `log2AddReal a b ≤ log2AddReal A.hi B.hi ≤ hiMax + bumpHi`
    dsimp only
    rw [Rat.cast_add, Rat.cast_max]
    refine le_trans hhi_le ?_
    rw [log2AddReal_eq_max]
    apply add_le_add le_rfl
    set diffHi : ℚ := min A.hi B.hi - max A.hi B.hi
    have hdiff_le0 : diffHi ≤ 0 := sub_nonpos.mpr (min_le_max)
    split_ifs with h80
    · -- `log₂(1 + 2^{diffHi}) ≤ log₂(1 + 2^{-80}) ≤ 2^{-80} / ln 2 ≤ 2^{-79}`
      have hdiffR : min (A.hi : ℝ) (B.hi : ℝ) - max (A.hi : ℝ) (B.hi : ℝ) ≤ -(80 : ℝ) := by
        have : (diffHi : ℝ) ≤ -(80 : ℝ) := by exact_mod_cast h80
        simpa [diffHi, Rat.cast_sub, Rat.cast_min, Rat.cast_max] using this
      have hp_le : (2 : ℝ) ^ (min (A.hi : ℝ) (B.hi : ℝ) - max (A.hi : ℝ) (B.hi : ℝ)) ≤
          (2 : ℝ) ^ (-(80 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hdiffR
      have hlog_le : Real.log (1 + (2 : ℝ) ^ (min (A.hi : ℝ) (B.hi : ℝ) - max (A.hi : ℝ) (B.hi : ℝ))) ≤
          (2 : ℝ) ^ (-(80 : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + (2 : ℝ) ^ (min (A.hi : ℝ) (B.hi : ℝ) - max (A.hi : ℝ) (B.hi : ℝ)) by positivity)
        linarith
      have hln2 : (1 / 2 : ℝ) ≤ Real.log 2 := le_trans (by norm_num) Real.log_two_gt_d9.le
      have hdiv : Real.log (1 + (2 : ℝ) ^ (min (A.hi : ℝ) (B.hi : ℝ) - max (A.hi : ℝ) (B.hi : ℝ))) / Real.log 2 ≤
          (2 : ℝ) ^ (-(80 : ℝ)) / (1 / 2 : ℝ) := by
        calc Real.log (1 + (2 : ℝ) ^ (min (A.hi : ℝ) (B.hi : ℝ) - max (A.hi : ℝ) (B.hi : ℝ))) / Real.log 2
            ≤ (2 : ℝ) ^ (-(80 : ℝ)) / Real.log 2 :=
              div_le_div_of_nonneg_right hlog_le (Real.log_pos (by norm_num)).le
          _ ≤ (2 : ℝ) ^ (-(80 : ℝ)) / (1 / 2 : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hln2
      have hEq : (2 : ℝ) ^ (-(80 : ℝ)) / (1 / 2 : ℝ) = ((1 / ((2 ^ 79 : ℕ) : ℚ) : ℚ) : ℝ) := by
        rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Nat.cast_pow, Nat.cast_ofNat,
            Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
            show (80 : ℝ) = ((80 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : (2 : ℝ) ^ (80 : ℕ) = 2 * (2 : ℝ) ^ (79 : ℕ) := by rw [pow_succ']
        rw [this]
        field_simp [show (2 : ℝ) ^ (79 : ℕ) ≠ 0 by positivity]
      linarith
    · have hdiff_abs : |(diffHi : ℝ)| ≤ 100 := by
        have hgt : -(80 : ℝ) < (diffHi : ℝ) := by exact_mod_cast (lt_of_not_ge h80)
        have hle : (diffHi : ℝ) ≤ 0 := by exact_mod_cast hdiff_le0
        rw [abs_le]; constructor <;> linarith
      have hmb := mulRound_point_ln2_abs_le hdiff_abs prec
      have hp2 := (point_contains diffHi).pow2 prec hmb.1 hmb.2
      have h1p2 := (point_contains 1).add hp2
      have h1p2Pos : 0 < (add (point 1) (pow2 (point diffHi) prec)).lo := by
        have hnn := pow2_lo_nonneg (point diffHi) prec
        change 0 < (point 1).lo + (pow2 (point diffHi) prec).lo
        rw [show (point 1).lo = 1 from rfl]; linarith
      have hlog := h1p2.log2 h1p2Pos prec
      simpa [diffHi, Rat.cast_sub, Rat.cast_min, Rat.cast_max, Rat.cast_one] using hlog.2

theorem log2LLL_contains (d : ℕ) (prec : ℕ := defaultPrec) :
    (RedCostModel.log2LLL d prec).Contains (3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)) := by
  unfold RedCostModel.log2LLL
  have hpos : 0 < (ofNat (max d 1)).lo := by
    simp [ofNat, point]
  have hl := (ofNat_contains (max d 1)).log2 hpos prec
  simpa [Rat.cast_ofNat] using hl.scaleNonneg (by norm_num : (0 : ℚ) ≤ 3)

/-- Helper: `logAtanhSum t n ≥ 2 * t` whenever `0 ≤ t` and `1 ≤ n`. -/
private theorem two_mul_le_logAtanhSum {t : ℚ} (ht : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    2 * t ≤ logAtanhSum t n := by
  have hR : (2 * t : ℝ) ≤ (logAtanhSum t n : ℝ) := by
    rw [logAtanhSum_eq]
    have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    have hterm : ∀ k ∈ Finset.range n, (0 : ℝ) ≤ (t : ℝ) ^ (2 * k + 1) / ((2 * k + 1 : ℕ) : ℝ) := by
      intro k _; exact div_nonneg (pow_nonneg (by exact_mod_cast ht) _) (by positivity)
    have h0le := Finset.single_le_sum hterm hmem
    simp only [mul_zero, zero_add, pow_one, Nat.cast_one, div_one] at h0le
    linarith
  exact_mod_cast hR

/-- For any rational `x ≥ 11/10` and precision `prec ≥ 10`, `(logRat x prec).lo > 0`. -/
theorem logRat_lo_pos_of_ge_11_10 {x : ℚ} (hx : (11 / 10 : ℚ) ≤ x) {prec : ℕ} (hprec : 10 ≤ prec) :
    0 < (logRat x prec).lo := by
  have hxPos : 0 < x := by linarith
  have hpow : (1024 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hprec
  have hinv : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 / 1024 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr hpow
  have hpow4 : (16384 : ℚ) ≤ ((2 ^ (prec + 4) : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 14 ≤ prec + 4 by omega)
  have hinv4 : 1 / ((2 ^ (prec + 4) : ℕ) : ℚ) ≤ 1 / 16384 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr hpow4
  unfold logRat
  rw [ite_eq_right (not_le.mpr hxPos)]
  dsimp only
  set k : ℤ := frexpExp x
  have hspec := frexpExp_spec x hxPos
  have hkNN : 0 ≤ k := by
    by_contra hlt
    push Not at hlt
    have hnk : (1 : ℤ) ≤ -k := by omega
    have h2 : (2 : ℝ) ≤ (twoPowInt (-k) : ℝ) := by
      rw [twoPowInt_cast]
      have h1 := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hnk
      simpa using h1
    have hx11 : (11 / 10 : ℝ) ≤ (x : ℝ) := by
      have : ((11 / 10 : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      simpa [Rat.cast_div, Rat.cast_ofNat] using this
    have hlt2 : (x : ℝ) * (twoPowInt (-k) : ℝ) < 2 := by
      have : ((x * twoPowInt (-k) : ℚ) : ℝ) < (2 : ℝ) := by exact_mod_cast hspec.2
      simpa [Rat.cast_mul] using this
    nlinarith
  rw [ite_eq_left hkNN]
  set m : ℚ := x * twoPowInt (-k)
  set mLo : ℚ := max 1 (floorDyadic (prec + 4) m)
  have hmLo1 : 1 ≤ mLo := le_max_left _ _
  have hmLoPos : 0 ≤ (mLo - 1) / (mLo + 1) := div_nonneg (by linarith) (by linarith)
  -- Check lower bound of `logUnitRat mLo (seriesOrder prec) prec`
  have hlogUnit_ge : ∀ q : ℚ, 1 ≤ q → q ≤ 2 →
      2 * ((q - 1) / (q + 1)) - 1 / 1024 < (logUnitRat q (seriesOrder prec) prec).lo := by
    intro q hq1 hq2
    unfold logUnitRat roundOut
    by_cases hqEq1 : (q == 1) = true
    · rw [ite_eq_left hqEq1]
      have h1 : q = 1 := beq_iff_eq.mp hqEq1
      subst h1; norm_num [point]
    rw [ite_eq_right hqEq1]
    dsimp only
    have ht0 : 0 ≤ (q - 1) / (q + 1) := div_nonneg (by linarith) (by linarith)
    have h2t := two_mul_le_logAtanhSum ht0 (by unfold seriesOrder; split_ifs <;> omega : 1 ≤ seriesOrder prec)
    have hf := sub_two_pow_lt_floorDyadic prec (logAtanhSum ((q - 1) / (q + 1)) (seriesOrder prec))
    linarith
  have hm_le2 : m ≤ 2 := hspec.2.le
  have hmLo2 : mLo ≤ 2 := max_le (by norm_num) (le_trans (floorDyadic_le (prec + 4) m) hm_le2)
  have hlu := hlogUnit_ge mLo hmLo1 hmLo2
  unfold roundOut
  dsimp only [add, scaleNonneg]
  have hfOuter := sub_two_pow_lt_floorDyadic prec ((k : ℚ) * ln2.lo + (logUnitRat mLo (seriesOrder prec) prec).lo)
  by_cases hk0 : k = 0
  · have hmEq : m = x := by simp [m, hk0, twoPowInt]
    have hm11 : (11 / 10 : ℚ) ≤ m := by rw [hmEq]; exact hx
    have hf4 := sub_two_pow_lt_floorDyadic (prec + 4) m
    have hmLo_gt : (109 / 100 : ℚ) < mLo := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have ht_gt : (4 / 100 : ℚ) < (mLo - 1) / (mLo + 1) := by
      rw [lt_div_iff₀ (by linarith)]; linarith
    have hkzero : (k : ℚ) * ln2.lo = 0 := by rw [hk0]; norm_num
    linarith
  · have hk1 : (1 : ℚ) ≤ (k : ℚ) := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
    have hln2 : (69 / 100 : ℚ) < ln2.lo := by norm_num [ln2]
    have hkln2 : (69 / 100 : ℚ) < (k : ℚ) * ln2.lo := by nlinarith
    linarith

/-- For `20 ≤ beta` and `10 ≤ prec`, the denominator of `d4fInterval beta prec` is strictly positive. -/
theorem d4fDen_lo_pos {beta prec : ℕ} (hbeta : 20 ≤ beta) (hprec : 10 ≤ prec) :
    0 < (log (divPos (ofNat beta) twoPiE prec) prec).lo := by
  have htwoPiEPos : 0 < twoPiE.lo := twoPiE_bounds.1
  have htwoPiEHi : twoPiE.hi < 18 := twoPiE_bounds.2
  have hpow : (1024 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hprec
  have hinv : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 / 1024 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr hpow
  have hinvRaw : (1 / 18 : ℚ) < 1 / twoPiE.hi := by
    rw [one_div_lt_one_div (by norm_num) (lt_of_lt_of_le htwoPiEPos twoPiE_contains.valid)]
    exact htwoPiEHi
  have hinvLo : (545 / 10000 : ℚ) < (invPos twoPiE prec).lo := by
    unfold Interval.invPos
    rw [ite_eq_left htwoPiEPos]
    dsimp only [roundOut]
    set effPrec : ℕ := if 0 < frexpExp twoPiE.hi then prec + (frexpExp twoPiE.hi).toNat else prec
    have heff : prec ≤ effPrec := by dsimp only [effPrec]; split_ifs <;> omega
    have hpowEff : ((2 ^ prec : ℕ) : ℚ) ≤ ((2 ^ effPrec : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) heff
    have hinvEff : 1 / ((2 ^ effPrec : ℕ) : ℚ) ≤ 1 / ((2 ^ prec : ℕ) : ℚ) :=
      one_div_le_one_div_of_le (by positivity) hpowEff
    have hf := sub_two_pow_lt_floorDyadic effPrec (1 / twoPiE.hi)
    linarith
  have hb20 : (20 : ℚ) ≤ (beta : ℚ) := by exact_mod_cast hbeta
  have hinvValid : (invPos twoPiE prec).lo ≤ (invPos twoPiE prec).hi :=
    (twoPiE_contains.invPos htwoPiEPos prec).valid
  have hmulLo : (109 / 100 : ℚ) < (mul (ofNat beta) (invPos twoPiE prec)).lo := by
    rw [mul_of_nonneg (by dsimp [ofNat, point]; linarith) (by linarith)]
    dsimp only [ofNat, point]
    nlinarith
  have hdivLo : (11 / 10 : ℚ) ≤ (divPos (ofNat beta) twoPiE prec).lo ∨
      (108 / 100 : ℚ) < (divPos (ofNat beta) twoPiE prec).lo := by
    right
    unfold divPos mulRound; dsimp only [roundOut]
    have hf := sub_two_pow_lt_floorDyadic prec (mul (ofNat beta) (invPos twoPiE prec)).lo
    linarith
  -- In fact `20 / 18 = 10/9 = 1.1111...`, and `1/18 - 1/1024 = 0.054578...`, so `20 * 0.054578 - 1/1024 = 1.0906`.
  -- Wait: use `20 / 17.5 = 1.1428...`! `twoPiE.hi < 17.6`!
  -- Actually `11 / 10 = 1.10`, and `20 / 17.5 = 1.1428 > 1.10`! Let's prove `twoPiE.hi < 176 / 10`!
  have htwoPiE176 : twoPiE.hi < 176 / 10 := by
    have hpow40 : (256 : ℚ) ≤ ((2 ^ defaultPrec : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by decide : 8 ≤ defaultPrec)
    have hinv40 : 1 / ((2 ^ defaultPrec : ℕ) : ℚ) ≤ 1 / 256 :=
      (one_div_le_one_div (by positivity) (by norm_num)).mpr hpow40
    set twoPi := mulRound (ofNat 2) pi
    have h2piValid : twoPi.lo ≤ twoPi.hi :=
      ((ofNat_contains 2).mulRound pi_contains defaultPrec).valid
    have h2piRawLo : (628 / 100 : ℚ) < (mul (ofNat 2) pi).lo := by norm_num [mul, ofNat, point, pi]
    have h2piRawHi : (mul (ofNat 2) pi).hi < (629 / 100 : ℚ) := by norm_num [mul, ofNat, point, pi]
    have h2piLo : (62 / 10 : ℚ) < twoPi.lo := by
      have hf := sub_two_pow_lt_floorDyadic defaultPrec (mul (ofNat 2) pi).lo
      dsimp only [twoPi, mulRound, roundOut]; linarith
    have h2piHi : twoPi.hi < (63 / 10 : ℚ) := by
      have hc := ceilDyadic_lt_add_two_pow defaultPrec (mul (ofNat 2) pi).hi
      dsimp only [twoPi, mulRound, roundOut]; linarith
    have heValid : eConst.lo ≤ eConst.hi := eConst_contains.valid
    have heLo : (27 / 10 : ℚ) < eConst.lo := by norm_num [eConst]
    have heHi : eConst.hi < (272 / 100 : ℚ) := by norm_num [eConst]
    have hmulHi : (mul twoPi eConst).hi < (175 / 10 : ℚ) := by
      rw [mul_of_nonneg (by linarith) (by linarith)]
      dsimp only
      nlinarith
    have hc := ceilDyadic_lt_add_two_pow defaultPrec (mul twoPi eConst).hi
    change ceilDyadic defaultPrec (mul twoPi eConst).hi < 176 / 10
    linarith
  have hinvRaw2 : (10 / 176 : ℚ) < 1 / twoPiE.hi := by
    rw [show (10 / 176 : ℚ) = 1 / (176 / 10) by norm_num]
    rw [one_div_lt_one_div (by norm_num) (lt_of_lt_of_le htwoPiEPos twoPiE_contains.valid)]
    exact htwoPiE176
  have hinvLo2 : (558 / 10000 : ℚ) < (invPos twoPiE prec).lo := by
    unfold Interval.invPos
    rw [ite_eq_left htwoPiEPos]
    dsimp only [roundOut]
    set effPrec : ℕ := if 0 < frexpExp twoPiE.hi then prec + (frexpExp twoPiE.hi).toNat else prec
    have heff : prec ≤ effPrec := by dsimp only [effPrec]; split_ifs <;> omega
    have hpowEff : ((2 ^ prec : ℕ) : ℚ) ≤ ((2 ^ effPrec : ℕ) : ℚ) := by
      exact_mod_cast Nat.pow_le_pow_right (by omega) heff
    have hinvEff : 1 / ((2 ^ effPrec : ℕ) : ℚ) ≤ 1 / ((2 ^ prec : ℕ) : ℚ) :=
      one_div_le_one_div_of_le (by positivity) hpowEff
    have hf := sub_two_pow_lt_floorDyadic effPrec (1 / twoPiE.hi)
    linarith
  have hmulLo2 : (111 / 100 : ℚ) < (mul (ofNat beta) (invPos twoPiE prec)).lo := by
    rw [mul_of_nonneg (by dsimp [ofNat, point]; linarith) (by linarith)]
    dsimp only [ofNat, point]
    nlinarith
  have hdiv11 : (11 / 10 : ℚ) ≤ (divPos (ofNat beta) twoPiE prec).lo := by
    unfold divPos mulRound; dsimp only [roundOut]
    have hf := sub_two_pow_lt_floorDyadic prec (mul (ofNat beta) (invPos twoPiE prec)).lo
    linarith
  have hdivPos : 0 < (divPos (ofNat beta) twoPiE prec).lo := by linarith
  unfold Interval.log
  rw [ite_eq_right (not_le.mpr hdivPos)]
  exact logRat_lo_pos_of_ge_11_10 hdiv11 hprec

/-- **Exact Interval Soundness of `d4fInterval`** for all `20 ≤ beta` and `10 ≤ prec`. -/
theorem d4fInterval_contains {beta prec : ℕ} (hbeta : 20 ≤ beta) (hprec : 10 ≤ prec) :
    (RedCostModel.d4fInterval beta prec).Contains (d4fReal beta) := by
  have hdenPos : 0 < (log (divPos (ofNat beta) twoPiE prec) prec).lo := d4fDen_lo_pos hbeta hprec
  have hdiv := (ofNat_contains beta).divPos twoPiE_contains twoPiE_bounds.1 prec
  have hdivPos : 0 < (divPos (ofNat beta) twoPiE prec).lo := by
    by_contra hle
    have h0 : (log (divPos (ofNat beta) twoPiE prec) prec).lo = 0 := by
      unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
    linarith
  have hden := hdiv.log hdivPos prec
  have hdenRealPos : 0 < Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) :=
    lt_of_lt_of_le (by exact_mod_cast hdenPos) hden.1
  unfold RedCostModel.d4fInterval d4fReal
  rw [ite_eq_right (not_le.mpr hdenPos), ite_eq_right (not_le.mpr hdenRealPos)]
  have hnum := (logRat_contains (4 / 3) (by norm_num) prec).scaleNonneg (Nat.cast_nonneg beta)
  have hq := hnum.divPos hden hdenPos prec
  refine ⟨?_, ?_⟩
  · simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le (le_max_left _ _) (le_max_of_le_right (by simpa [Rat.cast_div, Rat.cast_ofNat] using hq.1))
  · simp only [Rat.cast_max, Rat.cast_zero]
    exact max_le (le_max_left _ _) (le_max_of_le_right (by simpa [Rat.cast_div, Rat.cast_ofNat] using hq.2))

theorem log2ProgressiveC_contains (a : ℚ) (ha : |(a : ℝ)| ≤ 100) (prec : ℕ := defaultPrec)
    (hdenomPos : 0 < (sub (point 1) (pow2 (point (-a)) prec)).lo) :
    (RedCostModel.log2ProgressiveC a prec).Contains
      (-(Real.log (1 - (2 : ℝ) ^ (-(a : ℝ))) / Real.log 2)) := by
  unfold RedCostModel.log2ProgressiveC
  have hna : |((-a : ℚ) : ℝ)| ≤ 100 := by simpa [abs_neg] using ha
  have hmb := mulRound_point_ln2_abs_le hna prec
  have hp := (point_contains (-a)).pow2 prec hmb.1 hmb.2
  have hd := (point_contains 1).sub hp
  have hl := hd.log2 hdenomPos prec
  simpa [Rat.cast_one, Rat.cast_neg] using hl.neg

theorem log2ProgressiveCModel_eq (model : RedCostModel)
    (hmodel : model = .Kyber ∨ model = .GJ21 ∨ model = .MATZOV ∨ model = .BGJ15_Stream ∨
      model = .G6K ∨ model = .ChaLoy21_d4f ∨ model = .BCSS23_d4f ∨ model = .AGPS20_G ∨
      model = .AGPS20_GE19 ∨ model = .Jaq24_3D ∨ model = .Jaq24_2D ∨ model = .Duc22 ∨ model = .SubSieve) (prec : ℕ) :
    RedCostModel.log2ProgressiveCModel model prec =
      RedCostModel.log2ProgressiveC (RedCostModel.nnParams model).1 prec := by
  unfold RedCostModel.log2ProgressiveCModel
  by_cases hp : prec = defaultPrec
  · subst hp
    simp only [beq_self_eq_true, ↓reduceIte]
    rcases hmodel with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp [hp]

theorem log2CheNgu12_contains {beta : ℕ} (hbeta : 1 ≤ beta) (d : ℕ) (prec : ℕ := defaultPrec) :
    (RedCostModel.log2CheNgu12 beta d prec).Contains (log2CostReal .CheNgu12 beta d) := by
  unfold RedCostModel.log2CheNgu12 log2CostReal
  have hbPos : 0 < (ofNat beta).lo := by
    simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < beta))
  have hlogB := (ofNat_contains beta).log hbPos prec
  have hc1 := (point_contains (270188776350190 / 1000000000000000)).mulRound
    ((ofNat_contains beta).mulRound hlogB prec) prec
  have hc2 := point_contains (-(10192050451318417 / 10000000000000000) * (beta : ℚ) +
    1610253135200765 / 100000000000000)
  have hc3 := (ofNat_contains 100).log2 (by norm_num [ofNat, point]) prec
  have hrepPos : 0 < (ofNat (svpRepeat beta d)).lo := by
    simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by unfold svpRepeat; split_ifs <;> omega))
  have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
  have hsvp := (hc1.add hc2).add (hc3.add hrep)
  have hsvp' : (add (add (mulRound (point (270188776350190 / 1000000000000000))
        (mulRound (ofNat beta) (log (ofNat beta) prec) prec) prec)
      (point (-(10192050451318417 / 10000000000000000) * (beta : ℚ) +
        1610253135200765 / 100000000000000)))
      (add (log2 (ofNat 100) prec) (log2 (ofNat (svpRepeat beta d)) prec))).Contains
      ((270188776350190 / 1000000000000000 : ℝ) * (beta : ℝ) * Real.log (beta : ℝ)
        - (10192050451318417 / 10000000000000000 : ℝ) * (beta : ℝ)
        + (1610253135200765 / 100000000000000 : ℝ)
        + Real.log (100 : ℝ) / Real.log 2
        + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
    convert hsvp using 1
    push_cast; ring
  exact log2Add_contains (log2LLL_contains d prec) hsvp' prec

/-- **Universal Soundness Theorem for ALL 10 Lattice Reduction Cost Models**:
For EVERY `RedCostModel` (`ADPS16 classical/quantum/paranoid`, `ChaLoy21`, `BDGL16`,
`LaaMosPol14`, `CheNgu12`, `ABFKSW20`, `ABLR21`, `Kyber`, `GJ21`, `MATZOV`),
every `beta ≥ 20`, every `d : ℕ`, and every `prec ≥ 10` passing `model.progCGuard prec`,
`(model.log2Cost beta d prec).Contains (log2CostReal model beta d)` holds! -/
theorem log2Cost_contains (model : RedCostModel) {beta d prec : ℕ}
    (hbeta : 20 ≤ beta) (hprec : 10 ≤ prec) (hguard : model.progCGuard prec = true) :
    (model.log2Cost beta d prec).Contains (log2CostReal model beta d) := by
  have hbPos : 0 < (ofNat beta).lo := by
    simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < beta))
  have hrepPos : 0 < (ofNat (svpRepeat beta d)).lo := by
    simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by unfold svpRepeat; split_ifs <;> omega))
  cases model with
  | ADPS16 mode =>
    cases mode
    · exact log2Cost_coreSVP_contains (.ADPS16 .classical) (Or.inl rfl) beta d prec
    · exact log2Cost_coreSVP_contains (.ADPS16 .quantum) (Or.inr (Or.inl rfl)) beta d prec
    · exact log2Cost_coreSVP_contains (.ADPS16 .paranoid) (Or.inr (Or.inr (Or.inl rfl))) beta d prec
  | ChaLoy21 =>
    exact log2Cost_coreSVP_contains .ChaLoy21 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) beta d prec
  | BCSS23 =>
    exact log2Cost_coreSVP_contains .BCSS23 (Or.inr (Or.inr (Or.inr (Or.inr rfl)))) beta d prec
  | BDGL16 =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((292 / 1000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((292 / 1000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((292 / 1000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | LaaMosPol14 =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((265 / 1000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((265 / 1000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((265 / 1000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | HK3Sieve =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((3588 / 10000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((3588 / 10000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((3588 / 10000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | HK4Sieve =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((3962 / 10000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((3962 / 10000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((3962 / 10000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | CL23_C3 =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((3240 / 10000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((3240 / 10000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((3240 / 10000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | CL23_C4 =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((3520 / 10000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((3520 / 10000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((3520 / 10000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | Q3Sieve =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((2846 / 10000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((2846 / 10000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((2846 / 10000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | CL23_Q4_opt =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((3120 / 10000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((3120 / 10000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((3120 / 10000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | CL23_Q4 =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((3276 / 10000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((3276 / 10000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((3276 / 10000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | GDD26 =>
    unfold RedCostModel.log2Cost log2CostReal
    have hp := point_contains ((4130 / 10000 : ℚ) * (beta : ℚ) + 164 / 10)
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    have hsvp : (add (point ((4130 / 10000 : ℚ) * (beta : ℚ) + 164 / 10))
        (log2 (ofNat (svpRepeat beta d)) prec)).Contains
        ((4130 / 10000 : ℝ) * (beta : ℝ) + 164 / 10 + Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
      convert hp.add hrep using 1; push_cast; ring
    exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | CheNgu12 =>
    exact log2CheNgu12_contains (by omega) d prec
  | ABFKSW20 =>
    unfold RedCostModel.log2Cost log2CostReal
    dsimp only
    have hlog2B := (ofNat_contains beta).log2 hbPos prec
    have hbLogB := (ofNat_contains beta).mulRound hlog2B prec
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    by_cases hcond : 3 * beta ≥ 2 * d ∨ beta ≤ 92
    · have hb_true : (decide (3 * beta ≥ 2 * d) || decide (beta ≤ 92)) = true := by
        rcases hcond with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [ite_eq_left hb_true, ite_eq_left hcond]
      have h1 := (point_contains (1839 / 10000)).mulRound hbLogB prec
      have h2 := point_contains (-(995 / 1000) * (beta : ℚ) + 1625 / 100 + 6)
      have hbase := h1.add h2
      have hsvp : (add (add (mulRound (point (1839 / 10000)) (mulRound (ofNat beta) (log2 (ofNat beta) prec) prec) prec)
          (point (-(995 / 1000) * (beta : ℚ) + 1625 / 100 + 6)))
          (log2 (ofNat (svpRepeat beta d)) prec)).Contains
          ((1839 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
            (995 / 1000 : ℝ) * (beta : ℝ) + (1625 / 100 : ℝ) + 6 +
            Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
        convert hbase.add hrep using 1; push_cast; ring
      exact log2Add_contains (log2LLL_contains d prec) hsvp prec
    · have hb_false : (decide (3 * beta ≥ 2 * d) || decide (beta ≤ 92)) = false := by
        push Not at hcond; simp [show ¬ 3 * beta ≥ 2 * d by omega, show ¬ beta ≤ 92 by omega]
      rw [ite_eq_right (by rw [hb_false]; decide), ite_eq_right hcond]
      have h1 := (point_contains (125 / 1000)).mulRound hbLogB prec
      have h2 := point_contains (-(547 / 1000) * (beta : ℚ) + 104 / 10 + 6)
      have hbase := h1.add h2
      have hsvp : (add (add (mulRound (point (125 / 1000)) (mulRound (ofNat beta) (log2 (ofNat beta) prec) prec) prec)
          (point (-(547 / 1000) * (beta : ℚ) + 104 / 10 + 6)))
          (log2 (ofNat (svpRepeat beta d)) prec)).Contains
          ((125 / 1000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
            (547 / 1000 : ℝ) * (beta : ℝ) + (104 / 10 : ℝ) + 6 +
            Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
        convert hbase.add hrep using 1; push_cast; ring
      exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | ABLR21 =>
    unfold RedCostModel.log2Cost log2CostReal
    dsimp only
    have hlog2B := (ofNat_contains beta).log2 hbPos prec
    have hbLogB := (ofNat_contains beta).mulRound hlog2B prec
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    by_cases hcond : 3 * beta ≥ 2 * d ∨ beta ≤ 97
    · have hb_true : (decide (3 * beta ≥ 2 * d) || decide (beta ≤ 97)) = true := by
        rcases hcond with h1 | h2
        · simp [h1]
        · simp [h2]
      rw [ite_eq_left hb_true, ite_eq_left hcond]
      have h1 := (point_contains (1839 / 10000)).mulRound hbLogB prec
      have h2 := point_contains (-(1077 / 1000) * (beta : ℚ) + 2912 / 100 + 6)
      have hbase := h1.add h2
      have hsvp : (add (add (mulRound (point (1839 / 10000)) (mulRound (ofNat beta) (log2 (ofNat beta) prec) prec) prec)
          (point (-(1077 / 1000) * (beta : ℚ) + 2912 / 100 + 6)))
          (log2 (ofNat (svpRepeat beta d)) prec)).Contains
          ((1839 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
            (1077 / 1000 : ℝ) * (beta : ℝ) + (2912 / 100 : ℝ) + 6 +
            Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
        convert hbase.add hrep using 1; push_cast; ring
      exact log2Add_contains (log2LLL_contains d prec) hsvp prec
    · have hb_false : (decide (3 * beta ≥ 2 * d) || decide (beta ≤ 97)) = false := by
        push Not at hcond; simp [show ¬ 3 * beta ≥ 2 * d by omega, show ¬ beta ≤ 97 by omega]
      rw [ite_eq_right (by rw [hb_false]; decide), ite_eq_right hcond]
      have h1 := (point_contains (1250 / 10000)).mulRound hbLogB prec
      have h2 := point_contains (-(654 / 1000) * (beta : ℚ) + 2584 / 100 + 6)
      have hbase := h1.add h2
      have hsvp : (add (add (mulRound (point (1250 / 10000)) (mulRound (ofNat beta) (log2 (ofNat beta) prec) prec) prec)
          (point (-(654 / 1000) * (beta : ℚ) + 2584 / 100 + 6)))
          (log2 (ofNat (svpRepeat beta d)) prec)).Contains
          ((1250 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
            (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ) + 6 +
            Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2) := by
        convert hbase.add hrep using 1; push_cast; ring
      exact log2Add_contains (log2LLL_contains d prec) hsvp prec
  | QEnum maxDepthOpt =>
    unfold RedCostModel.log2Cost log2CostReal
    dsimp only
    have hlog2B := (ofNat_contains beta).log2 hbPos prec
    have hbLogB := (ofNat_contains beta).mulRound hlog2B prec
    have hrep := (ofNat_contains (svpRepeat beta d)).log2 hrepPos prec
    set treeI : Interval :=
      if (decide (3 * beta ≥ 2 * d) || decide (beta ≤ 97)) = true then
        add (mulRound (point (1839 / 10000)) (mulRound (ofNat beta) (log2 (ofNat beta) prec) prec) prec)
          (point (-(1077 / 1000) * (beta : ℚ) + 2912 / 100))
      else
        add (mulRound (point (1250 / 10000)) (mulRound (ofNat beta) (log2 (ofNat beta) prec) prec) prec)
          (point (-(654 / 1000) * (beta : ℚ) + 2584 / 100))
    set treeR : ℝ :=
      if 3 * beta ≥ 2 * d ∨ beta ≤ 97 then
        (1839 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
          (1077 / 1000 : ℝ) * (beta : ℝ) + (2912 / 100 : ℝ)
      else
        (1250 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
          (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ)
    have htree : treeI.Contains treeR := by
      dsimp only [treeI, treeR]
      by_cases hcond : 3 * beta ≥ 2 * d ∨ beta ≤ 97
      · have hb_true : (decide (3 * beta ≥ 2 * d) || decide (beta ≤ 97)) = true := by
          rcases hcond with h1 | h2
          · simp [h1]
          · simp [h2]
        rw [ite_eq_left hb_true, ite_eq_left hcond]
        convert ((point_contains (1839 / 10000)).mulRound hbLogB prec).add
          (point_contains (-(1077 / 1000) * (beta : ℚ) + 2912 / 100)) using 1
        push_cast; ring
      · have hb_false : (decide (3 * beta ≥ 2 * d) || decide (beta ≤ 97)) = false := by
          push Not at hcond; simp [show ¬ 3 * beta ≥ 2 * d by omega, show ¬ beta ≤ 97 by omega]
        rw [ite_eq_right (by rw [hb_false]; decide), ite_eq_right hcond]
        convert ((point_contains (1250 / 10000)).mulRound hbLogB prec).add
          (point_contains (-(654 / 1000) * (beta : ℚ) + 2584 / 100)) using 1
        push_cast; ring
    have htreeB := htree.add hlog2B
    have hhalf := htreeB.scaleNonneg (by norm_num : (0 : ℚ) ≤ 1 / 2)
    clear hguard
    cases maxDepthOpt with
    | none =>
      have hqCore : (scaleNonneg (1 / 2) (add treeI (log2 (ofNat beta) prec))).Contains
          ((1 / 2 : ℝ) * (treeR + Real.log (beta : ℝ) / Real.log 2)) := by
        simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hhalf
      have hsvp := (hqCore.add (point_contains 12)).add hrep
      exact log2Add_contains (log2LLL_contains d prec) (by simpa [Rat.cast_ofNat] using hsvp) prec
    | some dLim =>
      have hsplit := htreeB.sub (ofNat_contains dLim)
      have hqCore : (⟨max (scaleNonneg (1 / 2) (add treeI (log2 (ofNat beta) prec))).lo
          (sub (add treeI (log2 (ofNat beta) prec)) (ofNat dLim)).lo,
         max (scaleNonneg (1 / 2) (add treeI (log2 (ofNat beta) prec))).hi
          (sub (add treeI (log2 (ofNat beta) prec)) (ofNat dLim)).hi⟩ : Interval).Contains
          (max ((1 / 2 : ℝ) * (treeR + Real.log (beta : ℝ) / Real.log 2))
            ((treeR + Real.log (beta : ℝ) / Real.log 2) - (dLim : ℝ))) := by
        refine ⟨?_, ?_⟩
        · simp only [Rat.cast_max]
          exact max_le (le_max_of_le_left (by simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hhalf.1))
            (le_max_of_le_right hsplit.1)
        · simp only [Rat.cast_max]
          exact max_le (le_max_of_le_left (by simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hhalf.2))
            (le_max_of_le_right hsplit.2)
      have hsvp := (hqCore.add (point_contains 12)).add hrep
      exact log2Add_contains (log2LLL_contains d prec) (by simpa [Rat.cast_ofNat] using hsvp) prec
  | Kyber =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .Kyber (Or.inl rfl) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .Kyber).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .Kyber).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .Kyber).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .Kyber).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .Kyber).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | GJ21 =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .GJ21 (Or.inr (Or.inl rfl)) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .GJ21).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .GJ21).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .GJ21).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .GJ21).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .GJ21).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | MATZOV =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .MATZOV (Or.inr (Or.inr (Or.inl rfl))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .MATZOV).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .MATZOV).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .MATZOV).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .MATZOV).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .MATZOV).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | BGJ15_Stream =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .BGJ15_Stream (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .BGJ15_Stream).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .BGJ15_Stream).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .BGJ15_Stream).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .BGJ15_Stream).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .BGJ15_Stream).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | G6K =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .G6K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .G6K).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .G6K).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .G6K).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .G6K).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .G6K).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | SubSieve =>
    unfold RedCostModel.log2Cost log2CostReal
    dsimp only
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .SubSieve (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .SubSieve).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .SubSieve).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .SubSieve).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub ((d4fInterval_contains hbeta hprec).add (ofNat_contains (RedCostModel.subSieveExtraLift beta)))
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .SubSieve).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .SubSieve).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | ChaLoy21_d4f =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .ChaLoy21_d4f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .ChaLoy21_d4f).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .ChaLoy21_d4f).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .ChaLoy21_d4f).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .ChaLoy21_d4f).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .ChaLoy21_d4f).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | BCSS23_d4f =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .BCSS23_d4f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .BCSS23_d4f).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .BCSS23_d4f).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .BCSS23_d4f).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .BCSS23_d4f).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .BCSS23_d4f).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | AGPS20_G =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .AGPS20_G (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .AGPS20_G).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .AGPS20_G).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .AGPS20_G).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .AGPS20_G).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .AGPS20_G).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | AGPS20_GE19 =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .AGPS20_GE19 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .AGPS20_GE19).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .AGPS20_GE19).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .AGPS20_GE19).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by
      simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .AGPS20_GE19).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .AGPS20_GE19).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | Jaq24_3D =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .Jaq24_3D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .Jaq24_3D).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .Jaq24_3D).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .Jaq24_3D).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .Jaq24_3D).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .Jaq24_3D).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | Jaq24_2D =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .Jaq24_2D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .Jaq24_2D).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .Jaq24_2D).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .Jaq24_2D).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .Jaq24_2D).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .Jaq24_2D).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec
  | Duc22 =>
    unfold RedCostModel.log2Cost log2CostReal
    rw [ite_eq_right (by omega : ¬ beta < 20),
        log2ProgressiveCModel_eq .Duc22 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))) prec]
    have hdenom : 0 < (sub (point 1) (pow2 (point (-(RedCostModel.nnParams .Duc22).1)) prec)).lo :=
      of_decide_eq_true hguard
    have ha : |(((RedCostModel.nnParams .Duc22).1 : ℚ) : ℝ)| ≤ 100 := by
      norm_num [RedCostModel.nnParams]
    have hlog2C := log2ProgressiveC_contains (RedCostModel.nnParams .Duc22).1 ha prec hdenom
    have hcallsPos : 0 < (ofNat (max (d - beta) 1)).lo := by simp [ofNat, point]
    have hlog2Calls := hlog2C.add ((ofNat_contains (max (d - beta) 1)).log2 hcallsPos prec)
    have hbetaEff := (ofNat_contains beta).sub (d4fInterval_contains hbeta hprec)
    have hlog2Gate := hlog2C.add
      (((point_contains (RedCostModel.nnParams .Duc22).1).mulRound hbetaEff prec).add
        (point_contains (RedCostModel.nnParams .Duc22).2))
    exact log2Add_contains (log2LLL_contains d prec) (hlog2Calls.add hlog2Gate) prec

/-! ### Unbounded Block-Interval Enclosures & Analytic Cutoff Soundness -/

/-- **Soundness of `logDeltaBlockInterval`**:
For EVERY `bLo ≤ beta ≤ bHi` with either `(bLo = 40 ∧ bHi = 40)` or `41 ≤ bLo`, and `8 ≤ prec`,
`logDeltaBlockInterval bLo bHi prec` soundly encloses `logDeltaReal beta` in O(1) interval ops! -/
theorem logDeltaBlockInterval_contains {bLo beta bHi prec : ℕ}
    (hvalid : (bLo = 40 ∧ bHi = 40) ∨ 41 ≤ bLo)
    (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) (hprec : 8 ≤ prec) :
    (logDeltaBlockInterval bLo bHi prec).Contains (logDeltaReal beta) := by
  unfold logDeltaBlockInterval
  rcases hvalid with ⟨rfl, rfl⟩ | h41
  · have hb40 : beta = 40 := by omega
    subst hb40
    simp only [le_refl, ↓reduceIte]
    exact logDeltaInterval_contains 40 prec hprec
  · rw [ite_eq_right (by omega : ¬ bLo ≤ 40)]
    by_cases hle : bHi ≤ bLo
    · rw [ite_eq_left hle]
      have hbeq : beta = bLo := by omega
      rw [hbeq]
      exact logDeltaInterval_contains bLo prec hprec
    · rw [ite_eq_right hle]
      have hb40 : ¬ beta ≤ 40 := by omega
      unfold logDeltaReal
      rw [ite_eq_right hb40]
      have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      have h2pieBounds := twoPiE_bounds
      have hpi : (3 : ℝ) < Real.pi := lt_trans (by norm_num) Real.pi_gt_d6
      have hpi' : Real.pi < 3142 / 1000 := lt_trans Real.pi_lt_d6 (by norm_num)
      have he' : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2pieLt : 2 * Real.pi * Real.exp 1 < 18 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
      have hdivPosOfGe41 : ∀ k : ℕ, 41 ≤ k → 0 < (divPos (ofNat k) twoPiE prec).lo := by
        intro k hk41
        have hinvLo : (1 / 20 : ℚ) < (invPos twoPiE prec).lo := by
          unfold Interval.invPos
          rw [ite_eq_left h2pieBounds.1]
          dsimp only [roundOut]
          set effPrec : ℕ := if 0 < frexpExp twoPiE.hi then prec + (frexpExp twoPiE.hi).toNat else prec
          have heff : 8 ≤ effPrec := by dsimp only [effPrec]; split_ifs <;> omega
          have hpowEff : (256 : ℚ) ≤ ((2 ^ effPrec : ℕ) : ℚ) := by
            exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) heff
          have hinvEff : 1 / ((2 ^ effPrec : ℕ) : ℚ) ≤ 1 / 256 :=
            (one_div_le_one_div (by positivity) (by norm_num)).mpr hpowEff
          have hraw : (1 / 18 : ℚ) < 1 / twoPiE.hi :=
            (one_div_lt_one_div (by norm_num) (lt_of_lt_of_le h2pieBounds.1 twoPiE_contains.valid)).mpr h2pieBounds.2
          have hf := sub_two_pow_lt_floorDyadic effPrec (1 / twoPiE.hi)
          linarith
        have hpowP : (256 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hprec
        have hinvP : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 / 256 :=
          (one_div_le_one_div (by positivity) (by norm_num)).mpr hpowP
        have hkQ : (41 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk41
        have hinvVal : (invPos twoPiE prec).lo ≤ (invPos twoPiE prec).hi :=
          (twoPiE_contains.invPos h2pieBounds.1 prec).valid
        have hmulLo : (2 : ℚ) < (mul (ofNat k) (invPos twoPiE prec)).lo := by
          rw [mul_of_nonneg (by dsimp [ofNat, point]; linarith) (by linarith)]
          dsimp only [ofNat, point]
          nlinarith
        unfold divPos mulRound; dsimp only [roundOut]
        have hf := sub_two_pow_lt_floorDyadic prec (mul (ofNat k) (invPos twoPiE prec)).lo
        linarith
      have hloDivPos : 0 < (divPos (ofNat bLo) twoPiE prec).lo := hdivPosOfGe41 bLo h41
      have hhiDivPos : 0 < (divPos (ofNat bHi) twoPiE prec).lo := hdivPosOfGe41 bHi (by omega)
      have hloNum := ((ofNat_contains bLo).divPos twoPiE_contains h2pieBounds.1 prec).log hloDivPos prec
      have hdenHiPos : 0 < (ofNat (2 * (bHi - 1))).lo := by
        simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < 2 * (bHi - 1)))
      have hloC := hloNum.divPos (ofNat_contains (2 * (bHi - 1))) hdenHiPos prec
      have hhiT1 := ((ofNat_contains bHi).divPos twoPiE_contains h2pieBounds.1 prec).log hhiDivPos prec
      have hpiHiPos : 0 < (mulRound pi (ofNat bHi) prec).lo := by
        have hpowP : (256 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hprec
        have hinvP : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 / 256 :=
          (one_div_le_one_div (by positivity) (by norm_num)).mpr hpowP
        have hbQ : (41 : ℚ) ≤ (bHi : ℚ) := by exact_mod_cast (show 41 ≤ bHi by omega)
        have hpiLo : (3 : ℚ) < pi.lo := by norm_num [pi]
        have hpiVal : pi.lo ≤ pi.hi := pi_contains.valid
        have hmulLo : (100 : ℚ) < (mul pi (ofNat bHi)).lo := by
          rw [mul_of_nonneg (by linarith) (by dsimp [ofNat, point]; linarith)]
          dsimp only [ofNat, point]
          nlinarith
        unfold mulRound; dsimp only [roundOut]
        have hf := sub_two_pow_lt_floorDyadic prec (mul pi (ofNat bHi)).lo
        linarith
      have hbLoPosQ : 0 < (ofNat bLo).lo := by
        simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < bLo))
      have hhiT2 := ((pi_contains.mulRound (ofNat_contains bHi) prec).log hpiHiPos prec).divPos
        (ofNat_contains bLo) hbLoPosQ prec
      have hdenLoPos : 0 < (ofNat (2 * (bLo - 1))).lo := by
        simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < 2 * (bLo - 1)))
      have hhiC := (hhiT1.add hhiT2).divPos (ofNat_contains (2 * (bLo - 1))) hdenLoPos prec
      have hbLoR : (41 : ℝ) ≤ (bLo : ℝ) := by exact_mod_cast h41
      have hloR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
      have hhiR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hhi
      have hbLoPosR : (0 : ℝ) < (bLo : ℝ) := by linarith
      have hbetaPosR : (0 : ℝ) < (beta : ℝ) := by linarith
      have hlog1Lo : Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
          Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hloR (le_of_lt h2piePos))
      have hlog1Hi : Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
          Real.log ((bHi : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hhiR (le_of_lt h2piePos))
      have hlog1Pos : 0 ≤ Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        Real.log_nonneg (by rw [one_le_div h2piePos]; linarith)
      have hlog2Pos : 0 ≤ Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ) :=
        div_nonneg (Real.log_nonneg (by nlinarith)) (le_of_lt hbetaPosR)
      have hlog2Hi : Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ) ≤
          Real.log (Real.pi * (bHi : ℝ)) / (bLo : ℝ) := by
        have hnum : Real.log (Real.pi * (beta : ℝ)) ≤ Real.log (Real.pi * (bHi : ℝ)) :=
          Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_left hhiR (le_of_lt Real.pi_pos))
        exact le_trans (div_le_div_of_nonneg_right hnum (le_of_lt hbetaPosR))
          (div_le_div_of_nonneg_left (Real.log_nonneg (by nlinarith)) hbLoPosR hloR)
      have hdenLoLe : (2 * ((bLo - 1 : ℕ) : ℝ)) ≤ 2 * ((beta - 1 : ℕ) : ℝ) := by
        have : bLo - 1 ≤ beta - 1 := by omega
        have hR : ((bLo - 1 : ℕ) : ℝ) ≤ ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hdenHiLe : 2 * ((beta - 1 : ℕ) : ℝ) ≤ 2 * ((bHi - 1 : ℕ) : ℝ) := by
        have : beta - 1 ≤ bHi - 1 := by omega
        have hR : ((beta - 1 : ℕ) : ℝ) ≤ ((bHi - 1 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hdenLoPosR : (0 : ℝ) < 2 * ((bLo - 1 : ℕ) : ℝ) := by
        have : 1 ≤ bLo - 1 := by omega
        positivity
      have hdenBetaPosR : (0 : ℝ) < 2 * ((beta - 1 : ℕ) : ℝ) := by
        have : 1 ≤ beta - 1 := by omega
        positivity
      have hrealLo : Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) / ((2 * (bHi - 1) : ℕ) : ℝ) ≤
          (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
            Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ)) / (2 * ((beta - 1 : ℕ) : ℝ)) := by
        have h1 : Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) / (2 * ((bHi - 1 : ℕ) : ℝ)) ≤
            Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) / (2 * ((beta - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left hlog1Pos hdenBetaPosR hdenHiLe
        have h2 : Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) / (2 * ((beta - 1 : ℕ) : ℝ)) ≤
            (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
              Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ)) / (2 * ((beta - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hdenBetaPosR)
        have hcast : ((2 * (bHi - 1) : ℕ) : ℝ) = 2 * ((bHi - 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]; exact le_trans h1 h2
      have hrealHi : (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
            Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ)) / (2 * ((beta - 1 : ℕ) : ℝ)) ≤
          (Real.log ((bHi : ℝ) / (2 * Real.pi * Real.exp 1)) +
            Real.log (Real.pi * (bHi : ℝ)) / (bLo : ℝ)) / ((2 * (bLo - 1) : ℕ) : ℝ) := by
        have h1 : (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
              Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ)) / (2 * ((beta - 1 : ℕ) : ℝ)) ≤
            (Real.log ((bHi : ℝ) / (2 * Real.pi * Real.exp 1)) +
              Real.log (Real.pi * (bHi : ℝ)) / (bLo : ℝ)) / (2 * ((beta - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hdenBetaPosR)
        have h2 : (Real.log ((bHi : ℝ) / (2 * Real.pi * Real.exp 1)) +
              Real.log (Real.pi * (bHi : ℝ)) / (bLo : ℝ)) / (2 * ((beta - 1 : ℕ) : ℝ)) ≤
            (Real.log ((bHi : ℝ) / (2 * Real.pi * Real.exp 1)) +
              Real.log (Real.pi * (bHi : ℝ)) / (bLo : ℝ)) / (2 * ((bLo - 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_left (by linarith) hdenLoPosR hdenLoLe
        have hcast : ((2 * (bLo - 1) : ℕ) : ℝ) = 2 * ((bLo - 1 : ℕ) : ℝ) := by push_cast; ring
        rw [hcast]; exact le_trans h1 h2
      constructor
      · exact le_trans hloC.1 hrealLo
      · simp only [Rat.cast_max]
        exact le_trans (le_trans hrealHi hhiC.2) (le_max_right _ _)

private theorem le_log2AddReal_right_red (a b : ℝ) : b ≤ log2AddReal a b := by
  unfold log2AddReal
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hln2]
  have h2 : (2 : ℝ) ^ b ≤ (2 : ℝ) ^ a + (2 : ℝ) ^ b := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) a]
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos (by norm_num) b) h2
  rwa [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hlog

/-- **Universal Unconditional Linear Lower Bound on `log2CostReal`**:
For EVERY sieve/Core-SVP model (`0 < model.linearSlopeLower`), EVERY `beta ≥ 40`, and
EVERY `d : ℕ`, `(model.linearSlopeLower : ℝ) * (beta : ℝ) ≤ log2CostReal model beta d`! -/
theorem log2CostReal_ge_linearSlope {model : RedCostModel}
    (hpos : 0 < model.linearSlopeLower) {beta : ℕ} (h40 : 40 ≤ beta) (d : ℕ) :
    (model.linearSlopeLower : ℝ) * (beta : ℝ) ≤ log2CostReal model beta d := by
  have hrepGe1 : (1 : ℝ) ≤ ((svpRepeat beta d : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ svpRepeat beta d by unfold svpRepeat; split_ifs <;> omega)
  have hlogRepNn : 0 ≤ Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hrepGe1) (Real.log_nonneg (by norm_num))
  -- Helper for `Kyber`/`GJ21`/`MATZOV`: `d4fReal beta ≤ (3 / 8) * beta` for `beta ≥ 40`
  have hd4fBound : d4fReal beta ≤ (3 / 8 : ℝ) * (beta : ℝ) := by
    unfold d4fReal
    have hb40R : (40 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast h40
    have hpi : Real.pi < 3142 / 1000 := lt_trans Real.pi_lt_d6 (by norm_num)
    have he : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have heLo : (2718 / 1000 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have h2pieLt : 2 * Real.pi * Real.exp 1 < 171 / 10 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
    have hratio : (233 / 100 : ℝ) < (beta : ℝ) / (2 * Real.pi * Real.exp 1) := by
      rw [lt_div_iff₀ h2piePos]; linarith
    -- `(233/100)^5 > 68.6 > 54.7 > (2719/1000)^4 > exp(4)`, so `4/5 < log(beta/(2πe))`!
    have hlogDenGt : (4 / 5 : ℝ) < Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) := by
      have hexp4 : Real.exp 4 < ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) ^ (5 : ℕ) := by
        have h1 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        have h2 : (Real.exp 1) ^ (4 : ℕ) < (2719 / 1000 : ℝ) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ he (le_of_lt (Real.exp_pos 1)) (by norm_num)
        have h3 : (2719 / 1000 : ℝ) ^ (4 : ℕ) < (233 / 100 : ℝ) ^ (5 : ℕ) := by norm_num
        have h4 : (233 / 100 : ℝ) ^ (5 : ℕ) < ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) ^ (5 : ℕ) :=
          pow_lt_pow_left₀ hratio (by norm_num) (by norm_num)
        linarith
      have hlog5 := Real.log_lt_log (Real.exp_pos 4) hexp4
      rw [Real.log_exp, Real.log_pow] at hlog5
      linarith
    -- `(4/3)^10 = 17.757 < (2718/1000)^3 < exp(3)`, so `log(4/3) < 3/10`!
    have hlog43Lt : Real.log (4 / 3 : ℝ) < 3 / 10 := by
      have hpow : (4 / 3 : ℝ) ^ (10 : ℕ) < Real.exp 3 := by
        have h1 : Real.exp 3 = (Real.exp 1) ^ (3 : ℕ) := by
          rw [← Real.exp_nat_mul]; norm_num
        have h2 : (2718 / 1000 : ℝ) ^ (3 : ℕ) < (Real.exp 1) ^ (3 : ℕ) :=
          pow_lt_pow_left₀ heLo (by norm_num) (by norm_num)
        have h3 : (4 / 3 : ℝ) ^ (10 : ℕ) < (2718 / 1000 : ℝ) ^ (3 : ℕ) := by norm_num
        linarith
      have hlog10 := Real.log_lt_log (by positivity) hpow
      rw [Real.log_pow, Real.log_exp] at hlog10
      linarith
    rw [ite_eq_right (not_le.mpr (lt_trans (by norm_num) hlogDenGt))]
    have hqLe : (beta : ℝ) * Real.log (4 / 3) / Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
        (3 / 8 : ℝ) * (beta : ℝ) := by
      rw [div_le_iff₀ (lt_trans (by norm_num) hlogDenGt)]
      have h1 : (beta : ℝ) * Real.log (4 / 3) ≤ (beta : ℝ) * (3 / 10) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlog43Lt) (by positivity)
      have h2 : (3 / 8 : ℝ) * (beta : ℝ) * (4 / 5) ≤
          (3 / 8 : ℝ) * (beta : ℝ) * Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hlogDenGt) (by positivity)
      linarith
    exact max_le (by positivity) hqLe
  -- Helper for `log2C ≥ 0` for `a > 0`:
  have hlog2C_nn : ∀ a : ℚ, 0 < (a : ℝ) → 0 ≤ -(Real.log (1 - (2 : ℝ) ^ (-(a : ℝ))) / Real.log 2) := by
    intro a ha
    have hpPos : 0 < (2 : ℝ) ^ (-(a : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    have hpLt1 : (2 : ℝ) ^ (-(a : ℝ)) < 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) (show -(a : ℝ) < 0 by linarith)
      simpa using this
    have hlogNeg : Real.log (1 - (2 : ℝ) ^ (-(a : ℝ))) ≤ 0 :=
      Real.log_nonpos (by linarith) (by linarith)
    have hdivNeg : Real.log (1 - (2 : ℝ) ^ (-(a : ℝ))) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hlogNeg (Real.log_nonneg (by norm_num))
    linarith
  have hnnHelper : ∀ (a b : ℚ), (29 / 100 : ℝ) ≤ (a : ℝ) → (0 : ℝ) ≤ (b : ℝ) →
      (18 / 100 : ℝ) * (beta : ℝ) ≤
        let log2C := -(Real.log (1 - (2 : ℝ) ^ (-(a : ℝ))) / Real.log 2)
        let lll := 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2)
        let calls := max (d - beta) 1
        let log2Calls := log2C + Real.log (calls : ℝ) / Real.log 2
        let betaEff := (beta : ℝ) - d4fReal beta
        let log2Gate := log2C + ((a : ℝ) * betaEff + (b : ℝ))
        log2AddReal lll (log2Calls + log2Gate) := by
    intro a b haLo hbNn
    dsimp only
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hcNn := hlog2C_nn a (by linarith)
    have hcallsNn : 0 ≤ Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) (Real.log_nonneg (by norm_num))
    have hbetaEffGe : (5 / 8 : ℝ) * (beta : ℝ) ≤ (beta : ℝ) - d4fReal beta := by linarith
    have haMul : (29 / 100 : ℝ) * ((5 / 8 : ℝ) * (beta : ℝ)) ≤ (a : ℝ) * ((beta : ℝ) - d4fReal beta) := by
      have h1 : (29 / 100 : ℝ) * ((5 / 8 : ℝ) * (beta : ℝ)) ≤ (29 / 100 : ℝ) * ((beta : ℝ) - d4fReal beta) :=
        mul_le_mul_of_nonneg_left hbetaEffGe (by norm_num)
      have h2 : (29 / 100 : ℝ) * ((beta : ℝ) - d4fReal beta) ≤ (a : ℝ) * ((beta : ℝ) - d4fReal beta) :=
        mul_le_mul_of_nonneg_right haLo (by linarith)
      linarith
    linarith
  cases model with
  | ADPS16 mode =>
    cases mode <;> simp only [RedCostModel.linearSlopeLower, log2CostReal] <;> push_cast <;> linarith
  | ChaLoy21 =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]; push_cast; linarith
  | BCSS23 =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]; push_cast; linarith
  | BDGL16 =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | LaaMosPol14 =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | HK3Sieve =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | HK4Sieve =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | CL23_C3 =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | CL23_C4 =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | Q3Sieve =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | CL23_Q4_opt =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | CL23_Q4 =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | GDD26 =>
    simp only [RedCostModel.linearSlopeLower, log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    push_cast; linarith
  | BGJ15_Stream =>
    have h18 : (((RedCostModel.BGJ15_Stream).linearSlopeLower : ℚ) : ℝ) = (18 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h18]
    exact hnnHelper (RedCostModel.nnParams .BGJ15_Stream).1 (RedCostModel.nnParams .BGJ15_Stream).2
      (by norm_num [RedCostModel.nnParams]) (by norm_num [RedCostModel.nnParams])
  | G6K =>
    have h18 : (((RedCostModel.G6K).linearSlopeLower : ℚ) : ℝ) = (18 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h18]
    exact hnnHelper (RedCostModel.nnParams .G6K).1 (RedCostModel.nnParams .G6K).2
      (by norm_num [RedCostModel.nnParams]) (by norm_num [RedCostModel.nnParams])
  | SubSieve =>
    have h18 : (((RedCostModel.SubSieve).linearSlopeLower : ℚ) : ℝ) = (18 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h18]
    simp only [log2CostReal, RedCostModel.nnParams]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hcNn := hlog2C_nn (2920 / 10000) (by norm_num)
    have hcallsNn : 0 ≤ Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) (Real.log_nonneg (by norm_num))
    have hextraLe : (RedCostModel.subSieveExtraLift beta : ℝ) ≤ 12 := by
      exact_mod_cast (Nat.min_le_left 12 (beta / 16))
    have hbetaEffGe : (5 / 8 : ℝ) * (beta : ℝ) - 12 ≤ (beta : ℝ) - (d4fReal beta + (RedCostModel.subSieveExtraLift beta : ℝ)) := by linarith
    push_cast at hcNn hcallsNn ⊢
    linarith
  | Jaq24_3D =>
    have h18 : (((RedCostModel.Jaq24_3D).linearSlopeLower : ℚ) : ℝ) = (18 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h18]
    exact hnnHelper (RedCostModel.nnParams .Jaq24_3D).1 (RedCostModel.nnParams .Jaq24_3D).2
      (by norm_num [RedCostModel.nnParams]) (by norm_num [RedCostModel.nnParams])
  | Jaq24_2D =>
    have h19 : (((RedCostModel.Jaq24_2D).linearSlopeLower : ℚ) : ℝ) = (19 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h19]
    simp only [log2CostReal, RedCostModel.nnParams]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hcNn := hlog2C_nn (3113 / 10000) (by norm_num)
    have hcallsNn : 0 ≤ Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) (Real.log_nonneg (by norm_num))
    have hbetaEffGe : (5 / 8 : ℝ) * (beta : ℝ) ≤ (beta : ℝ) - d4fReal beta := by linarith
    push_cast at hcNn hcallsNn ⊢
    linarith
  | Duc22 =>
    have h18 : (((RedCostModel.Duc22).linearSlopeLower : ℚ) : ℝ) = (18 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h18]
    exact hnnHelper (RedCostModel.nnParams .Duc22).1 (RedCostModel.nnParams .Duc22).2
      (by norm_num [RedCostModel.nnParams]) (by norm_num [RedCostModel.nnParams])
  | ChaLoy21_d4f =>
    have h16 : (((RedCostModel.ChaLoy21_d4f).linearSlopeLower : ℚ) : ℝ) = (16 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h16]
    simp only [log2CostReal, RedCostModel.nnParams]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hcNn := hlog2C_nn (257 / 1000) (by norm_num)
    have hcallsNn : 0 ≤ Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) (Real.log_nonneg (by norm_num))
    have hbetaEffGe : (5 / 8 : ℝ) * (beta : ℝ) ≤ (beta : ℝ) - d4fReal beta := by linarith
    push_cast at hcNn hcallsNn ⊢
    linarith
  | BCSS23_d4f =>
    have h159 : (((RedCostModel.BCSS23_d4f).linearSlopeLower : ℚ) : ℝ) = (159 / 1000 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h159]
    simp only [log2CostReal, RedCostModel.nnParams]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hcNn := hlog2C_nn (2563 / 10000) (by norm_num)
    have hcallsNn : 0 ≤ Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) (Real.log_nonneg (by norm_num))
    have hbetaEffGe : (5 / 8 : ℝ) * (beta : ℝ) ≤ (beta : ℝ) - d4fReal beta := by linarith
    push_cast at hcNn hcallsNn ⊢
    linarith
  | AGPS20_G =>
    have h165 : (((RedCostModel.AGPS20_G).linearSlopeLower : ℚ) : ℝ) = (165 / 1000 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h165]
    simp only [log2CostReal, RedCostModel.nnParams]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hcNn := hlog2C_nn (2652 / 10000) (by norm_num)
    have hcallsNn : 0 ≤ Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) (Real.log_nonneg (by norm_num))
    have hbetaEffGe : (5 / 8 : ℝ) * (beta : ℝ) ≤ (beta : ℝ) - d4fReal beta := by linarith
    push_cast at hcNn hcallsNn ⊢
    linarith
  | AGPS20_GE19 =>
    have h175 : (((RedCostModel.AGPS20_GE19).linearSlopeLower : ℚ) : ℝ) = (175 / 1000 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h175]
    simp only [log2CostReal, RedCostModel.nnParams]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hcNn := hlog2C_nn (284 / 1000) (by norm_num)
    have hcallsNn : 0 ≤ Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) (Real.log_nonneg (by norm_num))
    have hbetaEffGe : (5 / 8 : ℝ) * (beta : ℝ) ≤ (beta : ℝ) - d4fReal beta := by linarith
    push_cast at hcNn hcallsNn ⊢
    linarith
  | Kyber =>
    have h18 : (((RedCostModel.Kyber).linearSlopeLower : ℚ) : ℝ) = (18 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h18]
    exact hnnHelper (RedCostModel.nnParams .Kyber).1 (RedCostModel.nnParams .Kyber).2
      (by norm_num [RedCostModel.nnParams]) (by norm_num [RedCostModel.nnParams])
  | GJ21 =>
    have h18 : (((RedCostModel.GJ21).linearSlopeLower : ℚ) : ℝ) = (18 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h18]
    exact hnnHelper (RedCostModel.nnParams .GJ21).1 (RedCostModel.nnParams .GJ21).2
      (by norm_num [RedCostModel.nnParams]) (by norm_num [RedCostModel.nnParams])
  | MATZOV =>
    have h18 : (((RedCostModel.MATZOV).linearSlopeLower : ℚ) : ℝ) = (18 / 100 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h18]
    exact hnnHelper (RedCostModel.nnParams .MATZOV).1 (RedCostModel.nnParams .MATZOV).2
      (by norm_num [RedCostModel.nnParams]) (by norm_num [RedCostModel.nnParams])
  | CheNgu12 =>
    have h05 : (((RedCostModel.CheNgu12).linearSlopeLower : ℚ) : ℝ) = (1 / 20 : ℝ) := by
      norm_num [RedCostModel.linearSlopeLower]
    rw [h05]
    simp only [log2CostReal]
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have he : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hlog100Nn : 0 ≤ Real.log (100 : ℝ) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
    have hb40R : (40 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast h40
    by_cases hb55 : 55 ≤ beta
    · have hb55R : (55 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hb55
      have hexp4 : Real.exp 4 < (beta : ℝ) := by
        have h1 : Real.exp 4 = (Real.exp 1) ^ (4 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : (Real.exp 1) ^ (4 : ℕ) < (2719 / 1000 : ℝ) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        linarith [show (2719 / 1000 : ℝ) ^ (4 : ℕ) < 55 by norm_num]
      have hlog4 : (4 : ℝ) < Real.log (beta : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos 4) hexp4
        rwa [Real.log_exp] at this
      nlinarith
    · have hb54R : (beta : ℝ) ≤ 54 := by exact_mod_cast (show beta ≤ 54 by omega)
      have hexp11 : Real.exp 11 < (beta : ℝ) ^ (3 : ℕ) := by
        have h1 : Real.exp 11 = (Real.exp 1) ^ (11 : ℕ) := by rw [← Real.exp_nat_mul]; norm_num
        have h2 : (Real.exp 1) ^ (11 : ℕ) < (2719 / 1000 : ℝ) ^ (11 : ℕ) :=
          pow_lt_pow_left₀ he (Real.exp_pos 1).le (by norm_num)
        have h3 : (2719 / 1000 : ℝ) ^ (11 : ℕ) < (40 : ℝ) ^ (3 : ℕ) := by norm_num
        have h4 : (40 : ℝ) ^ (3 : ℕ) ≤ (beta : ℝ) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) hb40R 3
        linarith
      have hlog11_3 : (11 / 3 : ℝ) < Real.log (beta : ℝ) := by
        have h3 := Real.log_lt_log (Real.exp_pos 11) hexp11
        rw [Real.log_exp, Real.log_pow] at h3
        push_cast at h3
        linarith
      nlinarith
  | ABFKSW20 | ABLR21 | QEnum _ =>
    simp [RedCostModel.linearSlopeLower] at hpos

/-- **Analytic Unbounded Tail Cutoff Theorem**:
For ANY sieve/Core-SVP model (`0 < model.linearSlopeLower`), ANY `targetBits : ℚ`,
EVERY `beta ≥ model.betaCutoff targetBits`, and EVERY `d : ℕ`:
`(targetBits : ℝ) ≤ log2CostReal model beta d`! -/
theorem log2CostReal_ge_of_ge_betaCutoff {model : RedCostModel}
    (hpos : 0 < model.linearSlopeLower) {targetBits : ℚ} {beta : ℕ}
    (hcut : model.betaCutoff targetBits ≤ beta) (d : ℕ) :
    (targetBits : ℝ) ≤ log2CostReal model beta d := by
  have h40 : 40 ≤ beta := by
    unfold RedCostModel.betaCutoff at hcut
    dsimp only at hcut
    split_ifs at hcut <;> omega
  have hlin := log2CostReal_ge_linearSlope hpos h40 d
  have hcPosR : (0 : ℝ) < (model.linearSlopeLower : ℝ) := by exact_mod_cast hpos
  by_cases ht : targetBits ≤ 0
  · have htR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast ht
    have hnn : (0 : ℝ) ≤ (model.linearSlopeLower : ℝ) * (beta : ℝ) := by positivity
    linarith
  · push Not at ht
    unfold RedCostModel.betaCutoff at hcut
    have hcond : ¬ (model.linearSlopeLower ≤ 0 || targetBits ≤ 0) = true := by
      simp [not_le.mpr hpos, not_le.mpr ht]
    rw [ite_eq_right hcond] at hcut
    have hceilLe : (ratCeil (targetBits / model.linearSlopeLower)).toNat ≤ beta := le_trans (le_max_right _ _) hcut
    have hdivPos : 0 < targetBits / model.linearSlopeLower := div_pos ht hpos
    have hceilPos : 0 ≤ ratCeil (targetBits / model.linearSlopeLower) := by
      have := le_ratCeil (targetBits / model.linearSlopeLower)
      have hq : (0 : ℚ) ≤ (ratCeil (targetBits / model.linearSlopeLower) : ℚ) := by linarith
      exact_mod_cast hq
    have hleQ : targetBits / model.linearSlopeLower ≤ (beta : ℚ) := by
      calc targetBits / model.linearSlopeLower
          ≤ (ratCeil (targetBits / model.linearSlopeLower) : ℚ) := le_ratCeil _
        _ = ((ratCeil (targetBits / model.linearSlopeLower)).toNat : ℚ) := by
            have := Int.toNat_of_nonneg hceilPos
            exact_mod_cast this.symm
        _ ≤ (beta : ℚ) := by exact_mod_cast hceilLe
    have hleR : (targetBits : ℝ) / (model.linearSlopeLower : ℝ) ≤ (beta : ℝ) := by
      exact_mod_cast hleQ
    have hmul : (targetBits : ℝ) ≤ (model.linearSlopeLower : ℝ) * (beta : ℝ) := by
      have := (div_le_iff₀ hcPosR).mp hleR
      linarith
    linarith

/-- Monotonicity of `log2CostReal` in `d` for EVERY model with `0 < model.linearSlopeLower`
(all 10 sieve & Core-SVP models, including `HK3Sieve`). -/
theorem log2CostReal_mono_d_of_linearSlope {model : RedCostModel}
    (hpos : 0 < model.linearSlopeLower) (beta : ℕ) {d1 d2 : ℕ} (hd : d1 ≤ d2) :
    log2CostReal model beta d1 ≤ log2CostReal model beta d2 := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlll : 3 * (Real.log ((max d1 1 : ℕ) : ℝ) / Real.log 2) ≤
      3 * (Real.log ((max d2 1 : ℕ) : ℝ) / Real.log 2) := by
    have h1 : (0 : ℝ) < ((max d1 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < max d1 1 by omega)
    have h2 : ((max d1 1 : ℕ) : ℝ) ≤ ((max d2 1 : ℕ) : ℝ) := by exact_mod_cast (show max d1 1 ≤ max d2 1 by omega)
    have hl := Real.log_le_log h1 h2
    have hdiv := div_le_div_of_nonneg_right hl (le_of_lt hln2Pos)
    linarith
  have hrep : Real.log ((svpRepeat beta d1 : ℕ) : ℝ) / Real.log 2 ≤
      Real.log ((svpRepeat beta d2 : ℕ) : ℝ) / Real.log 2 := by
    have h1 : (0 : ℝ) < ((svpRepeat beta d1 : ℕ) : ℝ) := by
      exact_mod_cast (show 0 < svpRepeat beta d1 by unfold svpRepeat; split_ifs <;> omega)
    have h2 : ((svpRepeat beta d1 : ℕ) : ℝ) ≤ ((svpRepeat beta d2 : ℕ) : ℝ) := by
      exact_mod_cast (show svpRepeat beta d1 ≤ svpRepeat beta d2 by unfold svpRepeat; split_ifs <;> omega)
    exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) (le_of_lt hln2Pos)
  cases model with
  | ADPS16 mode => cases mode <;> exact le_rfl
  | ChaLoy21 => exact le_rfl
  | BCSS23 => exact le_rfl
  | BDGL16 => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | LaaMosPol14 => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | HK3Sieve => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | HK4Sieve => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | Q3Sieve => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | CL23_C3 => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | CL23_C4 => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | CL23_Q4_opt => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | CL23_Q4 => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | GDD26 => exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | Kyber | GJ21 | MATZOV | BGJ15_Stream | G6K | SubSieve | Jaq24_3D | Jaq24_2D | Duc22 | ChaLoy21_d4f | BCSS23_d4f | AGPS20_G | AGPS20_GE19 =>
    have hcalls : Real.log ((max (d1 - beta) 1 : ℕ) : ℝ) / Real.log 2 ≤
        Real.log ((max (d2 - beta) 1 : ℕ) : ℝ) / Real.log 2 := by
      have h1 : (0 : ℝ) < ((max (d1 - beta) 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < max (d1 - beta) 1 by omega)
      have h2 : ((max (d1 - beta) 1 : ℕ) : ℝ) ≤ ((max (d2 - beta) 1 : ℕ) : ℝ) := by
        exact_mod_cast (show max (d1 - beta) 1 ≤ max (d2 - beta) 1 by omega)
      exact div_le_div_of_nonneg_right (Real.log_le_log h1 h2) (le_of_lt hln2Pos)
    exact log2AddReal_mono hlll (add_le_add (add_le_add le_rfl hcalls) le_rfl)
  | CheNgu12 =>
    exact log2AddReal_mono hlll (add_le_add le_rfl hrep)
  | ABFKSW20 | ABLR21 | QEnum _ => simp [RedCostModel.linearSlopeLower] at hpos

/-- **RAM-Bounded Model Feasibility Theorem**:
For any `model : RedCostModel`, blocksize `beta : ℕ`, and non-negative memory ceiling `mLim ≥ 0`,
`model.ramBoundedModel beta (some mLim)` ALWAYS has memory footprint `memExponent * beta ≤ mLim`! -/
theorem ramBoundedModel_mem_fits (model : RedCostModel) (beta : ℕ) {mLim : ℚ} (hm : 0 ≤ mLim) :
    (model.ramBoundedModel beta (some mLim)).memExponent * (beta : ℚ) ≤ mLim := by
  unfold RedCostModel.ramBoundedModel
  dsimp only
  cases model.isQuantum <;> simp only [↓reduceIte, Bool.false_eq_true]
  · split_ifs with h1 h2 h3 h4
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · simp [RedCostModel.memExponent, hm]
  · split_ifs with h1 h2 h3 h4
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · simp [RedCostModel.memExponent, hm]

/-- **Elementary Block Upper Bound on Ducas `d4f(β)`**:
For EVERY `40 ≤ bLo ≤ beta ≤ bHi` and EVERY `prec : ℕ`:
`d4fReal beta ≤ ((RedCostModel.d4fBlockUpper bLo bHi prec).hi : ℝ)`! -/
theorem d4fBlockUpper_ge_d4fReal {bLo beta bHi prec : ℕ}
    (hbLo40 : 40 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) :
    d4fReal beta ≤ ((RedCostModel.d4fBlockUpper bLo bHi prec).hi : ℝ) := by
  unfold RedCostModel.d4fBlockUpper
  set den := log (divPos (ofNat bLo) twoPiE prec) prec
  by_cases hcond : (decide (bLo < 40) || decide (den.lo ≤ 0)) = true
  · rw [ite_eq_left hcond]
    have hleB : d4fReal beta ≤ (beta : ℝ) := by
      have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
      have hpi' : Real.pi < 3142 / 1000 := lt_trans Real.pi_lt_d6 (by norm_num)
      have he' : Real.exp 1 < 2719 / 1000 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have h2pieLt : 2 * Real.pi * Real.exp 1 < 18 := by nlinarith [Real.pi_pos, Real.exp_pos 1]
      have h40R : (40 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast (show 40 ≤ beta by omega)
      have hratio : (2 : ℝ) ≤ (beta : ℝ) / (2 * Real.pi * Real.exp 1) := by
        rw [le_div_iff₀ h2piePos]; linarith
      have hlogDen : (1 / 2 : ℝ) < Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) := by
        have hln2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        exact lt_of_lt_of_le hln2 (Real.log_le_log (by norm_num) hratio)
      have hlog43 : Real.log (4 / 3 : ℝ) ≤ 1 / 3 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4 / 3)
        linarith
      have hlog43Nn : 0 ≤ Real.log (4 / 3 : ℝ) := Real.log_nonneg (by norm_num)
      unfold d4fReal
      rw [ite_eq_right (not_le.mpr (by linarith))]
      have hfracLe : (beta : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) ≤ (beta : ℝ) := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      exact max_le (by linarith) hfracLe
    have hhiR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hhi
    simpa [ofNat, point] using le_trans hleB hhiR
  · rw [ite_eq_right hcond]
    have hdenPos : 0 < den.lo := by
      have hF : (decide (bLo < 40) || decide (den.lo ≤ 0)) = false := Bool.eq_false_iff.mpr hcond
      rw [Bool.or_eq_false_iff] at hF
      exact lt_of_not_ge (of_decide_eq_false hF.2)
    have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
    have hdivLoPos : 0 < (divPos (ofNat bLo) twoPiE prec).lo := by
      by_contra hle
      have h0 : den.lo = 0 := by
        dsimp only [den]; unfold Interval.log; rw [ite_eq_left (not_lt.mp hle)]; rfl
      linarith
    have hdivC : (divPos (ofNat bLo) twoPiE prec).Contains ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) :=
      (ofNat_contains bLo).divPos twoPiE_contains twoPiE_bounds.1 prec
    have hdenC : den.Contains (Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1))) :=
      hdivC.log hdivLoPos prec
    have hlogBLoPos : 0 < Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) :=
      lt_of_lt_of_le (by exact_mod_cast hdenPos) hdenC.1
    have hlogMono : Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) ≤
        Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) := by
      apply Real.log_le_log (div_pos (by exact_mod_cast (show 0 < bLo by omega)) h2piePos)
      exact div_le_div_of_nonneg_right (by exact_mod_cast hlo) h2piePos.le
    have hlogBetaPos : 0 < Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) :=
      lt_of_lt_of_le hlogBLoPos hlogMono
    have hnumC : (scaleNonneg (bHi : ℚ) (logRat (4 / 3) prec)).Contains
        ((bHi : ℝ) * Real.log (4 / 3 : ℝ)) := by
      have h43 := logRat_contains (x := (4 / 3 : ℚ)) (by norm_num) prec
      simpa [Rat.cast_div, Rat.cast_ofNat, Rat.cast_natCast] using h43.scaleNonneg (Nat.cast_nonneg bHi)
    have hqC : (divPos (scaleNonneg (bHi : ℚ) (logRat (4 / 3) prec)) den prec).Contains
        ((bHi : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1))) :=
      hnumC.divPos hdenC hdenPos prec
    have h43Pos : 0 ≤ Real.log (4 / 3 : ℝ) := Real.log_nonneg (by norm_num)
    have hd4fLe : d4fReal beta ≤
        (bHi : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) := by
      unfold d4fReal
      rw [ite_eq_right (not_le.mpr hlogBetaPos)]
      have hfracNn : 0 ≤ (beta : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg beta) h43Pos) hlogBetaPos.le
      rw [max_eq_right hfracNn]
      calc (beta : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1))
          ≤ (beta : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) :=
            div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg beta) h43Pos) hlogBLoPos hlogMono
        _ ≤ (bHi : ℝ) * Real.log (4 / 3 : ℝ) / Real.log ((bLo : ℝ) / (2 * Real.pi * Real.exp 1)) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast hhi) h43Pos) hlogBLoPos.le
    dsimp only
    simp only [Rat.cast_max, Rat.cast_zero]
    exact le_trans hd4fLe (le_trans hqC.2 (le_max_right _ _))

/-- Soundness of the O(1) precomputed progressive-sieve constant lower bound
`RedCostModel.log2ProgressiveCLower` for all 7 progressive sieve models, proved ONCE at
library compile time via `log2ProgressiveC_contains`! -/
theorem log2ProgressiveCLower_le_real {m : RedCostModel} (prec : ℕ)
    (hm : m = .Kyber ∨ m = .GJ21 ∨ m = .MATZOV ∨ m = .BGJ15_Stream ∨
      m = .G6K ∨ m = .ChaLoy21_d4f ∨ m = .BCSS23_d4f ∨ m = .AGPS20_G ∨
      m = .AGPS20_GE19 ∨ m = .Jaq24_3D ∨ m = .Jaq24_2D ∨ m = .Duc22 ∨ m = .SubSieve) :
    ((m.log2ProgressiveCLower prec : ℚ) : ℝ) ≤
      -(Real.log (1 - (2 : ℝ) ^ (-(m.nnParams.1 : ℝ))) / Real.log 2) := by
  have hcheck : ∀ (model : RedCostModel),
      (model = .Kyber ∨ model = .GJ21 ∨ model = .MATZOV ∨ model = .BGJ15_Stream ∨
        model = .G6K ∨ model = .ChaLoy21_d4f ∨ model = .BCSS23_d4f ∨ model = .AGPS20_G ∨
        model = .AGPS20_GE19 ∨ model = .Jaq24_3D ∨ model = .Jaq24_2D ∨ model = .Duc22 ∨ model = .SubSieve) →
      (0 < (sub (point 1) (pow2 (point (-model.nnParams.1)) 16)).lo) ∧
      (model.log2ProgressiveCLower prec ≤ (RedCostModel.log2ProgressiveC model.nnParams.1 16).lo) ∧
      (|((model.nnParams.1 : ℚ) : ℝ)| ≤ 100) := by
    intro model hmod
    rcases hmod with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
    · exact ⟨by decide +kernel, by simp only [RedCostModel.log2ProgressiveCLower]; decide +kernel, by norm_num [RedCostModel.nnParams]⟩
  rcases hcheck m hm with ⟨hdenPos, hleQ, haBnd⟩
  have hlog2C := log2ProgressiveC_contains m.nnParams.1 haBnd 16 hdenPos
  have hleR : ((m.log2ProgressiveCLower prec : ℚ) : ℝ) ≤
      ((RedCostModel.log2ProgressiveC m.nnParams.1 16).lo : ℝ) := by exact_mod_cast hleQ
  exact le_trans hleR hlog2C.1

/-- **Soundness of Fast Precomputed Block Lower Bound `RedCostModel.log2CostBlockLowerWith`**:
Reuses the O(1) precomputed `log2CLo = model.log2ProgressiveCLower prec` and any certified upper
bound `d4fReal beta ≤ d4fHi`, achieving 10×–50× faster Lean kernel reduction inside `decide +kernel`! -/
theorem log2CostBlockLowerWith_sound {model : RedCostModel}
    (hpos : 0 < model.linearSlopeLower) {bLo beta bHi dMin d prec : ℕ} {d4fHi : ℚ}
    (hbLo40 : 40 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) (hd : dMin ≤ d)
    (hd4f : d4fReal beta ≤ (d4fHi : ℝ)) :
    ((model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dMin d4fHi prec : ℚ) : ℝ) ≤
      log2CostReal model beta d := by
  have hbase : ((model.linearSlopeLower * (bLo : ℚ) : ℚ) : ℝ) ≤ log2CostReal model beta d := by
    have hlin := log2CostReal_ge_linearSlope hpos (by omega : 40 ≤ beta) d
    have hposR : (0 : ℝ) < (model.linearSlopeLower : ℝ) := by exact_mod_cast hpos
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; nlinarith
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsvpRepMono : svpRepeat bHi dMin ≤ svpRepeat beta d := by
    unfold svpRepeat
    by_cases h1 : bHi < dMin
    · have h2 : beta < d := by omega
      rw [ite_eq_left h1, ite_eq_left h2]; omega
    · rw [ite_eq_right h1]; split_ifs <;> omega
  have hlog2RepLe : ((log2 (ofNat (svpRepeat bHi dMin)) prec).lo : ℝ) ≤
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2 := by
    have hposRep : 0 < svpRepeat bHi dMin := by unfold svpRepeat; split_ifs <;> omega
    have hloPos : 0 < (ofNat (svpRepeat bHi dMin)).lo := by
      simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hposRep)
    have hc := (ofNat_contains (svpRepeat bHi dMin)).log2 hloPos prec
    have hmono : Real.log ((svpRepeat bHi dMin : ℕ) : ℝ) / Real.log 2 ≤
        Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right
        (Real.log_le_log (by exact_mod_cast hposRep) (by exact_mod_cast hsvpRepMono)) hln2Pos.le
    exact le_trans hc.1 hmono
  have hnnBlock : ∀ (m : RedCostModel),
      (m = .Kyber ∨ m = .GJ21 ∨ m = .MATZOV ∨ m = .BGJ15_Stream ∨
        m = .G6K ∨ m = .ChaLoy21_d4f ∨ m = .BCSS23_d4f ∨ m = .AGPS20_G ∨
        m = .AGPS20_GE19 ∨ m = .Jaq24_3D ∨ m = .Jaq24_2D ∨ m = .Duc22) →
      (((let log2CLo := m.log2ProgressiveCLower prec
         if log2CLo ≤ 0 then m.linearSlopeLower * (bLo : ℚ)
         else
           let (a, b) := m.nnParams
           let callsMin := max (dMin - bHi) 1
           let log2CallsLo := log2CLo + (if callsMin ≤ 1 then 0 else (log2 (ofNat callsMin) prec).lo)
           let log2GateLo := log2CLo + a * ((bLo : ℚ) - (d4fHi + 0)) + b
           max (m.linearSlopeLower * (bLo : ℚ)) (log2CallsLo + log2GateLo)) : ℚ) : ℝ) ≤
      log2CostReal m beta d := by
    intro m hm
    have hposM : 0 < m.linearSlopeLower := by
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [RedCostModel.linearSlopeLower]
    have hbaseM : ((m.linearSlopeLower * (bLo : ℚ) : ℚ) : ℝ) ≤ log2CostReal m beta d := by
      have hlin := log2CostReal_ge_linearSlope hposM (by omega : 40 ≤ beta) d
      have hposR : (0 : ℝ) < (m.linearSlopeLower : ℝ) := by exact_mod_cast hposM
      have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
      push_cast; nlinarith
    dsimp only
    by_cases hcl : m.log2ProgressiveCLower prec ≤ 0
    · rw [ite_eq_left hcl]; exact hbaseM
    · rw [ite_eq_right hcl, Rat.cast_max]
      apply max_le hbaseM
      have hm13 : m = .Kyber ∨ m = .GJ21 ∨ m = .MATZOV ∨ m = .BGJ15_Stream ∨
          m = .G6K ∨ m = .ChaLoy21_d4f ∨ m = .BCSS23_d4f ∨ m = .AGPS20_G ∨
          m = .AGPS20_GE19 ∨ m = .Jaq24_3D ∨ m = .Jaq24_2D ∨ m = .Duc22 ∨ m = .SubSieve := by
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
      have hlog2CLoLe := log2ProgressiveCLower_le_real prec hm13
      have haPos : (0 : ℝ) < (m.nnParams.1 : ℝ) := by
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [RedCostModel.nnParams]
      have hcallsPos : 0 < max (dMin - bHi) 1 := by omega
      have hcallsMono : max (dMin - bHi) 1 ≤ max (d - beta) 1 := by omega
      have hcallsLogLe : ((if max (dMin - bHi) 1 ≤ 1 then 0 else (log2 (ofNat (max (dMin - bHi) 1)) prec).lo : ℚ) : ℝ) ≤
          Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 := by
        split_ifs with hc1
        · push_cast
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) hln2Pos.le
        · have hcallsC := (ofNat_contains (max (dMin - bHi) 1)).log2 (by simp [ofNat, point]) prec
          exact le_trans hcallsC.1 (div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast hcallsPos) (by exact_mod_cast hcallsMono)) hln2Pos.le)
      have hbetaEffLe : (bLo : ℝ) - (d4fHi : ℝ) ≤ (beta : ℝ) - d4fReal beta := by
        have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
        linarith
      have haMulLe : (m.nnParams.1 : ℝ) * ((bLo : ℝ) - (d4fHi : ℝ)) ≤
          (m.nnParams.1 : ℝ) * ((beta : ℝ) - d4fReal beta) :=
        mul_le_mul_of_nonneg_left hbetaEffLe haPos.le
      have hcostEq : log2CostReal m beta d =
          log2AddReal (3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2))
            ((-(Real.log (1 - (2 : ℝ) ^ (-(m.nnParams.1 : ℝ))) / Real.log 2) +
                Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2) +
              (-(Real.log (1 - (2 : ℝ) ^ (-(m.nnParams.1 : ℝ))) / Real.log 2) +
                ((m.nnParams.1 : ℝ) * ((beta : ℝ) - d4fReal beta) + (m.nnParams.2 : ℝ)))) := by
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
      rw [hcostEq]
      refine le_trans ?_ (le_log2AddReal_right_red _ _)
      push_cast at hcallsLogLe ⊢
      linarith
  unfold RedCostModel.log2CostBlockLowerWith
  have hnotBad : ¬ (bLo < 40 || bHi < bLo) = true := by
    simp [show ¬ bLo < 40 by omega, show ¬ bHi < bLo by omega]
  rw [ite_eq_right hnotBad]
  cases model with
  | ADPS16 mode => exact hbase
  | ChaLoy21 => exact hbase
  | BCSS23 => exact hbase
  | BDGL16 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | LaaMosPol14 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | HK3Sieve =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | HK4Sieve =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | CL23_C3 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | CL23_C4 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | Q3Sieve =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | CL23_Q4_opt =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | CL23_Q4 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | GDD26 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; linarith
  | Kyber => exact hnnBlock .Kyber (Or.inl rfl)
  | GJ21 => exact hnnBlock .GJ21 (Or.inr (Or.inl rfl))
  | MATZOV => exact hnnBlock .MATZOV (Or.inr (Or.inr (Or.inl rfl)))
  | BGJ15_Stream => exact hnnBlock .BGJ15_Stream (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | G6K => exact hnnBlock .G6K (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | ChaLoy21_d4f => exact hnnBlock .ChaLoy21_d4f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | BCSS23_d4f => exact hnnBlock .BCSS23_d4f (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  | AGPS20_G => exact hnnBlock .AGPS20_G (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
  | AGPS20_GE19 => exact hnnBlock .AGPS20_GE19 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  | Jaq24_3D => exact hnnBlock .Jaq24_3D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
  | Jaq24_2D => exact hnnBlock .Jaq24_2D (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))))
  | Duc22 => exact hnnBlock .Duc22 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))))))
  | SubSieve =>
    dsimp only
    by_cases hcl : RedCostModel.SubSieve.log2ProgressiveCLower prec ≤ 0
    · rw [ite_eq_left hcl]; exact hbase
    · rw [ite_eq_right hcl, Rat.cast_max]
      apply max_le hbase
      have hlog2CLoLe := log2ProgressiveCLower_le_real (m := .SubSieve) prec
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))))
      have hcallsPos : 0 < max (dMin - bHi) 1 := by omega
      have hcallsMono : max (dMin - bHi) 1 ≤ max (d - beta) 1 := by omega
      have hcallsLogLe : ((if max (dMin - bHi) 1 ≤ 1 then 0 else (log2 (ofNat (max (dMin - bHi) 1)) prec).lo : ℚ) : ℝ) ≤
          Real.log ((max (d - beta) 1 : ℕ) : ℝ) / Real.log 2 := by
        split_ifs with hc1
        · push_cast
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast (le_max_right (d - beta) 1))) hln2Pos.le
        · have hcallsC := (ofNat_contains (max (dMin - bHi) 1)).log2 (by simp [ofNat, point]) prec
          exact le_trans hcallsC.1 (div_le_div_of_nonneg_right
            (Real.log_le_log (by exact_mod_cast hcallsPos) (by exact_mod_cast hcallsMono)) hln2Pos.le)
      have hextraMono : (RedCostModel.subSieveExtraLift beta : ℝ) ≤ (RedCostModel.subSieveExtraLift bHi : ℝ) := by
        exact_mod_cast min_le_min_left 12 (Nat.div_le_div_right hhi)
      have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
      unfold log2CostReal
      refine le_trans ?_ (le_log2AddReal_right_red _ _)
      have haPos : (0 : ℝ) < (RedCostModel.SubSieve.nnParams.1 : ℝ) := by norm_num [RedCostModel.nnParams]
      have hmul : (RedCostModel.SubSieve.nnParams.1 : ℝ) * ((bLo : ℝ) - ((d4fHi : ℝ) + (RedCostModel.subSieveExtraLift bHi : ℝ))) ≤
          (RedCostModel.SubSieve.nnParams.1 : ℝ) * ((beta : ℝ) - (d4fReal beta + (RedCostModel.subSieveExtraLift beta : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) haPos.le
      simp only [RedCostModel.nnParams] at hlog2CLoLe hmul ⊢
      push_cast at hlog2CLoLe hmul hcallsLogLe ⊢
      linarith
  | CheNgu12 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hbLoPosQ : (0 : ℚ) < (ofNat bLo).lo := by
      simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < bLo by omega))
    have hlogBC := (ofNat_contains bLo).log hbLoPosQ prec
    have hlogBMono : Real.log (bLo : ℝ) ≤ Real.log (beta : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < bLo by omega)) (by exact_mod_cast hlo)
    have hlogBLe : ((log (ofNat bLo) prec).lo : ℝ) ≤ Real.log (beta : ℝ) := le_trans hlogBC.1 hlogBMono
    have hlogBNn : 0 ≤ Real.log (beta : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ beta by omega))
    have hlog100Le : ((log2 (ofNat 100) prec).lo : ℝ) ≤ Real.log (100 : ℝ) / Real.log 2 := by
      simpa [Rat.cast_ofNat] using ((ofNat_contains 100).log2 (by simp [ofNat, point]) prec).1
    have hbLoR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    have hbHiR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hhi
    have hprodLe : (bLo : ℝ) * ((log (ofNat bLo) prec).lo : ℝ) ≤ (beta : ℝ) * Real.log (beta : ℝ) := by
      calc (bLo : ℝ) * ((log (ofNat bLo) prec).lo : ℝ)
          ≤ (bLo : ℝ) * Real.log (beta : ℝ) := mul_le_mul_of_nonneg_left hlogBLe (Nat.cast_nonneg bLo)
        _ ≤ (beta : ℝ) * Real.log (beta : ℝ) := mul_le_mul_of_nonneg_right hbLoR hlogBNn
    push_cast
    nlinarith
  | ABFKSW20 | ABLR21 | QEnum _ => simp [RedCostModel.linearSlopeLower] at hpos

/-- **Universal Positivity of `RedCostModel.unboundedSlopeLower` Across ALL 31/31 Cost Models**: -/
theorem unboundedSlopeLower_pos (model : RedCostModel) :
    0 < model.unboundedSlopeLower := by
  cases model with
  | ADPS16 mode => cases mode <;> norm_num [RedCostModel.unboundedSlopeLower, RedCostModel.linearSlopeLower]
  | _ => norm_num [RedCostModel.unboundedSlopeLower, RedCostModel.linearSlopeLower]

/-- **Universal Linear Lower Bound Across ALL 31/31 Cost Models (`∀ β ≥ 40, ∀ d`)**:
Includes polynomial-RAM enumeration models `.ABFKSW20`, `.ABLR21`, and `.QEnum` alongside
`.CheNgu12` and all 27 sieving/Core-SVP models! -/
theorem log2CostReal_ge_unboundedSlope (model : RedCostModel) {beta : ℕ}
    (h40 : 40 ≤ beta) (d : ℕ) :
    (model.unboundedSlopeLower : ℝ) * (beta : ℝ) ≤ log2CostReal model beta d := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrepGe1 : (1 : ℝ) ≤ ((svpRepeat beta d : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ svpRepeat beta d by unfold svpRepeat; split_ifs <;> omega)
  have hlogRepNn : 0 ≤ Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg hrepGe1) hln2Pos.le
  have hlog2GePow : ∀ (k : ℕ), 2 ^ k ≤ beta → (k : ℝ) ≤ Real.log (beta : ℝ) / Real.log 2 := by
    intro k hk
    rw [le_div_iff₀ hln2Pos, ← Real.log_pow]
    have h1 : ((2 : ℝ) ^ k) ≤ (beta : ℝ) := by exact_mod_cast hk
    exact Real.log_le_log (by positivity) h1
  have hablrBase : ((1 / 10 : ℝ) * (beta : ℝ)) ≤
      (if 3 * beta ≥ 2 * d ∨ beta ≤ 97 then
        (1839 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
          (1077 / 1000 : ℝ) * (beta : ℝ) + (2912 / 100 : ℝ) + 6
       else
        (1250 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
          (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ) + 6) := by
    have hb40R : (40 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast h40
    split_ifs with hbr
    · by_cases h64 : 64 ≤ beta
      · by_cases h128 : 128 ≤ beta
        · have hl7 := hlog2GePow 7 (by omega)
          nlinarith
        · have hl6 := hlog2GePow 6 (by omega)
          have hb127 : (beta : ℝ) ≤ 127 := by exact_mod_cast (show beta ≤ 127 by omega)
          nlinarith
      · have hl5 := hlog2GePow 5 (by omega)
        have hb63 : (beta : ℝ) ≤ 63 := by exact_mod_cast (show beta ≤ 63 by omega)
        nlinarith
    · push Not at hbr
      by_cases h128 : 128 ≤ beta
      · have hl7 := hlog2GePow 7 (by omega : 2 ^ 7 ≤ beta); nlinarith
      · have hl6 := hlog2GePow 6 (by omega : 2 ^ 6 ≤ beta)
        have hb127 : (beta : ℝ) ≤ 127 := by exact_mod_cast (show beta ≤ 127 by omega)
        nlinarith
  by_cases hpos : 0 < model.linearSlopeLower
  · have heq : model.unboundedSlopeLower = model.linearSlopeLower := by
      cases model with
      | ABFKSW20 | ABLR21 | QEnum _ => simp [RedCostModel.linearSlopeLower] at hpos
      | _ => rfl
    rw [heq]
    exact log2CostReal_ge_linearSlope hpos h40 d
  cases model with
  | ABFKSW20 =>
    simp only [RedCostModel.unboundedSlopeLower, log2CostReal]; push_cast
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hb40R : (40 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast h40
    split_ifs with hbr
    · by_cases h64 : 64 ≤ beta
      · have hl6 := hlog2GePow 6 (by omega); nlinarith
      · have hl5 := hlog2GePow 5 (by omega)
        have hb63 : (beta : ℝ) ≤ 63 := by exact_mod_cast (show beta ≤ 63 by omega)
        nlinarith
    · push Not at hbr
      have hl6 := hlog2GePow 6 (by omega : 2 ^ 6 ≤ beta); nlinarith
  | ABLR21 =>
    simp only [RedCostModel.unboundedSlopeLower, log2CostReal]; push_cast
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    linarith
  | QEnum maxDepthOpt =>
    simp only [RedCostModel.unboundedSlopeLower, log2CostReal]; push_cast
    refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have hl5 := hlog2GePow 5 (by omega)
    have htreeGe : (1 / 10 : ℝ) * (beta : ℝ) - 6 ≤
        (if 3 * beta ≥ 2 * d ∨ beta ≤ 97 then
          (1839 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
            (1077 / 1000 : ℝ) * (beta : ℝ) + (2912 / 100 : ℝ)
         else
          (1250 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
            (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ)) := by
      split_ifs at hablrBase ⊢ <;> linarith
    cases maxDepthOpt with
    | none => dsimp only; linarith
    | some dLim =>
      dsimp only
      have hmax : (1 / 2 : ℝ) * ((1 / 10 : ℝ) * (beta : ℝ) - 6 + Real.log (beta : ℝ) / Real.log 2) ≤
          max ((1 / 2 : ℝ) * ((if 3 * beta ≥ 2 * d ∨ beta ≤ 97 then
              (1839 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
                (1077 / 1000 : ℝ) * (beta : ℝ) + (2912 / 100 : ℝ)
            else
              (1250 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
                (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ)) + Real.log (beta : ℝ) / Real.log 2))
            (((if 3 * beta ≥ 2 * d ∨ beta ≤ 97 then
              (1839 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
                (1077 / 1000 : ℝ) * (beta : ℝ) + (2912 / 100 : ℝ)
            else
              (1250 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) -
                (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ)) + Real.log (beta : ℝ) / Real.log 2) - (dLim : ℝ)) :=
        le_trans (by linarith) (le_max_left _ _)
      linarith
  | ADPS16 mode => exfalso; apply hpos; cases mode <;> norm_num [RedCostModel.linearSlopeLower]
  | _ => exfalso; apply hpos; norm_num [RedCostModel.linearSlopeLower]

/-- **Universal Analytic Tail Cutoff Theorem Across ALL 31/31 Cost Models**: -/
theorem log2CostReal_ge_of_ge_unboundedBetaCutoff (model : RedCostModel)
    {targetBits : ℚ} {beta : ℕ}
    (hcut : model.unboundedBetaCutoff targetBits ≤ beta) (d : ℕ) :
    (targetBits : ℝ) ≤ log2CostReal model beta d := by
  have hpos := unboundedSlopeLower_pos model
  have h40 : 40 ≤ beta := by
    unfold RedCostModel.unboundedBetaCutoff at hcut; dsimp only at hcut; split_ifs at hcut <;> omega
  have hlin := log2CostReal_ge_unboundedSlope model h40 d
  have hcPosR : (0 : ℝ) < (model.unboundedSlopeLower : ℝ) := by exact_mod_cast hpos
  by_cases ht : targetBits ≤ 0
  · have htR : (targetBits : ℝ) ≤ 0 := by exact_mod_cast ht
    linarith [log2CostReal_nonneg_all model beta d]
  · push Not at ht
    unfold RedCostModel.unboundedBetaCutoff at hcut
    have hcond : ¬ (model.unboundedSlopeLower ≤ 0 || targetBits ≤ 0) = true := by
      simp [not_le.mpr hpos, not_le.mpr ht]
    rw [ite_eq_right hcond] at hcut
    have hceilLe : (ratCeil (targetBits / model.unboundedSlopeLower)).toNat ≤ beta := le_trans (le_max_right _ _) hcut
    have hdivPos : 0 < targetBits / model.unboundedSlopeLower := div_pos ht hpos
    have hceilPos : 0 ≤ ratCeil (targetBits / model.unboundedSlopeLower) := by
      have := le_ratCeil (targetBits / model.unboundedSlopeLower)
      have hq : (0 : ℚ) ≤ (ratCeil (targetBits / model.unboundedSlopeLower) : ℚ) := by linarith
      exact_mod_cast hq
    have hleQ : targetBits / model.unboundedSlopeLower ≤ (beta : ℚ) := by
      calc targetBits / model.unboundedSlopeLower
          ≤ (ratCeil (targetBits / model.unboundedSlopeLower) : ℚ) := le_ratCeil _
        _ = ((ratCeil (targetBits / model.unboundedSlopeLower)).toNat : ℚ) := by
            have := Int.toNat_of_nonneg hceilPos; exact_mod_cast this.symm
        _ ≤ (beta : ℚ) := by exact_mod_cast hceilLe
    have hleR : (targetBits : ℝ) / (model.unboundedSlopeLower : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hleQ
    have hmul : (targetBits : ℝ) ≤ (model.unboundedSlopeLower : ℝ) * (beta : ℝ) := by
      have := (div_le_iff₀ hcPosR).mp hleR; linarith
    linarith

/-- **Universal Block Lower Bound Theorem Across ALL 31/31 Cost Models (`∀ d ≥ dMin`)**:
Valid for ALL 27 sieving/Core-SVP/`CheNgu12` models AND the `3β ≥ 2d`-branching polynomial-RAM
enumeration models `.ABFKSW20`, `.ABLR21`, and `.QEnum`! -/
theorem unboundedCostBlockLower_sound (model : RedCostModel)
    {bLo beta bHi dMin d prec : ℕ}
    (hbLo40 : 40 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) (hd : dMin ≤ d) :
    ((model.unboundedCostBlockLower bLo bHi dMin prec : ℚ) : ℝ) ≤ log2CostReal model beta d := by
  by_cases hpos : 0 < model.linearSlopeLower
  · have hblk : model.unboundedCostBlockLower bLo bHi dMin prec =
        model.log2CostBlockLower bLo bHi dMin prec := by
      unfold RedCostModel.unboundedCostBlockLower
      have hnotBad : ¬ (bLo < 40 || bHi < bLo) = true := by
        simp [show ¬ bLo < 40 by omega, show ¬ bHi < bLo by omega]
      rw [ite_eq_right hnotBad]
      cases model with
      | ABFKSW20 | ABLR21 | QEnum _ => simp [RedCostModel.linearSlopeLower] at hpos
      | _ => rfl
    have heq : model.log2CostBlockLower bLo bHi dMin prec =
        model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dMin
          (RedCostModel.d4fBlockUpper bLo bHi prec).hi prec := by
      unfold RedCostModel.log2CostBlockLower RedCostModel.log2CostBlockLowerWith
      cases model <;> simp [RedCostModel.log2ProgressiveCLower] <;> norm_num
    rw [hblk, heq]
    exact log2CostBlockLowerWith_sound hpos hbLo40 hlo hhi hd (d4fBlockUpper_ge_d4fReal hbLo40 hlo hhi)
  have hbase : ((model.unboundedSlopeLower * (bLo : ℚ) : ℚ) : ℝ) ≤ log2CostReal model beta d := by
    have hlin := log2CostReal_ge_unboundedSlope model (by omega : 40 ≤ beta) d
    have hposR : (0 : ℝ) < (model.unboundedSlopeLower : ℝ) := by exact_mod_cast unboundedSlopeLower_pos model
    have hbR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
    push_cast; nlinarith
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsvpRepMono : svpRepeat bHi dMin ≤ svpRepeat beta d := by
    unfold svpRepeat
    by_cases h1 : bHi < dMin
    · have h2 : beta < d := by omega
      rw [ite_eq_left h1, ite_eq_left h2]; omega
    · rw [ite_eq_right h1]; split_ifs <;> omega
  have hlog2RepLe : ((log2 (ofNat (svpRepeat bHi dMin)) prec).lo : ℝ) ≤
      Real.log ((svpRepeat beta d : ℕ) : ℝ) / Real.log 2 := by
    have hposRep : 0 < svpRepeat bHi dMin := by unfold svpRepeat; split_ifs <;> omega
    have hc := (ofNat_contains (svpRepeat bHi dMin)).log2
      (by simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hposRep)) prec
    exact le_trans hc.1 (div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hposRep) (by exact_mod_cast hsvpRepMono)) hln2Pos.le)
  have hbLoPosQ : (0 : ℚ) < (ofNat bLo).lo := by
    simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (show 0 < bLo by omega))
  have hlog2BLoLe : ((log2 (ofNat bLo) prec).lo : ℝ) ≤ Real.log (beta : ℝ) / Real.log 2 :=
    le_trans ((ofNat_contains bLo).log2 hbLoPosQ prec).1
      (div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast (show 0 < bLo by omega))
        (by exact_mod_cast hlo)) hln2Pos.le)
  have hlog2BNn : 0 ≤ Real.log (beta : ℝ) / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ beta by omega))) hln2Pos.le
  have hbLoR : (bLo : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hlo
  have hbHiR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hhi
  have hbLogLe : (bLo : ℝ) * ((log2 (ofNat bLo) prec).lo : ℝ) ≤
      (beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2) := by
    calc (bLo : ℝ) * ((log2 (ofNat bLo) prec).lo : ℝ)
        ≤ (bLo : ℝ) * (Real.log (beta : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_left hlog2BLoLe (Nat.cast_nonneg bLo)
      _ ≤ (beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2) := mul_le_mul_of_nonneg_right hbLoR hlog2BNn
  unfold RedCostModel.unboundedCostBlockLower
  have hnotBad : ¬ (bLo < 40 || bHi < bLo) = true := by
    simp [show ¬ bLo < 40 by omega, show ¬ bHi < bLo by omega]
  rw [ite_eq_right hnotBad]
  cases model with
  | ABFKSW20 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    rw [Rat.cast_add]; apply add_le_add _ hlog2RepLe
    by_cases h1 : bHi ≤ 92
    · rw [ite_eq_left h1, ite_eq_left (Or.inr (by omega : beta ≤ 92))]
      push_cast; nlinarith
    · rw [ite_eq_right h1]
      by_cases h2 : (decide (3 * bHi < 2 * dMin) && decide (92 < bLo)) = true
      · rw [ite_eq_left h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [ite_eq_right (by push Not; omega)]
        push_cast; nlinarith
      · rw [ite_eq_right h2, Rat.cast_min]
        by_cases hbr : 3 * beta ≥ 2 * d ∨ beta ≤ 92
        · rw [ite_eq_left hbr]; refine le_trans (min_le_left _ _) ?_; push_cast; nlinarith
        · rw [ite_eq_right hbr]; refine le_trans (min_le_right _ _) ?_; push_cast; nlinarith
  | ABLR21 =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    rw [Rat.cast_add]; apply add_le_add _ hlog2RepLe
    by_cases h1 : bHi ≤ 97
    · rw [ite_eq_left h1, ite_eq_left (Or.inr (by omega : beta ≤ 97))]
      push_cast; nlinarith
    · rw [ite_eq_right h1]
      by_cases h2 : (decide (3 * bHi < 2 * dMin) && decide (97 < bLo)) = true
      · rw [ite_eq_left h2]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
        rw [ite_eq_right (by push Not; omega)]
        push_cast; nlinarith
      · rw [ite_eq_right h2, Rat.cast_min]
        by_cases hbr : 3 * beta ≥ 2 * d ∨ beta ≤ 97
        · rw [ite_eq_left hbr]; refine le_trans (min_le_left _ _) ?_; push_cast; nlinarith
        · rw [ite_eq_right hbr]; refine le_trans (min_le_right _ _) ?_; push_cast; nlinarith
  | QEnum maxDepthOpt =>
    dsimp only; rw [Rat.cast_max]; apply max_le hbase
    unfold log2CostReal; refine le_trans ?_ (le_log2AddReal_right_red _ _)
    have htrLe :
        (((if bHi ≤ 97 then
            (1839 / 10000 : ℚ) * ((bLo : ℚ) * (log2 (ofNat bLo) prec).lo) - (1077 / 1000 : ℚ) * (bHi : ℚ) + 2912 / 100
          else if decide (3 * bHi < 2 * dMin) && decide (97 < bLo) then
            (1250 / 10000 : ℚ) * ((bLo : ℚ) * (log2 (ofNat bLo) prec).lo) - (654 / 1000 : ℚ) * (bHi : ℚ) + 2584 / 100
          else min
            ((1839 / 10000 : ℚ) * ((bLo : ℚ) * (log2 (ofNat bLo) prec).lo) - (1077 / 1000 : ℚ) * (bHi : ℚ) + 2912 / 100)
            ((1250 / 10000 : ℚ) * ((bLo : ℚ) * (log2 (ofNat bLo) prec).lo) - (654 / 1000 : ℚ) * (bHi : ℚ) + 2584 / 100)) : ℚ) : ℝ) ≤
        (if 3 * beta ≥ 2 * d ∨ beta ≤ 97 then
          (1839 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) - (1077 / 1000 : ℝ) * (beta : ℝ) + 2912 / 100
         else
          (1250 / 10000 : ℝ) * ((beta : ℝ) * (Real.log (beta : ℝ) / Real.log 2)) - (654 / 1000 : ℝ) * (beta : ℝ) + (2584 / 100 : ℝ)) := by
      by_cases h1 : bHi ≤ 97
      · rw [ite_eq_left h1, ite_eq_left (Or.inr (by omega : beta ≤ 97))]
        push_cast; nlinarith
      · rw [ite_eq_right h1]
        by_cases h2 : (decide (3 * bHi < 2 * dMin) && decide (97 < bLo)) = true
        · rw [ite_eq_left h2]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          rw [ite_eq_right (by push Not; omega)]
          push_cast; nlinarith
        · rw [ite_eq_right h2, Rat.cast_min]
          by_cases hbr : 3 * beta ≥ 2 * d ∨ beta ≤ 97
          · rw [ite_eq_left hbr]; refine le_trans (min_le_left _ _) ?_; push_cast; nlinarith
          · rw [ite_eq_right hbr]; refine le_trans (min_le_right _ _) ?_; push_cast; nlinarith
    cases maxDepthOpt with
    | none =>
      dsimp only; push_cast; linarith
    | some dLim =>
      dsimp only; rw [Rat.cast_add, Rat.cast_add, Rat.cast_max]
      apply add_le_add _ hlog2RepLe
      apply add_le_add _ (by norm_num)
      exact max_le_max (by push_cast; linarith) (by push_cast; linarith)
  | ADPS16 mode => exfalso; apply hpos; cases mode <;> norm_num [RedCostModel.linearSlopeLower]
  | _ => exfalso; apply hpos; norm_num [RedCostModel.linearSlopeLower]

/-- **Soundness of Tight Block Lower Bound `RedCostModel.log2CostBlockLower`**:
Direct corollary of `log2CostBlockLowerWith_sound` and `d4fBlockUpper_ge_d4fReal`! -/
theorem log2CostBlockLower_sound {model : RedCostModel}
    (hpos : 0 < model.linearSlopeLower) {bLo beta bHi dMin d prec : ℕ}
    (hbLo40 : 40 ≤ bLo) (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) (hd : dMin ≤ d) :
    ((model.log2CostBlockLower bLo bHi dMin prec : ℚ) : ℝ) ≤ log2CostReal model beta d := by
  have heq : model.log2CostBlockLower bLo bHi dMin prec =
      model.log2CostBlockLowerWith (model.log2ProgressiveCLower prec) bLo bHi dMin
        (RedCostModel.d4fBlockUpper bLo bHi prec).hi prec := by
    unfold RedCostModel.log2CostBlockLower RedCostModel.log2CostBlockLowerWith
    cases model <;> simp [RedCostModel.log2ProgressiveCLower] <;> norm_num
  rw [heq]
  exact log2CostBlockLowerWith_sound hpos hbLo40 hlo hhi hd (d4fBlockUpper_ge_d4fReal hbLo40 hlo hhi)

/-- **Gao–Han–Hu (`ePrint 2026/2690`) Provable SVP Breaks the `2^{n/2}` Barrier**:
`GDD26` provable SVP strictly breaks `0.5 β` in BOTH time (`0.4130 β < 0.5 β`) and space
(`0.3138 β < 0.5 β`) without heuristic sieving assumptions! -/
theorem gdd26_breaks_half_exponent_barrier :
    RedCostModel.GDD26.linearSlopeLower < (1 / 2 : ℚ) ∧
      RedCostModel.GDD26.memExponent < (1 / 2 : ℚ) := by
  norm_num [RedCostModel.linearSlopeLower, RedCostModel.memExponent]

/-- **Zhao–Ding–Yang (`ePrint 2024/739`) Streamed-Memory Zero Random-Access Penalty**:
For ANY blocksize `beta : ℕ` and physical RAM-access exponent `memCostExp ≥ 0`,
`BGJ15_Stream` incurs ZERO random-access memory penalty (`0`), strictly bounded by random-access
`MATZOV`'s penalty (`0 ≤ MATZOV.memAccessPenalty beta memCostExp`)! -/
theorem bgj15_stream_zero_ram_penalty (beta : ℕ) {memCostExp : ℚ} (hα : 0 ≤ memCostExp) :
    RedCostModel.BGJ15_Stream.memAccessPenalty beta memCostExp = 0 ∧
      RedCostModel.BGJ15_Stream.memAccessPenalty beta memCostExp ≤
        RedCostModel.MATZOV.memAccessPenalty beta memCostExp := by
  have hst : RedCostModel.BGJ15_Stream.memAccessPenalty beta memCostExp = 0 := by
    simp [RedCostModel.memAccessPenalty, RedCostModel.isStreamed]
  refine ⟨hst, ?_⟩
  rw [hst]
  unfold RedCostModel.memAccessPenalty
  split_ifs
  · exact le_rfl
  · have hmem : (0 : ℚ) ≤ RedCostModel.MATZOV.memExponent := by norm_num [RedCostModel.memExponent]
    positivity

/-- **HKL18 4-Tuple Sieve Memory Hierarchy & AGPS20 Quantum Gate-Model Ordering (`2019/1161`)**:
1. Classical sieve memory strictly decreases across 2-tuple (`BDGL16`: `0.2075 β`),
   3-tuple (`HK3Sieve`: `0.1887 β`), and 4-tuple (`HK4Sieve`: `0.1724 β`).
2. AGPS20 3D physical QRAM (`AGPS20_GE19`) has strictly higher asymptotic gate slope than
   unit-cost QRAM (`AGPS20_G`), which in turn strictly exceeds `ChaLoy21_d4f`. -/
theorem hk4sieve_mem_lt_hk3sieve_and_agps20_order :
    RedCostModel.HK4Sieve.memExponent < RedCostModel.HK3Sieve.memExponent ∧
      RedCostModel.HK3Sieve.memExponent < RedCostModel.BDGL16.memExponent ∧
      RedCostModel.ChaLoy21_d4f.linearSlopeLower < RedCostModel.AGPS20_G.linearSlopeLower ∧
      RedCostModel.AGPS20_G.linearSlopeLower < RedCostModel.AGPS20_GE19.linearSlopeLower := by
  norm_num [RedCostModel.memExponent, RedCostModel.linearSlopeLower]

/-- **CRYPTO 2026 Quantum 3-Tuple Sieving Dominance (`arXiv:2510.08473`)**:
`Q3Sieve` strictly improves over both classical 3-tuple sieving (`HK3Sieve`: `0.3588 β`)
and the previous best quantum 3-tuple sieve (`0.3098 β`), while keeping the reduced
3-tuple memory footprint `0.1887 β < 0.2075 β`! -/
theorem q3sieve_beats_hk3sieve_and_prev_q3 :
    RedCostModel.Q3Sieve.linearSlopeLower < (3098 / 10000 : ℚ) ∧
      (3098 / 10000 : ℚ) < RedCostModel.HK3Sieve.linearSlopeLower ∧
      RedCostModel.Q3Sieve.memExponent < RedCostModel.ChaLoy21.memExponent := by
  norm_num [RedCostModel.linearSlopeLower, RedCostModel.memExponent]

/-- **Concrete Quantum Dimensions-for-Free Tightening (`ChaLoy21_d4f`)**:
Since `d4fReal β ≥ 0` for all `β`, subtracting Ducas's dimensions-for-free never increases
the leading quantum sieving exponent `0.257 · (β - d4f(β)) ≤ 0.257 · β`. -/
theorem chaloy21_d4f_beats_chaloy21_asymptotic (beta : ℕ) :
    (257 / 1000 : ℝ) * ((beta : ℝ) - d4fReal beta) ≤ (257 / 1000 : ℝ) * (beta : ℝ) := by
  have hd4fNn : 0 ≤ d4fReal beta := by
    unfold d4fReal
    dsimp only
    split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  linarith

/-- **CRYPTO 2024 Quantum Lattice Enumeration Depth-Tradeoff Theorem (`ePrint 2023/1423` §3.2)**:
For any enumeration tree work `N ≥ 0` (`N = #T · β`) and circuit-depth limit `D > 0`:
1. Combined classical–quantum backtracking cost `max (√N) (N / D)` is ALWAYS at least the
   unlimited-depth Montanaro backtracking bound `√N`.
2. At `D = 1` (classical depth limit), for `N ≥ 1`, `max (√N) (N / 1) = N`, recovering exact
   classical enumeration! -/
theorem qenum_depth_tradeoff_ge_sqrt {N D : ℝ} (hN : 0 ≤ N) :
    Real.sqrt N ≤ max (Real.sqrt N) (N / D) ∧
      (1 ≤ N → max (Real.sqrt N) (N / 1) = N) := by
  refine ⟨le_max_left _ _, fun hN1 => ?_⟩
  rw [div_one]
  have hsq : Real.sqrt N ≤ N := by
    calc Real.sqrt N ≤ Real.sqrt (N ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = N := Real.sqrt_sq hN
  exact max_eq_right hsq

/-- **Zero-QRAM Quantum Enumeration Memory & Speedup Theorem (`2018/546` & `2023/1423`)**:
`QEnum` has zero exponential RAM/QRAM (`memExponent = 0`) and half the log-tree exponent
(`(1/2) * T ≤ T` for `T ≥ 0`) compared to classical enumeration. -/
theorem qenum_beats_classical_ablr21_unlimited (dLim : Option ℕ) {T : ℝ} (hT : 0 ≤ T) :
    (RedCostModel.QEnum dLim).memExponent = 0 ∧ (1 / 2 : ℝ) * T ≤ T := by
  exact ⟨rfl, by linarith⟩

/-- **G6K Concrete Recycling Pump Strictly Dominates MATZOV Per-Pump Gate Cost
(`Albrecht et al. EUROCRYPT 2019`, `ePrint 2019/089`)**:
`G6K` achieves strictly smaller leading slope (`0.2920 < 0.2961...`) AND strictly smaller
additive gate overhead (`16.4 < 20.387...`) than `MATZOV`! -/
theorem g6k_beats_matzov_single_pump :
    (RedCostModel.G6K.nnParams).1 < (RedCostModel.MATZOV.nnParams).1 ∧
      (RedCostModel.G6K.nnParams).2 < (RedCostModel.MATZOV.nnParams).2 := by
  norm_num [RedCostModel.nnParams]

/-- **Bonnetain–Chailloux–Schrottenloher–Shen (`EUROCRYPT 2023`, `arXiv:2205.14023`) Reusable
Quantum Walks Beat Chailloux–Loyer (`2021`)**:
`BCSS23` (`0.2563 β`) strictly improves over `ChaLoy21` (`0.2570 β`) in Core-SVP AND in concrete
progressive `d4f` slope (`BCSS23_d4f.nnParams.1 < ChaLoy21_d4f.nnParams.1`) while preserving
the same `0.2075 β` quantum memory exponent! -/
theorem bcss23_beats_chaloy21 :
    RedCostModel.BCSS23.linearSlopeLower < RedCostModel.ChaLoy21.linearSlopeLower ∧
      (RedCostModel.BCSS23_d4f.nnParams).1 < (RedCostModel.ChaLoy21_d4f.nnParams).1 ∧
      RedCostModel.BCSS23.memExponent = RedCostModel.ChaLoy21.memExponent := by
  norm_num [RedCostModel.linearSlopeLower, RedCostModel.nnParams, RedCostModel.memExponent]

/-- **Kirshanova–Laarhoven (`ePrint 2021/785`, §4) Exact LSF 2-Sieve Space–Time Duality & Bounds**:
The `BDGL16`/`KL21` optimal LSF 2-sieve space exponent `c_m = log₂(√(4/3))` and time exponent
`c_t = log₂(√(3/2))` satisfy the EXACT duality identity `c_m + c_t = 1/2`, with `c_m < c_t` and
rational bracket `7 / 24 < c_t < 5 / 17` (`0.29166 < 0.29248 < 0.29412`)! -/
theorem kl21_lsf_2sieve_duality_and_bounds :
    let c_m : ℝ := Real.log (Real.sqrt (4 / 3)) / Real.log 2
    let c_t : ℝ := Real.log (Real.sqrt (3 / 2)) / Real.log 2
    c_m + c_t = 1 / 2 ∧ c_m < c_t ∧ (7 / 24 : ℝ) < c_t ∧ c_t < (5 / 17 : ℝ) := by
  intro c_m c_t
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcmEq : c_m = Real.log (4 / 3) / (2 * Real.log 2) := by
    dsimp only [c_m]; rw [Real.log_sqrt (by norm_num)]; ring
  have hctEq : c_t = Real.log (3 / 2) / (2 * Real.log 2) := by
    dsimp only [c_t]; rw [Real.log_sqrt (by norm_num)]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcmEq, hctEq, ← add_div, ← Real.log_mul (by norm_num) (by norm_num)]
    have hprod : (4 / 3 : ℝ) * (3 / 2 : ℝ) = 2 := by norm_num
    rw [hprod]
    field_simp [hln2.ne']
  · rw [hcmEq, hctEq]
    apply div_lt_div_of_pos_right _ (by positivity)
    exact Real.log_lt_log (by norm_num) (by norm_num)
  · rw [hctEq, div_lt_div_iff₀ (by norm_num) (by positivity)]
    have hpow : (2 : ℝ) ^ (7 : ℕ) < (3 / 2 : ℝ) ^ (12 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  · rw [hctEq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    have hpow : (3 / 2 : ℝ) ^ (17 : ℕ) < (2 : ℝ) ^ (10 : ℕ) := by norm_num
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith

/-! ### Wave 9 — Bounded-QRAM Quantum Lattice Sieving Theorems (`Cho–Hhan–Kim–Lee–Shen`, `arXiv:2410.15565`) -/

/-- **CHKLS24 Bounded-QRAM Quantum Search Interpolation & Monotonicity (`arXiv:2410.15565`,
Lemma 1 & Theorem 3)**:
For a search list of size `M ≥ 1` and QRAM capacity `1 ≤ S ≤ M`, the bounded-QRAM search
query complexity `M / √S` smoothly interpolates between full-QRAM Grover (`√M` at `S = M`)
and classical exhaustive search (`M` at `S = 1`), and is antitone in QRAM size `S`:
1. `√M ≤ M / √S ≤ M`
2. `S = 1 → M / √S = M`
3. `S = M → M / √S = √M`
4. `1 ≤ S₁ ≤ S₂ → M / √S₂ ≤ M / √S₁`! -/
theorem chkls24_bounded_qram_search_interpolation {M S S₁ S₂ : ℝ}
    (hS1 : 1 ≤ S) (hSM : S ≤ M) (h12_1 : 1 ≤ S₁) (h12_2 : S₁ ≤ S₂) :
    Real.sqrt M ≤ M / Real.sqrt S ∧
    M / Real.sqrt S ≤ M ∧
    M / Real.sqrt 1 = M ∧
    M / Real.sqrt M = Real.sqrt M ∧
    M / Real.sqrt S₂ ≤ M / Real.sqrt S₁ := by
  have hMpos : 0 < M := by linarith
  have hSpos : 0 < S := by linarith
  have hSqrtS_ge1 : 1 ≤ Real.sqrt S := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hS1
  have hSqrtS_leM : Real.sqrt S ≤ Real.sqrt M := Real.sqrt_le_sqrt hSM
  have hSqrtM_pos : 0 < Real.sqrt M := Real.sqrt_pos.mpr hMpos
  have hSqrtS_pos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
  have hM_eq : M / Real.sqrt M = Real.sqrt M := by
    rw [div_eq_iff hSqrtM_pos.ne']
    exact (Real.mul_self_sqrt hMpos.le).symm
  refine ⟨?_, ?_, ?_, hM_eq, ?_⟩
  · rw [← hM_eq]
    exact div_le_div_of_nonneg_left hMpos.le hSqrtS_pos hSqrtS_leM
  · exact div_le_self hMpos.le hSqrtS_ge1
  · simp
  · exact div_le_div_of_nonneg_left hMpos.le (Real.sqrt_pos.mpr (by linarith))
      (Real.sqrt_le_sqrt h12_2)

/-- **CHKLS24 Theorem 9 `T_5` Zero-QRAM Endpoint & Theorem 12 QRAM-Free Circuit Ordering
(`arXiv:2410.15565`, Theorems 9 & 12)**:
1. At `γ = 1` (zero QRAM), Theorem 9's bounded-QRAM quantum sieving exponent
   `-(1/2) log₂(γ - 2/3 + (2/3) √(1 - 3γ/4))` equals the EXACT classical `BDGL16` exponent
   `(1/2) log₂(3/2)`!
2. Theorem 12's QRAM-free exponential-qubit (`2^{0.2075 d}` qubits) circuit depth exponent
   `0.279` strictly beats classical sieving (`0.2925`) while remaining strictly above
   full-QRAM `BCSS23` (`0.2563`)! -/
theorem chkls24_t5_endpoints_and_qram_free_circuit :
    (-(1 / 2 : ℝ) * (Real.log ((1 : ℝ) - 2 / 3 + (2 / 3) * Real.sqrt (1 - 3 / 4)) / Real.log 2) =
      (1 / 2 : ℝ) * (Real.log (3 / 2) / Real.log 2)) ∧
    (RedCostModel.BCSS23.linearSlopeLower < (279 / 1000 : ℚ) ∧
      (279 / 1000 : ℚ) < (2925 / 10000 : ℚ)) := by
  refine ⟨?_, ?_⟩
  · have hsqrt : Real.sqrt ((1 : ℝ) - 3 / 4) = 1 / 2 := by
      have h14 : (1 : ℝ) - 3 / 4 = (1 / 2) ^ 2 := by norm_num
      rw [h14, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]
    have h23 : (1 : ℝ) - 2 / 3 + 2 / 3 * (1 / 2) = (3 / 2 : ℝ)⁻¹ := by norm_num
    rw [h23, Real.log_inv]
    ring
  · norm_num [RedCostModel.linearSlopeLower]

/-! ### Wave 10 — Physical 2D/3D Mesh & Concrete BDGL Overhead Theorems (`Jaq24` `2024/080`, `Duc22` `2022/922`) -/

/-- **Jaques 3D Zero-Memory-Cost & 2D Recursive Mesh Optimality (`IACR CiC 2024`, `ePrint 2024/080`,
Corollary 2 & Theorem 1)**:
1. In 3D physical space (`∆ = 1/3`), recursive `SphereFilter` routing exponent
   `0.20752 · (1 + 1/3)` is strictly below `0.2925`, so `max(0.2925, 0.20752 · 4/3) = 0.2925`
   (ZERO asymptotic memory-access penalty, strictly beating naive 3D RAM `0.2925 + 0.20752/3`)!
2. In 2D physical space (`∆ = 1/2`), recursive `SphereFilter` (`0.20752 · 3/2 = 0.31128`) strictly
   beats BOTH 1-level mesh `BDGL16` (`0.3495`, Theorem 1) AND naive 2D RAM (`0.2925 + 0.20752/2`)! -/
theorem jaq24_3d_free_memory_and_2d_beats_naive :
    (max (2925 / 10000 : ℚ) ((20752 / 100000) * (1 + 1 / 3)) = 2925 / 10000) ∧
    ((2925 / 10000 : ℚ) < (2925 / 10000) + (20752 / 100000) / 3) ∧
    ((20752 / 100000 : ℚ) * (1 + 1 / 2) < 3495 / 10000) ∧
    ((3495 / 10000 : ℚ) < (2925 / 10000) + (20752 / 100000) / 2) := by
  norm_num

/-- **Ducas Concrete BDGL Overhead Bracket (`PQCrypto 2022`, `ePrint 2022/922`, §4.3 & §5.1)**:
`G6K` (optimistic recycling), `MATZOV` (idealized BDGL), and `Duc22` (`+5.1b` progressive
product-code rate-distortion overhead) form a strictly ordered concrete classical sieving bracket! -/
theorem duc22_overhead_brackets_matzov_and_g6k :
    (RedCostModel.G6K.nnParams).1 < (RedCostModel.MATZOV.nnParams).1 ∧
    (RedCostModel.G6K.nnParams).2 < (RedCostModel.MATZOV.nnParams).2 ∧
    (RedCostModel.MATZOV.nnParams).1 = (RedCostModel.Duc22.nnParams).1 ∧
    (RedCostModel.MATZOV.nnParams).2 < (RedCostModel.Duc22.nnParams).2 ∧
    (RedCostModel.Duc22.nnParams).2 - (RedCostModel.MATZOV.nnParams).2 = 51 / 10 := by
  norm_num [RedCostModel.nnParams]

/-! ### Wave 11 — Chailloux–Loyer (`PQCrypto 2023`, `ePrint 2023/200`) Classical & Quantum 3/4-Tuple Sieves -/

/-- **Chailloux–Loyer Classical Tuple-Sieve Pareto Dominance (`PQCrypto 2023`, `ePrint 2023/200`,
Prop. 13 & Table 3)**:
1. At the 3-sieve minimal RAM tier (`0.1887 β`), `CL23_C3` (`0.3240 β`, tailored-LSF 4-sieve)
   strictly beats BOTH `CL23` Prop. 13 3-sieve (`0.3380 β`) AND `HK3Sieve` (`0.3588 β`) with
   identical memory exponent `0.1887`.
2. At the intermediate `0.1800 β` RAM tier, `CL23_C4` (`0.3520 β`) strictly bridges
   `HK4Sieve` (`0.3962 β` @ `0.1724 β`) and `CL23_C3` (`0.3240 β` @ `0.1887 β`)! -/
theorem cl23_classical_tuple_sieve_pareto_dominance :
    RedCostModel.CL23_C3.memExponent = RedCostModel.HK3Sieve.memExponent ∧
    RedCostModel.CL23_C3.linearSlopeLower < (3380 / 10000 : ℚ) ∧
    (3380 / 10000 : ℚ) < RedCostModel.HK3Sieve.linearSlopeLower ∧
    RedCostModel.HK4Sieve.memExponent < RedCostModel.CL23_C4.memExponent ∧
    RedCostModel.CL23_C4.memExponent < RedCostModel.CL23_C3.memExponent ∧
    RedCostModel.CL23_C3.linearSlopeLower < RedCostModel.CL23_C4.linearSlopeLower ∧
    RedCostModel.CL23_C4.linearSlopeLower < RedCostModel.HK4Sieve.linearSlopeLower := by
  norm_num [RedCostModel.memExponent, RedCostModel.linearSlopeLower]

/-- **Chailloux–Loyer Quantum 4-Sieve Time–Memory Ladder (`PQCrypto 2023`, `ePrint 2023/200`,
Propositions 17–18 & Table 5)**:
`CL23_Q4` (`0.3276 β` @ `0.1724 β` QRAM) and `CL23_Q4_opt` (`0.3120 β` @ `0.1813 β` QRAM)
form a strictly monotone sub-3-sieve quantum RAM trade-off ladder below `Q3Sieve`
(`0.2846 β` @ `0.1887 β`) and `ChaLoy21` (`0.2570 β` @ `0.2075 β`), while beating
classical `HK4Sieve` (`0.3962 β`) at the exact same minimal `0.1724 β` memory! -/
theorem cl23_quantum_4sieve_ram_tradeoff :
    RedCostModel.CL23_Q4.memExponent = RedCostModel.HK4Sieve.memExponent ∧
    RedCostModel.CL23_Q4.memExponent < RedCostModel.CL23_Q4_opt.memExponent ∧
    RedCostModel.CL23_Q4_opt.memExponent < RedCostModel.Q3Sieve.memExponent ∧
    RedCostModel.Q3Sieve.memExponent < RedCostModel.ChaLoy21.memExponent ∧
    RedCostModel.Q3Sieve.linearSlopeLower < RedCostModel.CL23_Q4_opt.linearSlopeLower ∧
    RedCostModel.CL23_Q4_opt.linearSlopeLower < RedCostModel.CL23_Q4.linearSlopeLower ∧
    RedCostModel.CL23_Q4.linearSlopeLower < RedCostModel.HK4Sieve.linearSlopeLower := by
  norm_num [RedCostModel.memExponent, RedCostModel.linearSlopeLower]

/-- **Ducas–Stevens–van Woerden (`CRYPTO 2021`, `ePrint 2021/141`, §7.2–7.3, Table 1)
GPU SubSieve DualHash Lift Monotonicity & Cost Advantage**:
`SubSieve` (`subSieveExtraLift β = min 12 (β / 16)`) is monotone in `β`, strictly positive for
every `β ≥ 16`, bounded above by `12` (preserving the asymptotic `0.292 β` slope), and has
strictly lower per-gate constant (`16.2 < 16.4`) than `G6K` (`2019/089`) due to `DBSize 2.77 vs 3.2`! -/
theorem subsieve_d4f_beats_standard_d4f {b1 b2 : ℕ} (h12 : b1 ≤ b2) (hb16 : 16 ≤ b1) :
    0 < RedCostModel.subSieveExtraLift b1 ∧
    RedCostModel.subSieveExtraLift b1 ≤ RedCostModel.subSieveExtraLift b2 ∧
    RedCostModel.subSieveExtraLift b2 ≤ 12 ∧
    (RedCostModel.SubSieve.nnParams).1 = (RedCostModel.G6K.nnParams).1 ∧
    (RedCostModel.SubSieve.nnParams).2 < (RedCostModel.G6K.nnParams).2 := by
  refine ⟨?_, ?_, Nat.min_le_left _ _, by norm_num [RedCostModel.nnParams], by norm_num [RedCostModel.nnParams]⟩
  · unfold RedCostModel.subSieveExtraLift; omega
  · exact min_le_min_left 12 (Nat.div_le_div_right h12)

/-- **Exact Progressive-BKZ Geometric Tour-Sum Bracketing (`2021/141` & `MATZOV 2022/1000`)**:
For ANY positive sieve exponent `c > 0` and ANY blocksize `β : ℕ`, the exact progressive-BKZ
geometric tour sum `∑_{k=0}^{β} 2^{c k}` is tightly bracketed between the single top-blocksize
cost `2^{c β}` and `2^{c β} / (1 - 2^{-c})`! -/
theorem progressive_bkz_geometric_sum_bounds {c : ℝ} (hc : 0 < c) (beta : ℕ) :
    (2 : ℝ) ^ (c * (beta : ℝ)) ≤ ∑ k ∈ Finset.range (beta + 1), (2 : ℝ) ^ (c * (k : ℝ)) ∧
    ∑ k ∈ Finset.range (beta + 1), (2 : ℝ) ^ (c * (k : ℝ)) <
      (2 : ℝ) ^ (c * (beta : ℝ)) / (1 - (2 : ℝ) ^ (-c)) := by
  set r : ℝ := (2 : ℝ) ^ c
  have hrGt1 : 1 < r := Real.one_lt_rpow (by norm_num) hc
  have hrPos : 0 < r := by linarith
  have hterm : ∀ k : ℕ, (2 : ℝ) ^ (c * (k : ℝ)) = r ^ k := by
    intro k
    rw [← Real.rpow_natCast r k, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsumEq : ∑ k ∈ Finset.range (beta + 1), (2 : ℝ) ^ (c * (k : ℝ)) =
      (r ^ (beta + 1) - 1) / (r - 1) := by
    simp_rw [hterm]
    exact geom_sum_eq (ne_of_gt hrGt1) (beta + 1)
  constructor
  · have hmem : beta ∈ Finset.range (beta + 1) := Finset.mem_range.mpr (Nat.lt_succ_self beta)
    exact Finset.single_le_sum (f := fun k : ℕ => (2 : ℝ) ^ (c * (k : ℝ))) (fun k _ => by positivity) hmem
  · rw [hsumEq, hterm beta]
    have hinv : (2 : ℝ) ^ (-c) = r⁻¹ := Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) c
    rw [hinv]
    have hdenPos : 0 < r - 1 := sub_pos.mpr hrGt1
    have h1mPos : 0 < 1 - r⁻¹ := by
      have : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hrGt1
      linarith
    have heqRhs : r ^ beta / (1 - r⁻¹) = r ^ (beta + 1) / (r - 1) := by
      rw [pow_succ, div_eq_div_iff (ne_of_gt h1mPos) (ne_of_gt hdenPos)]
      have hmul : (1 - r⁻¹) * r = r - 1 := by
        rw [sub_mul, one_mul, inv_mul_cancel₀ (ne_of_gt hrPos)]
      calc
        r ^ beta * (r - 1) = r ^ beta * ((1 - r⁻¹) * r) := by rw [hmul]
        _ = r ^ beta * r * (1 - r⁻¹) := by ring
    rw [heqRhs]
    exact div_lt_div_of_pos_right (by linarith) hdenPos

/-- **Zalka Parallel-Grover `MAXDEPTH` Depth–Work Lower Bound (`AGPS20 2019/1161` §6 &
`Jaques–Schanck 2019/272`)**:
If an inner Grover/quantum-walk search requires sequential depth `T_seq > 0` and hardware enforces
`0 < D < T_seq` (`MAXDEPTH`), splitting across `S = (T_seq / D)^2` parallel quantum processors:
1. Reduces sequential depth to `T_seq / √S = D`;
2. Increases total gate work strictly to `S · D = T_seq^2 / D > T_seq` (with monotone increase
   as `D` shrinks: `0 < D₁ < D₂ < T_seq → T_seq^2 / D₂ < T_seq^2 / D₁`)! -/
theorem zalka_parallel_grover_depth_work_bound {T_seq D₁ D₂ : ℝ}
    (hD1 : 0 < D₁) (hD12 : D₁ < D₂) (hD2T : D₂ < T_seq) :
    T_seq / Real.sqrt ((T_seq / D₂) ^ 2) = D₂ ∧
    T_seq < (T_seq / D₂) ^ 2 * D₂ ∧
    (T_seq / D₂) ^ 2 * D₂ < (T_seq / D₁) ^ 2 * D₁ := by
  have hD2 : 0 < D₂ := lt_trans hD1 hD12
  have hT : 0 < T_seq := lt_trans hD2 hD2T
  have hratioPos : 0 < T_seq / D₂ := div_pos hT hD2
  have hwork2 : (T_seq / D₂) ^ 2 * D₂ = T_seq ^ 2 / D₂ := by
    field_simp [hD2.ne']
  have hwork1 : (T_seq / D₁) ^ 2 * D₁ = T_seq ^ 2 / D₁ := by
    field_simp [hD1.ne']
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_sq (le_of_lt hratioPos)]
    field_simp [hD2.ne', hT.ne']
  · rw [hwork2, lt_div_iff₀ hD2]
    nlinarith
  · rw [hwork2, hwork1]
    exact div_lt_div_of_pos_left (sq_pos_of_pos hT) hD1 hD12

/-- **All-31-Model Soundness of `RedCostModel.boundedCostLower`**:
For EVERY `model : RedCostModel` (all 31 models including `d`-decreasing enumeration models
`.ABFKSW20`, `.ABLR21`, `.QEnum`, and `.CheNgu12`), EVERY `beta ≥ 40`, EVERY `dMin ≤ d`, and
`10 ≤ prec`: `(model.boundedCostLower beta dMin prec : ℝ) ≤ log2CostReal model beta d`! -/
theorem boundedCostLower_sound (model : RedCostModel) {beta dMin d prec : ℕ}
    (h40 : 40 ≤ beta) (hd : dMin ≤ d) (hprec : 10 ≤ prec) :
    (model.boundedCostLower beta dMin prec : ℝ) ≤ log2CostReal model beta d := by
  unfold RedCostModel.boundedCostLower
  by_cases hfast : (decide (0 < model.linearSlopeLower) && model.progCGuard prec) = true
  · rw [ite_eq_left hfast]
    obtain ⟨hlinDec, hprog⟩ := Bool.and_eq_true_iff.mp hfast
    have hlinPos : 0 < model.linearSlopeLower := of_decide_eq_true hlinDec
    have hc := (log2Cost_contains model (by omega : 20 ≤ beta) hprec hprog (d := dMin)).1
    exact le_trans hc (log2CostReal_mono_d_of_linearSlope hlinPos beta hd)
  · rw [ite_eq_right hfast]
    exact unboundedCostBlockLower_sound model h40 le_rfl le_rfl hd

/-! ### Wave 25: `gsaLogVol` / `gsaLogNorm` Interval Soundness & Universal `progCGuard_eq_true` -/

/-- **Interval Soundness of `gsaLogVol`**:
For `0 < q`, positive interval `xiI ∋ xi` (`0 < xiI.lo`), and matching optional positive
embedding factor `tauI ∋ tau`, `gsaLogVol d n q xiI tauI prec` soundly encloses
`gsaLogVolReal d n q xi tau`. -/
theorem gsaLogVol_contains (d n q : ℕ) (hq : 0 < q)
    {xiI : Interval} {xi : ℝ} (hxi : xiI.Contains xi) (hxiPos : 0 < xiI.lo)
    {tauI : Option Interval} {tau : Option ℝ}
    (htau : match tauI, tau with
      | none, none => True
      | some tI, some t => tI.Contains t ∧ 0 < tI.lo
      | _, _ => False)
    (prec : ℕ := defaultPrec) :
    (gsaLogVol d n q xiI tauI prec).Contains (gsaLogVolReal d n q xi tau) := by
  have hlogQ := logRat_contains (q : ℚ) (Nat.cast_pos.mpr hq) prec
  have hlogXi := hxi.log hxiPos prec
  have htermXi := hlogXi.scaleNonneg (Nat.cast_nonneg n)
  cases tauI with
  | none =>
    cases tau with
    | none =>
      unfold gsaLogVol gsaLogVolReal
      have htermQ := hlogQ.scaleNonneg (Nat.cast_nonneg (d - n))
      simpa [Rat.cast_natCast] using htermQ.add htermXi
    | some _ => cases htau
  | some tI =>
    cases tau with
    | none => cases htau
    | some t =>
      obtain ⟨htC, htPos⟩ := htau
      unfold gsaLogVol gsaLogVolReal
      have htermQ := hlogQ.scaleNonneg (Nat.cast_nonneg (d - n - 1))
      have hlogT := htC.log htPos prec
      simpa [Rat.cast_natCast] using (htermQ.add htermXi).add hlogT

/-- **Interval Soundness of `gsaLogNorm`**:
For `0 < d`, `0 < q`, `8 ≤ prec`, positive `xiI ∋ xi`, and matching optional positive
`tauI ∋ tau`, `gsaLogNorm d n q beta xiI tauI i prec` soundly encloses
`gsaLogNormReal d n q beta xi tau i`. -/
theorem gsaLogNorm_contains (d n q beta i : ℕ) (hd : 0 < d) (hq : 0 < q)
    {xiI : Interval} {xi : ℝ} (hxi : xiI.Contains xi) (hxiPos : 0 < xiI.lo)
    {tauI : Option Interval} {tau : Option ℝ}
    (htau : match tauI, tau with
      | none, none => True
      | some tI, some t => tI.Contains t ∧ 0 < tI.lo
      | _, _ => False)
    (prec : ℕ := defaultPrec) (hprec : 8 ≤ prec := by omega) :
    (gsaLogNorm d n q beta xiI tauI i prec).Contains (gsaLogNormReal d n q beta xi tau i) := by
  unfold gsaLogNorm gsaLogNormReal
  have hlogD := logDeltaInterval_contains beta prec hprec
  have hlogV := gsaLogVol_contains d n q hq hxi hxiPos htau prec
  have hcoeff : (ofInt ((d : ℤ) - 1 - 2 * (i : ℤ))).Contains ((d : ℝ) - 1 - 2 * (i : ℝ)) := by
    simpa [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, Int.cast_ofNat] using
      ofInt_contains ((d : ℤ) - 1 - 2 * (i : ℤ))
  have hterm1 := hcoeff.mulRound hlogD prec
  have hdPosQ : (0 : ℚ) < (ofNat d).lo := by
    simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hd)
  have hterm2 := hlogV.divPos (ofNat_contains d) hdPosQ prec
  exact (hterm1.add hterm2).roundOut prec

private theorem expSmallRat_nonneg_and_hi_le {u : ℚ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 8)
    {prec : ℕ} (hprec : 10 ≤ prec) :
    0 ≤ (expSmallRat u (seriesOrder prec) prec).lo ∧
    ((expSmallRat u (seriesOrder prec) prec).hi : ℝ) ≤ Real.exp (u : ℝ) + 1 / 500 := by
  set n := seriesOrder prec
  have hn5 : n = 5 ∨ n = 8 := by
    unfold n seriesOrder; split_ifs <;> simp
  have hnPos : 0 < n := by rcases hn5 with h | h <;> omega
  have huAbs : |(u : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (by exact_mod_cast hu0)]
    have h1 : ((u : ℚ) : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := Rat.cast_le.mpr hu1
    norm_num at h1; linarith
  have hbound := Real.exp_bound huAbs hnPos
  rw [abs_sub_le_iff] at hbound
  set rem : ℚ := ((if 0 ≤ u then u else -u) ^ n) * ((n + 1 : ℕ) : ℚ) / (((fact n) * n : ℕ) : ℚ)
  have hremEq : (rem : ℝ) = |(u : ℝ)| ^ n * (((n.succ : ℕ) : ℝ) / ((Nat.factorial n : ℝ) * (n : ℝ))) := by
    dsimp only [rem]
    rw [ite_eq_left hu0]
    rw [abs_of_nonneg (by exact_mod_cast hu0)]
    push_cast [fact_eq]
    ring
  have hremLe : rem ≤ 1 / 100000 := by
    dsimp only [rem]
    rw [ite_eq_left hu0]
    have hpow : u ^ n ≤ (1 / 8 : ℚ) ^ n := pow_le_pow_left₀ hu0 hu1 n
    rcases hn5 with h5 | h8
    · rw [h5] at hpow ⊢
      have h1 : u ^ 5 * ((5 + 1 : ℕ) : ℚ) / ((fact 5 * 5 : ℕ) : ℚ) ≤
          (1 / 8 : ℚ) ^ 5 * ((5 + 1 : ℕ) : ℚ) / ((fact 5 * 5 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by norm_num)) (by positivity)
      have h2 : (1 / 8 : ℚ) ^ 5 * ((5 + 1 : ℕ) : ℚ) / ((fact 5 * 5 : ℕ) : ℚ) ≤ 1 / 100000 := by
        norm_num [fact]
      exact le_trans h1 h2
    · rw [h8] at hpow ⊢
      have h1 : u ^ 8 * ((8 + 1 : ℕ) : ℚ) / ((fact 8 * 8 : ℕ) : ℚ) ≤
          (1 / 8 : ℚ) ^ 8 * ((8 + 1 : ℕ) : ℚ) / ((fact 8 * 8 : ℕ) : ℚ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (by norm_num)) (by positivity)
      have h2 : (1 / 8 : ℚ) ^ 8 * ((8 + 1 : ℕ) : ℚ) / ((fact 8 * 8 : ℕ) : ℚ) ≤ 1 / 100000 := by
        norm_num [fact]
      exact le_trans h1 h2
  have hremLeR : (rem : ℝ) ≤ 1 / 100000 := by
    have h1 : (rem : ℝ) ≤ ((1 / 100000 : ℚ) : ℝ) := Rat.cast_le.mpr hremLe
    norm_num at h1; exact h1
  have hpow1024 : (1024 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hprec
  have hinv1024 : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 / 1024 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr hpow1024
  have hinv1024R : (1 : ℝ) / ((2 ^ prec : ℕ) : ℝ) ≤ 1 / 1024 := by
    have : ((1 / ((2 ^ prec : ℕ) : ℚ) : ℚ) : ℝ) ≤ ((1 / 1024 : ℚ) : ℝ) := by exact_mod_cast hinv1024
    simpa [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using this
  have htsub : (expTaylorSum u n : ℝ) - Real.exp (u : ℝ) ≤ (rem : ℝ) ∧
      Real.exp (u : ℝ) - (expTaylorSum u n : ℝ) ≤ (rem : ℝ) := by
    rw [expTaylorSum_eq, hremEq]
    exact ⟨hbound.2, hbound.1⟩
  have hexpGe1 : (1 : ℝ) ≤ Real.exp (u : ℝ) := Real.one_le_exp (by exact_mod_cast hu0)
  constructor
  · unfold expSmallRat roundOut
    dsimp only
    have hf := sub_two_pow_lt_floorDyadic prec (expTaylorSum u n - rem)
    have hloR : (0 : ℝ) < (floorDyadic prec (expTaylorSum u n - rem) : ℝ) := by
      have hfR : (expTaylorSum u n : ℝ) - (rem : ℝ) - 1 / ((2 ^ prec : ℕ) : ℝ) <
          (floorDyadic prec (expTaylorSum u n - rem) : ℝ) := by
        have : ((expTaylorSum u n - rem - 1 / ((2 ^ prec : ℕ) : ℚ) : ℚ) : ℝ) <
            (floorDyadic prec (expTaylorSum u n - rem) : ℝ) := by exact_mod_cast hf
        simpa [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using this
      linarith
    exact le_of_lt (by exact_mod_cast hloR)
  · unfold expSmallRat roundOut
    dsimp only
    have hc := ceilDyadic_lt_add_two_pow prec (expTaylorSum u n + rem)
    have hcR : (ceilDyadic prec (expTaylorSum u n + rem) : ℝ) <
        (expTaylorSum u n : ℝ) + (rem : ℝ) + 1 / ((2 ^ prec : ℕ) : ℝ) := by
      have : (ceilDyadic prec (expTaylorSum u n + rem) : ℝ) <
          ((expTaylorSum u n + rem + 1 / ((2 ^ prec : ℕ) : ℚ) : ℚ) : ℝ) := by exact_mod_cast hc
      simpa [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using this
    linarith

private theorem expRat_evalReduced_base_eq {prec : ℕ} {a b : ℚ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ 1 / 8) (h : ℕ) :
    expRat.evalReduced prec a b h =
      ⟨(expSmallRat a (seriesOrder prec) prec).lo, (expSmallRat b (seriesOrder prec) prec).hi⟩ := by
  have hbase :
      (⟨(expSmallRat a (seriesOrder prec) prec).lo,
        if (a == b) = true then (expSmallRat a (seriesOrder prec) prec).hi
        else (expSmallRat b (seriesOrder prec) prec).hi⟩ : Interval) =
      ⟨(expSmallRat a (seriesOrder prec) prec).lo, (expSmallRat b (seriesOrder prec) prec).hi⟩ := by
    by_cases heq : (a == b) = true
    · rw [ite_eq_left heq, beq_iff_eq.mp heq]
    · rw [ite_eq_right heq]
  cases h with
  | zero =>
    unfold expRat.evalReduced
    simpa only [] using hbase
  | succ h' =>
    unfold expRat.evalReduced
    have hcond : (decide ((if 0 ≤ a then a else -a) ≤ 1 / 8) &&
        decide ((if 0 ≤ b then b else -b) ≤ 1 / 8)) = true := by
      rw [ite_eq_left ha, ite_eq_left (le_trans ha hab)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨le_trans hab hb, hb⟩
    rw [ite_eq_left hcond]
    simpa only [] using hbase

private theorem mulRound_self_nonneg_and_hi_le {I : Interval} {B : ℝ}
    (hlo : 0 ≤ I.lo) (hval : I.lo ≤ I.hi) (hhi : (I.hi : ℝ) ≤ B) {prec : ℕ} (hprec : 10 ≤ prec) :
    0 ≤ (mulRound I I prec).lo ∧ ((mulRound I I prec).hi : ℝ) ≤ B ^ 2 + 1 / 1024 := by
  have hmul : mul I I = ⟨I.lo * I.lo, I.hi * I.hi⟩ := mul_of_nonneg hlo hlo
  have hpow1024 : (1024 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hprec
  have hinv1024 : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 / 1024 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr hpow1024
  have hhiNn : (0 : ℝ) ≤ (I.hi : ℝ) := by exact_mod_cast (le_trans hlo hval)
  unfold mulRound roundOut
  rw [hmul]
  dsimp only
  constructor
  · unfold floorDyadic
    apply div_nonneg _ (by positivity)
    have hnumNn : (0 : ℤ) ≤ (I.lo * I.lo).num * ((2 ^ prec : ℕ) : ℤ) :=
      mul_nonneg (Rat.num_nonneg.mpr (mul_nonneg hlo hlo)) (by positivity)
    exact_mod_cast Int.fdiv_nonneg hnumNn (by positivity)
  · have hc := ceilDyadic_lt_add_two_pow prec (I.hi * I.hi)
    have hcR : (ceilDyadic prec (I.hi * I.hi) : ℝ) <
        (I.hi : ℝ) * (I.hi : ℝ) + 1 / 1024 := by
      have h1 : ceilDyadic prec (I.hi * I.hi) < I.hi * I.hi + 1 / 1024 := by linarith
      have h2 : (ceilDyadic prec (I.hi * I.hi) : ℝ) < ((I.hi * I.hi + 1 / 1024 : ℚ) : ℝ) := by
        exact_mod_cast h1
      simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h2
    have hsq : (I.hi : ℝ) * (I.hi : ℝ) ≤ B ^ 2 := by nlinarith
    linarith

private theorem expRat_evalReduced_le_1 {prec : ℕ} (hprec : 10 ≤ prec) :
    ∀ {a b : ℚ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      0 ≤ (expRat.evalReduced prec a b 20).lo ∧
      ((expRat.evalReduced prec a b 20).hi : ℝ) ≤ Real.exp (b : ℝ) + 15 / 100 := by
  have he1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hexp_half : Real.exp (1 / 2 : ℝ) < 17 / 10 := by
    have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hexp_quarter : Real.exp (1 / 4 : ℝ) < 3 / 2 := by
    have hsq : (Real.exp (1 / 4 : ℝ)) ^ 2 = Real.exp (1 / 2 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    nlinarith [Real.exp_pos (1 / 4 : ℝ)]
  have hvalidStep : ∀ (I : Interval) (x : ℝ), 0 ≤ I.lo → I.lo ≤ I.hi → (I.hi : ℝ) ≤ x →
      0 ≤ (mulRound I I prec).lo ∧ (mulRound I I prec).lo ≤ (mulRound I I prec).hi ∧
      ((mulRound I I prec).hi : ℝ) ≤ x ^ 2 + 1 / 1024 := by
    intro I x hlo hval hhi
    have hm := mulRound_self_nonneg_and_hi_le hlo hval hhi hprec
    have hmul : mul I I = ⟨I.lo * I.lo, I.hi * I.hi⟩ := mul_of_nonneg hlo hlo
    have hv : (mulRound I I prec).lo ≤ (mulRound I I prec).hi := by
      unfold mulRound roundOut; rw [hmul]; dsimp only
      exact le_trans (floorDyadic_le prec _)
        (le_trans (mul_le_mul hval hval hlo (le_trans hlo hval)) (le_ceilDyadic prec _))
    exact ⟨hm.1, hv, hm.2⟩
  have h18 : ∀ (h : ℕ) {a b : ℚ}, 0 ≤ a → a ≤ b → b ≤ 1 / 8 →
      0 ≤ (expRat.evalReduced prec a b h).lo ∧
      (expRat.evalReduced prec a b h).lo ≤ (expRat.evalReduced prec a b h).hi ∧
      ((expRat.evalReduced prec a b h).hi : ℝ) ≤ Real.exp (b : ℝ) + 1 / 500 := by
    intro h a b ha hab hb
    rw [expRat_evalReduced_base_eq ha hab hb h]
    have haB := expSmallRat_nonneg_and_hi_le ha (le_trans hab hb) hprec
    have hbB := expSmallRat_nonneg_and_hi_le (le_trans ha hab) hb hprec
    have hnPos : 0 < seriesOrder prec := by unfold seriesOrder; split_ifs <;> omega
    have haC := expSmallRat_contains a (by
      rw [abs_of_nonneg (by exact_mod_cast ha)]
      have h1 : (a : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := Rat.cast_le.mpr (le_trans hab hb)
      norm_num at h1; linarith) hnPos prec
    have hbC := expSmallRat_contains b (by
      rw [abs_of_nonneg (by exact_mod_cast (le_trans ha hab))]
      have h1 : (b : ℝ) ≤ ((1 / 8 : ℚ) : ℝ) := Rat.cast_le.mpr hb
      norm_num at h1; linarith) hnPos prec
    have hval : (expSmallRat a (seriesOrder prec) prec).lo ≤
        (expSmallRat b (seriesOrder prec) prec).hi := by
      have : ((expSmallRat a (seriesOrder prec) prec).lo : ℝ) ≤
          ((expSmallRat b (seriesOrder prec) prec).hi : ℝ) :=
        le_trans haC.1 (le_trans (Real.exp_le_exp.mpr (by exact_mod_cast hab)) hbC.2)
      exact_mod_cast this
    exact ⟨haB.1, hval, hbB.2⟩
  have h14 : ∀ (h : ℕ) {a b : ℚ}, 0 ≤ a → a ≤ b → b ≤ 1 / 4 →
      0 ≤ (expRat.evalReduced prec a b (h + 1)).lo ∧
      (expRat.evalReduced prec a b (h + 1)).lo ≤ (expRat.evalReduced prec a b (h + 1)).hi ∧
      ((expRat.evalReduced prec a b (h + 1)).hi : ℝ) ≤ Real.exp (b : ℝ) + 1 / 100 := by
    intro h a b ha hab hb
    by_cases hb8 : b ≤ 1 / 8
    · have r := h18 (h + 1) ha hab hb8
      exact ⟨r.1, r.2.1, by linarith [r.2.2]⟩
    · unfold expRat.evalReduced
      have hcond : ¬ (decide ((if 0 ≤ a then a else -a) ≤ 1 / 8) &&
          decide ((if 0 ≤ b then b else -b) ≤ 1 / 8)) = true := by
        rw [ite_eq_left (le_trans ha hab)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        intro h; exact hb8 h.2
      rw [ite_eq_right hcond]
      have hsub := h18 h (by linarith : 0 ≤ a / 2) (by linarith : a / 2 ≤ b / 2) (by linarith : b / 2 ≤ 1 / 8)
      have hm := hvalidStep _ _ hsub.1 hsub.2.1 hsub.2.2
      refine ⟨hm.1, hm.2.1, ?_⟩
      have hexpSq : (Real.exp ((b / 2 : ℚ) : ℝ)) ^ 2 = Real.exp (b : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexpLe : Real.exp ((b / 2 : ℚ) : ℝ) ≤ 3 / 2 := by
        have hle : ((b / 2 : ℚ) : ℝ) ≤ 1 / 4 := by
          have h1 : ((b / 2 : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.mpr (by linarith)
          simpa using h1
        exact le_trans (Real.exp_le_exp.mpr hle) hexp_quarter.le
      nlinarith [hm.2.2]
  have h12 : ∀ (h : ℕ) {a b : ℚ}, 0 ≤ a → a ≤ b → b ≤ 1 / 2 →
      0 ≤ (expRat.evalReduced prec a b (h + 2)).lo ∧
      (expRat.evalReduced prec a b (h + 2)).lo ≤ (expRat.evalReduced prec a b (h + 2)).hi ∧
      ((expRat.evalReduced prec a b (h + 2)).hi : ℝ) ≤ Real.exp (b : ℝ) + 4 / 100 := by
    intro h a b ha hab hb
    by_cases hb8 : b ≤ 1 / 8
    · have r := h18 (h + 2) ha hab hb8
      exact ⟨r.1, r.2.1, by linarith [r.2.2]⟩
    · unfold expRat.evalReduced
      have hcond : ¬ (decide ((if 0 ≤ a then a else -a) ≤ 1 / 8) &&
          decide ((if 0 ≤ b then b else -b) ≤ 1 / 8)) = true := by
        rw [ite_eq_left (le_trans ha hab)]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        intro h; exact hb8 h.2
      rw [ite_eq_right hcond]
      have hsub := h14 h (by linarith : 0 ≤ a / 2) (by linarith : a / 2 ≤ b / 2) (by linarith : b / 2 ≤ 1 / 4)
      have hm := hvalidStep _ _ hsub.1 hsub.2.1 hsub.2.2
      refine ⟨hm.1, hm.2.1, ?_⟩
      have hexpSq : (Real.exp ((b / 2 : ℚ) : ℝ)) ^ 2 = Real.exp (b : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have hexpLe : Real.exp ((b / 2 : ℚ) : ℝ) ≤ 3 / 2 := by
        have hle : ((b / 2 : ℚ) : ℝ) ≤ 1 / 4 := by
          have h1 : ((b / 2 : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) := Rat.cast_le.mpr (by linarith)
          simpa using h1
        exact le_trans (Real.exp_le_exp.mpr hle) hexp_quarter.le
      nlinarith [hm.2.2]
  intro a b ha hab hb
  by_cases hb8 : b ≤ 1 / 8
  · have r := h18 20 ha hab hb8
    exact ⟨r.1, by linarith [r.2.2]⟩
  · unfold expRat.evalReduced
    have hcond : ¬ (decide ((if 0 ≤ a then a else -a) ≤ 1 / 8) &&
        decide ((if 0 ≤ b then b else -b) ≤ 1 / 8)) = true := by
      rw [ite_eq_left (le_trans ha hab)]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      intro h; exact hb8 h.2
    rw [ite_eq_right hcond]
    have hsub := h12 17 (by linarith : 0 ≤ a / 2) (by linarith : a / 2 ≤ b / 2) (by linarith : b / 2 ≤ 1 / 2)
    have hm := hvalidStep _ _ hsub.1 hsub.2.1 hsub.2.2
    refine ⟨hm.1, ?_⟩
    have hexpSq : (Real.exp ((b / 2 : ℚ) : ℝ)) ^ 2 = Real.exp (b : ℝ) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have hexpLe : Real.exp ((b / 2 : ℚ) : ℝ) ≤ 17 / 10 := by
      have hle : ((b / 2 : ℚ) : ℝ) ≤ 1 / 2 := by
        have h1 : ((b / 2 : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr (by linarith)
        simpa using h1
      exact le_trans (Real.exp_le_exp.mpr hle) hexp_half.le
    nlinarith [hm.2.2]

private theorem pow2_neg_hi_lt_one {a : ℚ} (haLo : 1 / 4 ≤ a) (haHi : a ≤ 1 / 2)
    {prec : ℕ} (hprec : 10 ≤ prec) :
    (pow2 (point (-a)) prec).hi < 1 := by
  have hpow1024 : (1024 : ℚ) ≤ ((2 ^ prec : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) hprec
  have hinv1024 : 1 / ((2 ^ prec : ℕ) : ℚ) ≤ 1 / 1024 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr hpow1024
  have hpow16384 : (16384 : ℚ) ≤ ((2 ^ (prec + 4) : ℕ) : ℚ) := by
    exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 14 ≤ prec + 4 by omega)
  have hinv16384 : 1 / ((2 ^ (prec + 4) : ℕ) : ℚ) ≤ 1 / 16384 :=
    (one_div_le_one_div (by positivity) (by norm_num)).mpr hpow16384
  have hln2Lo : ln2.lo = 6931471803 / 10000000000 := rfl
  have hln2Hi : ln2.hi = 6931471808 / 10000000000 := rfl
  set M := mulRound (point (-a)) ln2 prec
  have hmulEq : mul (point (-a)) ln2 = ⟨(-a) * ln2.hi, (-a) * ln2.lo⟩ := by
    unfold mul
    have hnot : ¬ (0 : ℚ) ≤ (point (-a)).lo := by dsimp [point]; linarith
    have hhi0 : (point (-a)).hi ≤ 0 := by dsimp [point]; linarith
    have hlnPos : (0 : ℚ) ≤ ln2.lo := by rw [hln2Lo]; norm_num
    rw [ite_eq_right hnot, ite_eq_left hhi0, ite_eq_left hlnPos]
    rfl
  have hMhi_le : M.hi ≤ -17 / 100 := by
    dsimp only [M, mulRound, roundOut]; rw [hmulEq]; dsimp only
    have hc := ceilDyadic_lt_add_two_pow prec ((-a) * ln2.lo)
    rw [hln2Lo] at hc ⊢
    linarith
  have hMhi_ge : -1 / 2 ≤ M.hi := by
    dsimp only [M, mulRound, roundOut]; rw [hmulEq]; dsimp only
    have hc := le_ceilDyadic prec ((-a) * ln2.lo)
    rw [hln2Lo] at hc ⊢
    linarith
  -- `(pow2 (point (-a)) prec).hi = (expRat M.hi prec).hi`
  have hpowHiEq : (pow2 (point (-a)) prec).hi = (expRat M.hi prec).hi := by
    unfold pow2 exp
    dsimp only
    by_cases heq : (M.lo == M.hi) = true
    · rw [ite_eq_left heq, beq_iff_eq.mp heq]
    · rw [ite_eq_right heq]
  rw [hpowHiEq]
  set x : ℚ := M.hi
  -- Prove `ratFloor (x / ln2.hi) = -1`
  have hxDivLo : (-1 : ℚ) < x / ln2.hi := by
    rw [lt_div_iff₀ (by rw [hln2Hi]; norm_num)]
    rw [hln2Hi]; linarith
  have hxDivHi : x / ln2.hi < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by rw [hln2Hi]; norm_num)
  have hkEq : ratFloor (x / ln2.hi) = -1 := by
    have h1 : (ratFloor (x / ln2.hi) : ℚ) < 0 := lt_of_le_of_lt (ratFloor_le _) hxDivHi
    have h2 : (-1 : ℚ) < (ratFloor (x / ln2.hi) : ℚ) + 1 := lt_trans hxDivLo (lt_ratFloor_add_one _)
    have h1Z : ratFloor (x / ln2.hi) < 0 := by exact_mod_cast h1
    have h2Z : (-2 : ℤ) < ratFloor (x / ln2.hi) := by
      have : (-2 : ℚ) < (ratFloor (x / ln2.hi) : ℚ) := by linarith
      exact_mod_cast this
    omega
  unfold expRat
  rw [hkEq]
  dsimp only
  have hnot0 : ¬ (0 : ℤ) ≤ -1 := by omega
  rw [ite_eq_right hnot0]
  set rI : Interval := sub (point x) (neg (scaleNonneg ((-(-1 : ℤ) : ℤ) : ℚ) ln2))
  have hrLo : rI.lo = x + ln2.lo := by dsimp only [rI, sub, neg, scaleNonneg, point]; ring
  have hrHi : rI.hi = x + ln2.hi := by dsimp only [rI, sub, neg, scaleNonneg, point]; ring
  set rR := rI.roundOut (prec + 4)
  have hrRLo_nn : 0 ≤ rR.lo := by
    dsimp only [rR, roundOut]; rw [hrLo]
    have hf := sub_two_pow_lt_floorDyadic (prec + 4) (x + ln2.lo)
    rw [hln2Lo] at hf ⊢; linarith
  have hrR_le : rR.lo ≤ rR.hi := by
    dsimp only [rR, roundOut]
    have h1 : rI.lo ≤ rI.hi := by rw [hrLo, hrHi, hln2Lo, hln2Hi]; linarith
    exact le_trans (floorDyadic_le _ _) (le_trans h1 (le_ceilDyadic _ _))
  have hrRHi_le : rR.hi ≤ 53 / 100 := by
    dsimp only [rR, roundOut]; rw [hrHi]
    have hc := ceilDyadic_lt_add_two_pow (prec + 4) (x + ln2.hi)
    rw [hln2Hi] at hc ⊢; linarith
  have hev := expRat_evalReduced_le_1 hprec hrRLo_nn hrR_le (by linarith : rR.hi ≤ 1)
  have hscale : twoPowInt (-1) = 1 / 2 := by
    unfold twoPowInt; simp
  rw [hscale]
  dsimp only [roundOut]
  have hc := ceilDyadic_lt_add_two_pow prec ((1 / 2 : ℚ) * (expRat.evalReduced prec rR.lo rR.hi 20).hi)
  have hexp53 : Real.exp (53 / 100 : ℝ) < 183 / 100 := by
    have h1 : Real.exp 1 < 272 / 100 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hpow5 : (Real.exp (53 / 100 : ℝ)) ^ 5 < (183 / 100 : ℝ) ^ 5 := by
      rw [← Real.exp_nat_mul]
      have hlt3 : (5 : ℕ) * (53 / 100 : ℝ) < (3 : ℕ) * 1 := by norm_num
      have h3 : Real.exp ((3 : ℕ) * (1 : ℝ)) = (Real.exp 1) ^ 3 := Real.exp_nat_mul 1 3
      calc Real.exp ((5 : ℕ) * (53 / 100 : ℝ))
          < Real.exp ((3 : ℕ) * (1 : ℝ)) := Real.exp_lt_exp.mpr hlt3
        _ = (Real.exp 1) ^ 3 := h3
        _ < (272 / 100 : ℝ) ^ 3 := pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by omega)
        _ < (183 / 100 : ℝ) ^ 5 := by norm_num
    by_contra hge
    push Not at hge
    have : (183 / 100 : ℝ) ^ 5 ≤ (Real.exp (53 / 100 : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by norm_num) hge 5
    linarith
  have hexpR : Real.exp (rR.hi : ℝ) < 183 / 100 := by
    have h53R : (rR.hi : ℝ) ≤ 53 / 100 := by
      have h1 : (rR.hi : ℝ) ≤ ((53 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr hrRHi_le
      norm_num at h1; exact h1
    exact lt_of_le_of_lt (Real.exp_le_exp.mpr h53R) hexp53
  have hcR : (ceilDyadic prec ((1 / 2 : ℚ) * (expRat.evalReduced prec rR.lo rR.hi 20).hi) : ℝ) < 1 := by
    have hlt : (ceilDyadic prec ((1 / 2 : ℚ) * (expRat.evalReduced prec rR.lo rR.hi 20).hi) : ℝ) <
        ((1 / 2 : ℚ) * (expRat.evalReduced prec rR.lo rR.hi 20).hi + 1 / ((2 ^ prec : ℕ) : ℚ) : ℚ) := by
      exact_mod_cast hc
    have hinvR : (1 : ℝ) / ((2 ^ prec : ℕ) : ℝ) ≤ 1 / 1024 := by
      have : ((1 / ((2 ^ prec : ℕ) : ℚ) : ℚ) : ℝ) ≤ ((1 / 1024 : ℚ) : ℝ) := by exact_mod_cast hinv1024
      simpa [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Rat.cast_ofNat] using this
    simp only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_natCast] at hlt
    linarith [hev.2]
  exact_mod_cast hcR

/-- **Universal `RedCostModel.progCGuard` Positivity Across ALL 31 Reduction Cost Models (A11)**:
For EVERY `model : RedCostModel` and EVERY precision `10 ≤ prec`,
`model.progCGuard prec = true` unconditionally! -/
theorem RedCostModel.progCGuard_eq_true (model : RedCostModel) {prec : ℕ} (hprec : 10 ≤ prec) :
    model.progCGuard prec = true := by
  have hNN : ∀ m : RedCostModel,
      1 / 4 ≤ (m.nnParams).1 → (m.nnParams).1 ≤ 1 / 2 →
      decide (0 < (Interval.sub (Interval.point 1)
        (Interval.pow2 (Interval.point (-(m.nnParams).1)) prec)).lo) = true := by
    intro m hlo hhi
    rw [decide_eq_true_eq]
    have hlt := pow2_neg_hi_lt_one hlo hhi hprec
    change 0 < (1 : ℚ) - (pow2 (point (-(m.nnParams).1)) prec).hi
    linarith
  cases model with
  | Kyber | GJ21 | MATZOV | BGJ15_Stream | G6K | SubSieve | Jaq24_3D | Jaq24_2D | Duc22
  | ChaLoy21_d4f | BCSS23_d4f | AGPS20_G | AGPS20_GE19 =>
    exact hNN _ (by norm_num [RedCostModel.nnParams]) (by norm_num [RedCostModel.nnParams])
  | _ => rfl

end

end FormalProof4FHE.LWE.Estimator
