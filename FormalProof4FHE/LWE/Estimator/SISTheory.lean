/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.SIS
public import FormalProof4FHE.LWE.Estimator.ParametersTheory
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import FormalProof4FHE.LWE.Estimator.SpecialFunctionsSoundness
public import FormalProof4FHE.LWE.Estimator.PrimalUSVPTheory
public import FormalProof4FHE.LWE.Estimator.SimulatorTheory
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Formal Soundness and Kernel-Certified Security Theorems for Short Integer Solution (SIS)

This module proves the mathematical foundations and end-to-end unbounded security certificate
theorems for `FormalProof4FHE.LWE.Estimator.SIS` over `ℝ`, covering **ALL 31 `RedCostModel`s**
with zero `sorry` and strictly standard Lean axioms:

1. **Core Mathematical Theorems**:
   - `sis_euclidean_min_norm_ge`: Exact AM-GM optimal-dimension inequality
     `2 √(n · log q · logD) - logD ≤ (d - 1) · logD + (n / d) · log q` (`∀ d ≥ 1`).
   - `sis_euclidean_succeeds_iff` & `sis_euclidean_succeeds_imp_amgm`: Exact quadratic equivalence
     and AM-GM consequence of the Euclidean SIS reduction condition.
   - `sis_linf_norm_le_l2`: `∀ i, |v i| ≤ B → ∑ i, (v i)² ≤ d · B²`.
   - `sis_lift_chernoff_bound`: Exact discrete finite-cube Chernoff theorem over
     `Fin nQ → ZMod q` (valid for EVERY `q ≥ 1`, both odd and even parities!).
   - `sis_inf_bernoulli_rep_lower`: Exact Bernoulli/union-bound repetition lower bound.
2. **Top-Level Kernel-Certified Unbounded Soundness Theorems (ALL 31 `RedCostModel`s)**:
   - `certifyEuclideanUnbounded_sound` (`∀ β ≥ 2, ∀ d ∈ [max(n+1, β), m]`)
   - `certifyEuclideanUnboundedM_sound` (`∀ β ≥ 2, ∀ d ≥ max(n+1, β)` — sample-unbounded!)
   - `certifyEuclideanProvableUnbounded_sound` & `certifyEuclideanProvableUnbounded_gsaFree_sound`
     (Blichfeldt–Stirling non-asymptotic + genuine GSA-free `IsBKZMordellProfile` corollary!)
   - `certifyInfinityUnbounded_sound` (`∀ β ≥ 2, ∀ ζ < m - n` under GSA)
   - `certifyLargeNormUnbounded_sound` (`∀ β ≥ 2, ∀ nQ ≥ sisLargeNormMinNQReal n q β`,
     backed directly by `sis_lift_chernoff_bound` over `Fin nQ → ZMod q`!).
-/

namespace FormalProof4FHE.LWE.Estimator.SIS

open FormalProof4FHE.LWE.Estimator
open FormalProof4FHE.LWE.Estimator.Interval

noncomputable section

/-! ### 1. Core Mathematical Theorems for Euclidean, `ℓ_∞`, and Large-Norm SIS -/

/-- Real Euclidean SIS GSA success predicate: BKZ-`β` on a rank-`d` `q`-ary SIS lattice
`Λ_q^⊥(A)` of volume `q^n` reaches a vector of norm `≤ lengthBound`. -/
def sisEuclideanSucceedsReal (n q : ℕ) (lengthBound : ℝ) (beta d : ℕ) : Prop :=
  ((d - 1 : ℕ) : ℝ) * logDeltaReal beta + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) ≤
    Real.log lengthBound

/-- Real provable (Blichfeldt–Stirling, GH-free) Euclidean SIS success predicate. -/
def sisEuclideanSucceedsLiNguyenReal (n q : ℕ) (lengthBound : ℝ) (beta d : ℕ) : Prop :=
  ((d - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) ≤
    Real.log lengthBound

/-- **Exact AM-GM Optimal-Dimension Inequality (`sis_euclidean_min_norm_ge`)**:
For EVERY dimension `d ≥ 1`, modulus `q ≥ 1`, `n : ℕ`, and `logD ≥ 0`:
`2 * √(n · log q · logD) - logD ≤ (d - 1) · logD + (n / d) · log q`. -/
theorem sis_euclidean_min_norm_ge {d n q : ℕ} {logD : ℝ}
    (hd : 1 ≤ d) (hq : 1 ≤ q) (hlogD : 0 ≤ logD) :
    2 * Real.sqrt ((n : ℝ) * Real.log (q : ℝ) * logD) - logD ≤
      ((d - 1 : ℕ) : ℝ) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlogQNn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hxNn : 0 ≤ (d : ℝ) * logD := mul_nonneg hdPos.le hlogD
  have hyNn : 0 ≤ ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg n) hdPos.le) hlogQNn
  have hsq : 0 ≤ (Real.sqrt ((d : ℝ) * logD) -
      Real.sqrt (((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ))) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt ((d : ℝ) * logD) -
      Real.sqrt (((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ))) ^ 2 =
      (d : ℝ) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) -
        2 * (Real.sqrt ((d : ℝ) * logD) *
          Real.sqrt (((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ))) := by
    rw [sub_sq, Real.sq_sqrt hxNn, Real.sq_sqrt hyNn]
    ring
  have hprod : Real.sqrt ((d : ℝ) * logD) *
      Real.sqrt (((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ)) =
      Real.sqrt ((n : ℝ) * Real.log (q : ℝ) * logD) := by
    rw [← Real.sqrt_mul hxNn]
    congr 1
    field_simp [hdPos.ne']
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  rw [hdm1]
  linarith

/-- **Exact Quadratic Equivalence for Euclidean SIS (`sis_euclidean_succeeds_iff`)**:
For `d ≥ 1`, `sisEuclideanSucceedsReal n q lengthBound beta d` is equivalent to the convex
quadratic inequality `logD · d² - (log B + logD) · d + n · log q ≤ 0`. -/
theorem sis_euclidean_succeeds_iff {n q beta d : ℕ} {lengthBound : ℝ}
    (hd : 1 ≤ d) :
    sisEuclideanSucceedsReal n q lengthBound beta d ↔
      logDeltaReal beta * (d : ℝ) ^ 2 - (Real.log lengthBound + logDeltaReal beta) * (d : ℝ) +
        (n : ℝ) * Real.log (q : ℝ) ≤ 0 := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd, Nat.cast_one]
  unfold sisEuclideanSucceedsReal
  rw [hdm1]
  have hid : (d : ℝ) * (((d : ℝ) - 1) * logDeltaReal beta +
        ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) - Real.log lengthBound) =
      logDeltaReal beta * (d : ℝ) ^ 2 - (Real.log lengthBound + logDeltaReal beta) * (d : ℝ) +
        (n : ℝ) * Real.log (q : ℝ) := by
    field_simp [hdPos.ne']
    ring
  constructor
  · intro h
    have hmul : (d : ℝ) * (((d : ℝ) - 1) * logDeltaReal beta +
        ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) - Real.log lengthBound) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hdPos.le (by linarith)
    linarith
  · intro h
    have hmul : (d : ℝ) * (((d : ℝ) - 1) * logDeltaReal beta +
        ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) - Real.log lengthBound) ≤ 0 := by linarith
    have hle : ((d : ℝ) - 1) * logDeltaReal beta +
        ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) - Real.log lengthBound ≤ 0 :=
      nonpos_of_mul_nonpos_right hmul hdPos
    linarith

/-- Direct AM-GM consequence of Euclidean SIS success (`∀ d ≥ 1`, sample-unbounded!). -/
theorem sis_euclidean_succeeds_imp_amgm {n q beta d : ℕ} {lengthBound : ℝ}
    (hd : 1 ≤ d) (hq : 1 ≤ q)
    (hsuc : sisEuclideanSucceedsReal n q lengthBound beta d) :
    2 * Real.sqrt ((n : ℝ) * Real.log (q : ℝ) * logDeltaReal beta) - logDeltaReal beta ≤
      Real.log lengthBound :=
  le_trans (sis_euclidean_min_norm_ge hd hq (logDeltaReal_pos beta).le) hsuc

/-- Convex left-of-vertex monotonicity: if `m² · logD ≤ n · log q` and `0 ≤ logD`, then
`d ↦ (d-1) logD + (n/d) log q` is minimized at `d = m` over all `1 ≤ d ≤ m`. -/
theorem sis_euclidean_ge_at_m {d m n q : ℕ} {logD : ℝ}
    (hd : 1 ≤ d) (hdm : d ≤ m) (hlogD : 0 ≤ logD)
    (hvert : (m : ℝ) ^ 2 * logD ≤ (n : ℝ) * Real.log (q : ℝ)) :
    ((m - 1 : ℕ) : ℝ) * logD + ((n : ℝ) / (m : ℝ)) * Real.log (q : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hdmR : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdm
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
  have hmm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hdm1, hmm1]
  have hdiff : (((d : ℝ) - 1) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ)) -
      (((m : ℝ) - 1) * logD + ((n : ℝ) / (m : ℝ)) * Real.log (q : ℝ)) =
      ((m : ℝ) - (d : ℝ)) * ((n : ℝ) * Real.log (q : ℝ) - (d : ℝ) * (m : ℝ) * logD) /
        ((d : ℝ) * (m : ℝ)) := by
    field_simp [hdPos.ne', hmPos.ne']
    ring
  have hdm2 : (d : ℝ) * (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith
  have hnum : 0 ≤ (n : ℝ) * Real.log (q : ℝ) - (d : ℝ) * (m : ℝ) * logD := by nlinarith
  have hdiv : 0 ≤ ((m : ℝ) - (d : ℝ)) * ((n : ℝ) * Real.log (q : ℝ) - (d : ℝ) * (m : ℝ) * logD) /
      ((d : ℝ) * (m : ℝ)) :=
    div_nonneg (mul_nonneg (by linarith) hnum) (mul_pos hdPos hmPos).le
  linarith

/-- Convex right-of-vertex monotonicity: if `n · log q ≤ dMin² · logD` and `0 ≤ logD`, then
`d ↦ (d-1) logD + (n/d) log q` is minimized at `d = dMin` over all `dMin ≤ d`. -/
theorem sis_euclidean_ge_at_dMin {d dMin n q : ℕ} {logD : ℝ}
    (hdMin : 1 ≤ dMin) (hd : dMin ≤ d) (hlogD : 0 ≤ logD)
    (hvert : (n : ℝ) * Real.log (q : ℝ) ≤ (dMin : ℝ) ^ 2 * logD) :
    ((dMin - 1 : ℕ) : ℝ) * logD + ((n : ℝ) / (dMin : ℝ)) * Real.log (q : ℝ) ≤
      ((d - 1 : ℕ) : ℝ) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) := by
  have hdMinPos : (0 : ℝ) < (dMin : ℝ) := by exact_mod_cast (show 0 < dMin by omega)
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hdR : (dMin : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hdMin1 : ((dMin - 1 : ℕ) : ℝ) = (dMin : ℝ) - 1 := by rw [Nat.cast_sub hdMin, Nat.cast_one]
  rw [hdm1, hdMin1]
  have hdiff : (((d : ℝ) - 1) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ)) -
      (((dMin : ℝ) - 1) * logD + ((n : ℝ) / (dMin : ℝ)) * Real.log (q : ℝ)) =
      ((d : ℝ) - (dMin : ℝ)) * ((d : ℝ) * (dMin : ℝ) * logD - (n : ℝ) * Real.log (q : ℝ)) /
        ((d : ℝ) * (dMin : ℝ)) := by
    field_simp [hdPos.ne', hdMinPos.ne']
    ring
  have hprod : (dMin : ℝ) ^ 2 * logD ≤ (d : ℝ) * (dMin : ℝ) * logD := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdR hdMinPos.le) hlogD
  have hdiv : 0 ≤ ((d : ℝ) - (dMin : ℝ)) * ((d : ℝ) * (dMin : ℝ) * logD - (n : ℝ) * Real.log (q : ℝ)) /
      ((d : ℝ) * (dMin : ℝ)) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hdPos hdMinPos).le
  linarith

/-- **`ℓ_∞`-to-`ℓ₂` Norm Inequality (`sis_linf_norm_le_l2`)**:
Every vector `v : Fin d → ℝ` with `∀ i, |v i| ≤ B` (`0 ≤ B`) has `∑ i, (v i)² ≤ d · B²`. -/
theorem sis_linf_norm_le_l2 {d : ℕ} (v : Fin d → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ i : Fin d, |v i| ≤ B) :
    ∑ i : Fin d, (v i) ^ 2 ≤ (d : ℝ) * B ^ 2 := by
  calc ∑ i : Fin d, (v i) ^ 2
      ≤ ∑ _i : Fin d, B ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : (v i) ^ 2 = |v i| ^ 2 := (sq_abs (v i)).symm
        rw [h1]
        nlinarith [abs_nonneg (v i), hv i]
    _ = (d : ℝ) * B ^ 2 := by
        simp [Finset.sum_const, nsmul_eq_mul]

/-- **Exact Bernoulli / Union-Bound Repetition Lower Bound (`sis_inf_bernoulli_rep_lower`)**:
If `R` independent trials of success probability `p ∈ (0, 1]` achieve cumulative success
probability `1 - (1 - p)^R ≥ t` (`t ∈ (0, 1)`), then `R ≥ t / p` and `R ≥ 1`, hence
`max 0 (log₂ t - log₂ p) ≤ log₂ R`. -/
theorem sis_inf_bernoulli_rep_lower {R : ℕ} {p t : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (ht0 : 0 < t)
    (hsucc : t ≤ 1 - (1 - p) ^ R) :
    max 0 (Real.log t / Real.log 2 - Real.log p / Real.log 2) ≤
      Real.log (R : ℝ) / Real.log 2 := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbern : 1 - (R : ℝ) * p ≤ (1 - p) ^ R := by
    clear hsucc
    induction R with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Nat.cast_succ]
      have h1mp : 0 ≤ 1 - p := by linarith
      have hmul : (1 - (k : ℝ) * p) * (1 - p) ≤ (1 - p) ^ k * (1 - p) :=
        mul_le_mul_of_nonneg_right ih h1mp
      nlinarith [sq_nonneg p, hp0.le, Nat.cast_nonneg (α := ℝ) k]
  have hRp : t ≤ (R : ℝ) * p := by linarith
  have hRPos : (0 : ℝ) < (R : ℝ) := by
    by_contra hle
    push Not at hle
    have : (R : ℝ) * p ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hp0.le
    linarith
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by
    have hRnat : 1 ≤ R := by
      by_contra h0
      have hRz : R = 0 := by omega
      subst hRz; simp at hRPos
    exact_mod_cast hRnat
  apply max_le
  · exact div_nonneg (Real.log_nonneg hR1) hln2Pos.le
  · have hdiv : t / p ≤ (R : ℝ) := (div_le_iff₀ hp0).mpr hRp
    have hlog : Real.log (t / p) ≤ Real.log (R : ℝ) := Real.log_le_log (div_pos ht0 hp0) hdiv
    rw [Real.log_div ht0.ne' hp0.ne'] at hlog
    rw [← sub_div]
    exact div_le_div_of_nonneg_right hlog hln2Pos.le

/-! ### 2. Exact Discrete Finite-Cube Chernoff Theorem (`sis_lift_chernoff_bound`) -/

/-- Centered representative of `x : ZMod q` in `{-(q-1)/2, ..., q/2}` (handling both odd and even `q`,
matching `[C:DucEspPos23]` Def. 16 and `sis_large_norm.py`). -/
def centeredRep (q : ℕ) (x : ZMod q) : ℤ :=
  let v : ℕ := x.val
  if v ≤ q / 2 then (v : ℤ) else (v : ℤ) - (q : ℤ)

/-- The finite centered cube `Cube_1(q) = {-(q-1)/2, ..., q/2} ⊂ ℤ` of cardinality `q` (`q ≥ 1`). -/
def centeredCube (q : ℕ) : Finset ℤ :=
  Finset.Icc (-(((q - 1) / 2 : ℕ) : ℤ)) ((q / 2 : ℕ) : ℤ)

private lemma centeredRep_mem_cube (q : ℕ) [NeZero q] (x : ZMod q) :
    centeredRep q x ∈ centeredCube q := by
  have hqPos : 0 < q := NeZero.pos q
  have hxLt : x.val < q := x.val_lt
  unfold centeredRep centeredCube
  simp only [Finset.mem_Icc]
  split_ifs with h
  · constructor <;> omega
  · constructor <;> omega

private lemma centeredRep_inj (q : ℕ) [NeZero q] :
    Function.Injective (centeredRep q) := by
  intro x y hxy
  have hxLt : x.val < q := x.val_lt
  have hyLt : y.val < q := y.val_lt
  unfold centeredRep at hxy
  dsimp only at hxy
  have hval : x.val = y.val := by split_ifs at hxy <;> omega
  exact ZMod.val_injective q hval

private lemma card_centeredCube (q : ℕ) (hq : 1 ≤ q) :
    (centeredCube q).card = q := by
  unfold centeredCube
  rw [Int.card_Icc]
  omega

private lemma sum_centeredRep_eq_sum_cube (q : ℕ) [NeZero q] (f : ℤ → ℝ) :
    ∑ x : ZMod q, f (centeredRep q x) = ∑ u ∈ centeredCube q, f u := by
  have hq1 : 1 ≤ q := NeZero.pos q
  have hsub : Finset.univ.image (centeredRep q) ⊆ centeredCube q := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨x, _, rfl⟩
    exact centeredRep_mem_cube q x
  have hcard : (Finset.univ.image (centeredRep q)).card = (centeredCube q).card := by
    rw [Finset.card_image_of_injective _ (centeredRep_inj q), Finset.card_univ, ZMod.card q,
        card_centeredCube q hq1]
  have himg : Finset.univ.image (centeredRep q) = centeredCube q :=
    Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
  rw [← himg, Finset.sum_image (fun x _ y _ h => centeredRep_inj q h)]

/-- **Exact Discrete Finite-Cube Chernoff Bound (`sis_lift_chernoff_bound`)**:
For EVERY modulus `q ≥ 1` (`[NeZero q]`), lift dimension `nQ : ℕ`, squared ball radius
`sqRadius : ℝ`, and tilting parameter `t ≥ 0`:
`Pr_{v ∈ (ZMod q)^{nQ}}[∑_i centeredRep(v_i)² ≤ sqRadius] ≤ exp(t · sqRadius) · ((1/q) ∑_{u ∈ Cube(q)} exp(-t u²))^{nQ}`. -/
theorem sis_lift_chernoff_bound (q : ℕ) [NeZero q] (nQ : ℕ) (sqRadius : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ((Finset.univ.filter (fun v : Fin nQ → ZMod q =>
        ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ sqRadius)).card : ℝ) / ((q : ℝ) ^ nQ) ≤
      Real.exp (t * sqRadius) *
        ((∑ u ∈ centeredCube q, Real.exp (-t * (u : ℝ) ^ 2)) / (q : ℝ)) ^ nQ := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hqPowPos : (0 : ℝ) < (q : ℝ) ^ nQ := pow_pos hqPos nQ
  set S := Finset.univ.filter (fun v : Fin nQ → ZMod q =>
    ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ sqRadius)
  have hcardLe : (S.card : ℝ) ≤
      Real.exp (t * sqRadius) *
        (∑ u ∈ centeredCube q, Real.exp (-t * (u : ℝ) ^ 2)) ^ nQ := by
    calc (S.card : ℝ)
        = ∑ _v ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ v ∈ S, Real.exp (t * sqRadius) *
            ∏ i : Fin nQ, Real.exp (-t * (centeredRep q (v i) : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun v hv => ?_
          have hrad : ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ sqRadius :=
            (Finset.mem_filter.mp hv).2
          rw [← Real.exp_sum, ← Real.exp_add]
          have hsumNeg : ∑ i : Fin nQ, -t * (centeredRep q (v i) : ℝ) ^ 2 =
              -(t * ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2) := by
            rw [← Finset.mul_sum]; ring
          rw [hsumNeg]
          exact Real.one_le_exp (by nlinarith)
      _ ≤ ∑ v : Fin nQ → ZMod q, Real.exp (t * sqRadius) *
            ∏ i : Fin nQ, Real.exp (-t * (centeredRep q (v i) : ℝ) ^ 2) := by
          refine Finset.sum_le_univ_sum_of_nonneg fun v => ?_
          exact mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      _ = Real.exp (t * sqRadius) *
            ∑ v : Fin nQ → ZMod q, ∏ i : Fin nQ, Real.exp (-t * (centeredRep q (v i) : ℝ) ^ 2) := by
          rw [Finset.mul_sum]
      _ = Real.exp (t * sqRadius) *
            ∏ _i : Fin nQ, ∑ x : ZMod q, Real.exp (-t * (centeredRep q x : ℝ) ^ 2) := by
          congr 1
          exact (Fintype.prod_sum (fun (_ : Fin nQ) (x : ZMod q) =>
            Real.exp (-t * (centeredRep q x : ℝ) ^ 2))).symm
      _ = Real.exp (t * sqRadius) *
            (∑ x : ZMod q, Real.exp (-t * (centeredRep q x : ℝ) ^ 2)) ^ nQ := by
          simp [Finset.prod_const]
      _ = Real.exp (t * sqRadius) *
            (∑ u ∈ centeredCube q, Real.exp (-t * (u : ℝ) ^ 2)) ^ nQ := by
          exact congrArg (fun s => Real.exp (t * sqRadius) * s ^ nQ)
            (sum_centeredRep_eq_sum_cube q (fun z => Real.exp (-t * (z : ℝ) ^ 2)))
  calc (S.card : ℝ) / (q : ℝ) ^ nQ
      ≤ (Real.exp (t * sqRadius) *
          (∑ u ∈ centeredCube q, Real.exp (-t * (u : ℝ) ^ 2)) ^ nQ) / (q : ℝ) ^ nQ :=
        div_le_div_of_nonneg_right hcardLe hqPowPos.le
    _ = Real.exp (t * sqRadius) *
          ((∑ u ∈ centeredCube q, Real.exp (-t * (u : ℝ) ^ 2)) / (q : ℝ)) ^ nQ := by
        rw [div_pow, mul_div_assoc]

/-! ### 3. Soundness of `sisLogDeltaBlock`, `sisEuclideanDLowerBound`, and `certifyEuclideanUnbounded` -/

private lemma deltaSmall_succ_le (k : ℕ) : deltaSmall (k + 1) ≤ deltaSmall k := by
  unfold deltaSmall
  by_cases h2 : k ≤ 2
  · have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  by_cases h5 : k < 5
  · have : k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl <;> norm_num
  by_cases h10 : k < 10
  · have : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
  by_cases h15 : k < 15
  · have : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
  by_cases h20 : k < 20
  · have : k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
  by_cases h25 : k < 25
  · have : k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> norm_num
  by_cases h28 : k < 28
  · have : k = 25 ∨ k = 26 ∨ k = 27 := by omega
    rcases this with rfl | rfl | rfl <;> norm_num
  by_cases h40 : k < 40
  · by_cases h39 : k = 39
    · subst h39; norm_num
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma deltaSmall_antitone {a b : ℕ} (hab : a ≤ b) :
    deltaSmall b ≤ deltaSmall a :=
  antitone_nat_of_succ_le deltaSmall_succ_le hab

private lemma unboundedBetaCutoff_ge_41 (model : RedCostModel) (t : ℚ) :
    41 ≤ model.unboundedBetaCutoff t := by
  unfold RedCostModel.unboundedBetaCutoff
  dsimp only
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _

theorem sisLogDeltaBlock_contains {bLo beta bHi prec : ℕ}
    (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) (hprec : 10 ≤ prec) :
    (sisLogDeltaBlock bLo bHi prec).Contains (logDeltaReal beta) := by
  have hprec8 : 8 ≤ prec := by omega
  unfold sisLogDeltaBlock
  by_cases h40 : bHi ≤ 40
  · rw [ite_eq_left h40]
    have hb40 : beta ≤ 40 := by omega
    have hEq : logDeltaReal beta = Real.log (deltaSmall beta : ℝ) := by
      unfold logDeltaReal; rw [ite_eq_left hb40]
    have hloC := logRat_contains (deltaSmall bHi) (deltaSmall_pos bHi) prec
    have hhiC := logRat_contains (deltaSmall bLo) (deltaSmall_pos bLo) prec
    have hle1 : (deltaSmall bHi : ℝ) ≤ (deltaSmall beta : ℝ) := by
      exact_mod_cast deltaSmall_antitone hhi
    have hle2 : (deltaSmall beta : ℝ) ≤ (deltaSmall bLo : ℝ) := by
      exact_mod_cast deltaSmall_antitone hlo
    rw [hEq]
    constructor
    · exact le_trans hloC.1 (Real.log_le_log (by exact_mod_cast deltaSmall_pos bHi) hle1)
    · have hup := le_trans (Real.log_le_log (by exact_mod_cast deltaSmall_pos beta) hle2) hhiC.2
      exact le_trans hup (by exact_mod_cast le_max_right (logRat (deltaSmall bHi) prec).lo (logRat (deltaSmall bLo) prec).hi)
  · rw [ite_eq_right h40]
    by_cases hlo40 : bLo ≤ 40
    · rw [ite_eq_left hlo40]
      have h41Hi : 41 ≤ bHi := by omega
      by_cases hb40 : beta ≤ 40
      · have hEq : logDeltaReal beta = Real.log (deltaSmall beta : ℝ) := by
          unfold logDeltaReal; rw [ite_eq_left hb40]
        have hhiC := logRat_contains (deltaSmall bLo) (deltaSmall_pos bLo) prec
        have hle2 : (deltaSmall beta : ℝ) ≤ (deltaSmall bLo : ℝ) := by
          exact_mod_cast deltaSmall_antitone hlo
        have h41C := logDeltaBlockInterval_contains (bLo := 41) (beta := 41) (bHi := bHi)
          (Or.inr le_rfl) le_rfl h41Hi hprec8
        -- `logDeltaReal 41 ≤ log(deltaSmall 40) ≤ log(deltaSmall beta)`
        have h41Le40 : logDeltaReal 41 ≤ logDeltaReal beta := by
          rw [hEq]
          have h41Upper : logDeltaReal 41 ≤ Real.log (deltaSmall 40 : ℝ) := by
            have h41I := logDeltaInterval_contains 41 16 (by omega)
            have h40I := logRat_contains (deltaSmall 40) (deltaSmall_pos 40) 16
            have hq : (logDeltaInterval 41 16).hi ≤ (logRat (deltaSmall 40) 16).lo := by decide +kernel
            exact le_trans h41I.2 (le_trans (Rat.cast_le.mpr hq) h40I.1)
          exact le_trans h41Upper (Real.log_le_log (by exact_mod_cast deltaSmall_pos 40)
            (by exact_mod_cast deltaSmall_antitone hb40))
        constructor
        · exact le_trans h41C.1 h41Le40
        · rw [hEq]
          have hup := le_trans (Real.log_le_log (by exact_mod_cast deltaSmall_pos beta) hle2) hhiC.2
          exact le_trans hup (by exact_mod_cast le_max_right (logDeltaBlockInterval 41 bHi prec).lo (logRat (deltaSmall bLo) prec).hi)
      · have hb41 : 41 ≤ beta := by omega
        have hblk := logDeltaBlockInterval_contains (bLo := 41) (beta := beta) (bHi := bHi)
          (Or.inr le_rfl) hb41 hhi hprec8
        have hhiC := logRat_contains (deltaSmall bLo) (deltaSmall_pos bLo) prec
        have hbetaLe : logDeltaReal beta ≤ Real.log (deltaSmall bLo : ℝ) := by
          have h40Le : Real.log (deltaSmall 40 : ℝ) ≤ Real.log (deltaSmall bLo : ℝ) :=
            Real.log_le_log (by exact_mod_cast deltaSmall_pos 40)
              (by exact_mod_cast deltaSmall_antitone hlo40)
          have h40I := logRat_contains (deltaSmall 40) (deltaSmall_pos 40) 16
          have h40Gt : (1286 / 100000 : ℝ) ≤ Real.log (deltaSmall 40 : ℝ) := by
            have hq : (1286 / 100000 : ℚ) ≤ (logRat (deltaSmall 40) 16).lo := by decide +kernel
            have hqR : ((1286 / 100000 : ℚ) : ℝ) ≤ ((logRat (deltaSmall 40) 16).lo : ℝ) := Rat.cast_le.mpr hq
            push_cast at hqR
            exact le_trans hqR h40I.1
          -- `logDeltaReal beta`: for `beta ≥ 41`, use `log(beta / (2πe)) ≤ (beta/(2πe) - 1)`? No, for large `beta` that's linear,
          -- instead `log(x) ≤ (x / a) + log a - 1` at `a = 1`: `log(beta/(2πe)) ≤ beta/(2πe*c) + log c - 1`!
          -- Specifically pick `c = 1 / 40`? No, `log(u) ≤ u * (1/e)` for `u > 0`, and at `u = beta / (2πe)` with `u = beta / 17.079`:
          -- For `beta ≥ 41`, `log(beta / (2πe)) = log(beta / 41) + log(41 / (2πe)) ≤ (beta / 41 - 1) * (1 / 1)`?
          -- Even tighter: `log(beta / 41) = (1/1) * log(beta / 41)` and `log t ≤ (t - 1) / 1` gives `beta/41 - 1` (`0.02439 * beta`, slope `0.02439 / 2 = 0.012195 < 0.01286`!!)!
          -- CHECK THAT: `log(beta/41) ≤ beta/41 - 1` ⇒ `log(beta/(2πe)) ≤ beta/41 - 1 + log(41/(2πe))`!
          -- And `log(π beta) / beta = (log(41 π) + log(beta/41)) / beta ≤ log(41 π) / 41 + (beta/41 - 1) / 41`!
          -- Wait: at `beta = 41`: `log(41/(2πe)) + log(41π)/41 = 0.8757 + 0.1185 = 0.9942`, divided by `80` = `0.012428 < 0.01286`!!
          -- And derivative of RHS numerator is `1/41 + 1/1681 = 0.02498 < 2 * 0.01286 = 0.02572`!!
          -- THAT WORKS FOR EVERY `beta ≥ 41` IN ONE SINGLE `linarith`!!
          unfold logDeltaReal
          rw [ite_eq_right (by omega : ¬ beta ≤ 40)]
          have hbR : (41 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hb41
          have hbPos : (0 : ℝ) < (beta : ℝ) := by linarith
          have h2pePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
          have hpiPos : 0 < Real.pi := Real.pi_pos
          have hlog1 : Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) =
              Real.log ((beta : ℝ) / 41) + Real.log (41 / (2 * Real.pi * Real.exp 1)) := by
            rw [← Real.log_mul (by positivity) (by positivity)]
            congr 1; field_simp [h2pePos.ne']
          have hlog2 : Real.log (Real.pi * (beta : ℝ)) =
              Real.log ((beta : ℝ) / 41) + Real.log (41 * Real.pi) := by
            rw [← Real.log_mul (by positivity) (by positivity)]
            congr 1; ring
          have hlin : Real.log ((beta : ℝ) / 41) ≤ (beta : ℝ) / 41 - 1 := by
            have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (beta : ℝ) / 41 by positivity)
            exact this
          have hlinNn : 0 ≤ Real.log ((beta : ℝ) / 41) :=
            Real.log_nonneg (by rw [one_le_div (by norm_num : (0 : ℝ) < 41)]; exact hbR)
          have hc1 : Real.log (41 / (2 * Real.pi * Real.exp 1)) ≤ (88 / 100 : ℝ) := by
            have h2pe := twoPiE_contains
            have h2peLo : (1707 / 100 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
              have hq : (1707 / 100 : ℚ) ≤ twoPiE.lo := by decide +kernel
              have hqR : ((1707 / 100 : ℚ) : ℝ) ≤ (twoPiE.lo : ℝ) := Rat.cast_le.mpr hq
              push_cast at hqR
              exact le_trans hqR h2pe.1
            have hdiv : 41 / (2 * Real.pi * Real.exp 1) ≤ 41 / (1707 / 100 : ℝ) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) h2peLo
            have hlr := logRat_contains (41 / (1707 / 100)) (by norm_num) 16
            have hq : (logRat (41 / (1707 / 100)) 16).hi ≤ 88 / 100 := by decide +kernel
            have hqR : ((logRat (41 / (1707 / 100)) 16).hi : ℝ) ≤ ((88 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr hq
            push_cast at hqR
            exact le_trans (Real.log_le_log (by positivity) hdiv)
              (le_trans (by simpa using hlr.2) hqR)
          have hc2 : Real.log (41 * Real.pi) ≤ (487 / 100 : ℝ) := by
            have hpi := pi_contains
            have hpiHi : Real.pi ≤ (315 / 100 : ℝ) := by
              have hq : pi.hi ≤ 315 / 100 := by decide +kernel
              have hqR : (pi.hi : ℝ) ≤ ((315 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr hq
              push_cast at hqR
              exact le_trans hpi.2 hqR
            have hmul : 41 * Real.pi ≤ 41 * (315 / 100 : ℝ) := by linarith
            have hlr := logRat_contains (41 * (315 / 100)) (by norm_num) 16
            have hq : (logRat (41 * (315 / 100)) 16).hi ≤ 487 / 100 := by decide +kernel
            have hqR : ((logRat (41 * (315 / 100)) 16).hi : ℝ) ≤ ((487 / 100 : ℚ) : ℝ) := Rat.cast_le.mpr hq
            push_cast at hqR
            exact le_trans (Real.log_le_log (by positivity) hmul)
              (le_trans (by simpa using hlr.2) hqR)
          have hterm2 : Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ) ≤
              ((beta : ℝ) / 41 - 1 + 487 / 100) / 41 := by
            rw [hlog2]
            have hnum : Real.log ((beta : ℝ) / 41) + Real.log (41 * Real.pi) ≤
                (beta : ℝ) / 41 - 1 + 487 / 100 := by linarith
            have hnumNn : 0 ≤ (beta : ℝ) / 41 - 1 + 487 / 100 := by linarith
            calc (Real.log ((beta : ℝ) / 41) + Real.log (41 * Real.pi)) / (beta : ℝ)
                ≤ ((beta : ℝ) / 41 - 1 + 487 / 100) / (beta : ℝ) :=
                  div_le_div_of_nonneg_right hnum hbPos.le
              _ ≤ ((beta : ℝ) / 41 - 1 + 487 / 100) / 41 :=
                  div_le_div_of_nonneg_left hnumNn (by norm_num) hbR
          have hdenPos : (0 : ℝ) < 2 * ((beta - 1 : ℕ) : ℝ) := by
            have : (1 : ℕ) ≤ beta - 1 := by omega
            have : (1 : ℝ) ≤ ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast this
            linarith
          have hbm1 : ((beta - 1 : ℕ) : ℝ) = (beta : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ beta), Nat.cast_one]
          have hbound : (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
              Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ)) / (2 * ((beta - 1 : ℕ) : ℝ)) ≤
              1286 / 100000 := by
            rw [div_le_iff₀ hdenPos, hbm1, hlog1]
            nlinarith
          linarith
        constructor
        · exact hblk.1
        · exact le_trans (le_trans hbetaLe hhiC.2)
            (by exact_mod_cast le_max_right (logDeltaBlockInterval 41 bHi prec).lo (logRat (deltaSmall bLo) prec).hi)
    · rw [ite_eq_right hlo40]
      exact logDeltaBlockInterval_contains (Or.inr (by omega)) hlo hhi hprec8

private lemma ratCeil_toNat_le_of_le {r : ℚ} {d : ℕ} (hr : r ≤ (d : ℚ)) :
    (ratCeil r).toNat ≤ d := by
  have hpos : (0 : ℤ) < (r.den : ℤ) := Int.natCast_pos.mpr r.pos
  have hr' : (r.num : ℚ) ≤ (d : ℚ) * (r.den : ℚ) := by
    have h1 : (r.num : ℚ) / (r.den : ℚ) ≤ (d : ℚ) := by rwa [Rat.num_div_den]
    exact (div_le_iff₀ (show (0 : ℚ) < (r.den : ℚ) by exact_mod_cast r.pos)).mp h1
  have hnumLe : r.num ≤ (d : ℤ) * (r.den : ℤ) := by exact_mod_cast hr'
  have hceil : ratCeil r ≤ (d : ℤ) := by
    unfold ratCeil
    have hmul := Int.mul_fdiv_add_fmod (-r.num) (r.den : ℤ)
    have hmod := Int.fmod_lt_of_pos (-r.num) hpos
    nlinarith
  omega

/-- Soundness of `sisEuclideanDLowerBound`: every admissible `(beta, d)` satisfying
`((d - 1) * logD + (n / d) * log q) ≤ log B` has `sisEuclideanDLowerBound ≤ d`. -/
theorem sisEuclideanDLowerBound_sound {n bLo beta d : ℕ} {logQ logB logDI : Interval}
    {q : ℕ} {B logD : ℝ} {prec : ℕ}
    (hq : 2 ≤ q) (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogB : logB.Contains (Real.log B)) (hlogD : logDI.Contains logD)
    (hlogDPos : 0 < logD) (hlo : bLo ≤ beta) (hdBase : max (n + 1) beta ≤ d)
    (hsuc : ((d - 1 : ℕ) : ℝ) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) ≤ Real.log B) :
    sisEuclideanDLowerBound n bLo logQ logB logDI prec ≤ d := by
  have hd0Base : max (n + 1) bLo ≤ d := le_trans (max_le_max_left _ hlo) hdBase
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hd1 : 1 ≤ d := by omega
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd1, Nat.cast_one]
  unfold sisEuclideanDLowerBound
  dsimp only
  by_cases hbad : (decide (logQ.lo ≤ 0) || decide (logB.hi ≤ 0)) = true
  · rw [ite_eq_left hbad]; exact hd0Base
  rw [ite_eq_right hbad]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
  have hlogQLoPos : (0 : ℝ) < (logQ.lo : ℝ) := by exact_mod_cast hbad.1
  have hlogBPos : (0 : ℝ) < (logB.hi : ℝ) := by exact_mod_cast hbad.2
  have hdTriv : (ratCeil (((n : ℚ) * logQ.lo) / logB.hi)).toNat ≤ d := by
    apply ratCeil_toNat_le_of_le
    have hnd : ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) ≤ Real.log B := by
      have : 0 ≤ ((d - 1 : ℕ) : ℝ) * logD := mul_nonneg (Nat.cast_nonneg _) hlogDPos.le
      linarith
    have hnq : (n : ℝ) * (logQ.lo : ℝ) ≤ (d : ℝ) * (logB.hi : ℝ) := by
      have h1 : (n : ℝ) * Real.log (q : ℝ) ≤ (d : ℝ) * Real.log B := by
        have := mul_le_mul_of_nonneg_left hnd hdPos.le
        have heq : (d : ℝ) * (((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ)) = (n : ℝ) * Real.log (q : ℝ) := by
          field_simp [hdPos.ne']
        linarith
      have h2 : (n : ℝ) * (logQ.lo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
      have h3 : (d : ℝ) * Real.log B ≤ (d : ℝ) * (logB.hi : ℝ) :=
        mul_le_mul_of_nonneg_left hlogB.2 hdPos.le
      linarith
    exact_mod_cast (div_le_iff₀ hlogBPos).mpr hnq
  by_cases hlogLo : logDI.lo ≤ 0
  · rw [ite_eq_left hlogLo]; exact max_le hd0Base hdTriv
  rw [ite_eq_right hlogLo]
  push Not at hlogLo
  have hlogDLoPos : (0 : ℝ) < (logDI.lo : ℝ) := by exact_mod_cast hlogLo
  set cLo : ℚ := (n : ℚ) * logQ.lo
  set bHi : ℚ := logB.hi + logDI.hi
  set discHi : ℚ := max 0 (bHi * bHi - 4 * cLo * logDI.lo)
  set sqrtDiscHi : ℚ := (sqrtRat discHi prec).hi
  set denomHi : ℚ := bHi + sqrtDiscHi
  by_cases hden : denomHi ≤ 0
  · rw [ite_eq_left hden]; exact max_le hd0Base hdTriv
  rw [ite_eq_right hden]
  push Not at hden
  refine max_le (max_le hd0Base hdTriv) ?_
  apply ratCeil_toNat_le_of_le
  have hquad : logD * (d : ℝ) ^ 2 - (Real.log B + logD) * (d : ℝ) +
      (n : ℝ) * Real.log (q : ℝ) ≤ 0 := by
    rw [hdm1] at hsuc
    have hmul := mul_le_mul_of_nonneg_left hsuc hdPos.le
    have hid : (d : ℝ) * (((d : ℝ) - 1) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ)) =
        logD * (d : ℝ) ^ 2 - logD * (d : ℝ) + (n : ℝ) * Real.log (q : ℝ) := by
      field_simp [hdPos.ne']
    linarith
  set bR := Real.log B + logD
  set cR := (n : ℝ) * Real.log (q : ℝ)
  have hdiscNn : 0 ≤ bR ^ 2 - 4 * logD * cR := by
    have hsq : 0 ≤ (2 * logD * (d : ℝ) - bR) ^ 2 := sq_nonneg _
    have hid : 4 * logD * (logD * (d : ℝ) ^ 2 - bR * (d : ℝ) + cR) =
        (2 * logD * (d : ℝ) - bR) ^ 2 - (bR ^ 2 - 4 * logD * cR) := by ring
    nlinarith
  have hcNn : 0 ≤ cR := mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ q)))
  have hbRPos : 0 < bR := by
    have h1 : 0 < logD * (d : ℝ) ^ 2 := mul_pos hlogDPos (sq_pos_of_pos hdPos)
    have h2 : 0 < bR * (d : ℝ) := by linarith
    exact pos_of_mul_pos_left h2 hdPos.le
  have hroot : (bR - Real.sqrt (bR ^ 2 - 4 * logD * cR)) / (2 * logD) ≤ (d : ℝ) := by
    rw [div_le_iff₀ (by linarith)]
    have hle : (bR - 2 * logD * (d : ℝ)) ^ 2 ≤ bR ^ 2 - 4 * logD * cR := by nlinarith
    have hsq : bR - 2 * logD * (d : ℝ) ≤ Real.sqrt (bR ^ 2 - 4 * logD * cR) := by
      by_cases hs : bR - 2 * logD * (d : ℝ) ≤ 0
      · exact le_trans hs (Real.sqrt_nonneg _)
      · push Not at hs
        rw [← Real.sqrt_sq hs.le]
        exact Real.sqrt_le_sqrt hle
    linarith
  have hdenPosR : 0 < bR + Real.sqrt (bR ^ 2 - 4 * logD * cR) := by
    linarith [Real.sqrt_nonneg (bR ^ 2 - 4 * logD * cR)]
  have hratEq : (2 * cR) / (bR + Real.sqrt (bR ^ 2 - 4 * logD * cR)) =
      (bR - Real.sqrt (bR ^ 2 - 4 * logD * cR)) / (2 * logD) := by
    rw [div_eq_div_iff hdenPosR.ne' (by linarith)]
    have hsq := Real.sq_sqrt hdiscNn
    nlinarith
  have hr1Real : (2 * cR) / (bR + Real.sqrt (bR ^ 2 - 4 * logD * cR)) ≤ (d : ℝ) := by
    rw [hratEq]; exact hroot
  have hcLoLe : (cLo : ℝ) ≤ cR := by
    dsimp only [cLo]; push_cast; exact mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
  have hcLoNn : (0 : ℝ) ≤ (cLo : ℝ) := by
    dsimp only [cLo]; push_cast; positivity
  have hbHiGe : bR ≤ (bHi : ℝ) := by
    dsimp only [bR, bHi]; push_cast; linarith [hlogB.2, hlogD.2]
  have hdiscLe : bR ^ 2 - 4 * logD * cR ≤ (discHi : ℝ) := by
    have h1 : bR ^ 2 ≤ (bHi : ℝ) * (bHi : ℝ) := by rw [sq]; nlinarith
    have h2 : 4 * (cLo : ℝ) * (logDI.lo : ℝ) ≤ 4 * logD * cR := by
      have hmul1 : (cLo : ℝ) * (logDI.lo : ℝ) ≤ cR * (logDI.lo : ℝ) :=
        mul_le_mul_of_nonneg_right hcLoLe hlogDLoPos.le
      have hmul2 : cR * (logDI.lo : ℝ) ≤ cR * logD :=
        mul_le_mul_of_nonneg_left hlogD.1 hcNn
      linarith
    have h3 : bR ^ 2 - 4 * logD * cR ≤ (bHi : ℝ) * (bHi : ℝ) - 4 * (cLo : ℝ) * (logDI.lo : ℝ) := by linarith
    have hmax : ((bHi * bHi - 4 * cLo * logDI.lo : ℚ) : ℝ) ≤ (discHi : ℝ) := by
      exact_mod_cast le_max_right (0 : ℚ) (bHi * bHi - 4 * cLo * logDI.lo)
    push_cast at hmax
    linarith
  have hsqrtC := sqrtRat_contains discHi (le_max_left 0 _) prec
  have hsqrtLe : Real.sqrt (bR ^ 2 - 4 * logD * cR) ≤ (sqrtDiscHi : ℝ) :=
    le_trans (Real.sqrt_le_sqrt hdiscLe) hsqrtC.2
  have hdenLe : bR + Real.sqrt (bR ^ 2 - 4 * logD * cR) ≤ (denomHi : ℝ) := by
    dsimp only [denomHi]; push_cast; linarith
  have hfinalR : ((2 * cLo / denomHi : ℚ) : ℝ) ≤ (d : ℝ) := by
    have h1 : (2 * (cLo : ℝ)) / (denomHi : ℝ) ≤ (2 * (cLo : ℝ)) / (bR + Real.sqrt (bR ^ 2 - 4 * logD * cR)) :=
      div_le_div_of_nonneg_left (by linarith) hdenPosR hdenLe
    have h2 : (2 * (cLo : ℝ)) / (bR + Real.sqrt (bR ^ 2 - 4 * logD * cR)) ≤
        (2 * cR) / (bR + Real.sqrt (bR ^ 2 - 4 * logD * cR)) :=
      div_le_div_of_nonneg_right (by linarith) hdenPosR.le
    push_cast; linarith
  exact_mod_cast hfinalR

/-- Soundness of `sisEuclideanBlockInfeasible`: whenever it returns `true`, NO `(beta, d)` with
`bLo ≤ beta`, `max (n + 1) beta ≤ d` (and `d ≤ m` if `!unboundedM`), and `logD ∈ logDI` can satisfy
`((d - 1) * logD + (n / d) * log q) ≤ log B`. -/
theorem sisEuclideanBlockInfeasible_sound {n m bLo beta d q prec : ℕ}
    {logQ logB logDI : Interval} {B logD : ℝ} {unboundedM : Bool}
    (hq : 2 ≤ q) (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogB : logB.Contains (Real.log B)) (hlogD : logDI.Contains logD)
    (hlo : bLo ≤ beta) (hdBase : max (n + 1) beta ≤ d)
    (hdm : unboundedM = false → d ≤ m)
    (hinf : sisEuclideanBlockInfeasible n m bLo logQ logB logDI unboundedM prec = true) :
    ¬ (((d - 1 : ℕ) : ℝ) * logD + ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) ≤ Real.log B) := by
  intro hsuc
  have hd1 : 1 ≤ d := by omega
  have hq1 : 1 ≤ q := by omega
  have hdMin : max (n + 1) bLo ≤ d := le_trans (max_le_max_left _ hlo) hdBase
  unfold sisEuclideanBlockInfeasible at hinf
  dsimp only at hinf
  by_cases hbad : logDI.lo ≤ 0 ∨ logQ.lo ≤ 0
  · have hb : (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0)) = true := by
      rcases hbad with h | h <;> simp [h]
    rw [ite_eq_left hb] at hinf; simp at hinf
  push Not at hbad
  have hnbad : ¬ (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0)) = true := by
    simp [not_le.mpr hbad.1, not_le.mpr hbad.2]
  rw [ite_eq_right hnbad] at hinf
  have hlogDPos : 0 < logD := lt_of_lt_of_le (by exact_mod_cast hbad.1) hlogD.1
  have hlogQPos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (by exact_mod_cast hbad.2) hlogQ.1
  -- Case 0: empty range `!unboundedM && m < dMin`
  by_cases hempty : (!unboundedM && decide (m < max (n + 1) bLo)) = true
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hempty
    have := hdm hempty.1
    omega
  rw [ite_eq_right hempty] at hinf
  -- Case 1: AM-GM lower bound
  set prodLo : ℚ := (n : ℚ) * logQ.lo * logDI.lo
  set amgmLo : ℚ := 2 * (sqrtRat prodLo prec).lo - logDI.hi
  by_cases hamgm : logB.hi < amgmLo
  · have hprodNn : 0 ≤ prodLo := by
      dsimp only [prodLo]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hbad.2.le) hbad.1.le
    have hsqC := sqrtRat_contains prodLo hprodNn prec
    have hprodLe : (prodLo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) * logD := by
      dsimp only [prodLo]; push_cast
      have h1 : (n : ℝ) * (logQ.lo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
      have h2 : ((n : ℝ) * (logQ.lo : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) :=
        mul_le_mul_of_nonneg_right h1 (by exact_mod_cast hbad.1.le)
      have h3 : ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * logD :=
        mul_le_mul_of_nonneg_left hlogD.1 (mul_nonneg (Nat.cast_nonneg n) hlogQPos.le)
      linarith
    have hsqLe : ((sqrtRat prodLo prec).lo : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (q : ℝ) * logD) :=
      le_trans hsqC.1 (Real.sqrt_le_sqrt hprodLe)
    have hge := sis_euclidean_min_norm_ge (n := n) hd1 hq1 hlogDPos.le
    have hamgmR : (logB.hi : ℝ) < (amgmLo : ℝ) := by exact_mod_cast hamgm
    dsimp only [amgmLo] at hamgmR; push_cast at hamgmR
    linarith [hlogB.2, hlogD.2]
  rw [ite_eq_right hamgm] at hinf
  -- Case 2: finite-m left-of-vertex bound
  by_cases hfinM : (if !unboundedM && decide (m ≥ 1) then
      if (m : ℚ) * (m : ℚ) * logDI.hi ≤ (n : ℚ) * logQ.lo then
        decide (logB.hi < ((m - 1 : ℕ) : ℚ) * logDI.lo + ((n : ℚ) / (m : ℚ)) * logQ.lo)
      else false
    else false) = true
  · split_ifs at hfinM with h1 h2
    · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h1
      have hdmLe : d ≤ m := hdm h1.1
      have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hvert : (m : ℝ) ^ 2 * logD ≤ (n : ℝ) * Real.log (q : ℝ) := by
        have h2R : (m : ℝ) * (m : ℝ) * (logDI.hi : ℝ) ≤ (n : ℝ) * (logQ.lo : ℝ) := by exact_mod_cast h2
        have hA : (m : ℝ) ^ 2 * logD ≤ (m : ℝ) * (m : ℝ) * (logDI.hi : ℝ) := by
          rw [sq]; exact mul_le_mul_of_nonneg_left hlogD.2 (by positivity)
        have hB : (n : ℝ) * (logQ.lo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
        linarith
      have hge := sis_euclidean_ge_at_m hd1 hdmLe hlogDPos.le hvert
      have hltQ : logB.hi < ((m - 1 : ℕ) : ℚ) * logDI.lo + ((n : ℚ) / (m : ℚ)) * logQ.lo :=
        of_decide_eq_true hfinM
      have hlt : (logB.hi : ℝ) < (((m - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) + ((n : ℝ) / (m : ℝ)) * (logQ.lo : ℝ)) := by
        have := Rat.cast_lt (K := ℝ).mpr hltQ
        simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using this
      have hlo1 : ((m - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * logD :=
        mul_le_mul_of_nonneg_left hlogD.1 (Nat.cast_nonneg _)
      have hlo2 : ((n : ℝ) / (m : ℝ)) * (logQ.lo : ℝ) ≤ ((n : ℝ) / (m : ℝ)) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogQ.1 (div_nonneg (Nat.cast_nonneg n) hmPos.le)
      linarith [hlogB.2]
  rw [ite_eq_right hfinM] at hinf
  -- Case 3: dMin right-of-vertex bound
  set dM := max (n + 1) bLo
  by_cases hright : (n : ℚ) * logQ.hi ≤ (dM : ℚ) * (dM : ℚ) * logDI.lo
  · rw [ite_eq_left hright] at hinf
    have hdM1 : 1 ≤ dM := by omega
    have hdMPos : (0 : ℝ) < (dM : ℝ) := by exact_mod_cast (show 0 < dM by omega)
    have hvert : (n : ℝ) * Real.log (q : ℝ) ≤ (dM : ℝ) ^ 2 * logD := by
      have hR : (n : ℝ) * (logQ.hi : ℝ) ≤ (dM : ℝ) * (dM : ℝ) * (logDI.lo : ℝ) := by exact_mod_cast hright
      have hA : (n : ℝ) * Real.log (q : ℝ) ≤ (n : ℝ) * (logQ.hi : ℝ) :=
        mul_le_mul_of_nonneg_left hlogQ.2 (Nat.cast_nonneg n)
      have hB : (dM : ℝ) * (dM : ℝ) * (logDI.lo : ℝ) ≤ (dM : ℝ) ^ 2 * logD := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hlogD.1 (by positivity)
      linarith
    have hge := sis_euclidean_ge_at_dMin hdM1 hdMin hlogDPos.le hvert
    have hltQ : logB.hi < ((dM - 1 : ℕ) : ℚ) * logDI.lo + ((n : ℚ) / (dM : ℚ)) * logQ.lo :=
      of_decide_eq_true hinf
    have hlt : (logB.hi : ℝ) < (((dM - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) + ((n : ℝ) / (dM : ℝ)) * (logQ.lo : ℝ)) := by
      have := Rat.cast_lt (K := ℝ).mpr hltQ
      simpa [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast] using this
    have hlo1 : ((dM - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) ≤ ((dM - 1 : ℕ) : ℝ) * logD :=
      mul_le_mul_of_nonneg_left hlogD.1 (Nat.cast_nonneg _)
    have hlo2 : ((n : ℝ) / (dM : ℝ)) * (logQ.lo : ℝ) ≤ ((n : ℝ) / (dM : ℝ)) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_left hlogQ.1 (div_nonneg (Nat.cast_nonneg n) hdMPos.le)
    linarith [hlogB.2]
  · rw [ite_eq_right hright] at hinf; simp at hinf

private theorem checkEuclideanRange_sound {n m q : ℕ} {logQ logB : Interval} {B : ℝ}
    {model : RedCostModel} {targetBits : ℚ} {unboundedM provable : Bool}
    {bLo bHi step prec : ℕ}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hbLo2 : 2 ≤ bLo)
    (hlogQ : logQ.Contains (Real.log (q : ℝ))) (hlogB : logB.Contains (Real.log B))
    (hcert : checkEuclideanRange n m logQ logB model targetBits unboundedM provable bLo bHi step prec = true) :
    ∀ beta d : ℕ, bLo ≤ beta → beta ≤ bHi → max (n + 1) beta ≤ d →
      (unboundedM = false → d ≤ m) →
      (((d - 1 : ℕ) : ℝ) * (if provable then logDeltaLiNguyenReal beta else logDeltaReal beta) +
        ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) ≤ Real.log B) →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
  unfold checkEuclideanRange at hcert
  -- First prove the inner `checkBlock` lemma by strong induction on `hi - lo`
  have hblk : ∀ (k : ℕ) (lo hi : ℕ), hi - lo = k → 2 ≤ lo →
      checkEuclideanRange.checkBlock n m logQ logB model targetBits unboundedM provable prec lo hi = true →
      ∀ beta d : ℕ, lo ≤ beta → beta ≤ hi → max (n + 1) beta ≤ d →
        (unboundedM = false → d ≤ m) →
        (((d - 1 : ℕ) : ℝ) * (if provable then logDeltaLiNguyenReal beta else logDeltaReal beta) +
          ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) ≤ Real.log B) →
        (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro lo hi hk hlo2 hcb beta d hlo hhi hdBase hdm hsuc
      have hnotGt : ¬ (lo > hi) := by omega
      rw [checkEuclideanRange.checkBlock] at hcb
      rw [ite_eq_right hnotGt] at hcb
      dsimp only at hcb
      set logDI := if provable then logDeltaLiNguyenBlockInterval lo hi prec else sisLogDeltaBlock lo hi prec
      set logD := if provable then logDeltaLiNguyenReal beta else logDeltaReal beta
      have hlogDC : logDI.Contains logD := by
        cases provable
        · exact sisLogDeltaBlock_contains hlo hhi hprec
        · exact logDeltaLiNguyenBlockInterval_contains hlo2 hlo hhi
      have hlogDPos : 0 < logD := by
        cases provable
        · exact logDeltaReal_pos beta
        · exact logDeltaLiNguyenReal_pos (by omega)
      set dMin := sisEuclideanDLowerBound n lo logQ logB logDI prec
      have hdMinLe : dMin ≤ d :=
        sisEuclideanDLowerBound_sound hq hlogQ hlogB hlogDC hlogDPos hlo hdBase hsuc
      by_cases hcost : (decide (40 ≤ lo) && decide (targetBits ≤ model.unboundedCostBlockLower lo hi dMin prec)) = true
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hcost
        have htR : (targetBits : ℝ) ≤ ((model.unboundedCostBlockLower lo hi dMin prec : ℚ) : ℝ) := by
          exact_mod_cast hcost.2
        exact le_trans htR (unboundedCostBlockLower_sound model hcost.1 hlo hhi hdMinLe)
      · rw [ite_eq_right hcost] at hcb
        by_cases hinf : sisEuclideanBlockInfeasible n m lo logQ logB logDI unboundedM prec = true
        · exact False.elim (sisEuclideanBlockInfeasible_sound hq hlogQ hlogB hlogDC hlo hdBase hdm hinf hsuc)
        · rw [ite_eq_right hinf] at hcb
          by_cases heq : lo = hi
          · rw [ite_eq_left heq] at hcb; simp at hcb
          · rw [ite_eq_right heq] at hcb
            simp only [Bool.and_eq_true] at hcb
            set mid := (lo + hi) / 2
            by_cases hbm : beta ≤ mid
            · exact ih (mid - lo) (by omega) lo mid rfl hlo2 hcb.1 beta d hlo hbm hdBase hdm hsuc
            · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hcb.2 beta d (by omega) hhi hdBase hdm hsuc
  -- Now induct over `sweep`
  have hsweep : ∀ (rem cur : ℕ), bHi + 1 - cur = rem → 2 ≤ cur →
      checkEuclideanRange.sweep n m logQ logB model targetBits unboundedM provable bHi step prec cur = true →
      ∀ beta d : ℕ, cur ≤ beta → beta ≤ bHi → max (n + 1) beta ≤ d →
        (unboundedM = false → d ≤ m) →
        (((d - 1 : ℕ) : ℝ) * (if provable then logDeltaLiNguyenReal beta else logDeltaReal beta) +
          ((n : ℝ) / (d : ℝ)) * Real.log (q : ℝ) ≤ Real.log B) →
        (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro cur hrem hcur2 hsw beta d hlo hhi hdBase hdm hsuc
      have hnotGt : ¬ (cur > bHi) := by omega
      rw [checkEuclideanRange.sweep] at hsw
      rw [ite_eq_right hnotGt] at hsw
      dsimp only at hsw
      set blkHi := min bHi (cur + (step - 1))
      by_cases hcb : checkEuclideanRange.checkBlock n m logQ logB model targetBits unboundedM provable prec cur blkHi = true
      · rw [ite_eq_left hcb] at hsw
        by_cases hbb : beta ≤ blkHi
        · exact hblk (blkHi - cur) cur blkHi rfl hcur2 hcb beta d hlo hbb hdBase hdm hsuc
        · exact ih (bHi + 1 - (blkHi + 1)) (by omega) (blkHi + 1) rfl (by omega) hsw beta d (by omega) hhi hdBase hdm hsuc
      · rw [ite_eq_right hcb] at hsw; simp at hsw
  exact hsweep (bHi + 1 - bLo) bLo rfl hbLo2 hcert

/-- **Kernel-Certified Unbounded Euclidean SIS Soundness (ALL 31 `RedCostModel`s, Finite `m`)**:
Whenever `certifyEuclideanUnbounded params model targetBits false blockStep prec = true`,
for EVERY `β ≥ 2` and EVERY `d ∈ [max(n+1, β), params.effectiveM]` satisfying the real
Euclidean SIS condition, `(targetBits : ℝ) ≤ log2CostReal model β d`! -/
theorem certifyEuclideanUnbounded_sound {params : SISParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ}
    (hcert : certifyEuclideanUnbounded params model targetBits false blockStep prec = true) :
    ∀ beta d : ℕ, 2 ≤ beta → max (params.n + 1) beta ≤ d → d ≤ params.effectiveM →
      sisEuclideanSucceedsReal params.n params.q (params.lengthBound : ℝ) beta d →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro beta d hb2 hdBase hdm hsuc
  unfold certifyEuclideanUnbounded at hcert
  by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 || prec < 10
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  rcases hbad with ⟨⟨⟨_, hq2⟩, hlenPos⟩, hprec10⟩
  set bCut := model.unboundedBetaCutoff targetBits
  have hbCut41 : 41 ≤ bCut := unboundedBetaCutoff_ge_41 model targetBits
  by_cases htail : bCut ≤ beta
  · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model htail d
  have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
  have hlogB := logRat_contains params.lengthBound hlenPos prec
  dsimp only at hcert
  by_cases hcut41 : bCut ≤ 41
  · rw [ite_eq_left hcut41] at hcert
    exact checkEuclideanRange_sound (unboundedM := false) (provable := false) hq2 hprec10 le_rfl
      (by simpa using hlogQ) hlogB hcert beta d hb2 (by omega) hdBase (fun _ => hdm) hsuc
  · rw [ite_eq_right hcut41] at hcert
    simp only [Bool.and_eq_true] at hcert
    by_cases hb40 : beta ≤ 40
    · exact checkEuclideanRange_sound (unboundedM := false) (provable := false) hq2 hprec10 le_rfl
        (by simpa using hlogQ) hlogB hcert.1 beta d hb2 hb40 hdBase (fun _ => hdm) hsuc
    · exact checkEuclideanRange_sound (unboundedM := false) (provable := false) hq2 hprec10 (by omega)
        (by simpa using hlogQ) hlogB hcert.2 beta d (by omega) (by omega) hdBase (fun _ => hdm) hsuc

/-- **Kernel-Certified Truly Sample-Unbounded Euclidean SIS Soundness (ALL 31 `RedCostModel`s, `∀ d`)**:
Whenever `certifyEuclideanUnbounded params model targetBits true blockStep prec = true`,
for EVERY `β ≥ 2` and EVERY `d ≥ max(n+1, β)` (NO upper bound on sample count `m`!),
`sisEuclideanSucceedsReal params.n params.q params.lengthBound β d → targetBits ≤ log2CostReal model β d`! -/
theorem certifyEuclideanUnboundedM_sound {params : SISParams} {model : RedCostModel}
    {targetBits : ℚ} {blockStep prec : ℕ}
    (hcert : certifyEuclideanUnbounded params model targetBits true blockStep prec = true) :
    ∀ beta d : ℕ, 2 ≤ beta → max (params.n + 1) beta ≤ d →
      sisEuclideanSucceedsReal params.n params.q (params.lengthBound : ℝ) beta d →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
  intro beta d hb2 hdBase hsuc
  unfold certifyEuclideanUnbounded at hcert
  by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 || prec < 10
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  rcases hbad with ⟨⟨⟨_, hq2⟩, hlenPos⟩, hprec10⟩
  set bCut := model.unboundedBetaCutoff targetBits
  have hbCut41 : 41 ≤ bCut := unboundedBetaCutoff_ge_41 model targetBits
  by_cases htail : bCut ≤ beta
  · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model htail d
  have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
  have hlogB := logRat_contains params.lengthBound hlenPos prec
  dsimp only at hcert
  by_cases hcut41 : bCut ≤ 41
  · rw [ite_eq_left hcut41] at hcert
    exact checkEuclideanRange_sound (unboundedM := true) (provable := false) hq2 hprec10 le_rfl
      (by simpa using hlogQ) hlogB hcert beta d hb2 (by omega) hdBase (by simp) hsuc
  · rw [ite_eq_right hcut41] at hcert
    simp only [Bool.and_eq_true] at hcert
    by_cases hb40 : beta ≤ 40
    · exact checkEuclideanRange_sound (unboundedM := true) (provable := false) hq2 hprec10 le_rfl
        (by simpa using hlogQ) hlogB hcert.1 beta d hb2 hb40 hdBase (by simp) hsuc
    · exact checkEuclideanRange_sound (unboundedM := true) (provable := false) hq2 hprec10 (by omega)
        (by simpa using hlogQ) hlogB hcert.2 beta d (by omega) (by omega) hdBase (by simp) hsuc

/-- **Kernel-Certified Provable (Blichfeldt–Stirling, GH-Free & GSA-Free) Unbounded Euclidean SIS Soundness
(ALL 31 `RedCostModel`s)**:
Proves BOTH:
1. Direct Blichfeldt–Stirling `sisEuclideanSucceedsLiNguyenReal` lower bound, AND
2. **Genuine GSA-Free BKZ/Mordell Corollary**: for ANY `(beta, d)` such that EVERY arbitrary
   GSA-free BKZ-`β`/Mordell basis `ℓ` of volume `q^n` (`PrimalUSVP.IsBKZMordellProfile d beta (n log q) ℓ`)
   has shortest vector `ℓ 0 ≤ log lengthBound`, `(targetBits : ℝ) ≤ log2CostReal model beta d`! -/
theorem certifyEuclideanProvableUnbounded_sound {params : SISParams} {model : RedCostModel}
    {targetBits : ℚ} {unboundedM : Bool} {blockStep prec : ℕ}
    (hcert : certifyEuclideanProvableUnbounded params model targetBits unboundedM blockStep prec = true) :
    ∀ beta d : ℕ, (hb2 : 2 ≤ beta) → (hdBase : max (params.n + 1) beta ≤ d) →
      (unboundedM = false → d ≤ params.effectiveM) →
      (sisEuclideanSucceedsLiNguyenReal params.n params.q (params.lengthBound : ℝ) beta d →
        (targetBits : ℝ) ≤ log2CostReal model beta d) ∧
      ((∀ ℓ : Fin d → ℝ,
          PrimalUSVP.IsBKZMordellProfile d beta ((params.n : ℝ) * Real.log (params.q : ℝ)) ℓ →
          ℓ ⟨0, by have := le_max_right (params.n + 1) beta; omega⟩ ≤ Real.log (params.lengthBound : ℝ)) →
        (targetBits : ℝ) ≤ log2CostReal model beta d) := by
  intro beta d hb2 hdBase hdm
  have hmain : sisEuclideanSucceedsLiNguyenReal params.n params.q (params.lengthBound : ℝ) beta d →
      (targetBits : ℝ) ≤ log2CostReal model beta d := by
    intro hsuc
    unfold certifyEuclideanProvableUnbounded at hcert
    by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 || prec < 10
    · rw [ite_eq_left hbad] at hcert; simp at hcert
    rw [ite_eq_right hbad] at hcert
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
    rcases hbad with ⟨⟨⟨_, hq2⟩, hlenPos⟩, hprec10⟩
    set bCut := model.unboundedBetaCutoff targetBits
    have hbCut41 : 41 ≤ bCut := unboundedBetaCutoff_ge_41 model targetBits
    by_cases htail : bCut ≤ beta
    · exact log2CostReal_ge_of_ge_unboundedBetaCutoff model htail d
    have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
    have hlogB := logRat_contains params.lengthBound hlenPos prec
    exact checkEuclideanRange_sound (unboundedM := unboundedM) (provable := true) hq2 hprec10 le_rfl
      (by simpa using hlogQ) hlogB hcert beta d hb2 (by omega) hdBase hdm hsuc
  refine ⟨hmain, fun hgsaFree => hmain ?_⟩
  have hbd : beta ≤ d := le_trans (le_max_right _ _) hdBase
  have hdPosN : 0 < d := by omega
  have hprof := (PrimalUSVP.gsaLiNguyenProfile_isBKZMordellProfile hb2 hbd
    ((params.n : ℝ) * Real.log (params.q : ℝ))).1
  have h0 := hgsaFree (PrimalUSVP.gsaLiNguyenProfile d beta ((params.n : ℝ) * Real.log (params.q : ℝ))) hprof
  unfold sisEuclideanSucceedsLiNguyenReal
  unfold PrimalUSVP.gsaLiNguyenProfile at h0
  have hdm1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  rw [hdm1]
  have heq : ((params.n : ℝ) * Real.log (params.q : ℝ)) / (d : ℝ) +
      ((d : ℝ) - 1 - 2 * ((0 : ℕ) : ℝ)) * logDeltaLiNguyenReal beta =
      ((d : ℝ) - 1) * logDeltaLiNguyenReal beta + ((params.n : ℝ) / (d : ℝ)) * Real.log (params.q : ℝ) := by
    simp; ring
  have h0' : ((params.n : ℝ) * Real.log (params.q : ℝ)) / (d : ℝ) +
      ((d : ℝ) - 1 - 2 * ((0 : ℕ) : ℝ)) * logDeltaLiNguyenReal beta ≤ Real.log (params.lengthBound : ℝ) := h0
  linarith

/-! ### 4. Real `ℓ_∞`-SIS Model & Soundness of `certifyInfinityUnbounded` -/

/-- Real GSA shortest-vector log-norm `log ‖b_0‖` on a rank-`d'` `q`-ary SIS lattice of volume `q^n`. -/
def sisGSALogNorm0Real (n q beta d' : ℕ) : ℝ :=
  ((d' - 1 : ℕ) : ℝ) * logDeltaReal beta + ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ)

/-- Real `ℓ_∞`-SIS per-coordinate Gaussian hit probability `erf(B / (√2 · σ))` under GSA
(`σ = ‖b_0‖ / √d'`, so `B / (√2 · σ) = B · √(d' / 2) / exp(log ‖b_0‖)`). -/
def sisInfCoordProbReal (n q : ℕ) (lengthBound : ℝ) (beta d' : ℕ) : ℝ :=
  erfReal (lengthBound * Real.sqrt ((d' : ℝ) / 2) / Real.exp (sisGSALogNorm0Real n q beta d'))

/-- Real `log₂` expected number of `ℓ_∞`-SIS solutions from a single BKZ-`β` + sieve pool
(`N ≤ 2^{0.2075 β}`), capped at `0` (`Pr ≤ 1`). -/
def log2InfExpSolReal (n q : ℕ) (lengthBound : ℝ) (beta d' : ℕ) : ℝ :=
  min 0 ((d' : ℝ) * (Real.log (sisInfCoordProbReal n q lengthBound beta d') / Real.log 2) +
    (2075 / 10000 : ℝ) * (beta : ℝ))

/-- Exact Bernoulli repetition `log₂` lower bound `max 0 (log₂(targetProb) - log2ExpSol)`. -/
def sisRepLowerLog2Real (targetProb log2ExpSol : ℝ) : ℝ :=
  max 0 (Real.log targetProb / Real.log 2 - log2ExpSol)

/-- Total real `log₂` attack cost for `ℓ_∞`-SIS under GSA (`BKZ-β` cost + Bernoulli repetitions). -/
def log2InfCostReal (model : RedCostModel) (n q : ℕ) (lengthBound targetProb : ℝ)
    (beta d' : ℕ) : ℝ :=
  log2CostReal model beta d' +
    sisRepLowerLog2Real targetProb (log2InfExpSolReal n q lengthBound beta d')

private theorem erfReal_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < erfReal x := by
  unfold erfReal
  have h1 : 0 < 2 / Real.sqrt Real.pi := div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)
  have hcont : Continuous (fun t : ℝ => Real.exp (-(t ^ 2))) := by fun_prop
  have h2 : 0 < ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) := by
    have hlow : ∀ t ∈ Set.Icc (0 : ℝ) x, Real.exp (-(x ^ 2)) ≤ Real.exp (-(t ^ 2)) := fun t ht =>
      Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2])
    have hint := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) hx.le
      ((continuous_const (y := Real.exp (-(x ^ 2)))).intervalIntegrable 0 x)
      (hcont.intervalIntegrable 0 x) hlow
    have hconst : ∫ _t in (0 : ℝ)..x, Real.exp (-(x ^ 2)) = x * Real.exp (-(x ^ 2)) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hpos : 0 < x * Real.exp (-(x ^ 2)) := mul_pos hx (Real.exp_pos _)
    linarith
  exact mul_pos h1 h2

private theorem sisInfBoxCostLower_sound {n q bLo bHi dLo dHi beta d' prec : ℕ}
    {logQ : Interval} {lenBound targetProb targetProbLog2Lo : ℚ}
    {model : RedCostModel}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hloB : bLo ≤ beta) (hhiB : beta ≤ bHi) (hloD : dLo ≤ d') (hhiD : d' ≤ dHi)
    (hdLoPos : 1 ≤ dLo) :
    ((sisInfBoxCostLower n logQ lenBound targetProbLog2Lo model bLo bHi dLo dHi prec : ℚ) : ℝ) ≤
      log2InfCostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrepNn : 0 ≤ sisRepLowerLog2Real (targetProb : ℝ) (log2InfExpSolReal n q (lenBound : ℝ) beta d') :=
    le_max_left _ _
  have hbkzSound : ((if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi dLo prec else (0 : ℚ) : ℚ) : ℝ) ≤
      log2CostReal model beta d' := by
    split_ifs with h40
    · exact unboundedCostBlockLower_sound model h40 hloB hhiB hloD
    · push_cast; exact log2CostReal_nonneg_all model beta d'
  have hbase : ((if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi dLo prec else (0 : ℚ) : ℚ) : ℝ) ≤
      log2InfCostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
    unfold log2InfCostReal; linarith
  unfold sisInfBoxCostLower
  dsimp only
  set logDI := sisLogDeltaBlock bLo bHi prec
  have hlogDC : logDI.Contains (logDeltaReal beta) := sisLogDeltaBlock_contains hloB hhiB hprec
  by_cases hbad : (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0) || (dLo == 0) || decide (dHi < dLo)) = true
  · rw [ite_eq_left hbad]; exact hbase
  rw [ite_eq_right hbad]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le, not_lt] at hbad
  rcases hbad with ⟨⟨⟨hlogDLoPos, hlogQLoPos⟩, hdLoNe⟩, hdHiGe⟩
  have hd'1 : 1 ≤ d' := by omega
  have hq1 : 1 ≤ q := by omega
  have hdHiPos : (0 : ℝ) < (dHi : ℝ) := by exact_mod_cast (show 0 < dHi by omega)
  have hd'Pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (show 0 < d' by omega)
  set prodLo : ℚ := (n : ℚ) * logQ.lo * logDI.lo
  set amgmLo : ℚ := 2 * (sqrtRat prodLo prec).lo - logDI.hi
  set boxLo : ℚ := ((dLo - 1 : ℕ) : ℚ) * logDI.lo + ((n : ℚ) / (dHi : ℚ)) * logQ.lo
  set logNorm0Lo : ℚ := max amgmLo boxLo
  set logBHi : ℚ := (logRat lenBound prec).hi
  set halfLogHalfDHi : ℚ := (logRat ((dHi : ℚ) / 2) prec).hi / 2
  set logXHi : ℚ := logBHi + halfLogHalfDHi - logNorm0Lo
  by_cases hbigX : logXHi ≥ 18 / 10
  · rw [ite_eq_left hbigX]; exact hbase
  rw [ite_eq_right hbigX]
  push Not at hbigX
  set logXClamped : ℚ := max (-100) logXHi
  set xHiRaw : ℚ := (expRat logXClamped prec).hi
  by_cases hbadX : (decide (xHiRaw ≥ 6) || decide (xHiRaw ≤ 0)) = true
  · rw [ite_eq_left hbadX]; exact hbase
  rw [ite_eq_right hbadX]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadX
  rcases hbadX with ⟨hxRawLt6, hxRawPos⟩
  set xHi : ℚ := min 6 (ceilDyadic (min prec 12) xHiRaw)
  set erfHi : ℚ := (erfRat xHi prec).hi
  by_cases hbadErf : (decide (erfHi ≥ 1) || decide (erfHi ≤ 0)) = true
  · rw [ite_eq_left hbadErf]; exact hbase
  rw [ite_eq_right hbadErf]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadErf
  rcases hbadErf with ⟨_, herfPos⟩
  set log2ErfHi : ℚ := (log2 (point erfHi) prec).hi
  by_cases hbadLog : log2ErfHi ≥ 0
  · rw [ite_eq_left hbadLog]; exact hbase
  rw [ite_eq_right hbadLog]
  push Not at hbadLog
  have hnorm0Le : (logNorm0Lo : ℝ) ≤ sisGSALogNorm0Real n q beta d' := by
    dsimp only [logNorm0Lo]; rw [Rat.cast_max]; apply max_le
    · have hprodNn : 0 ≤ prodLo := by
        dsimp only [prodLo]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogQLoPos.le) hlogDLoPos.le
      have hsqC := sqrtRat_contains prodLo hprodNn prec
      have hlogDPos : 0 < logDeltaReal beta := logDeltaReal_pos beta
      have hlogQPos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
      have hprodLe : (prodLo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) * logDeltaReal beta := by
        dsimp only [prodLo]; push_cast
        have h1 : (n : ℝ) * (logQ.lo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
        have h2 : ((n : ℝ) * (logQ.lo : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by exact_mod_cast hlogDLoPos.le)
        have h3 : ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * logDeltaReal beta :=
          mul_le_mul_of_nonneg_left hlogDC.1 (mul_nonneg (Nat.cast_nonneg n) hlogQPos.le)
        linarith
      have hsqLe := le_trans hsqC.1 (Real.sqrt_le_sqrt hprodLe)
      have hamgm := sis_euclidean_min_norm_ge (n := n) hd'1 hq1 hlogDPos.le
      dsimp only [amgmLo, sisGSALogNorm0Real]; push_cast; linarith [hlogDC.2]
    · dsimp only [boxLo, sisGSALogNorm0Real]; push_cast
      have h1 : ((dLo - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) ≤ ((d' - 1 : ℕ) : ℝ) * logDeltaReal beta := by
        have hdSub : ((dLo - 1 : ℕ) : ℝ) ≤ ((d' - 1 : ℕ) : ℝ) := by exact_mod_cast (show dLo - 1 ≤ d' - 1 by omega)
        calc ((dLo - 1 : ℕ) : ℝ) * (logDI.lo : ℝ)
            ≤ ((d' - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) := mul_le_mul_of_nonneg_right hdSub (by exact_mod_cast hlogDLoPos.le)
          _ ≤ ((d' - 1 : ℕ) : ℝ) * logDeltaReal beta := mul_le_mul_of_nonneg_left hlogDC.1 (Nat.cast_nonneg _)
      have h2 : ((n : ℝ) / (dHi : ℝ)) * (logQ.lo : ℝ) ≤ ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ) := by
        have hdDiv : (n : ℝ) / (dHi : ℝ) ≤ (n : ℝ) / (d' : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) hd'Pos (by exact_mod_cast hhiD)
        calc ((n : ℝ) / (dHi : ℝ)) * (logQ.lo : ℝ)
            ≤ ((n : ℝ) / (d' : ℝ)) * (logQ.lo : ℝ) := mul_le_mul_of_nonneg_right hdDiv (by exact_mod_cast hlogQLoPos.le)
          _ ≤ ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ) := mul_le_mul_of_nonneg_left hlogQ.1 (div_nonneg (Nat.cast_nonneg n) hd'Pos.le)
      linarith
  set xReal : ℝ := (lenBound : ℝ) * Real.sqrt ((d' : ℝ) / 2) / Real.exp (sisGSALogNorm0Real n q beta d')
  have hxRealPos : 0 < xReal := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    have hsqrtPos : 0 < Real.sqrt ((d' : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
    exact div_pos (mul_pos hlenR hsqrtPos) (Real.exp_pos _)
  have hlogXBound : |((logXClamped : ℚ) : ℝ)| ≤ 1000000 := by
    have hlo : (-100 : ℚ) ≤ logXClamped := le_max_left _ _
    have hhi : logXClamped ≤ 18 / 10 := max_le (by norm_num) (le_of_lt hbigX)
    have hloR : (-100 : ℝ) ≤ (logXClamped : ℝ) := by exact_mod_cast hlo
    have hhiR : (logXClamped : ℝ) ≤ 18 / 10 := by
      have := Rat.cast_le (K := ℝ).mpr hhi
      simpa using this
    rw [abs_le]; constructor <;> linarith
  have hexpC := expRat_contains logXClamped hlogXBound prec
  have hlogXRealLe : Real.log xReal ≤ (logXClamped : ℝ) := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    have hdHalfPos : (0 : ℝ) < (d' : ℝ) / 2 := by positivity
    have hxEq : Real.log xReal = Real.log (lenBound : ℝ) +
        Real.log ((d' : ℝ) / 2) / 2 - sisGSALogNorm0Real n q beta d' := by
      dsimp only [xReal]
      rw [Real.log_div (mul_pos hlenR (Real.sqrt_pos.mpr hdHalfPos)).ne' (Real.exp_pos _).ne',
          Real.log_mul hlenR.ne' (Real.sqrt_pos.mpr hdHalfPos).ne',
          Real.log_sqrt hdHalfPos.le, Real.log_exp]
    have hlogBC := logRat_contains lenBound hlenPos prec
    have hdHiHalfPosQ : (0 : ℚ) < (dHi : ℚ) / 2 := by
      have : (0 : ℚ) < (dHi : ℚ) := by exact_mod_cast (show 0 < dHi by omega)
      linarith
    have hlogDC2 := logRat_contains ((dHi : ℚ) / 2) hdHiHalfPosQ prec
    have hlogDLe : Real.log ((d' : ℝ) / 2) ≤ ((logRat ((dHi : ℚ) / 2) prec).hi : ℝ) := by
      have hle : (d' : ℝ) / 2 ≤ (dHi : ℝ) / 2 := by
        have : (d' : ℝ) ≤ (dHi : ℝ) := by exact_mod_cast hhiD
        linarith
      exact le_trans (Real.log_le_log hdHalfPos hle) (by simpa using hlogDC2.2)
    have hleXHi : Real.log xReal ≤ (logXHi : ℝ) := by
      rw [hxEq]; dsimp only [logXHi, logBHi, halfLogHalfDHi]; push_cast
      linarith [hlogBC.2, hnorm0Le]
    exact le_trans hleXHi (by exact_mod_cast le_max_right (-100 : ℚ) logXHi)
  have hxRawLe : xReal ≤ (xHiRaw : ℝ) := by
    have h1 : xReal ≤ Real.exp (logXClamped : ℝ) := by
      rw [← Real.exp_log hxRealPos]; exact Real.exp_le_exp.mpr hlogXRealLe
    exact le_trans h1 hexpC.2
  have hxHiLe6 : xHi ≤ 6 := min_le_left _ _
  have hxHiPos : 0 ≤ xHi := le_min (by norm_num) (le_trans hxRawPos.le (le_ceilDyadic _ _))
  have hxRealLeXHi : xReal ≤ (xHi : ℝ) := by
    dsimp only [xHi]; rw [Rat.cast_min]
    exact le_min (le_trans hxRawLe (by exact_mod_cast hxRawLt6.le))
      (le_trans hxRawLe (by exact_mod_cast le_ceilDyadic (min prec 12) xHiRaw))
  have herfC := erfRat_contains hxHiPos (by exact_mod_cast le_trans hxHiLe6 (by norm_num : (6 : ℚ) ≤ 1000)) prec
  have herfLe : sisInfCoordProbReal n q (lenBound : ℝ) beta d' ≤ (erfHi : ℝ) :=
    le_trans (erfReal_mono hxRealLeXHi) herfC.2
  have herfRealPos : 0 < sisInfCoordProbReal n q (lenBound : ℝ) beta d' :=
    erfReal_pos_of_pos hxRealPos
  have hlog2C := (point_contains erfHi).log2 (by simpa [point] using herfPos) prec
  have hlog2Le : Real.log (sisInfCoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2 ≤ (log2ErfHi : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (Real.log_le_log herfRealPos herfLe) hln2Pos.le) hlog2C.2
  have hlog2Neg : (log2ErfHi : ℝ) < 0 := by exact_mod_cast hbadLog
  have hprodLe : (d' : ℝ) * (Real.log (sisInfCoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2) ≤
      (dLo : ℝ) * (log2ErfHi : ℝ) := by
    have hdLoR : (dLo : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hloD
    calc (d' : ℝ) * (Real.log (sisInfCoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2)
        ≤ (d' : ℝ) * (log2ErfHi : ℝ) := mul_le_mul_of_nonneg_left hlog2Le (Nat.cast_nonneg d')
      _ ≤ (dLo : ℝ) * (log2ErfHi : ℝ) := by nlinarith
  have hbLe : (2075 / 10000 : ℝ) * (beta : ℝ) ≤ (2075 / 10000 : ℝ) * (bHi : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hhiB) (by norm_num)
  have hexpSolLe : log2InfExpSolReal n q (lenBound : ℝ) beta d' ≤
      ((min 0 ((dLo : ℚ) * log2ErfHi + (2075 / 10000 : ℚ) * (bHi : ℚ)) : ℚ) : ℝ) := by
    unfold log2InfExpSolReal
    rw [Rat.cast_min, Rat.cast_zero]
    exact min_le_min le_rfl (by push_cast; linarith)
  have hrepLe : ((max 0 (targetProbLog2Lo - min 0 ((dLo : ℚ) * log2ErfHi + (2075 / 10000 : ℚ) * (bHi : ℚ))) : ℚ) : ℝ) ≤
      sisRepLowerLog2Real (targetProb : ℝ) (log2InfExpSolReal n q (lenBound : ℝ) beta d') := by
    unfold sisRepLowerLog2Real
    rw [Rat.cast_max, Rat.cast_zero]
    apply max_le_max le_rfl
    rw [Rat.cast_sub]; linarith
  unfold log2InfCostReal
  rw [Rat.cast_add]
  linarith

private theorem checkInf2DBox_sound {n q bLo bHi dLo dHi prec : ℕ}
    {logQ : Interval} {lenBound targetProb targetProbLog2Lo targetBits : ℚ}
    {model : RedCostModel}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound) (hdLo1 : 1 ≤ dLo)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hcert : checkInf2DBox n logQ lenBound targetProbLog2Lo model targetBits bLo bHi dLo dHi prec = true) :
    ∀ beta d' : ℕ, bLo ≤ beta → beta ≤ bHi → dLo ≤ d' → d' ≤ dHi → beta ≤ d' →
      (targetBits : ℝ) ≤ log2InfCostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
  unfold checkInf2DBox at hcert
  have hgo : ∀ (k : ℕ) (loB hiB loD hiD : ℕ), (hiB - loB) + (hiD - loD) = k → 1 ≤ loD →
      checkInf2DBox.go n logQ lenBound targetProbLog2Lo model targetBits prec loB hiB loD hiD = true →
      ∀ beta d' : ℕ, loB ≤ beta → beta ≤ hiB → loD ≤ d' → d' ≤ hiD → beta ≤ d' →
        (targetBits : ℝ) ≤ log2InfCostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro loB hiB loD hiD hk hloD1 hok beta d' hloB hhiB hloD hhiD hbd
      rw [checkInf2DBox.go] at hok
      have hnotEmpty : ¬ (loB > hiB ∨ loD > hiD ∨ hiD < loB) := by omega
      rw [ite_eq_right hnotEmpty] at hok
      dsimp only at hok
      set effLoD := max loD loB
      have heffLo : effLoD ≤ d' := max_le hloD (le_trans hloB hbd)
      have heffNotGt : ¬ (effLoD > hiD) := by omega
      rw [ite_eq_right heffNotGt] at hok
      set lb := sisInfBoxCostLower n logQ lenBound targetProbLog2Lo model loB hiB effLoD hiD prec
      by_cases hlb : targetBits ≤ lb
      · have hlbR : (targetBits : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hlb
        exact le_trans hlbR (sisInfBoxCostLower_sound hq hprec hlenPos hlogQ htpLo
          hloB hhiB heffLo hhiD (by omega))
      · rw [ite_eq_right hlb] at hok
        by_cases hsplitB : hiB - loB ≥ hiD - effLoD
        · rw [ite_eq_left hsplitB] at hok
          by_cases heq : loB = hiB
          · rw [ite_eq_left heq] at hok; simp at hok
          · rw [ite_eq_right heq] at hok
            simp only [Bool.and_eq_true] at hok
            set midB := (loB + hiB) / 2
            by_cases hbm : beta ≤ midB
            · exact ih ((midB - loB) + (hiD - effLoD)) (by omega) loB midB effLoD hiD rfl
                (by omega) hok.1 beta d' hloB hbm heffLo hhiD hbd
            · exact ih ((hiB - (midB + 1)) + (hiD - effLoD)) (by omega) (midB + 1) hiB effLoD hiD rfl
                (by omega) hok.2 beta d' (by omega) hhiB heffLo hhiD hbd
        · rw [ite_eq_right hsplitB] at hok
          simp only [Bool.and_eq_true] at hok
          set midD := (effLoD + hiD) / 2
          by_cases hdm : d' ≤ midD
          · exact ih ((hiB - loB) + (midD - effLoD)) (by omega) loB hiB effLoD midD rfl
              (by omega) hok.1 beta d' hloB hhiB heffLo hdm hbd
          · exact ih ((hiB - loB) + (hiD - (midD + 1))) (by omega) loB hiB (midD + 1) hiD rfl
              (by omega) hok.2 beta d' hloB hhiB (by omega) hhiD hbd
  exact hgo ((bHi - bLo) + (dHi - dLo)) bLo bHi dLo dHi rfl hdLo1 hcert

/-- **Kernel-Certified Unbounded `ℓ_∞`-SIS Soundness (ALL 31 `RedCostModel`s)**:
Whenever `certifyInfinityUnbounded params model targetBits targetProb blockStep prec = true`,
for EVERY `β ≥ 2` and EVERY `ζ < params.effectiveM - params.n` (with `d' = m - ζ ≥ max(n+1, β)`),
`(targetBits : ℝ) ≤ log2InfCostReal model params.n params.q params.lengthBound targetProb β d'`! -/
theorem certifyInfinityUnbounded_sound {params : SISParams} {model : RedCostModel}
    {targetBits targetProb : ℚ} {blockStep prec : ℕ}
    (hcert : certifyInfinityUnbounded params model targetBits targetProb blockStep prec = true) :
    ∀ beta zeta : ℕ, 2 ≤ beta → zeta < params.effectiveM - params.n →
      max (params.n + 1) beta ≤ params.effectiveM - zeta →
      (targetBits : ℝ) ≤
        log2InfCostReal model params.n params.q (params.lengthBound : ℝ) (targetProb : ℝ)
          beta (params.effectiveM - zeta) := by
  intro beta zeta hb2 hzeta hdBase
  set m := params.effectiveM
  set d' := m - zeta
  unfold certifyInfinityUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 ||
      m ≤ params.n || targetProb ≤ 0 || targetProb ≥ 1 || prec < 10
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  rcases hbad with ⟨⟨⟨⟨⟨⟨_, hq2⟩, hlenPos⟩, hmGt⟩, htpPos⟩, _⟩, hprec10⟩
  set bCut := model.unboundedBetaCutoff targetBits
  by_cases htail : bCut ≤ beta
  · have hbkz := log2CostReal_ge_of_ge_unboundedBetaCutoff model htail d'
    have hrepNn : 0 ≤ sisRepLowerLog2Real (targetProb : ℝ) (log2InfExpSolReal params.n params.q (params.lengthBound : ℝ) beta d') :=
      le_max_left _ _
    unfold log2InfCostReal; linarith
  have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
  have htpC := (point_contains targetProb).log2 (by simpa [point] using htpPos) prec
  set bMax := min m (bCut - 1)
  have hbetaLeMax : beta ≤ bMax := by
    have : beta ≤ d' := le_trans (le_max_right _ _) hdBase
    have : d' ≤ m := Nat.sub_le m zeta
    omega
  have hdLo' : params.n + 1 ≤ d' := le_trans (le_max_left _ _) hdBase
  have hdHi' : d' ≤ m := Nat.sub_le m zeta
  have hbd' : beta ≤ d' := le_trans (le_max_right _ _) hdBase
  set lowOk := if bMax < 2 then true else
    checkInf2DBox params.n (logRat (params.q : ℚ) prec) params.lengthBound
      (log2 (point targetProb) prec).lo model targetBits 2 (min 40 bMax) (params.n + 1) m prec
  by_cases hlow : lowOk = false
  · rw [show (!lowOk) = true by simp [hlow]] at hcert; simp at hcert
  have hlowT : lowOk = true := by cases h : lowOk <;> simp_all
  rw [show (!lowOk) = false by simp [hlowT]] at hcert
  by_cases hb40 : beta ≤ 40
  · have hnotLt2 : ¬ (bMax < 2) := by omega
    dsimp only [lowOk] at hlowT
    rw [ite_eq_right hnotLt2] at hlowT
    exact checkInf2DBox_sound hq2 hprec10 hlenPos (by omega) (by simpa using hlogQ) htpC.1 hlowT
      beta d' hb2 (by omega) hdLo' hdHi' hbd'
  · have hnotLe40 : ¬ (bMax ≤ 40) := by omega
    rw [ite_eq_right hnotLe40] at hcert
    -- Induct over `sweep`
    have hsweep : ∀ (rem cur : ℕ), bMax + 1 - cur = rem → 41 ≤ cur →
        certifyInfinityUnbounded.sweep params model targetBits blockStep prec m (logRat (params.q : ℚ) prec)
          (log2 (point targetProb) prec).lo (params.n + 1) bMax cur = true →
        cur ≤ beta →
        (targetBits : ℝ) ≤ log2InfCostReal model params.n params.q (params.lengthBound : ℝ) (targetProb : ℝ) beta d' := by
      intro rem
      induction rem using Nat.strongRecOn with
      | ind rem ih =>
        intro cur hrem hcur41 hsw hcurLe
        have hnotGt : ¬ (cur > bMax) := by omega
        rw [certifyInfinityUnbounded.sweep] at hsw
        rw [ite_eq_right hnotGt] at hsw
        dsimp only at hsw
        set hi := min bMax (cur + (blockStep - 1))
        by_cases hbox : checkInf2DBox params.n (logRat (params.q : ℚ) prec) params.lengthBound
            (log2 (point targetProb) prec).lo model targetBits cur hi (max (params.n + 1) cur) m prec = true
        · rw [ite_eq_left hbox] at hsw
          by_cases hbb : beta ≤ hi
          · exact checkInf2DBox_sound hq2 hprec10 hlenPos (by omega) (by simpa using hlogQ) htpC.1 hbox
              beta d' hcurLe hbb (max_le hdLo' (le_trans hcurLe hbd')) hdHi' hbd'
          · exact ih (bMax + 1 - (hi + 1)) (by omega) (hi + 1) rfl (by omega) hsw (by omega)
        · rw [ite_eq_right hbox] at hsw; simp at hsw
    exact hsweep (bMax + 1 - 41) 41 rfl le_rfl hcert (by omega)

/-! ### 5. Soundness of `log2LiftChernoffUpper` & `certifyLargeNormUnbounded` -/

/-- Exact discrete finite-cube lift probability over `Fin nQ → ZMod q`:
`Pr_{v ∈ (ZMod q)^{nQ}}[∑_i centeredRep(v_i)² ≤ sqRadius]`. -/
def liftProbReal (q : ℕ) [NeZero q] (nQ : ℕ) (sqRadius : ℝ) : ℝ :=
  ((Finset.univ.filter (fun v : Fin nQ → ZMod q =>
      ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ sqRadius)).card : ℝ) / ((q : ℝ) ^ nQ)

/-- Real `log₂` lift probability (capped at `0`, with `-∞` represented conservatively via
an explicit bound when `liftProbReal = 0`). -/
def log2LiftProbReal (q : ℕ) [NeZero q] (nQ : ℕ) (sqRadius : ℝ) : ℝ :=
  if liftProbReal q nQ sqRadius ≤ 0 then -1000000000
  else Real.log (liftProbReal q nQ sqRadius) / Real.log 2

/-- Real minimum leading `q`-vector count `n_q(β) = n - min n ⌊log(q) / (4 logDeltaReal β) + 1/2⌋`. -/
def sisLargeNormMinNQReal (n q beta : ℕ) : ℕ :=
  n - min n (Int.toNat ⌊Real.log (q : ℝ) / (4 * logDeltaReal beta) + 1 / 2⌋)

/-- Real Large-Norm (`[C:DucEspPos23]`) expected solutions `log₂` across both lifting strategies
(terminal sieve `√(4/3) q` with density `(1/2) log₂(4/3)`, and on-the-fly `√2 q` with density
`(1/2) log₂(3/2)`), using the EXACT discrete finite-cube `liftProbReal` over `Fin nQ → ZMod q`! -/
def log2LargeNormExpSolReal (q m : ℕ) [NeZero q] (lengthBound : ℝ) (beta nQ : ℕ) : ℝ :=
  let sieveDim : ℕ := min beta (m - nQ)
  let sqRad1 : ℝ := lengthBound ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2
  let sqRad2 : ℝ := lengthBound ^ 2 - 2 * (q : ℝ) ^ 2
  let s1 : ℝ := (Real.log (4 / 3 : ℝ) / Real.log 2 / 2) * (sieveDim : ℝ) +
    log2LiftProbReal q nQ sqRad1
  let s2 : ℝ := (Real.log (3 / 2 : ℝ) / Real.log 2 / 2) * (sieveDim : ℝ) +
    log2LiftProbReal q nQ sqRad2
  if sqRad1 ≤ 0 ∧ sqRad2 ≤ 0 then -1000000
  else if sqRad2 ≤ 0 then min 0 s1
  else if sqRad1 ≤ 0 then min 0 s2
  else min 0 (max s1 s2)

/-- Total real `log₂` attack cost for Large-Norm Euclidean SIS (`BKZ-β` + Bernoulli repetitions). -/
def log2LargeNormCostReal (model : RedCostModel) (q m : ℕ) [NeZero q]
    (lengthBound targetProb : ℝ) (beta nQ : ℕ) : ℝ :=
  log2CostReal model beta m +
    sisRepLowerLog2Real targetProb (log2LargeNormExpSolReal q m lengthBound beta nQ)

/-- Decompose `∑_{u ∈ centeredCube q} f(u)` for any even function `f(-u) = f(u)`:
`f(0) + 2 · ∑_{k=1}^{(q-1)/2} f(k) + (if q % 2 = 0 then f(q / 2) else 0)`. -/
private lemma sum_centeredCube_even (q : ℕ) (hq : 1 ≤ q) (f : ℤ → ℝ)
    (heven : ∀ z : ℤ, f (-z) = f z) :
    ∑ u ∈ centeredCube q, f u =
      f 0 + 2 * (∑ k ∈ Finset.Icc 1 ((q - 1) / 2), f (k : ℤ)) +
        if q % 2 = 0 then f ((q / 2 : ℕ) : ℤ) else 0 := by
  set hLo : ℕ := (q - 1) / 2
  have hsplit : centeredCube q =
      ({(0 : ℤ)} ∪ (Finset.Icc 1 hLo).image (fun k : ℕ => (k : ℤ)) ∪
        (Finset.Icc 1 hLo).image (fun k : ℕ => -(k : ℤ))) ∪
      (if q % 2 = 0 then {((q / 2 : ℕ) : ℤ)} else ∅) := by
    ext u
    simp only [centeredCube, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_image]
    by_cases hev : q % 2 = 0
    · rw [ite_eq_left hev]; simp only [Finset.mem_singleton]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hu0 : u = 0
        · exact Or.inl (Or.inl (Or.inl hu0))
        · by_cases hpos : 0 < u
          · by_cases htop : u = ((q / 2 : ℕ) : ℤ)
            · exact Or.inr htop
            · refine Or.inl (Or.inl (Or.inr ⟨u.toNat, ⟨?_, ?_⟩, ?_⟩)) <;> omega
          · refine Or.inl (Or.inr ⟨(-u).toNat, ⟨?_, ?_⟩, ?_⟩) <;> omega
      · rintro (((rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩) | ⟨k, ⟨hk1, hk2⟩, rfl⟩) | rfl) <;> omega
    · rw [ite_eq_right hev]; simp only [Finset.notMem_empty, or_false]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hu0 : u = 0
        · exact Or.inl (Or.inl hu0)
        · by_cases hpos : 0 < u
          · refine Or.inl (Or.inr ⟨u.toNat, ⟨?_, ?_⟩, ?_⟩) <;> omega
          · refine Or.inr ⟨(-u).toNat, ⟨?_, ?_⟩, ?_⟩ <;> omega
      · rintro ((rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩) | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
  rw [hsplit]
  set Spos := (Finset.Icc 1 hLo).image (fun k : ℕ => (k : ℤ))
  set Sneg := (Finset.Icc 1 hLo).image (fun k : ℕ => -(k : ℤ))
  set Stop : Finset ℤ := if q % 2 = 0 then {((q / 2 : ℕ) : ℤ)} else ∅
  have hd0Pos : Disjoint ({(0 : ℤ)} : Finset ℤ) Spos := by
    rw [Finset.disjoint_singleton_left]; simp [Spos]
  have hd0PosNeg : Disjoint ({(0 : ℤ)} ∪ Spos) Sneg := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc, Spos, Sneg] at hu1 hu2
    rcases hu2 with ⟨k2, ⟨hk2, _⟩, rfl⟩
    rcases hu1 with h0 | ⟨k1, ⟨hk1, _⟩, h1⟩ <;> omega
  have hdTop : Disjoint (({(0 : ℤ)} ∪ Spos) ∪ Sneg) Stop := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    dsimp only [Stop] at hu2
    split_ifs at hu2 with hev
    · simp only [Finset.mem_singleton] at hu2
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image, Finset.mem_Icc, Spos, Sneg] at hu1
      rcases hu1 with ((rfl | ⟨k1, ⟨_, hk1⟩, rfl⟩) | ⟨k2, ⟨hk2, _⟩, rfl⟩) <;> omega
    · simp at hu2
  rw [Finset.sum_union hdTop, Finset.sum_union hd0PosNeg, Finset.sum_union hd0Pos, Finset.sum_singleton]
  have hsumPos : ∑ u ∈ Spos, f u = ∑ k ∈ Finset.Icc 1 hLo, f (k : ℤ) :=
    Finset.sum_image (fun a _ b _ h => by exact_mod_cast h)
  have hsumNeg : ∑ u ∈ Sneg, f u = ∑ k ∈ Finset.Icc 1 hLo, f (k : ℤ) := by
    rw [Finset.sum_image (fun a _ b _ h => by omega)]
    exact Finset.sum_congr rfl fun k _ => heven (k : ℤ)
  have hsumTop : ∑ u ∈ Stop, f u = if q % 2 = 0 then f ((q / 2 : ℕ) : ℤ) else 0 := by
    dsimp only [Stop]; split_ifs <;> simp
  rw [hsumPos, hsumNeg, hsumTop]
  ring

/-- Whenever `0 ≤ sqRadius`, the zero vector `0 : Fin nQ → ZMod q` lies in the ball, so
`0 < liftProbReal q nQ sqRadius` unconditionally! -/
theorem liftProbReal_pos_of_nonneg (q : ℕ) [NeZero q] (nQ : ℕ) {sqRadius : ℝ}
    (hsq : 0 ≤ sqRadius) :
    0 < liftProbReal q nQ sqRadius := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  unfold liftProbReal
  apply div_pos _ (pow_pos hqPos nQ)
  have h0mem : (fun _ : Fin nQ => (0 : ZMod q)) ∈
      Finset.univ.filter (fun v : Fin nQ → ZMod q =>
        ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ sqRadius) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have h0rep : centeredRep q (0 : ZMod q) = 0 := by
      unfold centeredRep; simp
    simpa [h0rep] using hsq
  have hcardPos : 0 < (Finset.univ.filter (fun v : Fin nQ → ZMod q =>
      ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ sqRadius)).card :=
    Finset.card_pos.mpr ⟨_, h0mem⟩
  exact_mod_cast hcardPos

/-- **Soundness of `log2LiftChernoffUpper`**:
For EVERY `q ≥ 1` (`[NeZero q]`), `nQLo ≤ nQ`, `0 ≤ sqRadius : ℚ`, `t ≥ 0`, and `prec : ℕ`:
`log2LiftProbReal q nQ (sqRadius : ℝ) ≤ ((log2LiftChernoffUpper nQLo sqRadius q t prec).hi : ℝ)`! -/
theorem log2LiftChernoffUpper_sound (q : ℕ) [NeZero q] {nQLo nQ prec : ℕ}
    {sqRadius t : ℚ} (hnQ : nQLo ≤ nQ) (hsq : 0 ≤ sqRadius) (ht : 0 ≤ t) :
    log2LiftProbReal q nQ (sqRadius : ℝ) ≤
      ((log2LiftChernoffUpper nQLo sqRadius q t prec).hi : ℝ) := by
  have hq1 : 1 ≤ q := NeZero.pos q
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Always `log2LiftProbReal ≤ 0`!
  have hle0 : log2LiftProbReal q nQ (sqRadius : ℝ) ≤ 0 := by
    unfold log2LiftProbReal
    split_ifs with h0
    · norm_num
    · push Not at h0
      have hcardLe : ((Finset.univ.filter (fun v : Fin nQ → ZMod q =>
          ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ (sqRadius : ℝ))).card : ℝ) ≤ (q : ℝ) ^ nQ := by
        have h1 : (Finset.univ.filter (fun v : Fin nQ → ZMod q =>
            ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ (sqRadius : ℝ))).card ≤
            Fintype.card (Fin nQ → ZMod q) := Finset.card_filter_le _ _
        rw [Fintype.card_fun, ZMod.card q, Fintype.card_fin] at h1
        exact_mod_cast h1
      have hpLe1 : liftProbReal q nQ (sqRadius : ℝ) ≤ 1 := by
        unfold liftProbReal; exact (div_le_one (pow_pos hqPos nQ)).mpr hcardLe
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h0.le hpLe1) hln2Pos.le
  unfold log2LiftChernoffUpper
  by_cases htriv : nQLo == 0 || q == 0 || t < 0
  · rw [ite_eq_left htriv]; simpa [point] using hle0
  rw [ite_eq_right htriv]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt] at htriv
  rcases htriv with ⟨⟨hnQLoNe, _⟩, _⟩
  dsimp only
  set halfLo := (q - 1) / 2
  set expPrec := min prec 8
  set expTailHi := (expRat (-20) expPrec).hi
  set expNegTerm : ℕ → Interval := fun k =>
    let arg : ℚ := -(t * ((k * k : ℕ) : ℚ))
    if arg < -20 then ⟨0, expTailHi⟩ else expRat arg expPrec
  have hexpTermSound : ∀ k : ℕ, (expNegTerm k).Contains (Real.exp (-(t : ℝ) * ((k : ℤ) : ℝ) ^ 2)) := by
    intro k
    dsimp only [expNegTerm]
    set arg : ℚ := -(t * ((k * k : ℕ) : ℚ))
    have hargEq : (arg : ℝ) = -(t : ℝ) * ((k : ℤ) : ℝ) ^ 2 := by
      dsimp only [arg]; push_cast; ring
    by_cases hlt : arg < -20
    · rw [ite_eq_left hlt]
      have h20C := expRat_contains (-20) (by norm_num) expPrec
      constructor
      · simp; exact (Real.exp_pos _).le
      · rw [← hargEq]
        exact le_trans (Real.exp_le_exp.mpr (by exact_mod_cast hlt.le)) h20C.2
    · rw [ite_eq_right hlt]
      push Not at hlt
      have hargLe0 : arg ≤ 0 := by
        dsimp only [arg]
        have : (0 : ℚ) ≤ t * ((k * k : ℕ) : ℚ) := mul_nonneg ht (Nat.cast_nonneg _)
        linarith
      have habs : |(arg : ℝ)| ≤ 1000000 := by
        rw [abs_le]
        constructor
        · exact_mod_cast (by linarith : (-1000000 : ℚ) ≤ arg)
        · exact_mod_cast (by linarith : arg ≤ 1000000)
      rw [← hargEq]
      exact expRat_contains arg habs expPrec
  -- Upper bound on `∑_{k=1}^{halfLo} exp(-t k²)` by `posSum.hi` (and `posSum.lo ≥ 0`)
  set posSum : Interval :=
    if halfLo == 0 then point 0
    else if q ≤ 64 then
      chernoffPosSumExact halfLo expNegTerm 1 (point 0)
    else
      chernoffPosSumBlock halfLo (halfLo / 16) expNegTerm 1 (point 0)
  have hposSumSound : (posSum.lo : ℝ) ≤ (∑ k ∈ Finset.Icc 1 halfLo, Real.exp (-(t : ℝ) * ((k : ℤ) : ℝ) ^ 2)) ∧
      (∑ k ∈ Finset.Icc 1 halfLo, Real.exp (-(t : ℝ) * ((k : ℤ) : ℝ) ^ 2)) ≤ (posSum.hi : ℝ) := by
    dsimp only [posSum]
    by_cases h0 : halfLo = 0
    · rw [ite_eq_left (by simp [h0])]
      simp [point, h0]
    · rw [ite_eq_right (by simp [h0])]
      by_cases h64 : q ≤ 64
      · rw [ite_eq_left h64]
        have hgoExact : ∀ (rem k : ℕ) (acc : Interval), halfLo + 1 - k = rem → 1 ≤ k →
            ∀ sAcc : ℝ, (acc.lo : ℝ) ≤ sAcc → sAcc ≤ (acc.hi : ℝ) →
            ((chernoffPosSumExact halfLo expNegTerm k acc).lo : ℝ) ≤
                sAcc + (∑ j ∈ Finset.Icc k halfLo, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) ∧
              sAcc + (∑ j ∈ Finset.Icc k halfLo, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) ≤
                ((chernoffPosSumExact halfLo expNegTerm k acc).hi : ℝ) := by
          intro rem
          induction rem using Nat.strongRecOn with
          | ind rem ih =>
            intro k acc hrem hk1 sAcc haccLo hsAcc
            rw [chernoffPosSumExact]
            by_cases hgt : k > halfLo
            · rw [ite_eq_left hgt]
              have hempty : Finset.Icc k halfLo = ∅ := Finset.Icc_eq_empty (by omega)
              rw [hempty, Finset.sum_empty, add_zero]
              exact ⟨haccLo, hsAcc⟩
            · rw [ite_eq_right hgt]
              have htk := hexpTermSound k
              have hnxtC : ((add acc (expNegTerm k)).roundOut).Contains
                  (sAcc + Real.exp (-(t : ℝ) * ((k : ℤ) : ℝ) ^ 2)) :=
                (Contains.add ⟨haccLo, hsAcc⟩ htk).roundOut defaultPrec
              have hrec := ih (halfLo + 1 - (k + 1)) (by omega) (k + 1) _ rfl (by omega)
                (sAcc + Real.exp (-(t : ℝ) * ((k : ℤ) : ℝ) ^ 2)) hnxtC.1 hnxtC.2
              have hsplitIcc : ∑ j ∈ Finset.Icc k halfLo, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2) =
                  Real.exp (-(t : ℝ) * ((k : ℤ) : ℝ) ^ 2) +
                    ∑ j ∈ Finset.Icc (k + 1) halfLo, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2) := by
                have hmem : k ∈ Finset.Icc k halfLo := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
                rw [← Finset.add_sum_erase _ _ hmem]
                congr 1
                apply Finset.sum_congr _ (fun _ _ => rfl)
                ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
              rw [hsplitIcc]
              exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩
        simpa [point] using hgoExact halfLo 1 (point 0) (by omega) le_rfl 0 (by simp [point]) (by simp [point])
      · rw [ite_eq_right h64]
        have hgoBlk : ∀ (rem k : ℕ) (acc : Interval), halfLo + 1 - k = rem → 1 ≤ k →
            ∀ sAcc : ℝ, (acc.lo : ℝ) ≤ sAcc → sAcc ≤ (acc.hi : ℝ) →
            ((chernoffPosSumBlock halfLo (halfLo / 16) expNegTerm k acc).lo : ℝ) ≤
                sAcc + (∑ j ∈ Finset.Icc k halfLo, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) ∧
              sAcc + (∑ j ∈ Finset.Icc k halfLo, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) ≤
                ((chernoffPosSumBlock halfLo (halfLo / 16) expNegTerm k acc).hi : ℝ) := by
          intro rem
          induction rem using Nat.strongRecOn with
          | ind rem ih =>
            intro k acc hrem hk1 sAcc haccLo hsAcc
            rw [chernoffPosSumBlock]
            by_cases hgt : k > halfLo
            · rw [ite_eq_left hgt]
              have hempty : Finset.Icc k halfLo = ∅ := Finset.Icc_eq_empty (by omega)
              rw [hempty, Finset.sum_empty, add_zero]
              exact ⟨haccLo, hsAcc⟩
            · rw [ite_eq_right hgt]
              set kEnd := min halfLo (k + halfLo / 16)
              have hkLeEnd : k ≤ kEnd := by omega
              have htk := hexpTermSound k
              have hblkSumNn : 0 ≤ ∑ j ∈ Finset.Icc k kEnd, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2) :=
                Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
              have hblkSumLe : (∑ j ∈ Finset.Icc k kEnd, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) ≤
                  ((((kEnd - k + 1 : ℕ) : ℚ) * (expNegTerm k).hi : ℚ) : ℝ) := by
                have hcard : (Finset.Icc k kEnd).card = kEnd - k + 1 := by
                  rw [Nat.card_Icc]; omega
                calc ∑ j ∈ Finset.Icc k kEnd, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)
                    ≤ ∑ _j ∈ Finset.Icc k kEnd, ((expNegTerm k).hi : ℝ) := by
                      refine Finset.sum_le_sum fun j hj => ?_
                      have hkj : k ≤ j := (Finset.mem_Icc.mp hj).1
                      have hsqLe : ((k : ℤ) : ℝ) ^ 2 ≤ ((j : ℤ) : ℝ) ^ 2 := by
                        have : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hkj
                        push_cast; nlinarith
                      have hexpLe : Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2) ≤
                          Real.exp (-(t : ℝ) * ((k : ℤ) : ℝ) ^ 2) := by
                        apply Real.exp_le_exp.mpr
                        have htR : (0 : ℝ) ≤ (t : ℝ) := Rat.cast_nonneg.mpr ht
                        nlinarith
                      exact le_trans hexpLe htk.2
                  _ = ((((kEnd - k + 1 : ℕ) : ℚ) * (expNegTerm k).hi : ℚ) : ℝ) := by
                      rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; rfl
              have hblkC : (⟨0, ((kEnd - k + 1 : ℕ) : ℚ) * (expNegTerm k).hi⟩ : Interval).Contains
                  (∑ j ∈ Finset.Icc k kEnd, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) :=
                ⟨by simpa using hblkSumNn, hblkSumLe⟩
              have hnxtC : ((add acc ⟨0, ((kEnd - k + 1 : ℕ) : ℚ) * (expNegTerm k).hi⟩).roundOut).Contains
                  (sAcc + ∑ j ∈ Finset.Icc k kEnd, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) :=
                (Contains.add ⟨haccLo, hsAcc⟩ hblkC).roundOut defaultPrec
              have hrec := ih (halfLo + 1 - (kEnd + 1)) (by omega) (kEnd + 1) _ rfl (by omega)
                (sAcc + ∑ j ∈ Finset.Icc k kEnd, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) hnxtC.1 hnxtC.2
              have hsplitIcc : ∑ j ∈ Finset.Icc k halfLo, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2) =
                  (∑ j ∈ Finset.Icc k kEnd, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) +
                    (∑ j ∈ Finset.Icc (kEnd + 1) halfLo, Real.exp (-(t : ℝ) * ((j : ℤ) : ℝ) ^ 2)) := by
                have hdisj : Disjoint (Finset.Icc k kEnd) (Finset.Icc (kEnd + 1) halfLo) := by
                  rw [Finset.disjoint_left]; intro j hj1 hj2
                  simp only [Finset.mem_Icc] at hj1 hj2; omega
                have hunion : Finset.Icc k kEnd ∪ Finset.Icc (kEnd + 1) halfLo = Finset.Icc k halfLo := by
                  ext j; simp only [Finset.mem_union, Finset.mem_Icc]; omega
                rw [← Finset.sum_union hdisj, hunion]
              rw [hsplitIcc]
              exact ⟨by linarith [hrec.1], by linarith [hrec.2]⟩
        simpa [point] using hgoBlk halfLo 1 (point 0) (by omega) le_rfl 0 (by simp [point]) (by simp [point])
  -- Combine into `totalSum` & `mgf`
  set sum01 := add (point 1) (scaleNonneg 2 posSum)
  set totalSum := if q % 2 == 0 then add sum01 (expNegTerm (q / 2)) else sum01
  set mgf := divNat totalSum q prec
  change log2LiftProbReal q nQ (sqRadius : ℝ) ≤
    ((if mgf.lo ≤ 0 then point 0
      else
        let logMgf := Interval.log mgf prec
        let lnBound := add (point (t * sqRadius)) (scaleNonneg (nQLo : ℚ) logMgf)
        let log2Bound := divPos lnBound ln2 prec
        ⟨min 0 log2Bound.lo, min 0 log2Bound.hi⟩).hi : ℝ)
  by_cases hmgfLo : mgf.lo ≤ 0
  · rw [ite_eq_left hmgfLo]; simpa [point] using hle0
  rw [ite_eq_right hmgfLo]
  push Not at hmgfLo
  -- Show `M(t) = (∑_{u ∈ Cube(q)} exp(-t u²)) / q ≤ mgf.hi` and `0 < M(t) ≤ 1`
  set Mreal : ℝ := (∑ u ∈ centeredCube q, Real.exp (-(t : ℝ) * (u : ℝ) ^ 2)) / (q : ℝ)
  have hMrealPos : 0 < Mreal := by
    dsimp only [Mreal]
    apply div_pos _ hqPos
    exact Finset.sum_pos (fun u _ => Real.exp_pos _) ⟨0, by unfold centeredCube; simp; omega⟩
  have hMrealLe1 : Mreal ≤ 1 := by
    dsimp only [Mreal]
    rw [div_le_one hqPos]
    calc ∑ u ∈ centeredCube q, Real.exp (-(t : ℝ) * (u : ℝ) ^ 2)
        ≤ ∑ _u ∈ centeredCube q, (1 : ℝ) := by
          refine Finset.sum_le_sum fun u _ => Real.exp_le_one_iff.mpr ?_
          have htR : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
          nlinarith [sq_nonneg (u : ℝ)]
      _ = (q : ℝ) := by rw [Finset.sum_const, card_centeredCube q hq1, nsmul_eq_mul, mul_one]
  have hsumCubeC : totalSum.Contains (∑ u ∈ centeredCube q, Real.exp (-(t : ℝ) * (u : ℝ) ^ 2)) := by
    have heven := sum_centeredCube_even q hq1 (fun z => Real.exp (-(t : ℝ) * (z : ℝ) ^ 2))
      (fun z => by simp)
    rw [heven]
    have hf0 : Real.exp (-(t : ℝ) * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
    rw [hf0]
    have hsum01C : sum01.Contains (1 + 2 * ∑ k ∈ Finset.Icc 1 halfLo, Real.exp (-(t : ℝ) * ((k : ℤ) : ℝ) ^ 2)) := by
      have h1 := Contains.add (point_contains 1) (Contains.scaleNonneg hposSumSound (by norm_num : (0 : ℚ) ≤ 2))
      simpa [sum01] using h1
    dsimp only [totalSum]
    by_cases hev : q % 2 = 0
    · have hbeq : (q % 2 == 0) = true := by simp [hev]
      rw [hbeq, ite_eq_left rfl, ite_eq_left hev]
      exact Contains.add hsum01C (hexpTermSound (q / 2))
    · have hbeq : (q % 2 == 0) = false := by simp [hev]
      rw [hbeq, ite_eq_right hev]
      simpa using hsum01C
  have hmgfC : mgf.Contains Mreal := hsumCubeC.divNat (NeZero.pos q) prec
  have hmgfValid : mgf.lo ≤ mgf.hi := hmgfC.valid
  have hMrealLeHi : Mreal ≤ (mgf.hi : ℝ) := hmgfC.2
  -- Now apply `sis_lift_chernoff_bound`!
  dsimp only
  rw [Rat.cast_min, Rat.cast_zero]
  apply le_min hle0
  unfold log2LiftProbReal
  have hpPos : 0 < liftProbReal q nQ (sqRadius : ℝ) :=
    liftProbReal_pos_of_nonneg q nQ (by exact_mod_cast hsq)
  rw [ite_eq_right (not_le.mpr hpPos)]
  · have hp0 : 0 < liftProbReal q nQ (sqRadius : ℝ) := hpPos
    have hch := sis_lift_chernoff_bound q nQ (sqRadius : ℝ) (t := (t : ℝ)) (Rat.cast_nonneg.mpr ht)
    have hMpow : Mreal ^ nQ ≤ Mreal ^ nQLo := pow_le_pow_of_le_one hMrealPos.le hMrealLe1 hnQ
    have hpBound : liftProbReal q nQ (sqRadius : ℝ) ≤ Real.exp ((t : ℝ) * (sqRadius : ℝ)) * Mreal ^ nQLo := by
      unfold liftProbReal
      exact le_trans hch (mul_le_mul_of_nonneg_left hMpow (Real.exp_pos _).le)
    have hrhsPos : 0 < Real.exp ((t : ℝ) * (sqRadius : ℝ)) * Mreal ^ nQLo :=
      mul_pos (Real.exp_pos _) (pow_pos hMrealPos nQLo)
    have hlogP : Real.log (liftProbReal q nQ (sqRadius : ℝ)) ≤
        (t : ℝ) * (sqRadius : ℝ) + (nQLo : ℝ) * Real.log Mreal := by
      have h1 := Real.log_le_log hp0 hpBound
      rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hMrealPos nQLo).ne', Real.log_exp, Real.log_pow] at h1
      exact h1
    have hlogMgfC := logRat_contains mgf.hi (lt_of_lt_of_le hmgfLo hmgfValid) prec
    have hlogMgfLe : Real.log Mreal ≤ ((Interval.log mgf prec).hi : ℝ) := by
      unfold Interval.log
      rw [ite_eq_right (not_le.mpr hmgfLo)]
      have hhiEq : (if mgf.lo == mgf.hi then (logRat mgf.lo prec).hi else (logRat mgf.hi prec).hi) =
          (logRat mgf.hi prec).hi := by
        split_ifs with heq
        · rw [beq_iff_eq.mp heq]
        · rfl
      dsimp only
      rw [hhiEq]
      exact le_trans (Real.log_le_log hMrealPos hMrealLeHi) hlogMgfC.2
    have hlnBoundLe : (t : ℝ) * (sqRadius : ℝ) + (nQLo : ℝ) * Real.log Mreal ≤
        ((add (point (t * sqRadius)) (scaleNonneg (nQLo : ℚ) (Interval.log mgf prec))).hi : ℝ) := by
      simp only [add, point, scaleNonneg, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
      linarith [mul_le_mul_of_nonneg_left hlogMgfLe (Nat.cast_nonneg nQLo)]
    set lnBound := add (point (t * sqRadius)) (scaleNonneg (nQLo : ℚ) (Interval.log mgf prec))
    have hln2C := ln2_contains
    have hln2LoPos : (0 : ℚ) < ln2.lo := by norm_num [ln2]
    -- Show `Real.log (liftProbReal ...) / Real.log 2 ≤ (divPos lnBound ln2 prec).hi`
    -- Since `Real.log (liftProbReal ...) ≤ lnBound.hi`:
    have hlogRealLe : Real.log (liftProbReal q nQ (sqRadius : ℝ)) ≤ (lnBound.hi : ℝ) :=
      le_trans hlogP hlnBoundLe
    -- Note `divPos lnBound ln2 prec = mulRound lnBound (invPos ln2 prec) prec`:
    -- If `lnBound.hi ≥ 0`, `(lnBound.hi / ln2.lo) ≥ Real.log p / Real.log 2`;
    -- If `lnBound.hi < 0`, `(lnBound.hi / ln2.hi) ≥ Real.log p / Real.log 2`!
    -- Both are AUTOMATICALLY covered by `(point_contains lnBound.hi).divPos hln2C hln2LoPos prec`?
    -- Better: `⟨lnBound.lo, lnBound.hi⟩` contains `min (lnBound.hi) ...` — specifically
    -- `Real.log (liftProbReal ...) ≤ lnBound.hi`, so `divPos (point lnBound.hi) ln2 prec` contains `lnBound.hi / Real.log 2`,
    -- and `(divPos (point lnBound.hi) ln2 prec).hi ≤ (divPos lnBound ln2 prec).hi`!
    have hdivPt := (point_contains lnBound.hi).divPos hln2C hln2LoPos prec
    have hdivHiMono : ((divPos (point lnBound.hi) ln2 prec).hi : ℝ) ≤ ((divPos lnBound ln2 prec).hi : ℝ) := by
      have hInvPos : 0 ≤ (invPos ln2 prec).lo := by
        have hinvC := hln2C.invPos hln2LoPos prec
        unfold invPos; rw [ite_eq_left hln2LoPos]; dsimp only
        exact floorDyadic_nonneg _ (div_nonneg zero_le_one (le_trans hln2LoPos.le hln2C.valid))
      -- `mul (point lnBound.hi) B` has `.hi = lnBound.hi * B.hi` (if `0 ≤ lnBound.hi`) or `lnBound.hi * B.lo` (if `lnBound.hi < 0`),
      -- which is `≤ (mul lnBound B).hi` whenever `lnBound.lo ≤ lnBound.hi` and `0 ≤ B.lo ≤ B.hi`!
      have hlnValid : lnBound.lo ≤ lnBound.hi := by
        dsimp only [lnBound, add, point, scaleNonneg]
        have hlogValid : (Interval.log mgf prec).lo ≤ (Interval.log mgf prec).hi := by
          unfold Interval.log; rw [ite_eq_right (not_le.mpr hmgfLo)]; dsimp only
          split_ifs with heq
          · exact (logRat_contains mgf.lo hmgfLo prec).valid
          · have h1 := logRat_contains mgf.lo hmgfLo prec
            have h2 := logRat_contains mgf.hi (lt_of_lt_of_le hmgfLo hmgfValid) prec
            have h3 : Real.log (mgf.lo : ℝ) ≤ Real.log (mgf.hi : ℝ) :=
              Real.log_le_log (by exact_mod_cast hmgfLo) (by exact_mod_cast hmgfValid)
            exact_mod_cast le_trans h1.1 (le_trans h3 h2.2)
        have hnn : (0 : ℚ) ≤ (nQLo : ℚ) := Nat.cast_nonneg nQLo
        nlinarith
      have hinvValid : (invPos ln2 prec).lo ≤ (invPos ln2 prec).hi :=
        (hln2C.invPos hln2LoPos prec).valid
      have hmulHi : (mul (point lnBound.hi) (invPos ln2 prec)).hi ≤ (mul lnBound (invPos ln2 prec)).hi := by
        unfold mul point; dsimp only
        rw [ite_eq_left hInvPos]
        split_ifs <;> nlinarith
      have hceilMono : ceilDyadic prec (mul (point lnBound.hi) (invPos ln2 prec)).hi ≤
          ceilDyadic prec (mul lnBound (invPos ln2 prec)).hi := by
        set a := (mul (point lnBound.hi) (invPos ln2 prec)).hi
        set b := (mul lnBound (invPos ln2 prec)).hi
        have hab : a ≤ b := hmulHi
        have hltA : ceilDyadic prec a < a + 1 / ((2 ^ prec : ℕ) : ℚ) := ceilDyadic_lt_add_inv_twoPow prec a
        have hleB : b ≤ ceilDyadic prec b := le_ceilDyadic prec b
        have hlt : ceilDyadic prec a < ceilDyadic prec b + 1 / ((2 ^ prec : ℕ) : ℚ) := by linarith
        unfold ceilDyadic at hlt ⊢
        have hs : (0 : ℚ) < ((2 ^ prec : ℕ) : ℚ) := by positivity
        have hltZ : (-Int.fdiv (-(a.num * ((2 ^ prec : ℕ) : ℤ))) (a.den : ℤ) : ℚ) <
            (-Int.fdiv (-(b.num * ((2 ^ prec : ℕ) : ℤ))) (b.den : ℤ) : ℚ) + 1 := by
          have h1 : (-Int.fdiv (-(a.num * ((2 ^ prec : ℕ) : ℤ))) (a.den : ℤ) : ℚ) / ((2 ^ prec : ℕ) : ℚ) <
              ((-Int.fdiv (-(b.num * ((2 ^ prec : ℕ) : ℤ))) (b.den : ℤ) : ℚ) + 1) / ((2 ^ prec : ℕ) : ℚ) := by
            rw [add_div]; exact hlt
          exact (div_lt_div_iff_of_pos_right hs).mp h1
        have hleZ : -Int.fdiv (-(a.num * ((2 ^ prec : ℕ) : ℤ))) (a.den : ℤ) ≤
            -Int.fdiv (-(b.num * ((2 ^ prec : ℕ) : ℤ))) (b.den : ℤ) := by
          have : -Int.fdiv (-(a.num * ((2 ^ prec : ℕ) : ℤ))) (a.den : ℤ) <
              -Int.fdiv (-(b.num * ((2 ^ prec : ℕ) : ℤ))) (b.den : ℤ) + 1 := by exact_mod_cast hltZ
          omega
        exact div_le_div_of_nonneg_right (Int.cast_le.mpr hleZ) hs.le
      exact_mod_cast hceilMono
    calc Real.log (liftProbReal q nQ (sqRadius : ℝ)) / Real.log 2
        ≤ (lnBound.hi : ℝ) / Real.log 2 := div_le_div_of_nonneg_right hlogRealLe hln2Pos.le
      _ ≤ ((divPos (point lnBound.hi) ln2 prec).hi : ℝ) := hdivPt.2
      _ ≤ ((divPos lnBound ln2 prec).hi : ℝ) := hdivHiMono

/-- Soundness of `bestChernoffUpperHi`: for EVERY `0 ≤ sqRadius` and `nQLo ≤ nQ`,
`log2LiftProbReal q nQ sqRadius ≤ bestChernoffUpperHi nQLo sqRadius q prec`. -/
theorem bestChernoffUpperHi_sound (q : ℕ) [NeZero q] {nQLo nQ prec : ℕ}
    {sqRadius : ℚ} (hnQ : nQLo ≤ nQ) (hsq : 0 ≤ sqRadius) :
    log2LiftProbReal q nQ (sqRadius : ℝ) ≤
      (bestChernoffUpperHi nQLo sqRadius q prec : ℝ) := by
  have hqPos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast NeZero.pos q
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hle0 : log2LiftProbReal q nQ (sqRadius : ℝ) ≤ 0 := by
    unfold log2LiftProbReal
    have hpPos := liftProbReal_pos_of_nonneg q nQ (sqRadius := (sqRadius : ℝ)) (Rat.cast_nonneg.mpr hsq)
    rw [ite_eq_right (not_le.mpr hpPos)]
    have hcardLe : ((Finset.univ.filter (fun v : Fin nQ → ZMod q =>
        ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ (sqRadius : ℝ))).card : ℝ) ≤ (q : ℝ) ^ nQ := by
      have h1 : (Finset.univ.filter (fun v : Fin nQ → ZMod q =>
          ∑ i : Fin nQ, (centeredRep q (v i) : ℝ) ^ 2 ≤ (sqRadius : ℝ))).card ≤
          Fintype.card (Fin nQ → ZMod q) := Finset.card_filter_le _ _
      rw [Fintype.card_fun, ZMod.card q, Fintype.card_fin] at h1
      exact_mod_cast h1
    have hpLe1 : liftProbReal q nQ (sqRadius : ℝ) ≤ 1 := by
      unfold liftProbReal; exact (div_le_one (pow_pos hqPos nQ)).mpr hcardLe
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hpPos.le hpLe1) hln2Pos.le
  unfold bestChernoffUpperHi
  dsimp only
  split_ifs
  · simpa using hle0
  · simpa using hle0
  · -- `foldl` over `cands` preserves `log2LiftProbReal ≤ best`!
    have hfold : ∀ (l : List ℚ) (acc : ℚ),
        log2LiftProbReal q nQ (sqRadius : ℝ) ≤ (acc : ℝ) →
        log2LiftProbReal q nQ (sqRadius : ℝ) ≤
          ((l.foldl (fun best t => if t < 0 then best else min best (log2LiftChernoffUpper nQLo sqRadius q t prec).hi) acc : ℚ) : ℝ) := by
      intro l
      induction l with
      | nil => intro acc hacc; exact hacc
      | cons t ts ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        split_ifs with htNeg
        · exact hacc
        · push Not at htNeg
          rw [Rat.cast_min]
          exact le_min hacc (log2LiftChernoffUpper_sound q hnQ hsq htNeg)
    exact hfold _ 0 (by simpa using hle0)

private lemma half_log2_four_thirds_le :
    Real.log (4 / 3 : ℝ) / Real.log 2 / 2 ≤ (2076 / 10000 : ℝ) := by
  have hln2C := ln2_contains
  have hln2Lo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by simpa [ln2] using hln2C.1
  have hlogC := logRat_contains (4 / 3) (by norm_num) 16
  have hq : (logRat (4 / 3) 16).hi ≤ (4152 / 10000 : ℚ) * (6931471803 / 10000000000) := by decide +kernel
  have hlogLe : Real.log (4 / 3 : ℝ) ≤ (4152 / 10000 : ℝ) * Real.log 2 := by
    have h1 : Real.log (4 / 3 : ℝ) ≤ ((logRat (4 / 3) 16).hi : ℝ) := by simpa using hlogC.2
    have h2 : ((logRat (4 / 3) 16).hi : ℝ) ≤ (((4152 / 10000 : ℚ) * (6931471803 / 10000000000) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq
    push_cast at h2
    nlinarith
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hln2Pos]
  linarith

private lemma half_log2_three_halves_le :
    Real.log (3 / 2 : ℝ) / Real.log 2 / 2 ≤ (2925 / 10000 : ℝ) := by
  have hln2C := ln2_contains
  have hln2Lo : (6931471803 / 10000000000 : ℝ) ≤ Real.log 2 := by simpa [ln2] using hln2C.1
  have hlogC := logRat_contains (3 / 2) (by norm_num) 16
  have hq : (logRat (3 / 2) 16).hi ≤ (5850 / 10000 : ℚ) * (6931471803 / 10000000000) := by decide +kernel
  have hlogLe : Real.log (3 / 2 : ℝ) ≤ (5850 / 10000 : ℝ) * Real.log 2 := by
    have h1 : Real.log (3 / 2 : ℝ) ≤ ((logRat (3 / 2) 16).hi : ℝ) := by simpa using hlogC.2
    have h2 : ((logRat (3 / 2) 16).hi : ℝ) ≤ (((5850 / 10000 : ℚ) * (6931471803 / 10000000000) : ℚ) : ℝ) :=
      Rat.cast_le.mpr hq
    push_cast at h2
    nlinarith
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hln2Pos]
  linarith

private lemma sisLargeNormNQBlockLower_sound {n q bLo beta bHi prec : ℕ} {logQ : Interval}
    (hprec : 10 ≤ prec) (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) :
    sisLargeNormNQBlockLower n bLo bHi logQ prec ≤ sisLargeNormMinNQReal n q beta := by
  unfold sisLargeNormNQBlockLower sisLargeNormMinNQReal
  dsimp only
  set logDI := sisLogDeltaBlock bLo bHi prec
  have hlogDC : logDI.Contains (logDeltaReal beta) := sisLogDeltaBlock_contains hlo hhi hprec
  split_ifs with hbad
  · exact Nat.zero_le _
  · push Not at hbad
    have h4Pos : (0 : ℚ) < (scaleNonneg 4 logDI).lo := by
      simp only [scaleNonneg]; linarith
    have h4C : (scaleNonneg 4 logDI).Contains (4 * logDeltaReal beta) := by
      simpa using hlogDC.scaleNonneg (by norm_num : (0 : ℚ) ≤ 4)
    have hdivC := hlogQ.divPos h4C h4Pos prec
    have hleR : Real.log (q : ℝ) / (4 * logDeltaReal beta) + 1 / 2 ≤
        ((divPos logQ (scaleNonneg 4 logDI) prec).hi + 1 / 2 : ℚ) := by
      push_cast; linarith [hdivC.2]
    have hflLe : ⌊Real.log (q : ℝ) / (4 * logDeltaReal beta) + 1 / 2⌋ ≤
        ratFloor ((divPos logQ (scaleNonneg 4 logDI) prec).hi + 1 / 2) := by
      set r := (divPos logQ (scaleNonneg 4 logDI) prec).hi + 1 / 2
      have hrf : (r : ℝ) < (ratFloor r : ℝ) + 1 := by
        have hpos : (0 : ℤ) < (r.den : ℤ) := Int.natCast_pos.mpr r.pos
        have hmul := Int.mul_fdiv_add_fmod r.num (r.den : ℤ)
        have hmod := Int.fmod_lt_of_pos r.num hpos
        have hq : r < (ratFloor r : ℚ) + 1 := by
          unfold ratFloor
          conv_lhs => rw [← Rat.num_div_den r]
          rw [div_lt_iff₀ (show (0 : ℚ) < (r.den : ℚ) by exact_mod_cast r.pos)]
          exact_mod_cast (by nlinarith : r.num < (Int.fdiv r.num (r.den : ℤ) + 1) * (r.den : ℤ))
        exact_mod_cast hq
      have hlt : Real.log (q : ℝ) / (4 * logDeltaReal beta) + 1 / 2 < (ratFloor r : ℝ) + 1 :=
        lt_of_le_of_lt hleR hrf
      exact Int.floor_le_iff.mpr (by exact_mod_cast hlt)
    have htoNatLe : Int.toNat ⌊Real.log (q : ℝ) / (4 * logDeltaReal beta) + 1 / 2⌋ ≤
        (ratFloor ((divPos logQ (scaleNonneg 4 logDI) prec).hi + 1 / 2)).toNat := by omega
    omega

private lemma le_log2AddReal_left_sis (a b : ℝ) : a ≤ log2AddReal a b := by
  unfold log2AddReal
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h2a : 0 < (2 : ℝ) ^ a := Real.rpow_pos_of_pos (by norm_num) a
  have h2b : 0 < (2 : ℝ) ^ b := Real.rpow_pos_of_pos (by norm_num) b
  have hle : Real.log ((2 : ℝ) ^ a) ≤ Real.log ((2 : ℝ) ^ a + (2 : ℝ) ^ b) :=
    Real.log_le_log h2a (by linarith)
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at hle
  rw [le_div_iff₀ hln2Pos]
  linarith

private lemma hasLLLBase_sound {model : RedCostModel} (hlll : hasLLLBase model = true)
    (beta d prec : ℕ) :
    ((RedCostModel.log2LLL d prec).lo : ℝ) ≤ log2CostReal model beta d := by
  have hlllC := log2LLL_contains d prec
  have hge : 3 * (Real.log ((max d 1 : ℕ) : ℝ) / Real.log 2) ≤ log2CostReal model beta d := by
    cases model with
    | ADPS16 _ | ChaLoy21 | BCSS23 => simp [hasLLLBase] at hlll
    | BDGL16 | LaaMosPol14 | HK3Sieve | HK4Sieve | CL23_C3 | CL23_C4 | Q3Sieve
    | CL23_Q4_opt | CL23_Q4 | GDD26 | CheNgu12 | ABFKSW20 | ABLR21 | QEnum _ =>
      unfold log2CostReal
      exact le_log2AddReal_left_sis _ _
    | Kyber | GJ21 | MATZOV | BGJ15_Stream | G6K | SubSieve | Jaq24_3D | Jaq24_2D
    | Duc22 | ChaLoy21_d4f | BCSS23_d4f | AGPS20_G | AGPS20_GE19 =>
      unfold log2CostReal
      split_ifs <;> exact le_log2AddReal_left_sis _ _
  exact le_trans hlllC.1 hge

private theorem sisLargeNormBlockCostLower_sound {n q m bLo bHi beta nQ prec : ℕ} [NeZero q]
    {lenBound targetProb targetProbLog2Lo : ℚ} {logQ : Interval} {model : RedCostModel}
    (hprec : 10 ≤ prec) (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) (hnQ : sisLargeNormMinNQReal n q beta ≤ nQ) :
    ((sisLargeNormBlockCostLower n q m lenBound targetProbLog2Lo logQ model bLo bHi prec : ℚ) : ℝ) ≤
      log2LargeNormCostReal model q m (lenBound : ℝ) (targetProb : ℝ) beta nQ := by
  have hbkzLe :
      ((if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi m prec
        else if 20 ≤ bLo && bLo = bHi then (model.log2Cost bLo m prec).lo
        else if hasLLLBase model then (RedCostModel.log2LLL m prec).lo
        else 0 : ℚ) : ℝ) ≤ log2CostReal model beta m := by
    split_ifs with h40 h20 hlll
    · exact unboundedCostBlockLower_sound model h40 hlo hhi le_rfl
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h20
      have hbeq : beta = bLo := by omega
      subst hbeq
      exact (log2Cost_contains model h20.1 hprec (RedCostModel.progCGuard_eq_true model hprec)).1
    · exact hasLLLBase_sound hlll beta m prec
    · push_cast; exact log2CostReal_nonneg_all model beta m
  have hnQLoLe : sisLargeNormNQBlockLower n bLo bHi logQ prec ≤ nQ :=
    le_trans (sisLargeNormNQBlockLower_sound hprec hlogQ hlo hhi) hnQ
  set nQLo := sisLargeNormNQBlockLower n bLo bHi logQ prec
  set sqRad1Q : ℚ := lenBound * lenBound - (4 / 3 : ℚ) * ((q * q : ℕ) : ℚ)
  set sqRad2Q : ℚ := lenBound * lenBound - 2 * ((q * q : ℕ) : ℚ)
  have hsq1Eq : (sqRad1Q : ℝ) = (lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2 := by
    dsimp only [sqRad1Q]; push_cast; ring
  have hsq2Eq : (sqRad2Q : ℝ) = (lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 := by
    dsimp only [sqRad2Q]; push_cast; ring
  have hsieveLe : ((min beta (m - nQ) : ℕ) : ℝ) ≤ (bHi : ℝ) := by
    exact_mod_cast le_trans (Nat.min_le_left _ _) hhi
  have hs1Le : 0 < sqRad1Q →
      (Real.log (4 / 3 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) +
        log2LiftProbReal q nQ ((lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2) ≤
      (((2076 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad1Q q prec : ℚ) : ℝ) := by
    intro hpos
    have hch := bestChernoffUpperHi_sound q hnQLoLe hpos.le (prec := prec)
    rw [hsq1Eq] at hch
    have hdens := half_log2_four_thirds_le
    have hmul : (Real.log (4 / 3 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) ≤
        (2076 / 10000 : ℝ) * (bHi : ℝ) := by
      have h1 : (Real.log (4 / 3 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) ≤
          (2076 / 10000 : ℝ) * ((min beta (m - nQ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hdens (Nat.cast_nonneg _)
      have h2 : (2076 / 10000 : ℝ) * ((min beta (m - nQ) : ℕ) : ℝ) ≤ (2076 / 10000 : ℝ) * (bHi : ℝ) :=
        mul_le_mul_of_nonneg_left hsieveLe (by norm_num)
      linarith
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    have hcoeff : ((2076 / 10000 : ℚ) : ℝ) = (2076 / 10000 : ℝ) := by norm_num
    rw [hcoeff]; linarith
  have hs2Le : 0 < sqRad2Q →
      (Real.log (3 / 2 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) +
        log2LiftProbReal q nQ ((lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2) ≤
      (((2925 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad2Q q prec : ℚ) : ℝ) := by
    intro hpos
    have hch := bestChernoffUpperHi_sound q hnQLoLe hpos.le (prec := prec)
    rw [hsq2Eq] at hch
    have hdens := half_log2_three_halves_le
    have hmul : (Real.log (3 / 2 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) ≤
        (2925 / 10000 : ℝ) * (bHi : ℝ) := by
      have h1 : (Real.log (3 / 2 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) ≤
          (2925 / 10000 : ℝ) * ((min beta (m - nQ) : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hdens (Nat.cast_nonneg _)
      have h2 : (2925 / 10000 : ℝ) * ((min beta (m - nQ) : ℕ) : ℝ) ≤ (2925 / 10000 : ℝ) * (bHi : ℝ) :=
        mul_le_mul_of_nonneg_left hsieveLe (by norm_num)
      linarith
    rw [Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    have hcoeff : ((2925 / 10000 : ℚ) : ℝ) = (2925 / 10000 : ℝ) := by norm_num
    rw [hcoeff]; linarith
  set bkzLo : ℚ :=
    if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi m prec
    else if 20 ≤ bLo && bLo = bHi then (model.log2Cost bLo m prec).lo
    else if hasLLLBase model then (RedCostModel.log2LLL m prec).lo
    else 0
  have hbkzLe' : (bkzLo : ℝ) ≤ log2CostReal model beta m := hbkzLe
  change ((match (if sqRad1Q ≤ 0 then none else some ((2076 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad1Q q prec)),
      (if sqRad2Q ≤ 0 then none else some ((2925 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad2Q q prec)) with
    | none, none => bkzLo + max 0 (targetProbLog2Lo + 1000000)
    | some s1, none => bkzLo + max 0 (targetProbLog2Lo - min 0 s1)
    | none, some s2 => bkzLo + max 0 (targetProbLog2Lo - min 0 s2)
    | some s1, some s2 => bkzLo + max 0 (targetProbLog2Lo - min 0 (max s1 s2)) : ℚ) : ℝ) ≤
    log2LargeNormCostReal model q m (lenBound : ℝ) (targetProb : ℝ) beta nQ
  unfold log2LargeNormCostReal log2LargeNormExpSolReal sisRepLowerLog2Real
  dsimp only
  by_cases h1 : sqRad1Q ≤ 0
  · have h1R : (lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2 ≤ 0 := by rw [← hsq1Eq]; exact_mod_cast h1
    by_cases h2 : sqRad2Q ≤ 0
    · have h2R : (lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 ≤ 0 := by rw [← hsq2Eq]; exact_mod_cast h2
      rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1R, h2R⟩]
      dsimp only
      rw [Rat.cast_add, Rat.cast_max, Rat.cast_zero, Rat.cast_add]
      have hmax : max 0 ((targetProbLog2Lo : ℝ) + ((1000000 : ℚ) : ℝ)) ≤
          max 0 (Real.log (targetProb : ℝ) / Real.log 2 - (-1000000 : ℝ)) :=
        max_le_max le_rfl (by push_cast; linarith)
      linarith
    · push Not at h2
      have h2R : ¬ ((lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 ≤ 0) := by rw [← hsq2Eq]; exact_mod_cast not_le.mpr h2
      have hnotBoth : ¬ ((lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2 ≤ 0 ∧ (lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 ≤ 0) :=
        fun h => h2R h.2
      rw [ite_eq_left h1, ite_eq_right (not_le.mpr h2), ite_eq_right hnotBoth, ite_eq_right h2R, ite_eq_left h1R]
      dsimp only; rw [Rat.cast_add, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_min, Rat.cast_zero]
      have h2s := hs2Le h2
      have hmin : min 0 ((Real.log (3 / 2 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) +
          log2LiftProbReal q nQ ((lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2)) ≤
          min 0 (((2925 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad2Q q prec : ℚ) : ℝ) :=
        min_le_min le_rfl h2s
      have hmax : max 0 ((targetProbLog2Lo : ℝ) - min 0 (((2925 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad2Q q prec : ℚ) : ℝ)) ≤
          max 0 (Real.log (targetProb : ℝ) / Real.log 2 - min 0 ((Real.log (3 / 2 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) +
            log2LiftProbReal q nQ ((lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2))) :=
        max_le_max le_rfl (by linarith)
      linarith
  · push Not at h1
    have h1R : ¬ ((lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2 ≤ 0) := by rw [← hsq1Eq]; exact_mod_cast not_le.mpr h1
    have hnotBoth : ¬ ((lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2 ≤ 0 ∧ (lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 ≤ 0) :=
      fun h => h1R h.1
    by_cases h2 : sqRad2Q ≤ 0
    · have h2R : (lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 ≤ 0 := by rw [← hsq2Eq]; exact_mod_cast h2
      rw [ite_eq_right (not_le.mpr h1), ite_eq_left h2, ite_eq_right hnotBoth, ite_eq_left h2R]
      dsimp only; rw [Rat.cast_add, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_min, Rat.cast_zero]
      have h1s := hs1Le h1
      have hmin : min 0 ((Real.log (4 / 3 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) +
          log2LiftProbReal q nQ ((lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2)) ≤
          min 0 (((2076 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad1Q q prec : ℚ) : ℝ) :=
        min_le_min le_rfl h1s
      have hmax := max_le_max (le_refl (0 : ℝ)) (show (targetProbLog2Lo : ℝ) -
          min 0 (((2076 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad1Q q prec : ℚ) : ℝ) ≤
          Real.log (targetProb : ℝ) / Real.log 2 - min 0 ((Real.log (4 / 3 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) +
            log2LiftProbReal q nQ ((lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2)) by linarith)
      linarith
    · push Not at h2
      have h2R : ¬ ((lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2 ≤ 0) := by rw [← hsq2Eq]; exact_mod_cast not_le.mpr h2
      rw [ite_eq_right (not_le.mpr h1), ite_eq_right (not_le.mpr h2), ite_eq_right hnotBoth, ite_eq_right h2R, ite_eq_right h1R]
      dsimp only; rw [Rat.cast_add, Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_min, Rat.cast_zero, Rat.cast_max]
      have h1s := hs1Le h1
      have h2s := hs2Le h2
      have hmin := min_le_min (le_refl (0 : ℝ)) (max_le_max h1s h2s)
      have hmax := max_le_max (le_refl (0 : ℝ)) (show (targetProbLog2Lo : ℝ) -
          min 0 (max (((2076 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad1Q q prec : ℚ) : ℝ)
            (((2925 / 10000 : ℚ) * (bHi : ℚ) + bestChernoffUpperHi nQLo sqRad2Q q prec : ℚ) : ℝ)) ≤
          Real.log (targetProb : ℝ) / Real.log 2 - min 0 (max
            ((Real.log (4 / 3 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) +
              log2LiftProbReal q nQ ((lenBound : ℝ) ^ 2 - (4 / 3 : ℝ) * (q : ℝ) ^ 2))
            ((Real.log (3 / 2 : ℝ) / Real.log 2 / 2) * ((min beta (m - nQ) : ℕ) : ℝ) +
              log2LiftProbReal q nQ ((lenBound : ℝ) ^ 2 - 2 * (q : ℝ) ^ 2))) by linarith)
      linarith

/-- **Kernel-Certified Unbounded Large-Norm SIS Soundness (ALL 31 `RedCostModel`s)**:
Whenever `certifyLargeNormUnbounded params model targetBits targetProb blockStep prec = true`,
for EVERY `β ≥ 2` (`β ≤ params.effectiveM`) and EVERY `nQ ≥ sisLargeNormMinNQReal params.n params.q β`,
the real Large-Norm (`[C:DucEspPos23]`) lifting attack cost backed directly by the exact finite-cube
discrete Chernoff probability over `Fin nQ → ZMod params.q` satisfies
`(targetBits : ℝ) ≤ log2LargeNormCostReal model params.q params.effectiveM params.lengthBound targetProb β nQ`! -/
theorem certifyLargeNormUnbounded_sound {params : SISParams} [NeZero params.q]
    {model : RedCostModel} {targetBits targetProb : ℚ} {blockStep prec : ℕ}
    (hcert : certifyLargeNormUnbounded params model targetBits targetProb blockStep prec = true) :
    ∀ beta nQ : ℕ, 2 ≤ beta → beta ≤ params.effectiveM →
      sisLargeNormMinNQReal params.n params.q beta ≤ nQ →
      (targetBits : ℝ) ≤
        log2LargeNormCostReal model params.q params.effectiveM
          (params.lengthBound : ℝ) (targetProb : ℝ) beta nQ := by
  intro beta nQ hb2 hbm hnQ
  set m := params.effectiveM
  unfold certifyLargeNormUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ (params.q : ℚ) ||
      m ≤ params.n || targetProb ≤ 0 || targetProb ≥ 1 || prec < 10
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  rcases hbad with ⟨⟨⟨⟨⟨⟨_, hq2⟩, _⟩, _⟩, htpPos⟩, _⟩, hprec10⟩
  set bCut := model.unboundedBetaCutoff targetBits
  by_cases htail : bCut ≤ beta
  · have hbkz := log2CostReal_ge_of_ge_unboundedBetaCutoff model htail m
    have hrepNn : 0 ≤ sisRepLowerLog2Real (targetProb : ℝ)
        (log2LargeNormExpSolReal params.q m (params.lengthBound : ℝ) beta nQ) := le_max_left _ _
    unfold log2LargeNormCostReal; linarith
  have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
  have htpC := (point_contains targetProb).log2 (by simpa [point] using htpPos) prec
  set bMax := min m (bCut - 1)
  have hbetaLeMax : beta ≤ bMax := by omega
  -- Inner `checkBlock` induction
  have hblk : ∀ (k lo hi : ℕ), hi - lo = k →
      certifyLargeNormUnbounded.checkBlock params model targetBits prec m
        (logRat (params.q : ℚ) prec) (log2 (point targetProb) prec).lo lo hi = true →
      lo ≤ beta → beta ≤ hi →
      (targetBits : ℝ) ≤ log2LargeNormCostReal model params.q m (params.lengthBound : ℝ) (targetProb : ℝ) beta nQ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro lo hi hk hcb hlo hhi
      have hnotGt : ¬ (lo > hi) := by omega
      rw [certifyLargeNormUnbounded.checkBlock] at hcb
      rw [ite_eq_right hnotGt] at hcb
      dsimp only at hcb
      set lb := sisLargeNormBlockCostLower params.n params.q m params.lengthBound
        (log2 (point targetProb) prec).lo (logRat (params.q : ℚ) prec) model lo hi prec
      by_cases hlb : targetBits ≤ lb
      · have hlbR : (targetBits : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hlb
        exact le_trans hlbR (sisLargeNormBlockCostLower_sound hprec10 (by simpa using hlogQ) htpC.1 hlo hhi hnQ)
      · rw [ite_eq_right hlb] at hcb
        by_cases heq : lo = hi
        · rw [ite_eq_left heq] at hcb; simp at hcb
        · rw [ite_eq_right heq] at hcb
          simp only [Bool.and_eq_true] at hcb
          set mid := (lo + hi) / 2
          by_cases hbm2 : beta ≤ mid
          · exact ih (mid - lo) (by omega) lo mid rfl hcb.1 hlo hbm2
          · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl hcb.2 (by omega) hhi
  set lowOk := if bMax < 2 then true else
    certifyLargeNormUnbounded.checkBlock params model targetBits prec m
      (logRat (params.q : ℚ) prec) (log2 (point targetProb) prec).lo 2 (min 40 bMax)
  by_cases hlow : lowOk = false
  · rw [show (!lowOk) = true by simp [hlow]] at hcert; simp at hcert
  have hlowT : lowOk = true := by cases h : lowOk <;> simp_all
  rw [show (!lowOk) = false by simp [hlowT]] at hcert
  by_cases hb40 : beta ≤ 40
  · have hnotLt2 : ¬ (bMax < 2) := by omega
    dsimp only [lowOk] at hlowT
    rw [ite_eq_right hnotLt2] at hlowT
    exact hblk (min 40 bMax - 2) 2 (min 40 bMax) rfl hlowT hb2 (by omega)
  · have hnotLe40 : ¬ (bMax ≤ 40) := by omega
    rw [ite_eq_right hnotLe40] at hcert
    have hsweep : ∀ (rem cur : ℕ), bMax + 1 - cur = rem →
        certifyLargeNormUnbounded.sweep params model targetBits blockStep prec m
          (logRat (params.q : ℚ) prec) (log2 (point targetProb) prec).lo bMax cur = true →
        cur ≤ beta →
        (targetBits : ℝ) ≤ log2LargeNormCostReal model params.q m (params.lengthBound : ℝ) (targetProb : ℝ) beta nQ := by
      intro rem
      induction rem using Nat.strongRecOn with
      | ind rem ih =>
        intro cur hrem hsw hcurLe
        have hnotGt : ¬ (cur > bMax) := by omega
        rw [certifyLargeNormUnbounded.sweep] at hsw
        rw [ite_eq_right hnotGt] at hsw
        dsimp only at hsw
        set hi := min bMax (cur + (blockStep - 1))
        by_cases hcb : certifyLargeNormUnbounded.checkBlock params model targetBits prec m
            (logRat (params.q : ℚ) prec) (log2 (point targetProb) prec).lo cur hi = true
        · rw [ite_eq_left hcb] at hsw
          by_cases hbb : beta ≤ hi
          · exact hblk (hi - cur) cur hi rfl hcb hcurLe hbb
          · exact ih (bMax + 1 - (hi + 1)) (by omega) (hi + 1) rfl hsw (by omega)
        · rw [ite_eq_right hcb] at hsw; simp at hsw
    exact hsweep (bMax + 1 - 41) 41 rfl hcert (by omega)

/-! ### 6. Real LGSA `ℓ_∞`-SIS Model & Soundness of `certifyInfinityLGSAUnbounded` -/

private lemma ratFloor_le_real (r : ℚ) : (ratFloor r : ℝ) ≤ (r : ℝ) := by
  have hpos : (0 : ℤ) < (r.den : ℤ) := Int.natCast_pos.mpr r.pos
  have hmul := Int.mul_fdiv_add_fmod r.num (r.den : ℤ)
  have hmod : 0 ≤ Int.fmod r.num (r.den : ℤ) := Int.fmod_nonneg_of_pos r.num hpos
  have hq : (ratFloor r : ℚ) ≤ r := by
    unfold ratFloor
    conv_rhs => rw [← Rat.num_div_den r]
    rw [le_div_iff₀ (show (0 : ℚ) < (r.den : ℚ) by exact_mod_cast r.pos)]
    exact_mod_cast (by nlinarith : Int.fdiv r.num (r.den : ℤ) * (r.den : ℤ) ≤ r.num)
  exact_mod_cast hq

private lemma real_lt_ratFloor_add_one (r : ℚ) : (r : ℝ) < (ratFloor r : ℝ) + 1 := by
  have hpos : (0 : ℤ) < (r.den : ℤ) := Int.natCast_pos.mpr r.pos
  have hmul := Int.mul_fdiv_add_fmod r.num (r.den : ℤ)
  have hmod := Int.fmod_lt_of_pos r.num hpos
  have hq : r < (ratFloor r : ℚ) + 1 := by
    unfold ratFloor
    conv_lhs => rw [← Rat.num_div_den r]
    rw [div_lt_iff₀ (show (0 : ℚ) < (r.den : ℚ) by exact_mod_cast r.pos)]
    exact_mod_cast (by nlinarith : r.num < (Int.fdiv r.num (r.den : ℤ) + 1) * (r.den : ℤ))
  exact_mod_cast hq

private lemma floor_le_ratFloor {x : ℝ} {r : ℚ} (h : x ≤ (r : ℝ)) : ⌊x⌋ ≤ ratFloor r :=
  Int.floor_le_iff.mpr (by exact_mod_cast lt_of_le_of_lt h (real_lt_ratFloor_add_one r))

private lemma ratFloor_le_floor {r : ℚ} {x : ℝ} (h : (r : ℝ) ≤ x) : ratFloor r ≤ ⌊x⌋ :=
  Int.le_floor.mpr (le_trans (ratFloor_le_real r) h)

/-- Number of leading `q`-ary plateau vectors `k_q ∈ [0, n]` in the Dilithium L-shape of a
rank-`d` `q`-ary lattice `Λ_q^⊥(A)` of volume `q^n` (`n < d`) under BKZ-`β`:
the remaining `d_s = d - k_q` vectors follow the GSA slope `-2 logDeltaReal β` with
remaining log-volume `(n - k_q) · log q` so that total volume `q^n` is preserved. -/
def lgsaPlateauCountReal (n q beta d : ℕ) : ℕ :=
  let ds := min d (max (d - n)
    (Int.toNat ⌊Real.sqrt (((d - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta)⌋ + 1))
  d - ds

/-- Exact real LGSA `ℓ_∞` leading-vector log-norm lower bound `lgsaMinLogNormReal n q beta d`
of the `d - k_q` GSA ramp following the `k_q` leading `q`-ary plateau vectors (preserving total
log-volume `k_q · log q + (n - k_q) · log q = n · log q`). -/
def lgsaMinLogNormReal (n q beta d : ℕ) : ℝ :=
  let kq := lgsaPlateauCountReal n q beta d
  let ds := d - kq
  ((ds - 1 : ℕ) : ℝ) * logDeltaReal beta + (((n - kq : ℕ) : ℝ) / (ds : ℝ)) * Real.log (q : ℝ)

/-- Exact volume conservation of the `q`-ary L-shape decomposition:
`k_q` leading `q`-vectors plus `(n - k_q)` log-`q` volume on the remaining `d - k_q` GSA ramp
sum identically to `n · log q`. -/
theorem lgsa_qary_volume_conservation {n q beta d : ℕ} (hnd : n ≤ d) :
    (lgsaPlateauCountReal n q beta d : ℝ) * Real.log (q : ℝ) +
      ((n - lgsaPlateauCountReal n q beta d : ℕ) : ℝ) * Real.log (q : ℝ) =
      (n : ℝ) * Real.log (q : ℝ) := by
  have hkqLe : lgsaPlateauCountReal n q beta d ≤ n := by
    unfold lgsaPlateauCountReal
    dsimp only
    have h1 : d - n ≤ min d (max (d - n)
        (Int.toNat ⌊Real.sqrt (((d - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta)⌋ + 1)) :=
      le_min (Nat.sub_le d n) (le_max_left _ _)
    omega
  rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hkqLe]

/-- Whenever the Dilithium `q`-ary L-shape plateau is active (`k_q > 0`), the leading GSA ramp
vector satisfies `log q - logDeltaReal β ≤ lgsaMinLogNormReal n q beta d` unconditionally! -/
theorem lgsaMinLogNormReal_ge_logQ_sub_logD {n q beta d : ℕ}
    (hq : 2 ≤ q) (hnd : n < d) (hkq : 0 < lgsaPlateauCountReal n q beta d) :
    Real.log (q : ℝ) - logDeltaReal beta ≤ lgsaMinLogNormReal n q beta d := by
  have hlogDPos : 0 < logDeltaReal beta := logDeltaReal_pos beta
  have hlogQNn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  set S : ℝ := ((d - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta
  have hSNn : 0 ≤ S := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogQNn) hlogDPos.le
  set ds : ℕ := min d (max (d - n) (Int.toNat ⌊Real.sqrt S⌋ + 1))
  have hkqEq : lgsaPlateauCountReal n q beta d = d - ds := rfl
  have hdsLtD : ds < d := by omega
  have hdsEqMax : ds = max (d - n) (Int.toNat ⌊Real.sqrt S⌋ + 1) := by
    dsimp only [ds] at hdsLtD ⊢
    apply min_eq_right
    by_contra h
    push Not at h
    have : min d (max (d - n) (Int.toNat ⌊Real.sqrt S⌋ + 1)) = d := min_eq_left h.le
    omega
  have hdnLeDs : d - n ≤ ds := by rw [hdsEqMax]; exact le_max_left _ _
  have hflLeDs : Int.toNat ⌊Real.sqrt S⌋ + 1 ≤ ds := by rw [hdsEqMax]; exact le_max_right _ _
  have hdsPos : (0 : ℝ) < (ds : ℝ) := by exact_mod_cast (show 0 < ds by omega)
  have hsqrtLtDs : Real.sqrt S < (ds : ℝ) := by
    have hflNn : 0 ≤ ⌊Real.sqrt S⌋ := Int.floor_nonneg.mpr (Real.sqrt_nonneg S)
    have h1 : Real.sqrt S < (⌊Real.sqrt S⌋ : ℝ) + 1 := Int.lt_floor_add_one (Real.sqrt S)
    have h2 : (⌊Real.sqrt S⌋ : ℝ) = ((Int.toNat ⌊Real.sqrt S⌋ : ℕ) : ℝ) := by
      exact_mod_cast (Int.toNat_of_nonneg hflNn).symm
    have h3 : ((Int.toNat ⌊Real.sqrt S⌋ : ℕ) : ℝ) + 1 ≤ (ds : ℝ) := by exact_mod_cast hflLeDs
    linarith
  have hSLtSq : S < (ds : ℝ) ^ 2 := by
    have h1 : Real.sqrt S ^ 2 < (ds : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg S]
    rwa [Real.sq_sqrt hSNn] at h1
  have hdnLogLt : ((d - n : ℕ) : ℝ) * Real.log (q : ℝ) / (ds : ℝ) < (ds : ℝ) * logDeltaReal beta := by
    rw [div_lt_iff₀ hdsPos]
    have hmul : S * logDeltaReal beta < (ds : ℝ) ^ 2 * logDeltaReal beta :=
      mul_lt_mul_of_pos_right hSLtSq hlogDPos
    have hSeq : S * logDeltaReal beta = ((d - n : ℕ) : ℝ) * Real.log (q : ℝ) := by
      dsimp only [S]; field_simp [hlogDPos.ne']
    linarith
  unfold lgsaMinLogNormReal
  dsimp only
  have hdSubKq : d - lgsaPlateauCountReal n q beta d = ds := by omega
  have hnkqEq : n - lgsaPlateauCountReal n q beta d = ds - (d - n) := by omega
  rw [hdSubKq, hnkqEq]
  have hdsm1 : ((ds - 1 : ℕ) : ℝ) = (ds : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hnkqR : ((ds - (d - n) : ℕ) : ℝ) = (ds : ℝ) - ((d - n : ℕ) : ℝ) := by
    rw [Nat.cast_sub hdnLeDs]
  rw [hdsm1, hnkqR]
  have hsplit : (((ds : ℝ) - ((d - n : ℕ) : ℝ)) / (ds : ℝ)) * Real.log (q : ℝ) =
      Real.log (q : ℝ) - ((d - n : ℕ) : ℝ) * Real.log (q : ℝ) / (ds : ℝ) := by
    field_simp [hdsPos.ne']
  rw [hsplit]
  linarith

/-- Real LGSA Zone-2 per-coordinate Gaussian hit probability `erf(B · √(d_s / 2) / exp(ℓ_LGSA))`. -/
def sisInfLGSACoordProbReal (n q : ℕ) (lengthBound : ℝ) (beta d' : ℕ) : ℝ :=
  let ds := d' - lgsaPlateauCountReal n q beta d'
  erfReal (lengthBound * Real.sqrt ((ds : ℝ) / 2) / Real.exp (lgsaMinLogNormReal n q beta d'))

/-- Real `log₂` expected solutions for LGSA `ℓ_∞`-SIS combining `k_q` leading `q`-ary plateau
coordinates (`(2 B + 1) / q` per coordinate) and `d' - k_q` GSA coordinates (`erfReal`) with
sieve pool `N ≤ 2^{0.2075 β}`. -/
def log2InfLGSAExpSolReal (n q : ℕ) (lengthBound : ℝ) (beta d' : ℕ) : ℝ :=
  let kq := lgsaPlateauCountReal n q beta d'
  let ds := d' - kq
  min 0 ((kq : ℝ) * (Real.log (min 1 ((2 * lengthBound + 1) / (q : ℝ))) / Real.log 2) +
    (ds : ℝ) * (Real.log (sisInfLGSACoordProbReal n q lengthBound beta d') / Real.log 2) +
    (2075 / 10000 : ℝ) * (beta : ℝ))

/-- Total real `log₂` attack cost for `ℓ_∞`-SIS under the Dilithium L-shape (`LGSA`) profile. -/
def log2InfLGSACostReal (model : RedCostModel) (n q : ℕ) (lengthBound targetProb : ℝ)
    (beta d' : ℕ) : ℝ :=
  log2CostReal model beta d' +
    sisRepLowerLog2Real targetProb (log2InfLGSAExpSolReal n q lengthBound beta d')

private lemma lgsa_ds_bounds {n q bLo beta bHi dLo d' dHi prec : ℕ} {logQ : Interval}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlogDLoPos : (0 : ℚ) < (sisLogDeltaBlock bLo bHi prec).lo)
    (hlogQLoPos : (0 : ℚ) < logQ.lo)
    (hloB : bLo ≤ beta) (hhiB : beta ≤ bHi) (hloD : dLo ≤ d') (hhiD : d' ≤ dHi)
    (hnLtDLo : n < dLo) :
    let logDI := sisLogDeltaBlock bLo bHi prec
    let sHi : ℚ := (((dHi - n : ℕ) : ℚ) * logQ.hi) / logDI.lo
    let sLo : ℚ := (((dLo - n : ℕ) : ℚ) * logQ.lo) / logDI.hi
    let dsHi : ℕ := min dHi (max (dHi - n) ((ratFloor (sqrtRat sHi prec).hi).toNat + 1))
    let dsLo : ℕ := min dLo (max (dLo - n) ((ratFloor (sqrtRat sLo prec).lo).toNat + 1))
    let ds := d' - lgsaPlateauCountReal n q beta d'
    dsLo ≤ ds ∧ ds ≤ dsHi ∧ (if dLo > dsHi then dLo - dsHi else 0) ≤ lgsaPlateauCountReal n q beta d' := by
  intro logDI sHi sLo dsHi dsLo ds
  have hlogDC : logDI.Contains (logDeltaReal beta) := sisLogDeltaBlock_contains hloB hhiB hprec
  have hlogDPos : 0 < logDeltaReal beta := logDeltaReal_pos beta
  have hlogDHiPos : (0 : ℚ) < logDI.hi := lt_of_lt_of_le hlogDLoPos hlogDC.valid
  have hlogQPos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hdsEq : ds = min d' (max (d' - n)
      (Int.toNat ⌊Real.sqrt (((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta)⌋ + 1)) := by
    dsimp only [ds, lgsaPlateauCountReal]
    have hle : min d' (max (d' - n)
        (Int.toNat ⌊Real.sqrt (((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta)⌋ + 1)) ≤ d' :=
      min_le_left _ _
    omega
  set Sreal : ℝ := ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta
  have hsLoNn : 0 ≤ sLo := by
    dsimp only [sLo]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogQLoPos.le) hlogDHiPos.le
  have hsHiNn : 0 ≤ sHi := by
    dsimp only [sHi]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_trans hlogQLoPos.le hlogQ.valid)) hlogDLoPos.le
  have hsLoLe : (sLo : ℝ) ≤ Sreal := by
    dsimp only [sLo, Sreal]; push_cast
    have hnum : ((dLo - n : ℕ) : ℝ) * (logQ.lo : ℝ) ≤ ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) := by
      have hdSub : ((dLo - n : ℕ) : ℝ) ≤ ((d' - n : ℕ) : ℝ) := by exact_mod_cast (show dLo - n ≤ d' - n by omega)
      calc ((dLo - n : ℕ) : ℝ) * (logQ.lo : ℝ)
          ≤ ((d' - n : ℕ) : ℝ) * (logQ.lo : ℝ) := mul_le_mul_of_nonneg_right hdSub (by exact_mod_cast hlogQLoPos.le)
        _ ≤ ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) := mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg _)
    calc ((dLo - n : ℕ) : ℝ) * (logQ.lo : ℝ) / (logDI.hi : ℝ)
        ≤ ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) / (logDI.hi : ℝ) :=
          div_le_div_of_nonneg_right hnum (by exact_mod_cast hlogDHiPos.le)
      _ ≤ ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta :=
          div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlogQPos.le) hlogDPos hlogDC.2
  have hSLeHi : Sreal ≤ (sHi : ℝ) := by
    dsimp only [sHi, Sreal]; push_cast
    have hnum : ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) ≤ ((dHi - n : ℕ) : ℝ) * (logQ.hi : ℝ) := by
      have hdSub : ((d' - n : ℕ) : ℝ) ≤ ((dHi - n : ℕ) : ℝ) := by exact_mod_cast (show d' - n ≤ dHi - n by omega)
      calc ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ)
          ≤ ((d' - n : ℕ) : ℝ) * (logQ.hi : ℝ) := mul_le_mul_of_nonneg_left hlogQ.2 (Nat.cast_nonneg _)
        _ ≤ ((dHi - n : ℕ) : ℝ) * (logQ.hi : ℝ) := mul_le_mul_of_nonneg_right hdSub
            (by exact_mod_cast (le_trans hlogQLoPos.le hlogQ.valid))
    calc ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta
        ≤ ((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) / (logDI.lo : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlogQPos.le) (by exact_mod_cast hlogDLoPos) hlogDC.1
      _ ≤ ((dHi - n : ℕ) : ℝ) * (logQ.hi : ℝ) / (logDI.lo : ℝ) :=
          div_le_div_of_nonneg_right hnum (by exact_mod_cast hlogDLoPos.le)
  have hsqrtLoC := sqrtRat_contains sLo hsLoNn prec
  have hsqrtHiC := sqrtRat_contains sHi hsHiNn prec
  have hflLo : (ratFloor (sqrtRat sLo prec).lo).toNat ≤ Int.toNat ⌊Real.sqrt Sreal⌋ := by
    have h1 : ((sqrtRat sLo prec).lo : ℝ) ≤ Real.sqrt Sreal :=
      le_trans hsqrtLoC.1 (Real.sqrt_le_sqrt hsLoLe)
    have h2 := ratFloor_le_floor h1
    omega
  have hflHi : Int.toNat ⌊Real.sqrt Sreal⌋ ≤ (ratFloor (sqrtRat sHi prec).hi).toNat := by
    have h1 : Real.sqrt Sreal ≤ ((sqrtRat sHi prec).hi : ℝ) :=
      le_trans (Real.sqrt_le_sqrt hSLeHi) hsqrtHiC.2
    have h2 := floor_le_ratFloor h1
    omega
  have hdsLoLe : dsLo ≤ ds := by
    rw [hdsEq]; dsimp only [dsLo]
    exact min_le_min hloD (max_le_max (by omega) (by omega))
  have hdsLeHi : ds ≤ dsHi := by
    rw [hdsEq]; dsimp only [dsHi]
    exact min_le_min hhiD (max_le_max (by omega) (by omega))
  refine ⟨hdsLoLe, hdsLeHi, ?_⟩
  have hkqEq2 : lgsaPlateauCountReal n q beta d' = d' - ds := by
    dsimp only [ds, lgsaPlateauCountReal]
    have hle : min d' (max (d' - n)
        (Int.toNat ⌊Real.sqrt (((d' - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta)⌋ + 1)) ≤ d' :=
      min_le_left _ _
    omega
  rw [hkqEq2]
  split_ifs <;> omega

private theorem sisInfLGSABoxCostLower_sound {n q bLo bHi dLo dHi beta d' prec : ℕ}
    {logQ : Interval} {lenBound targetProb targetProbLog2Lo : ℚ}
    {model : RedCostModel}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hloB : bLo ≤ beta) (hhiB : beta ≤ bHi) (hloD : dLo ≤ d') (hhiD : d' ≤ dHi) :
    ((sisInfLGSABoxCostLower n q logQ lenBound targetProbLog2Lo model bLo bHi dLo dHi prec : ℚ) : ℝ) ≤
      log2InfLGSACostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrepNn : 0 ≤ sisRepLowerLog2Real (targetProb : ℝ)
      (log2InfLGSAExpSolReal n q (lenBound : ℝ) beta d') := le_max_left _ _
  have hbkzSound : ((if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi dLo prec else (0 : ℚ) : ℚ) : ℝ) ≤
      log2CostReal model beta d' := by
    split_ifs with h40
    · exact unboundedCostBlockLower_sound model h40 hloB hhiB hloD
    · push_cast; exact log2CostReal_nonneg_all model beta d'
  have hbase : ((if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi dLo prec else (0 : ℚ) : ℚ) : ℝ) ≤
      log2InfLGSACostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
    unfold log2InfLGSACostReal; linarith
  unfold sisInfLGSABoxCostLower
  dsimp only
  set logDI := sisLogDeltaBlock bLo bHi prec
  have hlogDC : logDI.Contains (logDeltaReal beta) := sisLogDeltaBlock_contains hloB hhiB hprec
  by_cases hbad : (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0) || decide (dLo ≤ n) || decide (dHi < dLo)) = true
  · rw [ite_eq_left hbad]; exact hbase
  rw [ite_eq_right hbad]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hbad
  rcases hbad with ⟨⟨⟨hlogDLoPos, hlogQLoPos⟩, hnLtDLo⟩, hdHiGe⟩
  have hdsB := lgsa_ds_bounds (prec := prec) hq hprec hlogQ hlogDLoPos hlogQLoPos hloB hhiB hloD hhiD hnLtDLo
  dsimp only at hdsB
  rcases hdsB with ⟨hdsLoLe, hdsLeHi, hkqLoLe⟩
  set sHi : ℚ := (((dHi - n : ℕ) : ℚ) * logQ.hi) / logDI.lo
  set sLo : ℚ := (((dLo - n : ℕ) : ℚ) * logQ.lo) / logDI.hi
  set dsHi : ℕ := min dHi (max (dHi - n) ((ratFloor (sqrtRat sHi prec).hi).toNat + 1))
  set dsLo : ℕ := min dLo (max (dLo - n) ((ratFloor (sqrtRat sLo prec).lo).toNat + 1))
  set kqLo : ℕ := if dLo > dsHi then dLo - dsHi else 0
  set ds : ℕ := d' - lgsaPlateauCountReal n q beta d'
  set kq : ℕ := lgsaPlateauCountReal n q beta d'
  have hdsLoPos : 1 ≤ dsLo := by
    dsimp only [dsLo]
    have : 1 ≤ dLo - n := by omega
    have : 1 ≤ dLo := by omega
    exact le_min ‹1 ≤ dLo› (le_trans ‹1 ≤ dLo - n› (le_max_left _ _))
  have hdsPos : (0 : ℝ) < (ds : ℝ) := by exact_mod_cast (show 0 < ds by omega)
  have hdsHiPos : (0 : ℝ) < (dsHi : ℝ) := by exact_mod_cast (show 0 < dsHi by omega)
  -- Lower bound on `lgsaMinLogNormReal n q beta d'`
  set prodLo : ℚ := (n : ℚ) * logQ.lo * logDI.lo
  set amgmLo : ℚ := 2 * (sqrtRat prodLo prec).lo - logDI.hi
  set boxLo : ℚ := ((dLo - 1 : ℕ) : ℚ) * logDI.lo + ((n : ℚ) / (dHi : ℚ)) * logQ.lo
  set gsaLo : ℚ := max amgmLo boxLo
  set qPlatLo : ℚ := logQ.lo - logDI.hi
  set logNormLo : ℚ := if kqLo > 0 then qPlatLo else if dHi ≤ dsLo then gsaLo else min qPlatLo gsaLo
  have hgsaLe : (gsaLo : ℝ) ≤ sisGSALogNorm0Real n q beta d' := by
    dsimp only [gsaLo]; rw [Rat.cast_max]; apply max_le
    · have hprodNn : 0 ≤ prodLo := by
        dsimp only [prodLo]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogQLoPos.le) hlogDLoPos.le
      have hsqC := sqrtRat_contains prodLo hprodNn prec
      have hlogDPos : 0 < logDeltaReal beta := logDeltaReal_pos beta
      have hlogQPos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
      have hprodLe : (prodLo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) * logDeltaReal beta := by
        dsimp only [prodLo]; push_cast
        have h1 : (n : ℝ) * (logQ.lo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
        have h2 : ((n : ℝ) * (logQ.lo : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by exact_mod_cast hlogDLoPos.le)
        have h3 : ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * logDeltaReal beta :=
          mul_le_mul_of_nonneg_left hlogDC.1 (mul_nonneg (Nat.cast_nonneg n) hlogQPos.le)
        linarith
      have hsqLe := le_trans hsqC.1 (Real.sqrt_le_sqrt hprodLe)
      have hamgm := sis_euclidean_min_norm_ge (n := n) (show 1 ≤ d' by omega) (show 1 ≤ q by omega) hlogDPos.le
      dsimp only [amgmLo, sisGSALogNorm0Real]; push_cast; linarith [hlogDC.2]
    · dsimp only [boxLo, sisGSALogNorm0Real]; push_cast
      have hd'Pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (show 0 < d' by omega)
      have h1 : ((dLo - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) ≤ ((d' - 1 : ℕ) : ℝ) * logDeltaReal beta := by
        have hdSub : ((dLo - 1 : ℕ) : ℝ) ≤ ((d' - 1 : ℕ) : ℝ) := by exact_mod_cast (show dLo - 1 ≤ d' - 1 by omega)
        calc ((dLo - 1 : ℕ) : ℝ) * (logDI.lo : ℝ)
            ≤ ((d' - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) := mul_le_mul_of_nonneg_right hdSub (by exact_mod_cast hlogDLoPos.le)
          _ ≤ ((d' - 1 : ℕ) : ℝ) * logDeltaReal beta := mul_le_mul_of_nonneg_left hlogDC.1 (Nat.cast_nonneg _)
      have h2 : ((n : ℝ) / (dHi : ℝ)) * (logQ.lo : ℝ) ≤ ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ) := by
        have hdDiv : (n : ℝ) / (dHi : ℝ) ≤ (n : ℝ) / (d' : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) hd'Pos (by exact_mod_cast hhiD)
        calc ((n : ℝ) / (dHi : ℝ)) * (logQ.lo : ℝ)
            ≤ ((n : ℝ) / (d' : ℝ)) * (logQ.lo : ℝ) := mul_le_mul_of_nonneg_right hdDiv (by exact_mod_cast hlogQLoPos.le)
          _ ≤ ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ) := mul_le_mul_of_nonneg_left hlogQ.1 (div_nonneg (Nat.cast_nonneg n) hd'Pos.le)
      linarith
  have hqPlatLe : 0 < kq → (qPlatLo : ℝ) ≤ lgsaMinLogNormReal n q beta d' := by
    intro hkqPos
    have hge := lgsaMinLogNormReal_ge_logQ_sub_logD hq (by omega) hkqPos
    dsimp only [qPlatLo]; push_cast; linarith [hlogQ.1, hlogDC.2]
  have hkq0Eq : kq = 0 → lgsaMinLogNormReal n q beta d' = sisGSALogNorm0Real n q beta d' := by
    intro h0; unfold lgsaMinLogNormReal sisGSALogNorm0Real; rw [show lgsaPlateauCountReal n q beta d' = 0 from h0]; simp
  have hlogNormLe : (logNormLo : ℝ) ≤ lgsaMinLogNormReal n q beta d' := by
    dsimp only [logNormLo]
    split_ifs with h1 h2
    · exact hqPlatLe (by omega)
    · have hkq0 : kq = 0 := by
        have hdsLeD' : ds ≤ d' := Nat.sub_le _ _
        have hdsEq : ds = d' := by omega
        dsimp only [kq, ds] at hdsEq ⊢
        have hkqLeD' : lgsaPlateauCountReal n q beta d' ≤ d' := Nat.sub_le _ _
        omega
      rw [hkq0Eq hkq0]; exact hgsaLe
    · rw [Rat.cast_min]
      by_cases hkq0 : kq = 0
      · rw [hkq0Eq hkq0]; exact le_trans (min_le_right _ _) hgsaLe
      · exact le_trans (min_le_left _ _) (hqPlatLe (by omega))
  -- Zone-1 upper bound
  set pQ : ℚ := min 1 ((2 * lenBound + 1) / (q : ℚ))
  have hpQR : (pQ : ℝ) = min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ)) := by
    dsimp only [pQ]; rw [Rat.cast_min]; push_cast; rfl
  have hpQPos : 0 < pQ := by
    dsimp only [pQ]
    refine lt_min zero_lt_one (div_pos (by linarith) (by exact_mod_cast (show 0 < q by omega)))
  have hpQLe1 : (pQ : ℝ) ≤ 1 := by exact_mod_cast min_le_left (1 : ℚ) _
  have hz1RealNonpos : (kq : ℝ) * (Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) ≤ 0 := by
    rw [← hpQR]
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg kq)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by exact_mod_cast hpQPos.le) hpQLe1) hln2Pos.le)
  set z1Hi : ℚ := if kqLo == 0 || pQ ≥ 1 || pQ ≤ 0 then 0 else (kqLo : ℚ) * min 0 (log2 (point pQ) prec).hi
  have hz1Le : (kq : ℝ) * (Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) ≤ (z1Hi : ℝ) := by
    dsimp only [z1Hi]
    split_ifs with h1
    · simpa using hz1RealNonpos
    · rw [← hpQR]
      have hlog2C := (point_contains pQ).log2 (by simpa [point] using hpQPos) prec
      set mQ : ℚ := min 0 (log2 (point pQ) prec).hi
      have hmQEq : (mQ : ℝ) = min 0 (((log2 (point pQ) prec).hi : ℚ) : ℝ) := by
        dsimp only [mQ]; rw [Rat.cast_min, Rat.cast_zero]
      have hleMin : Real.log (pQ : ℝ) / Real.log 2 ≤ (mQ : ℝ) := by
        rw [hmQEq]
        exact le_min (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by exact_mod_cast hpQPos.le) hpQLe1) hln2Pos.le) hlog2C.2
      have hkqR : (kqLo : ℝ) ≤ (kq : ℝ) := by exact_mod_cast hkqLoLe
      have hminNp : (mQ : ℝ) ≤ 0 := by rw [hmQEq]; exact min_le_left _ _
      rw [Rat.cast_mul, Rat.cast_natCast]
      calc (kq : ℝ) * (Real.log (pQ : ℝ) / Real.log 2)
          ≤ (kq : ℝ) * (mQ : ℝ) := mul_le_mul_of_nonneg_left hleMin (Nat.cast_nonneg kq)
        _ ≤ (kqLo : ℝ) * (mQ : ℝ) := by nlinarith
  -- Zone-2 upper bound
  set xReal : ℝ := (lenBound : ℝ) * Real.sqrt ((ds : ℝ) / 2) / Real.exp (lgsaMinLogNormReal n q beta d')
  have hxRealPos : 0 < xReal := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    exact div_pos (mul_pos hlenR (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have herfRealPos : 0 < sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d' :=
    erfReal_pos_of_pos hxRealPos
  have hz2RealNonpos : (ds : ℝ) * (Real.log (sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ds)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos herfRealPos.le erfReal_le_one) hln2Pos.le)
  set logBHi : ℚ := (logRat lenBound prec).hi
  set halfLogHalfDsHi : ℚ := (logRat ((dsHi : ℚ) / 2) prec).hi / 2
  set logXHi : ℚ := logBHi + halfLogHalfDsHi - logNormLo
  set z2Hi : ℚ :=
    if logXHi ≥ 18 / 10 then 0
    else
      let logXClamped : ℚ := max (-100) logXHi
      let xHiRaw : ℚ := (expRat logXClamped prec).hi
      if xHiRaw ≥ 6 || xHiRaw ≤ 0 then 0
      else
        let xHi : ℚ := min 6 (ceilDyadic (min prec 12) xHiRaw)
        let erfHi : ℚ := (erfRat xHi prec).hi
        if erfHi ≥ 1 || erfHi ≤ 0 then 0
        else
          let log2ErfHi : ℚ := (log2 (point erfHi) prec).hi
          if log2ErfHi ≥ 0 then 0
          else (dsLo : ℚ) * log2ErfHi
  have hz2Le : (ds : ℝ) * (Real.log (sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2) ≤ (z2Hi : ℝ) := by
    dsimp only [z2Hi]
    by_cases hbigX : logXHi ≥ 18 / 10
    · rw [ite_eq_left hbigX]; simpa using hz2RealNonpos
    rw [ite_eq_right hbigX]; push Not at hbigX
    set logXClamped : ℚ := max (-100) logXHi
    set xHiRaw : ℚ := (expRat logXClamped prec).hi
    by_cases hbadX : (decide (xHiRaw ≥ 6) || decide (xHiRaw ≤ 0)) = true
    · rw [ite_eq_left hbadX]; simpa using hz2RealNonpos
    rw [ite_eq_right hbadX]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadX
    rcases hbadX with ⟨hxRawLt6, hxRawPos⟩
    set xHi : ℚ := min 6 (ceilDyadic (min prec 12) xHiRaw)
    set erfHi : ℚ := (erfRat xHi prec).hi
    by_cases hbadErf : (decide (erfHi ≥ 1) || decide (erfHi ≤ 0)) = true
    · rw [ite_eq_left hbadErf]; simpa using hz2RealNonpos
    rw [ite_eq_right hbadErf]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadErf
    rcases hbadErf with ⟨_, herfPos⟩
    set log2ErfHi : ℚ := (log2 (point erfHi) prec).hi
    by_cases hbadLog : log2ErfHi ≥ 0
    · rw [ite_eq_left hbadLog]; simpa using hz2RealNonpos
    rw [ite_eq_right hbadLog]; push Not at hbadLog
    have hlogXBound : |((logXClamped : ℚ) : ℝ)| ≤ 1000000 := by
      have hlo : (-100 : ℚ) ≤ logXClamped := le_max_left _ _
      have hhi : logXClamped ≤ 18 / 10 := max_le (by norm_num) (le_of_lt hbigX)
      have hloR : (-100 : ℝ) ≤ (logXClamped : ℝ) := by exact_mod_cast hlo
      have hhiR : (logXClamped : ℝ) ≤ 18 / 10 := by
        have := Rat.cast_le (K := ℝ).mpr hhi; simpa using this
      rw [abs_le]; constructor <;> linarith
    have hexpC := expRat_contains logXClamped hlogXBound prec
    have hlogXRealLe : Real.log xReal ≤ (logXClamped : ℝ) := by
      have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
      have hdsHalfPos : (0 : ℝ) < (ds : ℝ) / 2 := by positivity
      have hxEq : Real.log xReal = Real.log (lenBound : ℝ) +
          Real.log ((ds : ℝ) / 2) / 2 - lgsaMinLogNormReal n q beta d' := by
        dsimp only [xReal]
        rw [Real.log_div (mul_pos hlenR (Real.sqrt_pos.mpr hdsHalfPos)).ne' (Real.exp_pos _).ne',
            Real.log_mul hlenR.ne' (Real.sqrt_pos.mpr hdsHalfPos).ne',
            Real.log_sqrt hdsHalfPos.le, Real.log_exp]
      have hlogBC := logRat_contains lenBound hlenPos prec
      have hdsHiHalfPosQ : (0 : ℚ) < (dsHi : ℚ) / 2 := by
        have : (0 : ℚ) < (dsHi : ℚ) := by exact_mod_cast (show 0 < dsHi by omega)
        linarith
      have hlogDC2 := logRat_contains ((dsHi : ℚ) / 2) hdsHiHalfPosQ prec
      have hlogDLe : Real.log ((ds : ℝ) / 2) ≤ ((logRat ((dsHi : ℚ) / 2) prec).hi : ℝ) := by
        have hle : (ds : ℝ) / 2 ≤ (dsHi : ℝ) / 2 := by
          have : (ds : ℝ) ≤ (dsHi : ℝ) := by exact_mod_cast hdsLeHi
          linarith
        exact le_trans (Real.log_le_log hdsHalfPos hle) (by simpa using hlogDC2.2)
      have hleXHi : Real.log xReal ≤ (logXHi : ℝ) := by
        rw [hxEq]; dsimp only [logXHi, logBHi, halfLogHalfDsHi]; push_cast
        linarith [hlogBC.2, hlogNormLe]
      exact le_trans hleXHi (by exact_mod_cast le_max_right (-100 : ℚ) logXHi)
    have hxRawLe : xReal ≤ (xHiRaw : ℝ) := by
      have h1 : xReal ≤ Real.exp (logXClamped : ℝ) := by
        rw [← Real.exp_log hxRealPos]; exact Real.exp_le_exp.mpr hlogXRealLe
      exact le_trans h1 hexpC.2
    have hxHiLe6 : xHi ≤ 6 := min_le_left _ _
    have hxHiPos : 0 ≤ xHi := le_min (by norm_num) (le_trans hxRawPos.le (le_ceilDyadic _ _))
    have hxRealLeXHi : xReal ≤ (xHi : ℝ) := by
      dsimp only [xHi]; rw [Rat.cast_min]
      exact le_min (le_trans hxRawLe (by exact_mod_cast hxRawLt6.le))
        (le_trans hxRawLe (by exact_mod_cast le_ceilDyadic (min prec 12) xHiRaw))
    have herfC := erfRat_contains hxHiPos (by exact_mod_cast le_trans hxHiLe6 (by norm_num : (6 : ℚ) ≤ 1000)) prec
    have herfLe : sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d' ≤ (erfHi : ℝ) :=
      le_trans (erfReal_mono hxRealLeXHi) herfC.2
    have hlog2C := (point_contains erfHi).log2 (by simpa [point] using herfPos) prec
    have hlog2Le : Real.log (sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2 ≤ (log2ErfHi : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (Real.log_le_log herfRealPos herfLe) hln2Pos.le) hlog2C.2
    have hlog2Neg : (log2ErfHi : ℝ) < 0 := by exact_mod_cast hbadLog
    have hdsLoR : (dsLo : ℝ) ≤ (ds : ℝ) := by exact_mod_cast hdsLoLe
    push_cast
    calc (ds : ℝ) * (Real.log (sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2)
        ≤ (ds : ℝ) * (log2ErfHi : ℝ) := mul_le_mul_of_nonneg_left hlog2Le (Nat.cast_nonneg ds)
      _ ≤ (dsLo : ℝ) * (log2ErfHi : ℝ) := by nlinarith
  -- Combine Zone-1 + Zone-2 + sieve pool + BKZ cost
  have hbLe : (2075 / 10000 : ℝ) * (beta : ℝ) ≤ (2075 / 10000 : ℝ) * (bHi : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hhiB) (by norm_num)
  have hexpSolLe : log2InfLGSAExpSolReal n q (lenBound : ℝ) beta d' ≤
      ((min 0 (z1Hi + z2Hi + (2075 / 10000 : ℚ) * (bHi : ℚ)) : ℚ) : ℝ) := by
    unfold log2InfLGSAExpSolReal
    rw [Rat.cast_min, Rat.cast_zero]
    apply min_le_min le_rfl
    push_cast; linarith
  have hrepLe : ((max 0 (targetProbLog2Lo - min 0 (z1Hi + z2Hi + (2075 / 10000 : ℚ) * (bHi : ℚ))) : ℚ) : ℝ) ≤
      sisRepLowerLog2Real (targetProb : ℝ) (log2InfLGSAExpSolReal n q (lenBound : ℝ) beta d') := by
    unfold sisRepLowerLog2Real
    rw [Rat.cast_max, Rat.cast_zero]
    apply max_le_max le_rfl
    rw [Rat.cast_sub]; linarith
  unfold log2InfLGSACostReal
  rw [Rat.cast_add]
  linarith

private theorem checkInfLGSA2DBox_sound {n q bLo bHi dLo dHi prec : ℕ}
    {logQ : Interval} {lenBound targetProb targetProbLog2Lo targetBits : ℚ}
    {model : RedCostModel}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hcert : checkInfLGSA2DBox n q logQ lenBound targetProbLog2Lo model targetBits bLo bHi dLo dHi prec = true) :
    ∀ beta d' : ℕ, bLo ≤ beta → beta ≤ bHi → dLo ≤ d' → d' ≤ dHi → beta ≤ d' →
      (targetBits : ℝ) ≤ log2InfLGSACostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
  unfold checkInfLGSA2DBox at hcert
  have hgo : ∀ (k : ℕ) (loB hiB loD hiD : ℕ), (hiB - loB) + (hiD - loD) = k →
      checkInfLGSA2DBox.go n q logQ lenBound targetProbLog2Lo model targetBits prec loB hiB loD hiD = true →
      ∀ beta d' : ℕ, loB ≤ beta → beta ≤ hiB → loD ≤ d' → d' ≤ hiD → beta ≤ d' →
        (targetBits : ℝ) ≤ log2InfLGSACostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro loB hiB loD hiD hk hok beta d' hloB hhiB hloD hhiD hbd
      rw [checkInfLGSA2DBox.go] at hok
      have hnotEmpty : ¬ (loB > hiB ∨ loD > hiD ∨ hiD < loB) := by omega
      rw [ite_eq_right hnotEmpty] at hok
      dsimp only at hok
      set effLoD := max loD loB
      have heffLo : effLoD ≤ d' := max_le hloD (le_trans hloB hbd)
      have heffNotGt : ¬ (effLoD > hiD) := by omega
      rw [ite_eq_right heffNotGt] at hok
      set lb := sisInfLGSABoxCostLower n q logQ lenBound targetProbLog2Lo model loB hiB effLoD hiD prec
      by_cases hlb : targetBits ≤ lb
      · have hlbR : (targetBits : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hlb
        exact le_trans hlbR (sisInfLGSABoxCostLower_sound hq hprec hlenPos hlogQ htpLo hloB hhiB heffLo hhiD)
      · rw [ite_eq_right hlb] at hok
        by_cases hsplitB : hiB - loB ≥ hiD - effLoD
        · rw [ite_eq_left hsplitB] at hok
          by_cases heq : loB = hiB
          · rw [ite_eq_left heq] at hok; simp at hok
          · rw [ite_eq_right heq] at hok
            simp only [Bool.and_eq_true] at hok
            set midB := (loB + hiB) / 2
            by_cases hbm : beta ≤ midB
            · exact ih ((midB - loB) + (hiD - effLoD)) (by omega) loB midB effLoD hiD rfl
                hok.1 beta d' hloB hbm heffLo hhiD hbd
            · exact ih ((hiB - (midB + 1)) + (hiD - effLoD)) (by omega) (midB + 1) hiB effLoD hiD rfl
                hok.2 beta d' (by omega) hhiB heffLo hhiD hbd
        · rw [ite_eq_right hsplitB] at hok
          simp only [Bool.and_eq_true] at hok
          set midD := (effLoD + hiD) / 2
          by_cases hdm : d' ≤ midD
          · exact ih ((hiB - loB) + (midD - effLoD)) (by omega) loB hiB effLoD midD rfl
              hok.1 beta d' hloB hhiB heffLo hdm hbd
          · exact ih ((hiB - loB) + (hiD - (midD + 1))) (by omega) loB hiB (midD + 1) hiD rfl
              hok.2 beta d' hloB hhiB (by omega) hhiD hbd
  exact hgo ((bHi - bLo) + (dHi - dLo)) bLo bHi dLo dHi rfl hcert

/-- **Kernel-Certified Unbounded LGSA `ℓ_∞`-SIS Soundness (ALL 31 `RedCostModel`s)**:
Whenever `certifyInfinityLGSAUnbounded params model targetBits targetProb blockStep prec = true`,
for EVERY `β ≥ 2` and EVERY `ζ < params.effectiveM - params.n` (with `d' = m - ζ ≥ max(n+1, β)`),
`(targetBits : ℝ) ≤ log2InfLGSACostReal model params.n params.q params.lengthBound targetProb β d'`! -/
theorem certifyInfinityLGSAUnbounded_sound {params : SISParams} {model : RedCostModel}
    {targetBits targetProb : ℚ} {blockStep prec : ℕ}
    (hcert : certifyInfinityLGSAUnbounded params model targetBits targetProb blockStep prec = true) :
    ∀ beta zeta : ℕ, 2 ≤ beta → zeta < params.effectiveM - params.n →
      max (params.n + 1) beta ≤ params.effectiveM - zeta →
      (targetBits : ℝ) ≤
        log2InfLGSACostReal model params.n params.q (params.lengthBound : ℝ) (targetProb : ℝ)
          beta (params.effectiveM - zeta) := by
  intro beta zeta hb2 hzeta hdBase
  set m := params.effectiveM
  set d' := m - zeta
  unfold certifyInfinityLGSAUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 ||
      m ≤ params.n || targetProb ≤ 0 || targetProb ≥ 1 || prec < 10
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  rcases hbad with ⟨⟨⟨⟨⟨⟨_, hq2⟩, hlenPos⟩, hmGt⟩, htpPos⟩, _⟩, hprec10⟩
  set bCut := model.unboundedBetaCutoff targetBits
  by_cases htail : bCut ≤ beta
  · have hbkz := log2CostReal_ge_of_ge_unboundedBetaCutoff model htail d'
    have hrepNn : 0 ≤ sisRepLowerLog2Real (targetProb : ℝ)
        (log2InfLGSAExpSolReal params.n params.q (params.lengthBound : ℝ) beta d') := le_max_left _ _
    unfold log2InfLGSACostReal; linarith
  have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
  have htpC := (point_contains targetProb).log2 (by simpa [point] using htpPos) prec
  set bMax := min m (bCut - 1)
  have hbetaLeMax : beta ≤ bMax := by
    have : beta ≤ d' := le_trans (le_max_right _ _) hdBase
    have : d' ≤ m := Nat.sub_le m zeta
    omega
  have hdLo' : params.n + 1 ≤ d' := le_trans (le_max_left _ _) hdBase
  have hdHi' : d' ≤ m := Nat.sub_le m zeta
  have hbd' : beta ≤ d' := le_trans (le_max_right _ _) hdBase
  set lowOk := if bMax < 2 then true else
    checkInfLGSA2DBox params.n params.q (logRat (params.q : ℚ) prec) params.lengthBound
      (log2 (point targetProb) prec).lo model targetBits 2 (min 40 bMax) (params.n + 1) m prec
  by_cases hlow : lowOk = false
  · rw [show (!lowOk) = true by simp [hlow]] at hcert; simp at hcert
  have hlowT : lowOk = true := by cases h : lowOk <;> simp_all
  rw [show (!lowOk) = false by simp [hlowT]] at hcert
  by_cases hb40 : beta ≤ 40
  · have hnotLt2 : ¬ (bMax < 2) := by omega
    dsimp only [lowOk] at hlowT
    rw [ite_eq_right hnotLt2] at hlowT
    exact checkInfLGSA2DBox_sound hq2 hprec10 hlenPos (by simpa using hlogQ) htpC.1 hlowT
      beta d' hb2 (by omega) hdLo' hdHi' hbd'
  · have hnotLe40 : ¬ (bMax ≤ 40) := by omega
    rw [ite_eq_right hnotLe40] at hcert
    have hsweep : ∀ (rem cur : ℕ), bMax + 1 - cur = rem → 41 ≤ cur →
        certifyInfinityLGSAUnbounded.sweep params model targetBits blockStep prec m
          (logRat (params.q : ℚ) prec) (log2 (point targetProb) prec).lo (params.n + 1) bMax cur = true →
        cur ≤ beta →
        (targetBits : ℝ) ≤
          log2InfLGSACostReal model params.n params.q (params.lengthBound : ℝ) (targetProb : ℝ) beta d' := by
      intro rem
      induction rem using Nat.strongRecOn with
      | ind rem ih =>
        intro cur hrem hcur41 hsw hcurLe
        have hnotGt : ¬ (cur > bMax) := by omega
        rw [certifyInfinityLGSAUnbounded.sweep] at hsw
        rw [ite_eq_right hnotGt] at hsw
        dsimp only at hsw
        set hi := min bMax (cur + (blockStep - 1))
        by_cases hbox : checkInfLGSA2DBox params.n params.q (logRat (params.q : ℚ) prec) params.lengthBound
            (log2 (point targetProb) prec).lo model targetBits cur hi (max (params.n + 1) cur) m prec = true
        · rw [ite_eq_left hbox] at hsw
          by_cases hbb : beta ≤ hi
          · exact checkInfLGSA2DBox_sound hq2 hprec10 hlenPos (by simpa using hlogQ) htpC.1 hbox
              beta d' hcurLe hbb (max_le hdLo' (le_trans hcurLe hbd')) hdHi' hbd'
          · exact ih (bMax + 1 - (hi + 1)) (by omega) (hi + 1) rfl (by omega) hsw (by omega)
        · rw [ite_eq_right hbox] at hsw; simp at hsw
    exact hsweep (bMax + 1 - 41) 41 rfl le_rfl hcert (by omega)

/-! ### 7. GH-Free & GSA-Free Provable `ℓ_∞`-SIS Model & Soundness of `certifyInfinityProvableUnbounded` -/

/-- Real provable (Blichfeldt–Stirling, GH-free) shortest-vector log-norm `log ‖b_0‖` on a
rank-`d'` `q`-ary SIS lattice of volume `q^n`. -/
def sisLiNguyenLogNorm0Real (n q beta d' : ℕ) : ℝ :=
  ((d' - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta + ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ)

/-- Arbitrary-profile `ℓ_∞`-SIS `log₂` cost for a basis with leading log-norm `logNorm0`. -/
def log2InfProfileCostReal (model : RedCostModel) (lengthBound targetProb : ℝ)
    (beta d' : ℕ) (logNorm0 : ℝ) : ℝ :=
  let coordProb := erfReal (lengthBound * Real.sqrt ((d' : ℝ) / 2) / Real.exp logNorm0)
  let expSol := min 0 ((d' : ℝ) * (Real.log coordProb / Real.log 2) + (2075 / 10000 : ℝ) * (beta : ℝ))
  log2CostReal model beta d' + sisRepLowerLog2Real targetProb expSol

/-- Real provable (Blichfeldt–Stirling, GH-free) `ℓ_∞`-SIS `log₂` attack cost. -/
def log2InfProvableCostReal (model : RedCostModel) (n q : ℕ) (lengthBound targetProb : ℝ)
    (beta d' : ℕ) : ℝ :=
  log2InfProfileCostReal model lengthBound targetProb beta d' (sisLiNguyenLogNorm0Real n q beta d')

private theorem sisInfProvableBoxCostLower_sound {n q bLo bHi dLo dHi beta d' prec : ℕ}
    {logQ : Interval} {lenBound targetProb targetProbLog2Lo : ℚ}
    {model : RedCostModel}
    (hq : 2 ≤ q) (_hprec : 10 ≤ prec) (hlenPos : 0 < lenBound) (hbLo2 : 2 ≤ bLo)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hloB : bLo ≤ beta) (hhiB : beta ≤ bHi) (hloD : dLo ≤ d') (hhiD : d' ≤ dHi)
    (hdLoPos : 1 ≤ dLo) :
    ((sisInfProvableBoxCostLower n logQ lenBound targetProbLog2Lo model bLo bHi dLo dHi prec : ℚ) : ℝ) ≤
      log2InfProvableCostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbkzSound : ((if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi dLo prec else (0 : ℚ) : ℚ) : ℝ) ≤
      log2CostReal model beta d' := by
    split_ifs with h40
    · exact unboundedCostBlockLower_sound model h40 hloB hhiB hloD
    · push_cast; exact log2CostReal_nonneg_all model beta d'
  have hbase : ((if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi dLo prec else (0 : ℚ) : ℚ) : ℝ) ≤
      log2InfProvableCostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
    unfold log2InfProvableCostReal log2InfProfileCostReal sisRepLowerLog2Real
    exact le_add_of_le_of_nonneg hbkzSound (le_max_left _ _)
  unfold sisInfProvableBoxCostLower
  dsimp only
  set logDI := logDeltaLiNguyenBlockInterval bLo bHi prec
  have hlogDC : logDI.Contains (logDeltaLiNguyenReal beta) :=
    logDeltaLiNguyenBlockInterval_contains hbLo2 hloB hhiB
  by_cases hbad : (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0) || (dLo == 0) || decide (dHi < dLo)) = true
  · rw [ite_eq_left hbad]; exact hbase
  rw [ite_eq_right hbad]
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, not_or, not_le, not_lt] at hbad
  rcases hbad with ⟨⟨⟨hlogDLoPos, hlogQLoPos⟩, _⟩, hdHiGe⟩
  have hd'1 : 1 ≤ d' := by omega
  have hq1 : 1 ≤ q := by omega
  have hd'Pos : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast (show 0 < d' by omega)
  set prodLo : ℚ := (n : ℚ) * logQ.lo * logDI.lo
  set amgmLo : ℚ := 2 * (sqrtRat prodLo prec).lo - logDI.hi
  set boxLo : ℚ := ((dLo - 1 : ℕ) : ℚ) * logDI.lo + ((n : ℚ) / (dHi : ℚ)) * logQ.lo
  set logNorm0Lo : ℚ := max amgmLo boxLo
  set logBHi : ℚ := (logRat lenBound prec).hi
  set halfLogHalfDHi : ℚ := (logRat ((dHi : ℚ) / 2) prec).hi / 2
  set logXHi : ℚ := logBHi + halfLogHalfDHi - logNorm0Lo
  by_cases hbigX : logXHi ≥ 18 / 10
  · rw [ite_eq_left hbigX]; exact hbase
  rw [ite_eq_right hbigX]; push Not at hbigX
  set logXClamped : ℚ := max (-100) logXHi
  set xHiRaw : ℚ := (expRat logXClamped prec).hi
  by_cases hbadX : (decide (xHiRaw ≥ 6) || decide (xHiRaw ≤ 0)) = true
  · rw [ite_eq_left hbadX]; exact hbase
  rw [ite_eq_right hbadX]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadX
  rcases hbadX with ⟨hxRawLt6, hxRawPos⟩
  set xHi : ℚ := min 6 (ceilDyadic (min prec 12) xHiRaw)
  set erfHi : ℚ := (erfRat xHi prec).hi
  by_cases hbadErf : (decide (erfHi ≥ 1) || decide (erfHi ≤ 0)) = true
  · rw [ite_eq_left hbadErf]; exact hbase
  rw [ite_eq_right hbadErf]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadErf
  rcases hbadErf with ⟨_, herfPos⟩
  set log2ErfHi : ℚ := (log2 (point erfHi) prec).hi
  by_cases hbadLog : log2ErfHi ≥ 0
  · rw [ite_eq_left hbadLog]; exact hbase
  rw [ite_eq_right hbadLog]; push Not at hbadLog
  have hlogDPos : 0 < logDeltaLiNguyenReal beta := logDeltaLiNguyenReal_pos (by omega)
  have hnorm0Le : (logNorm0Lo : ℝ) ≤ sisLiNguyenLogNorm0Real n q beta d' := by
    dsimp only [logNorm0Lo]; rw [Rat.cast_max]; apply max_le
    · have hprodNn : 0 ≤ prodLo := by
        dsimp only [prodLo]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogQLoPos.le) hlogDLoPos.le
      have hsqC := sqrtRat_contains prodLo hprodNn prec
      have hlogQPos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
      have hprodLe : (prodLo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) * logDeltaLiNguyenReal beta := by
        dsimp only [prodLo]; push_cast
        have h1 : (n : ℝ) * (logQ.lo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
        have h2 : ((n : ℝ) * (logQ.lo : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by exact_mod_cast hlogDLoPos.le)
        have h3 : ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * logDeltaLiNguyenReal beta :=
          mul_le_mul_of_nonneg_left hlogDC.1 (mul_nonneg (Nat.cast_nonneg n) hlogQPos.le)
        linarith
      have hsqLe := le_trans hsqC.1 (Real.sqrt_le_sqrt hprodLe)
      have hamgm := sis_euclidean_min_norm_ge (n := n) hd'1 hq1 hlogDPos.le
      dsimp only [amgmLo, sisLiNguyenLogNorm0Real]; push_cast; linarith [hlogDC.2]
    · dsimp only [boxLo, sisLiNguyenLogNorm0Real]; push_cast
      have h1 : ((dLo - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) ≤ ((d' - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta := by
        have hdSub : ((dLo - 1 : ℕ) : ℝ) ≤ ((d' - 1 : ℕ) : ℝ) := by exact_mod_cast (show dLo - 1 ≤ d' - 1 by omega)
        calc ((dLo - 1 : ℕ) : ℝ) * (logDI.lo : ℝ)
            ≤ ((d' - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) := mul_le_mul_of_nonneg_right hdSub (by exact_mod_cast hlogDLoPos.le)
          _ ≤ ((d' - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta := mul_le_mul_of_nonneg_left hlogDC.1 (Nat.cast_nonneg _)
      have h2 : ((n : ℝ) / (dHi : ℝ)) * (logQ.lo : ℝ) ≤ ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ) := by
        have hdDiv : (n : ℝ) / (dHi : ℝ) ≤ (n : ℝ) / (d' : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg n) hd'Pos (by exact_mod_cast hhiD)
        calc ((n : ℝ) / (dHi : ℝ)) * (logQ.lo : ℝ)
            ≤ ((n : ℝ) / (d' : ℝ)) * (logQ.lo : ℝ) := mul_le_mul_of_nonneg_right hdDiv (by exact_mod_cast hlogQLoPos.le)
          _ ≤ ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ) := mul_le_mul_of_nonneg_left hlogQ.1 (div_nonneg (Nat.cast_nonneg n) hd'Pos.le)
      linarith
  set xReal : ℝ := (lenBound : ℝ) * Real.sqrt ((d' : ℝ) / 2) / Real.exp (sisLiNguyenLogNorm0Real n q beta d')
  have hxRealPos : 0 < xReal := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    exact div_pos (mul_pos hlenR (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have hlogXBound : |((logXClamped : ℚ) : ℝ)| ≤ 1000000 := by
    have hlo : (-100 : ℚ) ≤ logXClamped := le_max_left _ _
    have hhi : logXClamped ≤ 18 / 10 := max_le (by norm_num) (le_of_lt hbigX)
    have hloR : (-100 : ℝ) ≤ (logXClamped : ℝ) := by exact_mod_cast hlo
    have hhiR : (logXClamped : ℝ) ≤ 18 / 10 := by
      have := Rat.cast_le (K := ℝ).mpr hhi; simpa using this
    rw [abs_le]; constructor <;> linarith
  have hexpC := expRat_contains logXClamped hlogXBound prec
  have hlogXRealLe : Real.log xReal ≤ (logXClamped : ℝ) := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    have hdHalfPos : (0 : ℝ) < (d' : ℝ) / 2 := by positivity
    have hxEq : Real.log xReal = Real.log (lenBound : ℝ) +
        Real.log ((d' : ℝ) / 2) / 2 - sisLiNguyenLogNorm0Real n q beta d' := by
      dsimp only [xReal]
      rw [Real.log_div (mul_pos hlenR (Real.sqrt_pos.mpr hdHalfPos)).ne' (Real.exp_pos _).ne',
          Real.log_mul hlenR.ne' (Real.sqrt_pos.mpr hdHalfPos).ne',
          Real.log_sqrt hdHalfPos.le, Real.log_exp]
    have hlogBC := logRat_contains lenBound hlenPos prec
    have hdHiHalfPosQ : (0 : ℚ) < (dHi : ℚ) / 2 := by
      have : (0 : ℚ) < (dHi : ℚ) := by exact_mod_cast (show 0 < dHi by omega)
      linarith
    have hlogDC2 := logRat_contains ((dHi : ℚ) / 2) hdHiHalfPosQ prec
    have hlogDLe : Real.log ((d' : ℝ) / 2) ≤ ((logRat ((dHi : ℚ) / 2) prec).hi : ℝ) := by
      have hle : (d' : ℝ) / 2 ≤ (dHi : ℝ) / 2 := by
        have : (d' : ℝ) ≤ (dHi : ℝ) := by exact_mod_cast hhiD
        linarith
      exact le_trans (Real.log_le_log hdHalfPos hle) (by simpa using hlogDC2.2)
    have hleXHi : Real.log xReal ≤ (logXHi : ℝ) := by
      rw [hxEq]; dsimp only [logXHi, logBHi, halfLogHalfDHi]; push_cast
      linarith [hlogBC.2, hnorm0Le]
    exact le_trans hleXHi (by exact_mod_cast le_max_right (-100 : ℚ) logXHi)
  have hxRawLe : xReal ≤ (xHiRaw : ℝ) := by
    have h1 : xReal ≤ Real.exp (logXClamped : ℝ) := by
      rw [← Real.exp_log hxRealPos]; exact Real.exp_le_exp.mpr hlogXRealLe
    exact le_trans h1 hexpC.2
  have hxHiLe6 : xHi ≤ 6 := min_le_left _ _
  have hxHiPos : 0 ≤ xHi := le_min (by norm_num) (le_trans hxRawPos.le (le_ceilDyadic _ _))
  have hxRealLeXHi : xReal ≤ (xHi : ℝ) := by
    dsimp only [xHi]; rw [Rat.cast_min]
    exact le_min (le_trans hxRawLe (by exact_mod_cast hxRawLt6.le))
      (le_trans hxRawLe (by exact_mod_cast le_ceilDyadic (min prec 12) xHiRaw))
  have herfC := erfRat_contains hxHiPos (by exact_mod_cast le_trans hxHiLe6 (by norm_num : (6 : ℚ) ≤ 1000)) prec
  have herfLe : erfReal xReal ≤ (erfHi : ℝ) := le_trans (erfReal_mono hxRealLeXHi) herfC.2
  have herfRealPos : 0 < erfReal xReal := erfReal_pos_of_pos hxRealPos
  have hlog2C := (point_contains erfHi).log2 (by simpa [point] using herfPos) prec
  have hlog2Le : Real.log (erfReal xReal) / Real.log 2 ≤ (log2ErfHi : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (Real.log_le_log herfRealPos herfLe) hln2Pos.le) hlog2C.2
  have hlog2Neg : (log2ErfHi : ℝ) < 0 := by exact_mod_cast hbadLog
  have hprodLe : (d' : ℝ) * (Real.log (erfReal xReal) / Real.log 2) ≤ (dLo : ℝ) * (log2ErfHi : ℝ) := by
    have hdLoR : (dLo : ℝ) ≤ (d' : ℝ) := by exact_mod_cast hloD
    calc (d' : ℝ) * (Real.log (erfReal xReal) / Real.log 2)
        ≤ (d' : ℝ) * (log2ErfHi : ℝ) := mul_le_mul_of_nonneg_left hlog2Le (Nat.cast_nonneg d')
      _ ≤ (dLo : ℝ) * (log2ErfHi : ℝ) := by nlinarith
  have hbLe : (2075 / 10000 : ℝ) * (beta : ℝ) ≤ (2075 / 10000 : ℝ) * (bHi : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hhiB) (by norm_num)
  unfold log2InfProvableCostReal log2InfProfileCostReal sisRepLowerLog2Real
  dsimp only
  have hexpSolLe : min 0 ((d' : ℝ) * (Real.log (erfReal xReal) / Real.log 2) + (2075 / 10000 : ℝ) * (beta : ℝ)) ≤
      ((min 0 ((dLo : ℚ) * log2ErfHi + (2075 / 10000 : ℚ) * (bHi : ℚ)) : ℚ) : ℝ) := by
    rw [Rat.cast_min, Rat.cast_zero]
    exact min_le_min le_rfl (by push_cast; linarith)
  have hrepLe : ((max 0 (targetProbLog2Lo - min 0 ((dLo : ℚ) * log2ErfHi + (2075 / 10000 : ℚ) * (bHi : ℚ))) : ℚ) : ℝ) ≤
      max 0 (Real.log (targetProb : ℝ) / Real.log 2 -
        min 0 ((d' : ℝ) * (Real.log (erfReal xReal) / Real.log 2) + (2075 / 10000 : ℝ) * (beta : ℝ))) := by
    rw [Rat.cast_max, Rat.cast_zero]
    apply max_le_max le_rfl
    rw [Rat.cast_sub]; linarith
  rw [Rat.cast_add]
  linarith

private theorem checkInfProvable2DBox_sound {n q bLo bHi dLo dHi prec : ℕ}
    {logQ : Interval} {lenBound targetProb targetProbLog2Lo targetBits : ℚ}
    {model : RedCostModel}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound) (hbLo2 : 2 ≤ bLo) (hdLo1 : 1 ≤ dLo)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hcert : checkInfProvable2DBox n logQ lenBound targetProbLog2Lo model targetBits bLo bHi dLo dHi prec = true) :
    ∀ beta d' : ℕ, bLo ≤ beta → beta ≤ bHi → dLo ≤ d' → d' ≤ dHi → beta ≤ d' →
      (targetBits : ℝ) ≤ log2InfProvableCostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
  unfold checkInfProvable2DBox at hcert
  have hgo : ∀ (k : ℕ) (loB hiB loD hiD : ℕ), (hiB - loB) + (hiD - loD) = k → 2 ≤ loB → 1 ≤ loD →
      checkInfProvable2DBox.go n logQ lenBound targetProbLog2Lo model targetBits prec loB hiB loD hiD = true →
      ∀ beta d' : ℕ, loB ≤ beta → beta ≤ hiB → loD ≤ d' → d' ≤ hiD → beta ≤ d' →
        (targetBits : ℝ) ≤ log2InfProvableCostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro loB hiB loD hiD hk hloB2 hloD1 hok beta d' hloB hhiB hloD hhiD hbd
      rw [checkInfProvable2DBox.go] at hok
      have hnotEmpty : ¬ (loB > hiB ∨ loD > hiD ∨ hiD < loB) := by omega
      rw [ite_eq_right hnotEmpty] at hok
      dsimp only at hok
      set effLoD := max loD loB
      have heffLo : effLoD ≤ d' := max_le hloD (le_trans hloB hbd)
      have heffNotGt : ¬ (effLoD > hiD) := by omega
      rw [ite_eq_right heffNotGt] at hok
      set lb := sisInfProvableBoxCostLower n logQ lenBound targetProbLog2Lo model loB hiB effLoD hiD prec
      by_cases hlb : targetBits ≤ lb
      · have hlbR : (targetBits : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hlb
        exact le_trans hlbR (sisInfProvableBoxCostLower_sound hq hprec hlenPos hloB2 hlogQ htpLo
          hloB hhiB heffLo hhiD (by omega))
      · rw [ite_eq_right hlb] at hok
        by_cases hsplitB : hiB - loB ≥ hiD - effLoD
        · rw [ite_eq_left hsplitB] at hok
          by_cases heq : loB = hiB
          · rw [ite_eq_left heq] at hok; simp at hok
          · rw [ite_eq_right heq] at hok
            simp only [Bool.and_eq_true] at hok
            set midB := (loB + hiB) / 2
            by_cases hbm : beta ≤ midB
            · exact ih ((midB - loB) + (hiD - effLoD)) (by omega) loB midB effLoD hiD rfl
                hloB2 (by omega) hok.1 beta d' hloB hbm heffLo hhiD hbd
            · exact ih ((hiB - (midB + 1)) + (hiD - effLoD)) (by omega) (midB + 1) hiB effLoD hiD rfl
                (by omega) (by omega) hok.2 beta d' (by omega) hhiB heffLo hhiD hbd
        · rw [ite_eq_right hsplitB] at hok
          simp only [Bool.and_eq_true] at hok
          set midD := (effLoD + hiD) / 2
          by_cases hdm : d' ≤ midD
          · exact ih ((hiB - loB) + (midD - effLoD)) (by omega) loB hiB effLoD midD rfl
              hloB2 (by omega) hok.1 beta d' hloB hhiB heffLo hdm hbd
          · exact ih ((hiB - loB) + (hiD - (midD + 1))) (by omega) loB hiB (midD + 1) hiD rfl
              hloB2 (by omega) hok.2 beta d' hloB hhiB (by omega) hhiD hbd
  exact hgo ((bHi - bLo) + (dHi - dLo)) bLo bHi dLo dHi rfl hbLo2 hdLo1 hcert

/-- **Kernel-Certified GH-Free & GSA-Free Provable Unbounded `ℓ_∞`-SIS Soundness (ALL 31 Models)**:
Whenever `certifyInfinityProvableUnbounded params model targetBits targetProb blockStep prec = true`,
for EVERY `β ≥ 2` and EVERY `ζ < m - n` (`d' = m - ζ ≥ max (n + 1) β`), proves BOTH:
1. Direct Blichfeldt–Stirling lower bound `(targetBits : ℝ) ≤ log2InfProvableCostReal ...`, AND
2. **Genuine GSA-Free `IsBKZMordellProfile` Corollary**: for ANY bound `C : ℝ`, if EVERY
   arbitrary GSA-free BKZ-`β`/Mordell basis `ℓ` of volume `q^n` satisfies
   `log2InfProfileCostReal model lengthBound targetProb β d' (ℓ 0) ≤ C`, then `(targetBits : ℝ) ≤ C`! -/
theorem certifyInfinityProvableUnbounded_sound {params : SISParams} {model : RedCostModel}
    {targetBits targetProb : ℚ} {blockStep prec : ℕ}
    (hcert : certifyInfinityProvableUnbounded params model targetBits targetProb blockStep prec = true) :
    ∀ beta zeta : ℕ, (hb2 : 2 ≤ beta) → zeta < params.effectiveM - params.n →
      (hdBase : max (params.n + 1) beta ≤ params.effectiveM - zeta) →
      (targetBits : ℝ) ≤
        log2InfProvableCostReal model params.n params.q (params.lengthBound : ℝ) (targetProb : ℝ)
          beta (params.effectiveM - zeta) ∧
      (∀ C : ℝ,
        (∀ ℓ : Fin (params.effectiveM - zeta) → ℝ,
          PrimalUSVP.IsBKZMordellProfile (params.effectiveM - zeta) beta
            ((params.n : ℝ) * Real.log (params.q : ℝ)) ℓ →
          log2InfProfileCostReal model (params.lengthBound : ℝ) (targetProb : ℝ) beta
            (params.effectiveM - zeta)
            (ℓ ⟨0, by have := le_max_right (params.n + 1) beta; omega⟩) ≤ C) →
        (targetBits : ℝ) ≤ C) := by
  intro beta zeta hb2 hzeta hdBase
  set m := params.effectiveM
  set d' := m - zeta
  have hmain : (targetBits : ℝ) ≤
      log2InfProvableCostReal model params.n params.q (params.lengthBound : ℝ) (targetProb : ℝ) beta d' := by
    unfold certifyInfinityProvableUnbounded at hcert
    dsimp only at hcert
    by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 ||
        m ≤ params.n || targetProb ≤ 0 || targetProb ≥ 1 || prec < 10
    · rw [ite_eq_left hbad] at hcert; simp at hcert
    rw [ite_eq_right hbad] at hcert
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
    rcases hbad with ⟨⟨⟨⟨⟨⟨_, hq2⟩, hlenPos⟩, _⟩, htpPos⟩, _⟩, hprec10⟩
    set bCut := model.unboundedBetaCutoff targetBits
    by_cases htail : bCut ≤ beta
    · have hbkz := log2CostReal_ge_of_ge_unboundedBetaCutoff model htail d'
      unfold log2InfProvableCostReal log2InfProfileCostReal sisRepLowerLog2Real
      exact le_add_of_le_of_nonneg hbkz (le_max_left _ _)
    have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
    have htpC := (point_contains targetProb).log2 (by simpa [point] using htpPos) prec
    set bMax := min m (bCut - 1)
    have hbetaLeMax : beta ≤ bMax := by
      have : beta ≤ d' := le_trans (le_max_right _ _) hdBase
      have : d' ≤ m := Nat.sub_le m zeta
      omega
    have hdLo' : params.n + 1 ≤ d' := le_trans (le_max_left _ _) hdBase
    have hdHi' : d' ≤ m := Nat.sub_le m zeta
    have hbd' : beta ≤ d' := le_trans (le_max_right _ _) hdBase
    set lowOk := if bMax < 2 then true else
      checkInfProvable2DBox params.n (logRat (params.q : ℚ) prec) params.lengthBound
        (log2 (point targetProb) prec).lo model targetBits 2 (min 40 bMax) (params.n + 1) m prec
    by_cases hlow : lowOk = false
    · rw [show (!lowOk) = true by simp [hlow]] at hcert; simp at hcert
    have hlowT : lowOk = true := by cases h : lowOk <;> simp_all
    rw [show (!lowOk) = false by simp [hlowT]] at hcert
    by_cases hb40 : beta ≤ 40
    · have hnotLt2 : ¬ (bMax < 2) := by omega
      dsimp only [lowOk] at hlowT
      rw [ite_eq_right hnotLt2] at hlowT
      exact checkInfProvable2DBox_sound hq2 hprec10 hlenPos le_rfl (by omega)
        (by simpa using hlogQ) htpC.1 hlowT beta d' hb2 (by omega) hdLo' hdHi' hbd'
    · have hnotLe40 : ¬ (bMax ≤ 40) := by omega
      rw [ite_eq_right hnotLe40] at hcert
      have hsweep : ∀ (rem cur : ℕ), bMax + 1 - cur = rem → 41 ≤ cur →
          certifyInfinityProvableUnbounded.sweep params model targetBits blockStep prec m
            (logRat (params.q : ℚ) prec) (log2 (point targetProb) prec).lo (params.n + 1) bMax cur = true →
          cur ≤ beta →
          (targetBits : ℝ) ≤
            log2InfProvableCostReal model params.n params.q (params.lengthBound : ℝ) (targetProb : ℝ) beta d' := by
        intro rem
        induction rem using Nat.strongRecOn with
        | ind rem ih =>
          intro cur hrem hcur41 hsw hcurLe
          have hnotGt : ¬ (cur > bMax) := by omega
          rw [certifyInfinityProvableUnbounded.sweep] at hsw
          rw [ite_eq_right hnotGt] at hsw
          dsimp only at hsw
          set hi := min bMax (cur + (blockStep - 1))
          by_cases hbox : checkInfProvable2DBox params.n (logRat (params.q : ℚ) prec) params.lengthBound
              (log2 (point targetProb) prec).lo model targetBits cur hi (max (params.n + 1) cur) m prec = true
          · rw [ite_eq_left hbox] at hsw
            by_cases hbb : beta ≤ hi
            · exact checkInfProvable2DBox_sound hq2 hprec10 hlenPos (by omega) (by omega)
                (by simpa using hlogQ) htpC.1 hbox beta d' hcurLe hbb
                (max_le hdLo' (le_trans hcurLe hbd')) hdHi' hbd'
            · exact ih (bMax + 1 - (hi + 1)) (by omega) (hi + 1) rfl (by omega) hsw (by omega)
          · rw [ite_eq_right hbox] at hsw; simp at hsw
      exact hsweep (bMax + 1 - 41) 41 rfl le_rfl hcert (by omega)
  refine ⟨hmain, fun C hall => ?_⟩
  have hbd : beta ≤ d' := le_trans (le_max_right _ _) hdBase
  have hprof := (PrimalUSVP.gsaLiNguyenProfile_isBKZMordellProfile hb2 hbd
    ((params.n : ℝ) * Real.log (params.q : ℝ))).1
  have hC := hall (PrimalUSVP.gsaLiNguyenProfile d' beta ((params.n : ℝ) * Real.log (params.q : ℝ))) hprof
  have h0eq : PrimalUSVP.gsaLiNguyenProfile d' beta ((params.n : ℝ) * Real.log (params.q : ℝ))
      ⟨0, by omega⟩ = sisLiNguyenLogNorm0Real params.n params.q beta d' := by
    unfold PrimalUSVP.gsaLiNguyenProfile sisLiNguyenLogNorm0Real
    have hdm1 : ((d' - 1 : ℕ) : ℝ) = (d' : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hdm1]; simp; ring
  rw [h0eq] at hC
  exact le_trans hmain hC

/-! ### 8. Real Wagner-`SIS_∞` Model (`ePrint 2025/575`) & Soundness of `certifyWagnerSISUnbounded` -/

/-- Exact real classical Ducas–Engelberts–Loyer (`ePrint 2025/575`) Wagner-`SIS_∞` `log₂` cost
at tree depth `r ≥ 1` (`2^r` tree leaves vs `n · log₂(q) / (r_eff + 1)` list cost capped by
the `ℓ_∞` range bit-width `log₂(2 B + 1)`). -/
def wagnerSISClassicalLog2CostReal (n q : ℕ) (B : ℝ) (r : ℕ) : ℝ :=
  let log2Q := Real.log (q : ℝ) / Real.log 2
  let log2Range := max 1 (Real.log (2 * B + 1) / Real.log 2)
  let rEff := min (r : ℝ) log2Range
  (r : ℝ) + ((n : ℝ) * log2Q) / (rEff + 1)

/-- Exact real Wagner-`SIS_∞` `log₂` cost (classical or quantum Grover `1/2` factor) across ALL `r ≥ 1`. -/
def wagnerSISLog2CostReal (n q : ℕ) (B : ℝ) (r : ℕ) (quantum : Bool) : ℝ :=
  let c := wagnerSISClassicalLog2CostReal n q B r
  if quantum then c / 2 else c

/-- Unconditional AM-GM lower bound on classical Wagner-`SIS_∞` cost across ALL `r ≥ 1`. -/
theorem wagnerSIS_amgm_lower {n q r : ℕ} {B : ℝ} (hq : 2 ≤ q) (hr : 1 ≤ r) :
    2 * Real.sqrt ((n : ℝ) * (Real.log (q : ℝ) / Real.log 2)) - 1 ≤
      wagnerSISClassicalLog2CostReal n q B r := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := (n : ℝ) * (Real.log (q : ℝ) / Real.log 2)
  have hLNn : 0 ≤ L := mul_nonneg (Nat.cast_nonneg n)
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))) hln2Pos.le)
  unfold wagnerSISClassicalLog2CostReal
  set log2Range := max 1 (Real.log (2 * B + 1) / Real.log 2)
  set rEff := min (r : ℝ) log2Range
  have hrEffPos : 0 < rEff + 1 := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have : (1 : ℝ) ≤ rEff := le_min hr1 (le_max_left _ _)
    linarith
  have hrGe : rEff ≤ (r : ℝ) := min_le_left _ _
  have hsq : 0 ≤ (Real.sqrt (rEff + 1) - Real.sqrt (L / (rEff + 1))) ^ 2 := sq_nonneg _
  have hdivNn : 0 ≤ L / (rEff + 1) := div_nonneg hLNn hrEffPos.le
  have hexp : (Real.sqrt (rEff + 1) - Real.sqrt (L / (rEff + 1))) ^ 2 =
      (rEff + 1) + L / (rEff + 1) - 2 * (Real.sqrt (rEff + 1) * Real.sqrt (L / (rEff + 1))) := by
    rw [sub_sq, Real.sq_sqrt hrEffPos.le, Real.sq_sqrt hdivNn]; ring
  have hprod : Real.sqrt (rEff + 1) * Real.sqrt (L / (rEff + 1)) = Real.sqrt L := by
    rw [← Real.sqrt_mul hrEffPos.le]
    congr 1; field_simp [hrEffPos.ne']
  linarith

/-- Range-capped lower bound on classical Wagner-`SIS_∞` cost across ALL `r ≥ 1` whenever
`(rMax + 1)² ≤ n · log₂ q`. -/
theorem wagnerSIS_cap_lower {n q r : ℕ} {B : ℝ} (_hq : 2 ≤ q) (hr : 1 ≤ r)
    (hcap : (max 1 (Real.log (2 * B + 1) / Real.log 2) + 1) ^ 2 ≤
      (n : ℝ) * (Real.log (q : ℝ) / Real.log 2)) :
    max 1 (Real.log (2 * B + 1) / Real.log 2) +
      ((n : ℝ) * (Real.log (q : ℝ) / Real.log 2)) / (max 1 (Real.log (2 * B + 1) / Real.log 2) + 1) ≤
      wagnerSISClassicalLog2CostReal n q B r := by
  set L : ℝ := (n : ℝ) * (Real.log (q : ℝ) / Real.log 2)
  set rMax := max 1 (Real.log (2 * B + 1) / Real.log 2)
  have hrMaxPos : 0 < rMax + 1 := by
    have : (1 : ℝ) ≤ rMax := le_max_left _ _; linarith
  have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hrPos : 0 < (r : ℝ) + 1 := by linarith
  unfold wagnerSISClassicalLog2CostReal
  dsimp only
  by_cases hle : (r : ℝ) ≤ rMax
  · rw [min_eq_left hle]
    have hdiff : ((r : ℝ) + L / ((r : ℝ) + 1)) - (rMax + L / (rMax + 1)) =
        (rMax - (r : ℝ)) * (L - ((r : ℝ) + 1) * (rMax + 1)) / (((r : ℝ) + 1) * (rMax + 1)) := by
      field_simp [hrPos.ne', hrMaxPos.ne']; ring
    have hprod : ((r : ℝ) + 1) * (rMax + 1) ≤ (rMax + 1) ^ 2 := by rw [sq]; nlinarith
    have hdiv : 0 ≤ (rMax - (r : ℝ)) * (L - ((r : ℝ) + 1) * (rMax + 1)) / (((r : ℝ) + 1) * (rMax + 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_pos hrPos hrMaxPos).le
    linarith
  · push Not at hle
    rw [min_eq_right hle.le]
    linarith

/-- **Kernel-Certified Unbounded Wagner-`SIS_∞` Soundness (`ePrint 2025/575`, Classical & Quantum)**:
Whenever `certifyWagnerSISUnbounded params targetBits quantum prec = true`,
for EVERY tree depth `r ≥ 1`,
`(targetBits : ℝ) ≤ wagnerSISLog2CostReal params.n params.q params.lengthBound r quantum`! -/
theorem certifyWagnerSISUnbounded_sound {params : SISParams} {targetBits : ℚ}
    {quantum : Bool} {prec : ℕ}
    (hcert : certifyWagnerSISUnbounded params targetBits quantum prec = true) :
    ∀ r : ℕ, 1 ≤ r →
      (targetBits : ℝ) ≤
        wagnerSISLog2CostReal params.n params.q (params.lengthBound : ℝ) r quantum := by
  intro r hr
  unfold certifyWagnerSISUnbounded at hcert
  by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 || prec < 10
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  rcases hbad with ⟨⟨⟨hnNe, hq2⟩, hlenPos⟩, hprec10⟩
  have htLe : targetBits ≤ wagnerSISMinLog2CostLower params.n params.q params.lengthBound quantum prec :=
    of_decide_eq_true hcert
  have hminLe : (wagnerSISMinLog2CostLower params.n params.q params.lengthBound quantum prec : ℝ) ≤
      wagnerSISLog2CostReal params.n params.q (params.lengthBound : ℝ) r quantum := by
    unfold wagnerSISMinLog2CostLower wagnerSISLog2CostReal
    have hnb : ¬ (params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 || prec < 10) = true := by
      simp [hnNe, show ¬ params.q < 2 by omega, not_le.mpr hlenPos, show ¬ prec < 10 by omega]
    rw [ite_eq_right hnb]
    dsimp only
    set log2QI := log2 (ofNat params.q) prec
    have hqPosQ : (0 : ℚ) < (params.q : ℚ) := by exact_mod_cast (show 0 < params.q by omega)
    have hlog2QC : log2QI.Contains (Real.log (params.q : ℝ) / Real.log 2) := by
      have h := (point_contains (params.q : ℚ)).log2 (by simpa [point] using hqPosQ) prec
      simpa [log2QI, ofNat, Rat.cast_natCast] using h
    by_cases hlo : log2QI.lo ≤ 0
    · rw [ite_eq_left hlo]
      have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hclsNn : 0 ≤ wagnerSISClassicalLog2CostReal params.n params.q (params.lengthBound : ℝ) r := by
        unfold wagnerSISClassicalLog2CostReal
        have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
        have hdenPos : 0 < min (r : ℝ) (max 1 (Real.log (2 * (params.lengthBound : ℝ) + 1) / Real.log 2)) + 1 := by
          have : (1 : ℝ) ≤ min (r : ℝ) (max 1 (Real.log (2 * (params.lengthBound : ℝ) + 1) / Real.log 2)) :=
            le_min hr1 (le_max_left _ _)
          linarith
        have hlogQ : 0 ≤ Real.log (params.q : ℝ) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ params.q by omega))) hln2Pos.le
        have hdiv : 0 ≤ ((params.n : ℝ) * (Real.log (params.q : ℝ) / Real.log 2)) / _ :=
          div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogQ) hdenPos.le
        linarith
      cases quantum <;> simp <;> linarith
    rw [ite_eq_right hlo]; push Not at hlo
    set lLo : ℚ := (params.n : ℚ) * log2QI.lo
    set L : ℝ := (params.n : ℝ) * (Real.log (params.q : ℝ) / Real.log 2)
    have hlLoNn : 0 ≤ lLo := mul_nonneg (Nat.cast_nonneg _) hlo.le
    have hlLoLe : (lLo : ℝ) ≤ L := by
      dsimp only [lLo, L]; push_cast
      exact mul_le_mul_of_nonneg_left hlog2QC.1 (Nat.cast_nonneg _)
    set rangeI := log2 (point (2 * params.lengthBound + 1)) prec
    have hrangePos : (0 : ℚ) < 2 * params.lengthBound + 1 := by linarith
    have hrangeC : rangeI.Contains (Real.log (2 * (params.lengthBound : ℝ) + 1) / Real.log 2) := by
      have h := (point_contains (2 * params.lengthBound + 1)).log2 (by simpa [point] using hrangePos) prec
      simpa using h
    set rMaxLo : ℚ := max 1 rangeI.lo
    set rMaxHi : ℚ := max 1 rangeI.hi
    set rMax : ℝ := max 1 (Real.log (2 * (params.lengthBound : ℝ) + 1) / Real.log 2)
    have hrMaxLoLe : (rMaxLo : ℝ) ≤ rMax := by
      dsimp only [rMaxLo, rMax]; rw [Rat.cast_max, Rat.cast_one]; exact max_le_max le_rfl hrangeC.1
    have hrMaxLeHi : rMax ≤ (rMaxHi : ℝ) := by
      dsimp only [rMaxHi, rMax]; rw [Rat.cast_max, Rat.cast_one]; exact max_le_max le_rfl hrangeC.2
    have hamgmSound : ((2 * (sqrtRat lLo prec).lo - 1 : ℚ) : ℝ) ≤
        wagnerSISClassicalLog2CostReal params.n params.q (params.lengthBound : ℝ) r := by
      have hsqC := sqrtRat_contains lLo hlLoNn prec
      have hsqLe : ((sqrtRat lLo prec).lo : ℝ) ≤ Real.sqrt L :=
        le_trans hsqC.1 (Real.sqrt_le_sqrt hlLoLe)
      have hge := wagnerSIS_amgm_lower (n := params.n) (B := (params.lengthBound : ℝ)) hq2 hr
      push_cast; linarith
    have hclsLe : ((max (2 * (sqrtRat lLo prec).lo - 1)
        (if (rMaxHi + 1) * (rMaxHi + 1) ≤ lLo then rMaxLo + lLo / (rMaxHi + 1)
         else 2 * (sqrtRat lLo prec).lo - 1) : ℚ) : ℝ) ≤
        wagnerSISClassicalLog2CostReal params.n params.q (params.lengthBound : ℝ) r := by
      rw [Rat.cast_max]; apply max_le hamgmSound
      split_ifs with hcapQ
      · have hrMaxPos : 0 < rMax + 1 := by
          have : (1 : ℝ) ≤ rMax := le_max_left _ _; linarith
        have hcapR : (rMax + 1) ^ 2 ≤ L := by
          have h1 : (rMax + 1) ^ 2 ≤ ((rMaxHi : ℝ) + 1) * ((rMaxHi : ℝ) + 1) := by
            rw [sq]; nlinarith
          have h2 : (((rMaxHi + 1) * (rMaxHi + 1) : ℚ) : ℝ) ≤ (lLo : ℝ) := Rat.cast_le.mpr hcapQ
          push_cast at h2; linarith
        have hge := wagnerSIS_cap_lower (n := params.n) (B := (params.lengthBound : ℝ)) hq2 hr hcapR
        have hdivLe : (lLo : ℝ) / ((rMaxHi : ℝ) + 1) ≤ L / (rMax + 1) := by
          calc (lLo : ℝ) / ((rMaxHi : ℝ) + 1)
              ≤ (lLo : ℝ) / (rMax + 1) :=
                div_le_div_of_nonneg_left (by exact_mod_cast hlLoNn) hrMaxPos (by linarith)
            _ ≤ L / (rMax + 1) := div_le_div_of_nonneg_right hlLoLe hrMaxPos.le
        push_cast; linarith
      · exact hamgmSound
    cases quantum <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_ofNat]
    · exact hclsLe
    · linarith
  exact le_trans (Rat.cast_le.mpr htLe) hminLe

/-! ### 9. Real Split-Sieve Model (`ePrint 2026/3399`) & Soundness of `certifySplitSieveUnbounded` -/

/-- Effective BKZ sieve block size for Split-Sieve (`2026/3399` §5.2):
subtracts `⌊d4fReal β⌋` when `useD4f = true` and `model` does not already subtract `d4f` natively. -/
def splitSieveEffBetaReal (model : RedCostModel) (useD4f : Bool) (beta : ℕ) : ℕ :=
  if useD4f && !hasNativeD4f model then
    max 2 (beta - Int.toNat ⌊d4fReal beta⌋)
  else
    beta

/-- Real Ramakrishna (`ePrint 2026/3399`) Split-Sieve `log₂` cost lower bound across ALL `β ≥ 2`
and ALL 31 `RedCostModel`s, combining sieve cost under `model` (supporting `useD4f`) with
Zone-1 shifted range-bucket survival (`Lemma 3.2`: `p_ok = ρ₁ (2 - ρ₁)`) + Zone-2 Gaussian
coordinate survival (`erfReal`), conservatively allowing `0.415 β` bits of collision-tree pool! -/
def splitSieveLog2CostReal (model : RedCostModel) (n q m : ℕ) (B : ℝ)
    (useD4f : Bool) (beta : ℕ) : ℝ :=
  let betaEff := splitSieveEffBetaReal model useD4f beta
  let kq := lgsaPlateauCountReal n q beta m
  let ds := m - kq
  let p1 := min 1 ((2 * B + 1) / (q : ℝ))
  let pOk := min 1 (p1 * (2 - p1))
  let z1Log2 := (kq : ℝ) * (Real.log pOk / Real.log 2)
  let logNorm := lgsaMinLogNormReal n q beta m
  let z2CoordProb := erfReal (B * Real.sqrt ((ds : ℝ) / 2) / Real.exp logNorm)
  let z2Log2 := (ds : ℝ) * (Real.log z2CoordProb / Real.log 2)
  let log2ExpSol := min 0 (z1Log2 + z2Log2 + (415 / 1000 : ℝ) * (beta : ℝ))
  log2CostReal model betaEff m + max 0 (-log2ExpSol)

/-- For EVERY `β ≥ 41`, Ducas dimensions-for-free satisfies `d4fReal β ≤ β / 2` unconditionally
(since `41 / (2 π e) > 41 / 18 > 16 / 9 = (4 / 3)²`). -/
theorem d4fReal_le_half_beta {beta : ℕ} (hb : 41 ≤ beta) :
    d4fReal beta ≤ (beta : ℝ) / 2 := by
  unfold d4fReal
  dsimp only
  have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have h2piePos : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have h2pieLt : 2 * Real.pi * Real.exp 1 < 18 := by
    have hC := twoPiE_contains
    have hB := twoPiE_bounds.2
    have hR : (twoPiE.hi : ℝ) < 18 := by exact_mod_cast hB
    linarith [hC.2]
  have hratio : ((4 / 3 : ℝ) ^ 2) < (beta : ℝ) / (2 * Real.pi * Real.exp 1) := by
    rw [lt_div_iff₀ h2piePos]
    have hb41 : (41 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hb
    nlinarith
  have hlog43Pos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hdenGe : 2 * Real.log (4 / 3 : ℝ) ≤ Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) := by
    have h1 := Real.log_le_log (by norm_num : (0 : ℝ) < (4 / 3 : ℝ) ^ 2) hratio.le
    rw [Real.log_pow] at h1
    simpa using h1
  have hdenPos : 0 < Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) := by linarith
  rw [ite_eq_right (not_le.mpr hdenPos)]
  apply max_le (by linarith)
  rw [div_le_iff₀ hdenPos]
  nlinarith

private theorem sisSplitSieveBlockCostLower_sound {n q m bLo bHi beta prec : ℕ}
    {logQ : Interval} {lenBound : ℚ} {model : RedCostModel} {useD4f : Bool}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) :
    ((sisSplitSieveBlockCostLower n q m logQ lenBound model useD4f bLo bHi prec : ℚ) : ℝ) ≤
      splitSieveLog2CostReal model n q m (lenBound : ℝ) useD4f beta := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set applyD4f := useD4f && !hasNativeD4f model
  set bkzLo : ℚ :=
    if applyD4f then
      if 40 ≤ bLo then
        let d4fHi := (ratFloor (RedCostModel.d4fBlockUpper bLo bHi prec).hi).toNat
        let effLo := max 2 (bLo - d4fHi)
        if 40 ≤ effLo then model.unboundedCostBlockLower effLo bHi m prec else 0
      else 0
    else
      if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi m prec else 0
  have hbkzSound : (bkzLo : ℝ) ≤ log2CostReal model (splitSieveEffBetaReal model useD4f beta) m := by
    dsimp only [bkzLo]
    unfold splitSieveEffBetaReal
    by_cases hap : applyD4f = true
    · rw [ite_eq_left hap]
      have hap' : (useD4f && !hasNativeD4f model) = true := hap
      rw [ite_eq_left hap']
      split_ifs with h40 heff40
      · have hd4fLe : d4fReal beta ≤ ((RedCostModel.d4fBlockUpper bLo bHi prec).hi : ℝ) :=
          d4fBlockUpper_ge_d4fReal h40 hlo hhi
        have hflLe : Int.toNat ⌊d4fReal beta⌋ ≤
            (ratFloor (RedCostModel.d4fBlockUpper bLo bHi prec).hi).toNat := by
          have := floor_le_ratFloor hd4fLe; omega
        have heffLoLe : max 2 (bLo - (ratFloor (RedCostModel.d4fBlockUpper bLo bHi prec).hi).toNat) ≤
            max 2 (beta - Int.toNat ⌊d4fReal beta⌋) := max_le_max le_rfl (by omega)
        have heffHiGe : max 2 (beta - Int.toNat ⌊d4fReal beta⌋) ≤ bHi := max_le (by omega) (by omega)
        exact unboundedCostBlockLower_sound model heff40 heffLoLe heffHiGe le_rfl
      · push_cast; exact log2CostReal_nonneg_all model _ m
      · push_cast; exact log2CostReal_nonneg_all model _ m
    · rw [ite_eq_right hap]
      have hap' : ¬ (useD4f && !hasNativeD4f model) = true := hap
      rw [ite_eq_right hap']
      split_ifs with h40
      · exact unboundedCostBlockLower_sound model h40 hlo hhi le_rfl
      · push_cast; exact log2CostReal_nonneg_all model beta m
  have hbase : (bkzLo : ℝ) ≤ splitSieveLog2CostReal model n q m (lenBound : ℝ) useD4f beta := by
    unfold splitSieveLog2CostReal
    exact le_add_of_le_of_nonneg hbkzSound (le_max_left _ _)
  unfold sisSplitSieveBlockCostLower
  dsimp only
  set logDI := sisLogDeltaBlock bLo bHi prec
  have hlogDC : logDI.Contains (logDeltaReal beta) := sisLogDeltaBlock_contains hlo hhi hprec
  by_cases hbad : (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0) || decide (m ≤ n)) = true
  · rw [ite_eq_left hbad]; exact hbase
  rw [ite_eq_right hbad]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbad
  rcases hbad with ⟨⟨hlogDLoPos, hlogQLoPos⟩, hnLtM⟩
  have hdsB := lgsa_ds_bounds (dLo := m) (d' := m) (dHi := m) (prec := prec)
    hq hprec hlogQ hlogDLoPos hlogQLoPos hlo hhi le_rfl le_rfl hnLtM
  dsimp only at hdsB
  rcases hdsB with ⟨hdsLoLe, hdsLeHi, hkqLoLe⟩
  set sHi : ℚ := (((m - n : ℕ) : ℚ) * logQ.hi) / logDI.lo
  set sLo : ℚ := (((m - n : ℕ) : ℚ) * logQ.lo) / logDI.hi
  set dsHi : ℕ := min m (max (m - n) ((ratFloor (sqrtRat sHi prec).hi).toNat + 1))
  set dsLo : ℕ := min m (max (m - n) ((ratFloor (sqrtRat sLo prec).lo).toNat + 1))
  set kqLo : ℕ := if m > dsHi then m - dsHi else 0
  set ds : ℕ := m - lgsaPlateauCountReal n q beta m
  set kq : ℕ := lgsaPlateauCountReal n q beta m
  have hdsLoPos : 1 ≤ dsLo := by
    dsimp only [dsLo]
    exact le_min (by omega) (le_trans (show 1 ≤ m - n by omega) (le_max_left _ _))
  have hdsPos : (0 : ℝ) < (ds : ℝ) := by exact_mod_cast (show 0 < ds by omega)
  -- Lower bound on `lgsaMinLogNormReal n q beta m`
  set prodLo : ℚ := (n : ℚ) * logQ.lo * logDI.lo
  set amgmLo : ℚ := 2 * (sqrtRat prodLo prec).lo - logDI.hi
  set boxLo : ℚ := ((m - 1 : ℕ) : ℚ) * logDI.lo + ((n : ℚ) / (m : ℚ)) * logQ.lo
  set gsaLo : ℚ := max amgmLo boxLo
  set qPlatLo : ℚ := logQ.lo - logDI.hi
  set logNormLo : ℚ := if kqLo > 0 then qPlatLo else if m ≤ dsLo then gsaLo else min qPlatLo gsaLo
  have hgsaLe : (gsaLo : ℝ) ≤ sisGSALogNorm0Real n q beta m := by
    dsimp only [gsaLo]; rw [Rat.cast_max]; apply max_le
    · have hprodNn : 0 ≤ prodLo := by
        dsimp only [prodLo]; exact mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogQLoPos.le) hlogDLoPos.le
      have hsqC := sqrtRat_contains prodLo hprodNn prec
      have hlogDPos : 0 < logDeltaReal beta := logDeltaReal_pos beta
      have hlogQPos : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
      have hprodLe : (prodLo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) * logDeltaReal beta := by
        dsimp only [prodLo]; push_cast
        have h1 : (n : ℝ) * (logQ.lo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
        have h2 : ((n : ℝ) * (logQ.lo : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (by exact_mod_cast hlogDLoPos.le)
        have h3 : ((n : ℝ) * Real.log (q : ℝ)) * (logDI.lo : ℝ) ≤ ((n : ℝ) * Real.log (q : ℝ)) * logDeltaReal beta :=
          mul_le_mul_of_nonneg_left hlogDC.1 (mul_nonneg (Nat.cast_nonneg n) hlogQPos.le)
        linarith
      have hsqLe := le_trans hsqC.1 (Real.sqrt_le_sqrt hprodLe)
      have hamgm := sis_euclidean_min_norm_ge (n := n) (show 1 ≤ m by omega) (show 1 ≤ q by omega) hlogDPos.le
      dsimp only [amgmLo, sisGSALogNorm0Real]; push_cast; linarith [hlogDC.2]
    · dsimp only [boxLo, sisGSALogNorm0Real]; push_cast
      have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have h1 : ((m - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * logDeltaReal beta :=
        mul_le_mul_of_nonneg_left hlogDC.1 (Nat.cast_nonneg _)
      have h2 : ((n : ℝ) / (m : ℝ)) * (logQ.lo : ℝ) ≤ ((n : ℝ) / (m : ℝ)) * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_left hlogQ.1 (div_nonneg (Nat.cast_nonneg n) hmPos.le)
      linarith
  have hlogNormLe : (logNormLo : ℝ) ≤ lgsaMinLogNormReal n q beta m := by
    have hqPlatLe : 0 < kq → (qPlatLo : ℝ) ≤ lgsaMinLogNormReal n q beta m := by
      intro hkqPos
      have hge := lgsaMinLogNormReal_ge_logQ_sub_logD hq hnLtM hkqPos
      dsimp only [qPlatLo]; push_cast; linarith [hlogQ.1, hlogDC.2]
    have hkq0Eq : kq = 0 → lgsaMinLogNormReal n q beta m = sisGSALogNorm0Real n q beta m := by
      intro h0; unfold lgsaMinLogNormReal sisGSALogNorm0Real
      rw [show lgsaPlateauCountReal n q beta m = 0 from h0]; simp
    dsimp only [logNormLo]
    split_ifs with h1 h2
    · exact hqPlatLe (by omega)
    · have hkq0 : kq = 0 := by
        have hdsLeM : ds ≤ m := Nat.sub_le _ _
        have hdsEq : ds = m := by omega
        dsimp only [kq, ds] at hdsEq ⊢
        have hkqLeM : lgsaPlateauCountReal n q beta m ≤ m := Nat.sub_le _ _
        omega
      rw [hkq0Eq hkq0]; exact hgsaLe
    · rw [Rat.cast_min]
      by_cases hkq0 : kq = 0
      · rw [hkq0Eq hkq0]; exact le_trans (min_le_right _ _) hgsaLe
      · exact le_trans (min_le_left _ _) (hqPlatLe (by omega))
  -- Zone-1 range-bucket survival `pOk = min 1 (p1 * (2 - p1))`
  set p1 : ℚ := min 1 ((2 * lenBound + 1) / (q : ℚ))
  set pOk : ℚ := min 1 (p1 * (2 - p1))
  have hp1Pos : 0 < p1 := lt_min zero_lt_one (div_pos (by linarith) (by exact_mod_cast (show 0 < q by omega)))
  have hp1Le1 : p1 ≤ 1 := min_le_left _ _
  have hpOkPos : 0 < pOk := lt_min zero_lt_one (mul_pos hp1Pos (by linarith))
  have hpOkLe1 : (pOk : ℝ) ≤ 1 := by exact_mod_cast min_le_left (1 : ℚ) _
  have hpOkEq : (pOk : ℝ) = min 1 (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ)) *
      (2 - min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ)))) := by
    dsimp only [pOk, p1]; rw [Rat.cast_min, Rat.cast_mul, Rat.cast_sub, Rat.cast_min]; push_cast; rfl
  have hz1RealNonpos : (kq : ℝ) * (Real.log (pOk : ℝ) / Real.log 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg kq)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by exact_mod_cast hpOkPos.le) hpOkLe1) hln2Pos.le)
  set z1Hi : ℚ := if kqLo == 0 || pOk ≥ 1 || pOk ≤ 0 then 0 else (kqLo : ℚ) * min 0 (log2 (point pOk) prec).hi
  have hz1Le : (kq : ℝ) * (Real.log (pOk : ℝ) / Real.log 2) ≤ (z1Hi : ℝ) := by
    dsimp only [z1Hi]
    split_ifs with h1
    · simpa using hz1RealNonpos
    · have hlog2C := (point_contains pOk).log2 (by simpa [point] using hpOkPos) prec
      set mOk : ℚ := min 0 (log2 (point pOk) prec).hi
      have hmOkEq : (mOk : ℝ) = min 0 (((log2 (point pOk) prec).hi : ℚ) : ℝ) := by
        dsimp only [mOk]; rw [Rat.cast_min, Rat.cast_zero]
      have hleMin : Real.log (pOk : ℝ) / Real.log 2 ≤ (mOk : ℝ) := by
        rw [hmOkEq]
        exact le_min (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (by exact_mod_cast hpOkPos.le) hpOkLe1) hln2Pos.le) hlog2C.2
      have hkqR : (kqLo : ℝ) ≤ (kq : ℝ) := by exact_mod_cast hkqLoLe
      have hminNp : (mOk : ℝ) ≤ 0 := by rw [hmOkEq]; exact min_le_left _ _
      rw [Rat.cast_mul, Rat.cast_natCast]
      calc (kq : ℝ) * (Real.log (pOk : ℝ) / Real.log 2)
          ≤ (kq : ℝ) * (mOk : ℝ) := mul_le_mul_of_nonneg_left hleMin (Nat.cast_nonneg kq)
        _ ≤ (kqLo : ℝ) * (mOk : ℝ) := by nlinarith
  -- Zone-2 Gaussian survival
  set xReal : ℝ := (lenBound : ℝ) * Real.sqrt ((ds : ℝ) / 2) / Real.exp (lgsaMinLogNormReal n q beta m)
  have hxRealPos : 0 < xReal := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    exact div_pos (mul_pos hlenR (Real.sqrt_pos.mpr (by positivity))) (Real.exp_pos _)
  have herfRealPos : 0 < erfReal xReal := erfReal_pos_of_pos hxRealPos
  have hz2RealNonpos : (ds : ℝ) * (Real.log (erfReal xReal) / Real.log 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg ds)
      (div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos herfRealPos.le erfReal_le_one) hln2Pos.le)
  set logBHi : ℚ := (logRat lenBound prec).hi
  set halfLogHalfDsHi : ℚ := (logRat ((dsHi : ℚ) / 2) prec).hi / 2
  set logXHi : ℚ := logBHi + halfLogHalfDsHi - logNormLo
  set z2Hi : ℚ :=
    if logXHi ≥ 18 / 10 then 0
    else
      let logXClamped : ℚ := max (-100) logXHi
      let xHiRaw : ℚ := (expRat logXClamped prec).hi
      if xHiRaw ≥ 6 || xHiRaw ≤ 0 then 0
      else
        let xHi : ℚ := min 6 (ceilDyadic (min prec 12) xHiRaw)
        let erfHi : ℚ := (erfRat xHi prec).hi
        if erfHi ≥ 1 || erfHi ≤ 0 then 0
        else
          let log2ErfHi : ℚ := (log2 (point erfHi) prec).hi
          if log2ErfHi ≥ 0 then 0
          else (dsLo : ℚ) * log2ErfHi
  have hz2Le : (ds : ℝ) * (Real.log (erfReal xReal) / Real.log 2) ≤ (z2Hi : ℝ) := by
    dsimp only [z2Hi]
    by_cases hbigX : logXHi ≥ 18 / 10
    · rw [ite_eq_left hbigX]; simpa using hz2RealNonpos
    rw [ite_eq_right hbigX]; push Not at hbigX
    set logXClamped : ℚ := max (-100) logXHi
    set xHiRaw : ℚ := (expRat logXClamped prec).hi
    by_cases hbadX : (decide (xHiRaw ≥ 6) || decide (xHiRaw ≤ 0)) = true
    · rw [ite_eq_left hbadX]; simpa using hz2RealNonpos
    rw [ite_eq_right hbadX]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadX
    rcases hbadX with ⟨hxRawLt6, hxRawPos⟩
    set xHi : ℚ := min 6 (ceilDyadic (min prec 12) xHiRaw)
    set erfHi : ℚ := (erfRat xHi prec).hi
    by_cases hbadErf : (decide (erfHi ≥ 1) || decide (erfHi ≤ 0)) = true
    · rw [ite_eq_left hbadErf]; simpa using hz2RealNonpos
    rw [ite_eq_right hbadErf]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadErf
    rcases hbadErf with ⟨_, herfPos⟩
    set log2ErfHi : ℚ := (log2 (point erfHi) prec).hi
    by_cases hbadLog : log2ErfHi ≥ 0
    · rw [ite_eq_left hbadLog]; simpa using hz2RealNonpos
    rw [ite_eq_right hbadLog]; push Not at hbadLog
    have hlogXBound : |((logXClamped : ℚ) : ℝ)| ≤ 1000000 := by
      have hlo : (-100 : ℚ) ≤ logXClamped := le_max_left _ _
      have hhi : logXClamped ≤ 18 / 10 := max_le (by norm_num) (le_of_lt hbigX)
      have hloR : (-100 : ℝ) ≤ (logXClamped : ℝ) := by exact_mod_cast hlo
      have hhiR : (logXClamped : ℝ) ≤ 18 / 10 := by
        have := Rat.cast_le (K := ℝ).mpr hhi; simpa using this
      rw [abs_le]; constructor <;> linarith
    have hexpC := expRat_contains logXClamped hlogXBound prec
    have hlogXRealLe : Real.log xReal ≤ (logXClamped : ℝ) := by
      have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
      have hdsHalfPos : (0 : ℝ) < (ds : ℝ) / 2 := by positivity
      have hxEq : Real.log xReal = Real.log (lenBound : ℝ) +
          Real.log ((ds : ℝ) / 2) / 2 - lgsaMinLogNormReal n q beta m := by
        dsimp only [xReal]
        rw [Real.log_div (mul_pos hlenR (Real.sqrt_pos.mpr hdsHalfPos)).ne' (Real.exp_pos _).ne',
            Real.log_mul hlenR.ne' (Real.sqrt_pos.mpr hdsHalfPos).ne',
            Real.log_sqrt hdsHalfPos.le, Real.log_exp]
      have hlogBC := logRat_contains lenBound hlenPos prec
      have hdsHiHalfPosQ : (0 : ℚ) < (dsHi : ℚ) / 2 := by
        have : (0 : ℚ) < (dsHi : ℚ) := by exact_mod_cast (show 0 < dsHi by omega)
        linarith
      have hlogDC2 := logRat_contains ((dsHi : ℚ) / 2) hdsHiHalfPosQ prec
      have hlogDLe : Real.log ((ds : ℝ) / 2) ≤ ((logRat ((dsHi : ℚ) / 2) prec).hi : ℝ) := by
        have hle : (ds : ℝ) / 2 ≤ (dsHi : ℝ) / 2 := by
          have : (ds : ℝ) ≤ (dsHi : ℝ) := by exact_mod_cast hdsLeHi
          linarith
        exact le_trans (Real.log_le_log hdsHalfPos hle) (by simpa using hlogDC2.2)
      have hleXHi : Real.log xReal ≤ (logXHi : ℝ) := by
        rw [hxEq]; dsimp only [logXHi, logBHi, halfLogHalfDsHi]; push_cast
        linarith [hlogBC.2, hlogNormLe]
      exact le_trans hleXHi (by exact_mod_cast le_max_right (-100 : ℚ) logXHi)
    have hxRawLe : xReal ≤ (xHiRaw : ℝ) := by
      have h1 : xReal ≤ Real.exp (logXClamped : ℝ) := by
        rw [← Real.exp_log hxRealPos]; exact Real.exp_le_exp.mpr hlogXRealLe
      exact le_trans h1 hexpC.2
    have hxHiLe6 : xHi ≤ 6 := min_le_left _ _
    have hxHiPos : 0 ≤ xHi := le_min (by norm_num) (le_trans hxRawPos.le (le_ceilDyadic _ _))
    have hxRealLeXHi : xReal ≤ (xHi : ℝ) := by
      dsimp only [xHi]; rw [Rat.cast_min]
      exact le_min (le_trans hxRawLe (by exact_mod_cast hxRawLt6.le))
        (le_trans hxRawLe (by exact_mod_cast le_ceilDyadic (min prec 12) xHiRaw))
    have herfC := erfRat_contains hxHiPos (by exact_mod_cast le_trans hxHiLe6 (by norm_num : (6 : ℚ) ≤ 1000)) prec
    have herfLe : erfReal xReal ≤ (erfHi : ℝ) := le_trans (erfReal_mono hxRealLeXHi) herfC.2
    have hlog2C := (point_contains erfHi).log2 (by simpa [point] using herfPos) prec
    have hlog2Le : Real.log (erfReal xReal) / Real.log 2 ≤ (log2ErfHi : ℝ) :=
      le_trans (div_le_div_of_nonneg_right (Real.log_le_log herfRealPos herfLe) hln2Pos.le) hlog2C.2
    have hlog2Neg : (log2ErfHi : ℝ) < 0 := by exact_mod_cast hbadLog
    have hdsLoR : (dsLo : ℝ) ≤ (ds : ℝ) := by exact_mod_cast hdsLoLe
    push_cast
    calc (ds : ℝ) * (Real.log (erfReal xReal) / Real.log 2)
        ≤ (ds : ℝ) * (log2ErfHi : ℝ) := mul_le_mul_of_nonneg_left hlog2Le (Nat.cast_nonneg ds)
      _ ≤ (dsLo : ℝ) * (log2ErfHi : ℝ) := by nlinarith
  have hbLe : (415 / 1000 : ℝ) * (beta : ℝ) ≤ (415 / 1000 : ℝ) * (bHi : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hhi) (by norm_num)
  unfold splitSieveLog2CostReal
  dsimp only
  rw [← hpOkEq]
  have hexpSolLe : min 0 ((kq : ℝ) * (Real.log (pOk : ℝ) / Real.log 2) +
      (ds : ℝ) * (Real.log (erfReal xReal) / Real.log 2) + (415 / 1000 : ℝ) * (beta : ℝ)) ≤
      ((min 0 (z1Hi + z2Hi + (415 / 1000 : ℚ) * (bHi : ℚ)) : ℚ) : ℝ) := by
    have hcast : ((min 0 (z1Hi + z2Hi + (415 / 1000 : ℚ) * (bHi : ℚ)) : ℚ) : ℝ) =
        min 0 (((z1Hi + z2Hi + (415 / 1000 : ℚ) * (bHi : ℚ) : ℚ) : ℝ)) := by
      rw [Rat.cast_min, Rat.cast_zero]
    rw [hcast]
    exact min_le_min le_rfl (by push_cast; linarith)
  have hrepLe : ((max 0 (-min 0 (z1Hi + z2Hi + (415 / 1000 : ℚ) * (bHi : ℚ))) : ℚ) : ℝ) ≤
      max 0 (-(min 0 ((kq : ℝ) * (Real.log (pOk : ℝ) / Real.log 2) +
        (ds : ℝ) * (Real.log (erfReal xReal) / Real.log 2) + (415 / 1000 : ℝ) * (beta : ℝ)))) := by
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_neg]
    exact max_le_max le_rfl (by linarith)
  rw [Rat.cast_add]
  linarith

/-- **Kernel-Certified Unbounded Split-Sieve Soundness (`ePrint 2026/3399`, ALL 31 `RedCostModel`s)**:
Whenever `certifySplitSieveUnbounded params model targetBits useD4f blockStep prec = true`,
for EVERY `β ≥ 2`,
`(targetBits : ℝ) ≤ splitSieveLog2CostReal model params.n params.q params.effectiveM params.lengthBound useD4f β`! -/
theorem certifySplitSieveUnbounded_sound {params : SISParams} {model : RedCostModel}
    {targetBits : ℚ} {useD4f : Bool} {blockStep prec : ℕ}
    (hcert : certifySplitSieveUnbounded params model targetBits useD4f blockStep prec = true) :
    ∀ beta : ℕ, 2 ≤ beta →
      (targetBits : ℝ) ≤
        splitSieveLog2CostReal model params.n params.q params.effectiveM
          (params.lengthBound : ℝ) useD4f beta := by
  intro beta hb2
  set m := params.effectiveM
  unfold certifySplitSieveUnbounded at hcert
  dsimp only at hcert
  by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ 0 || m ≤ params.n || prec < 10
  · rw [ite_eq_left hbad] at hcert; simp at hcert
  rw [ite_eq_right hbad] at hcert
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
  rcases hbad with ⟨⟨⟨⟨_, hq2⟩, hlenPos⟩, _⟩, hprec10⟩
  set bCut0 := model.unboundedBetaCutoff targetBits
  have hbCut041 : 41 ≤ bCut0 := unboundedBetaCutoff_ge_41 model targetBits
  set bCut := if useD4f && !hasNativeD4f model then 2 * bCut0 else bCut0
  by_cases htail : bCut ≤ beta
  · have heffGe : bCut0 ≤ splitSieveEffBetaReal model useD4f beta := by
      unfold splitSieveEffBetaReal
      dsimp only [bCut] at htail
      split_ifs at htail ⊢ with h1
      · have hb41 : 41 ≤ beta := by omega
        have hd4fHalf := d4fReal_le_half_beta hb41
        have hflHalf : Int.toNat ⌊d4fReal beta⌋ ≤ beta / 2 := by
          have h1 : (⌊d4fReal beta⌋ : ℝ) ≤ (beta : ℝ) / 2 := le_trans (Int.floor_le _) hd4fHalf
          have h2 : 2 * ⌊d4fReal beta⌋ ≤ (beta : ℤ) := by
            have : ((2 * ⌊d4fReal beta⌋ : ℤ) : ℝ) ≤ ((beta : ℤ) : ℝ) := by push_cast; linarith
            exact_mod_cast this
          omega
        exact le_trans (by omega : bCut0 ≤ beta - Int.toNat ⌊d4fReal beta⌋) (le_max_right _ _)
      · exact htail
    have hbkz := log2CostReal_ge_of_ge_unboundedBetaCutoff model heffGe m
    unfold splitSieveLog2CostReal
    exact le_add_of_le_of_nonneg hbkz (le_max_left _ _)
  have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
  set bMax := bCut - 1
  have hbetaLeMax : beta ≤ bMax := by omega
  have hblk : ∀ (k lo hi : ℕ), hi - lo = k →
      certifySplitSieveUnbounded.checkBlock params model targetBits useD4f prec m
        (logRat (params.q : ℚ) prec) lo hi = true →
      lo ≤ beta → beta ≤ hi →
      (targetBits : ℝ) ≤
        splitSieveLog2CostReal model params.n params.q m (params.lengthBound : ℝ) useD4f beta := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro lo hi hk hcb hlo hhi
      have hnotGt : ¬ (lo > hi) := by omega
      rw [certifySplitSieveUnbounded.checkBlock] at hcb
      rw [ite_eq_right hnotGt] at hcb
      dsimp only at hcb
      set lb := sisSplitSieveBlockCostLower params.n params.q m (logRat (params.q : ℚ) prec)
        params.lengthBound model useD4f lo hi prec
      by_cases hlb : targetBits ≤ lb
      · have hlbR : (targetBits : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hlb
        exact le_trans hlbR (sisSplitSieveBlockCostLower_sound hq2 hprec10 hlenPos (by simpa using hlogQ) hlo hhi)
      · rw [ite_eq_right hlb] at hcb
        by_cases heq : lo = hi
        · rw [ite_eq_left heq] at hcb; simp at hcb
        · rw [ite_eq_right heq] at hcb
          simp only [Bool.and_eq_true] at hcb
          set mid := (lo + hi) / 2
          by_cases hbm2 : beta ≤ mid
          · exact ih (mid - lo) (by omega) lo mid rfl hcb.1 hlo hbm2
          · exact ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl hcb.2 (by omega) hhi
  set lowOk := if bMax < 2 then true else
    certifySplitSieveUnbounded.checkBlock params model targetBits useD4f prec m
      (logRat (params.q : ℚ) prec) 2 (min 40 bMax)
  by_cases hlow : lowOk = false
  · rw [show (!lowOk) = true by simp [hlow]] at hcert; simp at hcert
  have hlowT : lowOk = true := by cases h : lowOk <;> simp_all
  rw [show (!lowOk) = false by simp [hlowT]] at hcert
  by_cases hb40 : beta ≤ 40
  · have hnotLt2 : ¬ (bMax < 2) := by omega
    dsimp only [lowOk] at hlowT
    rw [ite_eq_right hnotLt2] at hlowT
    exact hblk (min 40 bMax - 2) 2 (min 40 bMax) rfl hlowT hb2 (by omega)
  · have hnotLe40 : ¬ (bMax ≤ 40) := by omega
    rw [ite_eq_right hnotLe40] at hcert
    have hsweep : ∀ (rem cur : ℕ), bMax + 1 - cur = rem →
        certifySplitSieveUnbounded.sweep params model targetBits useD4f blockStep prec m
          (logRat (params.q : ℚ) prec) bMax cur = true →
        cur ≤ beta →
        (targetBits : ℝ) ≤
          splitSieveLog2CostReal model params.n params.q m (params.lengthBound : ℝ) useD4f beta := by
      intro rem
      induction rem using Nat.strongRecOn with
      | ind rem ih =>
        intro cur hrem hsw hcurLe
        have hnotGt : ¬ (cur > bMax) := by omega
        rw [certifySplitSieveUnbounded.sweep] at hsw
        rw [ite_eq_right hnotGt] at hsw
        dsimp only at hsw
        set hi := min bMax (cur + (blockStep - 1))
        by_cases hcb : certifySplitSieveUnbounded.checkBlock params model targetBits useD4f prec m
            (logRat (params.q : ℚ) prec) cur hi = true
        · rw [ite_eq_left hcb] at hsw
          by_cases hbb : beta ≤ hi
          · exact hblk (hi - cur) cur hi rfl hcb hcurLe hbb
          · exact ih (bMax + 1 - (hi + 1)) (by omega) (hi + 1) rfl hsw (by omega)
        · rw [ite_eq_right hcb] at hsw; simp at hsw
    exact hsweep (bMax + 1 - 41) 41 rfl hcert (by omega)

end

end FormalProof4FHE.LWE.Estimator.SIS
