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
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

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

/-- Real sieve-pool exponent `max(0.2076, model.memExponent)` for `ℓ_∞`-SIS and Split-Sieve
(matching `log₂(4/3)/2 < 0.2076` and properly crediting larger-memory sieves such as `.GDD26`). -/
def sievePoolExpReal (model : RedCostModel) : ℝ :=
  ((sievePoolExp model : ℚ) : ℝ)

private lemma sievePoolExp_nonneg (model : RedCostModel) : (0 : ℚ) ≤ sievePoolExp model :=
  le_trans (by norm_num : (0 : ℚ) ≤ 2076 / 10000) (le_max_left _ _)

private lemma sievePoolExpReal_nonneg (model : RedCostModel) : 0 ≤ sievePoolExpReal model := by
  unfold sievePoolExpReal
  exact_mod_cast sievePoolExp_nonneg model

/-- Real GSA shortest-vector log-norm `log ‖b_0‖` on a rank-`d'` `q`-ary SIS lattice of volume `q^n`. -/
def sisGSALogNorm0Real (n q beta d' : ℕ) : ℝ :=
  ((d' - 1 : ℕ) : ℝ) * logDeltaReal beta + ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ)

/-- Real `ℓ_∞`-SIS per-coordinate Gaussian hit probability `erf(B / (√2 · σ))` under GSA
(`σ = ‖b_0‖ / √d'`, so `B / (√2 · σ) = B · √(d' / 2) / exp(log ‖b_0‖)`). -/
def sisInfCoordProbReal (n q : ℕ) (lengthBound : ℝ) (beta d' : ℕ) : ℝ :=
  erfReal (lengthBound * Real.sqrt ((d' : ℝ) / 2) / Real.exp (sisGSALogNorm0Real n q beta d'))

/-- Real `log₂` expected number of `ℓ_∞`-SIS solutions from a single BKZ-`β` + sieve pool
(`N ≤ 2^{sievePoolExpReal(model) · β}`), capped at `0` (`Pr ≤ 1`). -/
def log2InfExpSolReal (model : RedCostModel) (n q : ℕ) (lengthBound : ℝ) (beta d' : ℕ) : ℝ :=
  min 0 ((d' : ℝ) * (Real.log (sisInfCoordProbReal n q lengthBound beta d') / Real.log 2) +
    sievePoolExpReal model * (beta : ℝ))

/-- Exact Bernoulli repetition `log₂` lower bound `max 0 (log₂(targetProb) - log2ExpSol)`. -/
def sisRepLowerLog2Real (targetProb log2ExpSol : ℝ) : ℝ :=
  max 0 (Real.log targetProb / Real.log 2 - log2ExpSol)

/-- Total real `log₂` attack cost for `ℓ_∞`-SIS under GSA (`BKZ-β` cost + Bernoulli repetitions). -/
def log2InfCostReal (model : RedCostModel) (n q : ℕ) (lengthBound targetProb : ℝ)
    (beta d' : ℕ) : ℝ :=
  log2CostReal model beta d' +
    sisRepLowerLog2Real targetProb (log2InfExpSolReal model n q lengthBound beta d')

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
  have hrepNn : 0 ≤ sisRepLowerLog2Real (targetProb : ℝ) (log2InfExpSolReal model n q (lenBound : ℝ) beta d') :=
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
  have hbLe : sievePoolExpReal model * (beta : ℝ) ≤ sievePoolExpReal model * (bHi : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hhiB) (sievePoolExpReal_nonneg model)
  have hexpSolLe : log2InfExpSolReal model n q (lenBound : ℝ) beta d' ≤
      ((min 0 ((dLo : ℚ) * log2ErfHi + sievePoolExp model * (bHi : ℚ)) : ℚ) : ℝ) := by
    unfold log2InfExpSolReal sievePoolExpReal at hbLe ⊢
    rw [Rat.cast_min, Rat.cast_zero]
    exact min_le_min le_rfl (by push_cast; linarith)
  have hrepLe : ((max 0 (targetProbLog2Lo - min 0 ((dLo : ℚ) * log2ErfHi + sievePoolExp model * (bHi : ℚ))) : ℚ) : ℝ) ≤
      sisRepLowerLog2Real (targetProb : ℝ) (log2InfExpSolReal model n q (lenBound : ℝ) beta d') := by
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
    have hrepNn : 0 ≤ sisRepLowerLog2Real (targetProb : ℝ) (log2InfExpSolReal model params.n params.q (params.lengthBound : ℝ) beta d') :=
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

/-! #### 5A. Exact ZGSA Bridge for Large-Norm SIS (`zgsaSlopeReal`, `zgsaNQReal`) -/

/-- Exact real ZGSA slope `slope(β)` matching `Simulator.zgsaSlope` and `SIS.zgsaSlopeFloat`. -/
def zgsaSlopeReal (beta : ℕ) : ℝ :=
  if beta ≤ 60 then (Simulator.smallSlopeT8 beta : ℝ)
  else if beta ≤ 70 then
    let ratio : ℝ := ((70 - beta : ℕ) : ℝ) / 10
    ratio * (Simulator.smallSlopeT8 60 : ℝ) +
      (1 - ratio) * (2 * (logGHReal 70 0 / 69))
  else
    2 * (logGHReal beta 0 / ((beta - 1 : ℕ) : ℝ))

/-- Exact real ZGSA leading `q`-vector count `n - min n ⌊ln q / (2 · zgsaSlopeReal β) + 1 / 2⌋`. -/
def zgsaNQReal (n q beta : ℕ) : ℕ :=
  n - min n (Int.toNat ⌊Real.log (q : ℝ) / (2 * zgsaSlopeReal beta) + 1 / 2⌋)

private def gammaStirlingSIS (x : ℝ) : ℝ :=
  Real.Gamma (x + 1) / (Real.sqrt (2 * x) * (x / Real.exp 1) ^ x)

private lemma gammaStirlingSIS_pos {x : ℝ} (hx : 0 < x) : 0 < gammaStirlingSIS x := by
  unfold gammaStirlingSIS
  have h1 : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
  have h2 : 0 < Real.sqrt (2 * x) := Real.sqrt_pos.mpr (by linarith)
  have h3 : 0 < (x / Real.exp 1) ^ x := Real.rpow_pos_of_pos (div_pos hx (Real.exp_pos 1)) x
  positivity

private lemma two_mul_le_log_div_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * u ≤ Real.log ((1 + u) / (1 - u)) := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  rw [Real.log_div h1pu.ne' h1mu.ne']
  set f : ℝ → ℝ := fun t => Real.log (1 + t) - Real.log (1 - t) - 2 * t
  have hfDeriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * t ^ 2 / ((1 + t) * (1 - t))) t := by
    intro t ht
    have hpt : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
    have hmt : (1 : ℝ) - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h := ((hasDerivAt_id t).const_add (1 : ℝ)).log hpt
      simpa using h
    have hd2 : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have h := ((hasDerivAt_id t).const_sub (1 : ℝ)).log hmt
      simpa [div_eq_mul_inv] using h
    have hd3 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hcomb := (hd1.sub hd2).sub hd3
    convert hcomb using 1
    field_simp [hpt, hmt]
    ring
  have hmono : MonotoneOn f (Set.Icc (0 : ℝ) u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hfDeriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hfDeriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have hmem : t ∈ Set.Icc (0 : ℝ) u := interior_subset ht
      rw [(hfDeriv t hmem).deriv]
      have h1 : 0 < (1 + t) * (1 - t) := mul_pos (by linarith [hmem.1]) (by linarith [hmem.2])
      exact div_nonneg (by positivity) h1.le
  have h0 : f 0 ≤ f u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by simp [f]
  dsimp only [f] at h0
  linarith

private lemma gammaStirlingSIS_succ_le {x : ℝ} (hx : 0 < x) :
    gammaStirlingSIS (x + 1) ≤ gammaStirlingSIS x := by
  have hx1 : 0 < x + 1 := by linarith
  have hpos1 := gammaStirlingSIS_pos hx1
  have hpos0 := gammaStirlingSIS_pos hx
  rw [← Real.log_le_log_iff hpos1 hpos0]
  have hlog : ∀ y : ℝ, 0 < y →
      Real.log (gammaStirlingSIS y) =
        Real.log (Real.Gamma (y + 1)) - Real.log (2 * y) / 2 - y * (Real.log y - 1) := by
    intro y hy
    unfold gammaStirlingSIS
    have hG : 0 < Real.Gamma (y + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hS : 0 < Real.sqrt (2 * y) := Real.sqrt_pos.mpr (by linarith)
    have hR : 0 < (y / Real.exp 1) ^ y := Real.rpow_pos_of_pos (div_pos hy (Real.exp_pos 1)) y
    rw [Real.log_div hG.ne' (mul_pos hS hR).ne', Real.log_mul hS.ne' hR.ne',
        Real.log_sqrt (by linarith), Real.log_rpow (div_pos hy (Real.exp_pos 1)),
        Real.log_div hy.ne' (Real.exp_pos 1).ne', Real.log_exp]
    ring
  rw [hlog (x + 1) hx1, hlog x hx]
  have hGsucc : Real.Gamma (x + 1 + 1) = (x + 1) * Real.Gamma (x + 1) :=
    Real.Gamma_add_one hx1.ne'
  rw [hGsucc, Real.log_mul hx1.ne' (Real.Gamma_pos_of_pos hx1).ne',
      Real.log_mul (by norm_num) hx1.ne', Real.log_mul (by norm_num) hx.ne']
  set u : ℝ := 1 / (2 * x + 1)
  have hu0 : 0 ≤ u := by dsimp only [u]; positivity
  have hu1 : u < 1 := by dsimp only [u]; rw [div_lt_one (by linarith)]; linarith
  have hdiv : (1 + u) / (1 - u) = (x + 1) / x := by
    dsimp only [u]
    have h2x1 : 2 * x + 1 ≠ 0 := by linarith
    field_simp [h2x1, hx.ne']
    ring
  have hineq := two_mul_le_log_div_one_sub hu0 hu1
  rw [hdiv, Real.log_div hx1.ne' hx.ne'] at hineq
  have hmul : 1 ≤ (x + 1 / 2) * (Real.log (x + 1) - Real.log x) := by
    have h2x1Pos : 0 < 2 * x + 1 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hineq (show 0 ≤ x + 1 / 2 by linarith)
    have h2 : (x + 1 / 2) * (2 * u) = 1 := by
      dsimp only [u]; field_simp [h2x1Pos.ne']
    linarith
  linarith

private lemma gammaStirlingSIS_nat_add_half_eq (m : ℕ) (hm : 1 ≤ m) :
    gammaStirlingSIS ((m : ℝ) + 1 / 2) =
      (Stirling.stirlingSeq (2 * m) / Stirling.stirlingSeq m) * Real.sqrt Real.pi *
        Real.exp (1 / 2) / (1 + (1 / 2 : ℝ) / (m : ℝ)) ^ m := by
  have hmPos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1Pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
  have hmHalfPos : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith
  have hdup := Real.Gamma_mul_Gamma_add_half_of_pos hm1Pos
  have h2s : 2 * ((m : ℝ) + 1) = ((2 * m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  have hG1 : Real.Gamma ((m : ℝ) + 1) = (m.factorial : ℝ) := Real.Gamma_nat_eq_factorial m
  have hG2 : Real.Gamma (2 * ((m : ℝ) + 1)) = ((2 * m + 1).factorial : ℝ) := by
    rw [h2s, Real.Gamma_nat_eq_factorial]
  have hfacmPos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hGamma : Real.Gamma ((m : ℝ) + 1 / 2 + 1) =
      ((2 * m).factorial : ℝ) * ((m : ℝ) + 1 / 2) * Real.sqrt Real.pi / ((4 : ℝ) ^ m * (m.factorial : ℝ)) := by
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
    have h4ne : (4 : ℝ) ^ m ≠ 0 := by positivity
    field_simp [hfacmPos.ne', h4ne]
  unfold gammaStirlingSIS Stirling.stirlingSeq
  rw [hGamma]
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

private lemma sqrt_pi_le_gammaStirlingSIS_half {beta : ℕ} (hb : 2 ≤ beta) :
    Real.sqrt Real.pi ≤ gammaStirlingSIS ((beta : ℝ) / 2) := by
  set x : ℝ := (beta : ℝ) / 2
  have hxPos : 0 < x := by dsimp only [x]; positivity
  have hanti : ∀ m : ℕ, gammaStirlingSIS (x + (m : ℝ)) ≤ gammaStirlingSIS x := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      have hstep := gammaStirlingSIS_succ_le (x := x + (k : ℝ)) (by positivity)
      have hadd : x + ((k + 1 : ℕ) : ℝ) = (x + (k : ℝ)) + 1 := by push_cast; ring
      rw [hadd]
      exact le_trans hstep ih
  rcases Nat.even_or_odd beta with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hxEq : x = (k : ℝ) := by dsimp only [x]; push_cast; ring
    have hkNe : k ≠ 0 := by omega
    have hgs : gammaStirlingSIS (k : ℝ) = Stirling.stirlingSeq k := by
      unfold gammaStirlingSIS Stirling.stirlingSeq
      rw [Real.Gamma_nat_eq_factorial, Real.rpow_natCast]
    rw [hxEq, hgs]
    exact Stirling.sqrt_pi_le_stirlingSeq hkNe
  · have hk1 : 1 ≤ k := by omega
    have hxEq : x = (k : ℝ) + 1 / 2 := by dsimp only [x]; push_cast; ring
    have hsqPiPos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have htendAdd : Filter.Tendsto (fun m : ℕ => k + m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by omega⟩
    have htendMul2 : Filter.Tendsto (fun m : ℕ => 2 * m) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_atTop.mpr fun N => ⟨N, fun m hm => by omega⟩
    have hst1 : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (k + m))
        Filter.atTop (nhds (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp htendAdd
    have hst2 : Filter.Tendsto (fun m : ℕ => Stirling.stirlingSeq (2 * (k + m)))
        Filter.atTop (nhds (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp (htendMul2.comp htendAdd)
    have hexpBase : Filter.Tendsto (fun n : ℕ => (1 + (1 / 2 : ℝ) / (n : ℝ)) ^ n)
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
            field_simp [hnPos.ne', htPos.ne']; ring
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
        (fun m : ℕ => (1 + (1 / 2 : ℝ) / ((k + m : ℕ) : ℝ)) ^ (k + m))
        Filter.atTop (nhds (Real.exp (1 / 2))) :=
      hexpBase.comp htendAdd
    have hcomb : Filter.Tendsto
        (fun m : ℕ =>
          (Stirling.stirlingSeq (2 * (k + m)) / Stirling.stirlingSeq (k + m)) *
            Real.sqrt Real.pi * Real.exp (1 / 2) /
            (1 + (1 / 2 : ℝ) / ((k + m : ℕ) : ℝ)) ^ (k + m))
        Filter.atTop
        (nhds (((Real.sqrt Real.pi / Real.sqrt Real.pi) * Real.sqrt Real.pi *
          Real.exp (1 / 2)) / Real.exp (1 / 2))) :=
      (((hst2.div hst1 hsqPiPos.ne').mul_const _).mul_const _).div hexp (Real.exp_pos _).ne'
    have hlim : (((Real.sqrt Real.pi / Real.sqrt Real.pi) * Real.sqrt Real.pi *
        Real.exp (1 / 2)) / Real.exp (1 / 2)) = Real.sqrt Real.pi := by
      field_simp [hsqPiPos.ne', (Real.exp_pos _).ne']
    rw [hlim] at hcomb
    have htend : Filter.Tendsto (fun m : ℕ => gammaStirlingSIS (x + (m : ℝ)))
        Filter.atTop (nhds (Real.sqrt Real.pi)) := by
      refine hcomb.congr' (Filter.Eventually.of_forall fun m => ?_)
      dsimp only
      have hadd : x + (m : ℝ) = ((k + m : ℕ) : ℝ) + 1 / 2 := by rw [hxEq]; push_cast; ring
      rw [hadd, gammaStirlingSIS_nat_add_half_eq (k + m) (by omega)]
    exact le_of_tendsto htend (Filter.Eventually.of_forall hanti)

private lemma logDeltaReal_le_logGH0_div {beta : ℕ} (hb : 49 ≤ beta) :
    logDeltaReal beta ≤ logGHReal beta 0 / ((beta - 1 : ℕ) : ℝ) := by
  have hb41 : ¬ beta ≤ 40 := by omega
  have hb49 : ¬ beta < 49 := by omega
  have hbNe : beta ≠ 0 := by omega
  have hbPos : (0 : ℝ) < (beta : ℝ) := by exact_mod_cast (show 0 < beta by omega)
  have hbm1Pos : (0 : ℝ) < ((beta - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < beta - 1 by omega)
  set x : ℝ := (beta : ℝ) / 2
  have hxPos : 0 < x := by dsimp only [x]; positivity
  have hst := sqrt_pi_le_gammaStirlingSIS_half (by omega : 2 ≤ beta)
  unfold gammaStirlingSIS at hst
  have hdenPos : 0 < Real.sqrt (2 * x) * (x / Real.exp 1) ^ x :=
    mul_pos (Real.sqrt_pos.mpr (by linarith))
      (Real.rpow_pos_of_pos (div_pos hxPos (Real.exp_pos 1)) x)
  have hGge : Real.sqrt Real.pi * (Real.sqrt (2 * x) * (x / Real.exp 1) ^ x) ≤
      Real.Gamma (x + 1) := (le_div_iff₀ hdenPos).mp hst
  have hprodPos : 0 < Real.sqrt Real.pi * (Real.sqrt (2 * x) * (x / Real.exp 1) ^ x) :=
    mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hdenPos
  have hlogG := Real.log_le_log hprodPos hGge
  have h2xEq : 2 * x = (beta : ℝ) := by dsimp only [x]; ring
  have hlhsEq :
      Real.log (Real.sqrt Real.pi * (Real.sqrt (2 * x) * (x / Real.exp 1) ^ x)) =
        (1 / 2 : ℝ) * Real.log (Real.pi * (beta : ℝ)) +
          ((beta : ℝ) / 2) * (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) + Real.log Real.pi) := by
    rw [Real.log_mul (Real.sqrt_pos.mpr Real.pi_pos).ne' hdenPos.ne',
        Real.log_mul (Real.sqrt_pos.mpr (by linarith)).ne'
          (Real.rpow_pos_of_pos (div_pos hxPos (Real.exp_pos 1)) x).ne',
        Real.log_sqrt Real.pi_pos.le, Real.log_sqrt (by linarith),
        Real.log_rpow (div_pos hxPos (Real.exp_pos 1)),
        Real.log_mul Real.pi_pos.ne' hbPos.ne', h2xEq]
    have hxe : x / Real.exp 1 = ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) * Real.pi := by
      dsimp only [x]; field_simp [Real.pi_pos.ne', (Real.exp_pos 1).ne']
    rw [hxe, Real.log_mul (div_pos hbPos (by positivity)).ne' Real.pi_pos.ne']
    dsimp only [x]; ring
  rw [hlhsEq] at hlogG
  unfold logDeltaReal logGHReal ballLogVolReal
  rw [ite_eq_right hb41, ite_eq_right hbNe, ite_eq_right hb49]
  rw [div_le_div_iff₀ (by positivity) hbm1Pos]
  have hsub : 0 - (((beta : ℝ) / 2) * Real.log Real.pi - Real.log (Real.Gamma ((beta : ℝ) / 2 + 1))) =
      Real.log (Real.Gamma (x + 1)) - ((beta : ℝ) / 2) * Real.log Real.pi := by
    dsimp only [x]; ring
  rw [hsub]
  have hdivLe : (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
      Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ)) / 2 ≤
      (Real.log (Real.Gamma (x + 1)) - ((beta : ℝ) / 2) * Real.log Real.pi) / (beta : ℝ) := by
    rw [le_div_iff₀ hbPos]
    have hmul : (Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
        Real.log (Real.pi * (beta : ℝ)) / (beta : ℝ)) / 2 * (beta : ℝ) =
        ((beta : ℝ) / 2) * Real.log ((beta : ℝ) / (2 * Real.pi * Real.exp 1)) +
          (1 / 2 : ℝ) * Real.log (Real.pi * (beta : ℝ)) := by
      field_simp [hbPos.ne']
    linarith
  nlinarith

private lemma two_mul_logDeltaReal_le_zgsaSlopeReal {beta : ℕ} (hb : 2 ≤ beta) :
    2 * logDeltaReal beta ≤ zgsaSlopeReal beta := by
  unfold zgsaSlopeReal
  by_cases h60 : beta ≤ 60
  · rw [ite_eq_left h60]
    have hcheck : (List.range' 2 59).all (fun b =>
        decide (2 * (logDeltaInterval b 16).hi ≤ Simulator.smallSlopeT8 b)) = true := by
      decide +kernel
    have hmem : beta ∈ List.range' 2 59 := List.mem_range'.mpr ⟨beta - 2, by omega, by omega⟩
    have hq : 2 * (logDeltaInterval beta 16).hi ≤ Simulator.smallSlopeT8 beta :=
      of_decide_eq_true (List.all_eq_true.mp hcheck beta hmem)
    have hC := logDeltaInterval_contains beta 16 (by omega)
    have hR : ((2 * (logDeltaInterval beta 16).hi : ℚ) : ℝ) ≤ (Simulator.smallSlopeT8 beta : ℝ) := by
      exact_mod_cast hq
    push_cast at hR
    linarith [hC.2]
  · rw [ite_eq_right h60]
    by_cases h70 : beta ≤ 70
    · rw [ite_eq_left h70]
      by_cases hEq70 : beta = 70
      · subst hEq70
        have h := logDeltaReal_le_logGH0_div (beta := 70) (by omega)
        norm_num at h ⊢
        linarith
      · have hcheck : (List.range' 61 9).all (fun b =>
            decide (20 * (logDeltaInterval b 16).hi ≤
              (Interval.ofNat (70 - b)).lo * Simulator.smallSlopeT8 60 +
                (Interval.ofNat (b - 60)).lo * (2 * (logDeltaInterval 70 16).lo))) = true := by
          decide +kernel
        have hmem : beta ∈ List.range' 61 9 := List.mem_range'.mpr ⟨beta - 61, by omega, by omega⟩
        have hq : 20 * (logDeltaInterval beta 16).hi ≤
            (Interval.ofNat (70 - beta)).lo * Simulator.smallSlopeT8 60 +
              (Interval.ofNat (beta - 60)).lo * (2 * (logDeltaInterval 70 16).lo) :=
          of_decide_eq_true (List.all_eq_true.mp hcheck beta hmem)
        have hC := logDeltaInterval_contains beta 16 (by omega)
        have hC70 := logDeltaInterval_contains 70 16 (by omega)
        have hst70 : logDeltaReal 70 ≤ logGHReal 70 0 / 69 := by
          simpa using logDeltaReal_le_logGH0_div (beta := 70) (by omega)
        have hR : ((20 * (logDeltaInterval beta 16).hi : ℚ) : ℝ) ≤
            (((Interval.ofNat (70 - beta)).lo * Simulator.smallSlopeT8 60 +
              (Interval.ofNat (beta - 60)).lo * (2 * (logDeltaInterval 70 16).lo) : ℚ) : ℝ) :=
          Rat.cast_le.mpr hq
        simp only [Interval.ofNat, Interval.point] at hR
        push_cast at hR
        dsimp only
        have hsum10 : ((70 - beta : ℕ) : ℝ) + ((beta - 60 : ℕ) : ℝ) = 10 := by
          have : (70 - beta) + (beta - 60) = 10 := by omega
          exact_mod_cast this
        have h1mr : 1 - ((70 - beta : ℕ) : ℝ) / 10 = ((beta - 60 : ℕ) : ℝ) / 10 := by linarith
        rw [h1mr]
        have hbm60Nn : (0 : ℝ) ≤ ((beta - 60 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith [hC.2, hC70.1, hst70]
    · rw [ite_eq_right h70]
      have h := logDeltaReal_le_logGH0_div (beta := beta) (by omega)
      linarith

/-- For EVERY `q ≥ 2` and EVERY `β ≥ 2`, the GSA-based leading `q`-vector lower bound
`sisLargeNormMinNQReal n q β` is unconditionally `≤ zgsaNQReal n q β` (because
`2 · logDeltaReal β ≤ zgsaSlopeReal β` across all `β ≥ 2` via exact `smallSlopeT8` table
checks on `β ≤ 70` and Stirling's inequality on `β > 70`)! -/
theorem sisLargeNormMinNQReal_le_zgsaNQReal {n q beta : ℕ} (hq : 2 ≤ q) (hb : 2 ≤ beta) :
    sisLargeNormMinNQReal n q beta ≤ zgsaNQReal n q beta := by
  have hslope := two_mul_logDeltaReal_le_zgsaSlopeReal hb
  have hlogDPos : 0 < logDeltaReal beta := logDeltaReal_pos beta
  have hslopePos : 0 < zgsaSlopeReal beta := by linarith
  have hlogQNn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
  have hdiv : Real.log (q : ℝ) / (2 * zgsaSlopeReal beta) ≤
      Real.log (q : ℝ) / (4 * logDeltaReal beta) :=
    div_le_div_of_nonneg_left hlogQNn (by linarith) (by linarith)
  have hfl : ⌊Real.log (q : ℝ) / (2 * zgsaSlopeReal beta) + 1 / 2⌋ ≤
      ⌊Real.log (q : ℝ) / (4 * logDeltaReal beta) + 1 / 2⌋ :=
    Int.floor_mono (by linarith)
  have htoNat : Int.toNat ⌊Real.log (q : ℝ) / (2 * zgsaSlopeReal beta) + 1 / 2⌋ ≤
      Int.toNat ⌊Real.log (q : ℝ) / (4 * logDeltaReal beta) + 1 / 2⌋ := by omega
  unfold sisLargeNormMinNQReal zgsaNQReal
  omega

/-- **Direct ZGSA Corollary of `certifyLargeNormUnbounded_sound`**:
Whenever `certifyLargeNormUnbounded params model targetBits targetProb blockStep prec = true`,
for EVERY `β ∈ [2, params.effectiveM]`, `(targetBits : ℝ)` directly lower-bounds the Large-Norm
(`CRYPTO 2023`) lifting attack cost evaluated at the exact ZGSA `q`-plateau count
`nQ = zgsaNQReal params.n params.q β`! -/
theorem certifyLargeNormUnbounded_zgsa_sound {params : SISParams} [NeZero params.q]
    {model : RedCostModel} {targetBits targetProb : ℚ} {blockStep prec : ℕ}
    (hcert : certifyLargeNormUnbounded params model targetBits targetProb blockStep prec = true) :
    ∀ beta : ℕ, 2 ≤ beta → beta ≤ params.effectiveM →
      (targetBits : ℝ) ≤
        log2LargeNormCostReal model params.q params.effectiveM
          (params.lengthBound : ℝ) (targetProb : ℝ) beta
          (zgsaNQReal params.n params.q beta) := by
  intro beta hb2 hbm
  have hq2 : 2 ≤ params.q := by
    unfold certifyLargeNormUnbounded at hcert
    dsimp only at hcert
    by_cases hbad : params.n == 0 || params.q < 2 || params.lengthBound ≤ (params.q : ℚ) ||
        params.effectiveM ≤ params.n || targetProb ≤ 0 || targetProb ≥ 1 || prec < 10
    · rw [ite_eq_left hbad] at hcert; simp at hcert
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_lt, not_le] at hbad
      exact hbad.1.1.1.1.1.2
  exact certifyLargeNormUnbounded_sound hcert beta (zgsaNQReal params.n params.q beta) hb2 hbm
    (sisLargeNormMinNQReal_le_zgsaNQReal hq2 hb2)

/-! ### 6. Real `[Dilithium21]` LGSA `ℓ_∞`-SIS Model & Soundness of `certifyInfinityLGSAUnbounded` -/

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

private lemma ratCeil_sub_one_lt_real (r : ℚ) : (ratCeil r : ℝ) - 1 < (r : ℝ) := by
  have hpos : (0 : ℤ) < (r.den : ℤ) := Int.natCast_pos.mpr r.pos
  have hmul := Int.mul_fdiv_add_fmod (-r.num) (r.den : ℤ)
  have hmod := Int.fmod_lt_of_pos (-r.num) hpos
  have hq : (ratCeil r : ℚ) - 1 < r := by
    unfold ratCeil
    conv_rhs => rw [← Rat.num_div_den r]
    rw [lt_div_iff₀ (show (0 : ℚ) < (r.den : ℚ) by exact_mod_cast r.pos)]
    exact_mod_cast (by nlinarith : (-Int.fdiv (-r.num) (r.den : ℤ) - 1) * (r.den : ℤ) < r.num)
  exact_mod_cast hq

private lemma ratCeil_toNat_le_natCeil {r : ℚ} {x : ℝ} (h : (r : ℝ) ≤ x) :
    (ratCeil r).toNat ≤ Nat.ceil x := by
  by_cases hle0 : ratCeil r ≤ 0
  · rw [Int.toNat_of_nonpos hle0]; exact Nat.zero_le _
  · push Not at hle0
    have hlt : ((ratCeil r).toNat : ℝ) - 1 < x := by
      have hcast : ((ratCeil r).toNat : ℝ) = (ratCeil r : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hle0.le
      rw [hcast]
      exact lt_of_lt_of_le (ratCeil_sub_one_lt_real r) h
    have hceil := Nat.le_ceil x
    have hltNat : (ratCeil r).toNat < Nat.ceil x + 1 := by
      have : ((ratCeil r).toNat : ℝ) < ((Nat.ceil x + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega

private lemma natCeil_le_ratCeil_toNat {x : ℝ} {r : ℚ} (h : x ≤ (r : ℝ)) :
    Nat.ceil x ≤ (ratCeil r).toNat := by
  apply Nat.ceil_le.mpr
  have h1 : (r : ℝ) ≤ (ratCeil r : ℝ) := by exact_mod_cast le_ratCeil r
  have h2 : (ratCeil r : ℝ) ≤ ((ratCeil r).toNat : ℝ) := by exact_mod_cast Int.self_le_toNat (ratCeil r)
  linarith

/-- Exact `[Dilithium21]` LGSA GSA-ramp length `numGsa ∈ [1, d']`:
`max 1 (min d' ⌈(-1 + √(1 + 4 n ln q / ln δ_β)) / 2⌉)`, matching `lgsaProfileFloat` and
`simulator.py: LGSA` (the smallest `k ≥ 1` with `k(k + 1) ln δ_β ≥ n ln q`, capped at `d'`). -/
def lgsaNumGsaReal (n q beta d' : ℕ) : ℕ :=
  max 1 (min d' (Nat.ceil ((-1 + Real.sqrt (1 + 4 * (n : ℝ) * Real.log (q : ℝ) / logDeltaReal beta)) / 2)))

/-- Exact `[Dilithium21]` LGSA Gram-Schmidt log-profile `ℓ_i = ln ‖b_i*‖` (`0 ≤ i < d'`):
`numGsa` leading GSA vectors of slope `-2 ln δ_β` preserving total log-volume `n ln q`,
followed by `d' - numGsa` free Zone-III `1`-vectors (`ℓ_i = 0`). -/
def lgsaLogNormAtReal (n q beta d' i : ℕ) : ℝ :=
  let k := lgsaNumGsaReal n q beta d'
  if i < k then
    ((k - 1 : ℕ) : ℝ) * logDeltaReal beta - 2 * (i : ℝ) * logDeltaReal beta +
      ((n : ℝ) * Real.log (q : ℝ)) / (k : ℝ)
  else 0

/-- Exact `[Dilithium21]` LGSA leading vector log-norm `ℓ_0`:
`(numGsa - 1) · ln δ_β + (n · ln q) / numGsa`. -/
def lgsaLogNorm0Real (n q beta d' : ℕ) : ℝ :=
  let k := lgsaNumGsaReal n q beta d'
  ((k - 1 : ℕ) : ℝ) * logDeltaReal beta + ((n : ℝ) * Real.log (q : ℝ)) / (k : ℝ)

/-- Active Gaussian coordinate count `gaussCoords = min d' (max numGsa β)` in `[Dilithium21]` LGSA
(dropping the `d' - gaussCoords` free trailing Zone-III `1`-vectors). -/
def lgsaGaussCoordsReal (n q beta d' : ℕ) : ℕ :=
  min d' (max (lgsaNumGsaReal n q beta d') beta)

/-- Exact `[Dilithium21]` L-shape volume conservation:
the `numGsa` leading GSA vectors plus `d - numGsa` trailing Zone-III `1`-vectors (`0` log-norm)
sum identically to `n · ln q`! -/
theorem lgsa_qary_volume_conservation {n q beta d : ℕ} (hd : 1 ≤ d) :
    ∑ i ∈ Finset.range d, lgsaLogNormAtReal n q beta d i = (n : ℝ) * Real.log (q : ℝ) := by
  set k := lgsaNumGsaReal n q beta d
  have hk1 : 1 ≤ k := le_max_left _ _
  have hkd : k ≤ d := by
    dsimp only [k, lgsaNumGsaReal]
    exact max_le hd (min_le_left _ _)
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hsplit : ∑ i ∈ Finset.range d, lgsaLogNormAtReal n q beta d i =
      ∑ i ∈ Finset.range k,
        (((k - 1 : ℕ) : ℝ) * logDeltaReal beta - 2 * (i : ℝ) * logDeltaReal beta +
          ((n : ℝ) * Real.log (q : ℝ)) / (k : ℝ)) := by
    rw [← Finset.sum_range_add_sum_Ico _ hkd]
    have hzero : ∑ i ∈ Finset.Ico k d, lgsaLogNormAtReal n q beta d i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have hge : ¬ i < k := by have := (Finset.mem_Ico.mp hi).1; omega
      simp [lgsaLogNormAtReal, k, hge]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl
    intro i hi
    have hlt : i < k := Finset.mem_range.mp hi
    simp [lgsaLogNormAtReal, k, hlt]
  rw [hsplit]
  have hsumIdx : 2 * ∑ i ∈ Finset.range k, (i : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have hnat : 2 * ∑ i ∈ Finset.range k, i = k * (k - 1) := by
      have := Finset.sum_range_id_mul_two k
      omega
    have hcast : ((2 * ∑ i ∈ Finset.range k, i : ℕ) : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    simpa [Nat.cast_sum] using hcast
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  have h2 : 2 * (∑ i ∈ Finset.range k, (i : ℝ)) * logDeltaReal beta =
      (k : ℝ) * (((k - 1 : ℕ) : ℝ) * logDeltaReal beta) := by
    calc 2 * (∑ i ∈ Finset.range k, (i : ℝ)) * logDeltaReal beta
        = (2 * ∑ i ∈ Finset.range k, (i : ℝ)) * logDeltaReal beta := by ring
      _ = ((k : ℝ) * ((k - 1 : ℕ) : ℝ)) * logDeltaReal beta := by rw [hsumIdx]
      _ = (k : ℝ) * (((k - 1 : ℕ) : ℝ) * logDeltaReal beta) := by ring
  have h3 : (k : ℝ) * (((n : ℝ) * Real.log (q : ℝ)) / (k : ℝ)) = (n : ℝ) * Real.log (q : ℝ) :=
    mul_div_cancel₀ _ hkPos.ne'
  linarith

/-- Real `[Dilithium21]` LGSA per-coordinate Gaussian hit probability
`erf(B · √(gaussCoords / 2) / exp(lgsaLogNorm0Real))` across the `gaussCoords` active coordinates. -/
def sisInfLGSACoordProbReal (n q : ℕ) (lengthBound : ℝ) (beta d' : ℕ) : ℝ :=
  let g := lgsaGaussCoordsReal n q beta d'
  erfReal (lengthBound * Real.sqrt ((g : ℝ) / 2) / Real.exp (lgsaLogNorm0Real n q beta d'))

/-- Real `log₂` expected solutions for `[Dilithium21]` LGSA `ℓ_∞`-SIS:
only the `gaussCoords = min d' (max numGsa β)` non-trivial coordinates incur the Gaussian `erf`
penalty (the remaining `d' - gaussCoords` trailing `1`-vectors are free Zone-III coordinates),
with sieve pool `N ≤ 2^{sievePoolExpReal(model) · β}`. -/
def log2InfLGSAExpSolReal (model : RedCostModel) (n q : ℕ) (lengthBound : ℝ) (beta d' : ℕ) : ℝ :=
  let g := lgsaGaussCoordsReal n q beta d'
  min 0 ((g : ℝ) * (Real.log (sisInfLGSACoordProbReal n q lengthBound beta d') / Real.log 2) +
    sievePoolExpReal model * (beta : ℝ))

/-- Total real `log₂` attack cost for `ℓ_∞`-SIS under the `[Dilithium21]` LGSA profile. -/
def log2InfLGSACostReal (model : RedCostModel) (n q : ℕ) (lengthBound targetProb : ℝ)
    (beta d' : ℕ) : ℝ :=
  log2CostReal model beta d' +
    sisRepLowerLog2Real targetProb (log2InfLGSAExpSolReal model n q lengthBound beta d')

private theorem sisInfLGSABoxCostLower_sound {n q bLo bHi dLo dHi beta d' prec : ℕ}
    {logQ : Interval} {lenBound targetProb targetProbLog2Lo : ℚ}
    {model : RedCostModel}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hloB : bLo ≤ beta) (hhiB : beta ≤ bHi) (hloD : dLo ≤ d') (hhiD : d' ≤ dHi)
    (hdLoPos : 1 ≤ dLo) :
    ((sisInfLGSABoxCostLower n logQ lenBound targetProbLog2Lo model bLo bHi dLo dHi prec : ℚ) : ℝ) ≤
      log2InfLGSACostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold sisInfLGSABoxCostLower
  dsimp only
  set bkzLo : ℚ := if 40 ≤ bLo then model.unboundedCostBlockLower bLo bHi dLo prec else 0
  have hbkzSound : (bkzLo : ℝ) ≤ log2CostReal model beta d' := by
    dsimp only [bkzLo]
    split_ifs with h40
    · exact unboundedCostBlockLower_sound model h40 hloB hhiB hloD
    · exact_mod_cast log2CostReal_nonneg_all model beta d'
  have hbase : (bkzLo : ℝ) ≤ log2InfLGSACostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
    unfold log2InfLGSACostReal sisRepLowerLog2Real
    exact le_add_of_le_of_nonneg hbkzSound (le_max_left _ _)
  set logDI := sisLogDeltaBlock bLo bHi prec
  by_cases hguard : (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0) || (dLo == 0) || decide (dHi < dLo)) = true
  · rw [ite_eq_left hguard]; exact hbase
  rw [ite_eq_right hguard]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or, not_le, not_lt] at hguard
  rcases hguard with ⟨⟨⟨hlogDLoPos, hlogQLoPos⟩, _⟩, _⟩
  have hlogDC : logDI.Contains (logDeltaReal beta) := sisLogDeltaBlock_contains hloB hhiB hprec
  have hlogDPos : 0 < logDeltaReal beta := lt_of_lt_of_le (by exact_mod_cast hlogDLoPos) hlogDC.1
  have hlogDHiPos : (0 : ℚ) < logDI.hi := lt_of_lt_of_le hlogDLoPos (by exact_mod_cast le_trans hlogDC.1 hlogDC.2)
  have hlogQPos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (by exact_mod_cast hlogQLoPos) hlogQ.1
  set uLo : ℚ := 1 + 4 * (n : ℚ) * logQ.lo / logDI.hi
  set uHi : ℚ := 1 + 4 * (n : ℚ) * logQ.hi / logDI.lo
  set uReal : ℝ := 1 + 4 * (n : ℝ) * Real.log (q : ℝ) / logDeltaReal beta
  have huLoNn : 0 ≤ uLo := by dsimp only [uLo]; positivity
  have huHiNn : 0 ≤ uHi := by
    have hlogQHiNn : (0 : ℚ) ≤ logQ.hi := by
      have : (0 : ℝ) ≤ (logQ.hi : ℝ) := le_trans hlogQPos.le hlogQ.2
      exact_mod_cast this
    dsimp only [uHi]; positivity
  have huLoLe : (uLo : ℝ) ≤ uReal := by
    dsimp only [uLo, uReal]; push_cast
    have hnum : 4 * (n : ℝ) * (logQ.lo : ℝ) ≤ 4 * (n : ℝ) * Real.log (q : ℝ) :=
      mul_le_mul_of_nonneg_left hlogQ.1 (by positivity)
    have hdiv : 4 * (n : ℝ) * (logQ.lo : ℝ) / (logDI.hi : ℝ) ≤
        4 * (n : ℝ) * Real.log (q : ℝ) / logDeltaReal beta := by
      calc 4 * (n : ℝ) * (logQ.lo : ℝ) / (logDI.hi : ℝ)
          ≤ 4 * (n : ℝ) * (logQ.lo : ℝ) / logDeltaReal beta :=
            div_le_div_of_nonneg_left (by positivity) hlogDPos hlogDC.2
        _ ≤ 4 * (n : ℝ) * Real.log (q : ℝ) / logDeltaReal beta :=
            div_le_div_of_nonneg_right hnum hlogDPos.le
    linarith
  have huHiGe : uReal ≤ (uHi : ℝ) := by
    dsimp only [uHi, uReal]; push_cast
    have hnum : 4 * (n : ℝ) * Real.log (q : ℝ) ≤ 4 * (n : ℝ) * (logQ.hi : ℝ) :=
      mul_le_mul_of_nonneg_left hlogQ.2 (by positivity)
    have hdiv : 4 * (n : ℝ) * Real.log (q : ℝ) / logDeltaReal beta ≤
        4 * (n : ℝ) * (logQ.hi : ℝ) / (logDI.lo : ℝ) := by
      calc 4 * (n : ℝ) * Real.log (q : ℝ) / logDeltaReal beta
          ≤ 4 * (n : ℝ) * Real.log (q : ℝ) / (logDI.lo : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hlogDLoPos) hlogDC.1
        _ ≤ 4 * (n : ℝ) * (logQ.hi : ℝ) / (logDI.lo : ℝ) :=
            div_le_div_of_nonneg_right hnum (by exact_mod_cast hlogDLoPos.le)
    linarith
  have hsqLoC := sqrtRat_contains uLo huLoNn prec
  have hsqHiC := sqrtRat_contains uHi huHiNn prec
  have hsqLoLe : ((sqrtRat uLo prec).lo : ℝ) ≤ Real.sqrt uReal :=
    le_trans hsqLoC.1 (Real.sqrt_le_sqrt huLoLe)
  have hsqHiGe : Real.sqrt uReal ≤ ((sqrtRat uHi prec).hi : ℝ) :=
    le_trans (Real.sqrt_le_sqrt huHiGe) hsqHiC.2
  set kLo : ℕ := max 1 (ratCeil ((-1 + (sqrtRat uLo prec).lo) / 2)).toNat
  set kHi : ℕ := max 1 (ratCeil ((-1 + (sqrtRat uHi prec).hi) / 2)).toNat
  set numGsaLo : ℕ := max 1 (min dLo kLo)
  set numGsaHi : ℕ := max 1 (min dHi kHi)
  set numGsa : ℕ := lgsaNumGsaReal n q beta d'
  have hkLoLe : (ratCeil ((-1 + (sqrtRat uLo prec).lo) / 2)).toNat ≤
      Nat.ceil ((-1 + Real.sqrt uReal) / 2) :=
    ratCeil_toNat_le_natCeil (by push_cast; linarith)
  have hkHiGe : Nat.ceil ((-1 + Real.sqrt uReal) / 2) ≤
      (ratCeil ((-1 + (sqrtRat uHi prec).hi) / 2)).toNat :=
    natCeil_le_ratCeil_toNat (by push_cast; linarith)
  have hnumGsaLo : numGsaLo ≤ numGsa := by
    dsimp only [numGsaLo, kLo, numGsa, lgsaNumGsaReal]
    have hmin : min dLo (max 1 (ratCeil ((-1 + (sqrtRat uLo prec).lo) / 2)).toNat) ≤
        max 1 (min d' (Nat.ceil ((-1 + Real.sqrt uReal) / 2))) := by omega
    exact max_le (le_max_left _ _) hmin
  have hnumGsaHi : numGsa ≤ numGsaHi := by
    dsimp only [numGsaHi, kHi, numGsa, lgsaNumGsaReal]
    have hmin : min d' (Nat.ceil ((-1 + Real.sqrt uReal) / 2)) ≤
        min dHi (max 1 (ratCeil ((-1 + (sqrtRat uHi prec).hi) / 2)).toNat) := by omega
    exact max_le (le_max_left _ _) (le_trans hmin (le_max_right _ _))
  set gLo : ℕ := max 1 (min dLo (max numGsaLo bLo))
  set gHi : ℕ := max 1 (min dHi (max numGsaHi bHi))
  set gReal : ℕ := lgsaGaussCoordsReal n q beta d'
  have hgPos : 1 ≤ gReal := by
    dsimp only [gReal, lgsaGaussCoordsReal]
    have hk1 : 1 ≤ lgsaNumGsaReal n q beta d' := le_max_left _ _
    omega
  have hgLoLe : gLo ≤ gReal := by
    dsimp only [gLo, gReal, lgsaGaussCoordsReal]
    exact max_le hgPos (min_le_min hloD (max_le_max hnumGsaLo hloB))
  have hgHiGe : gReal ≤ gHi := by
    dsimp only [gHi, gReal, lgsaGaussCoordsReal]
    exact le_trans (min_le_min hhiD (max_le_max hnumGsaHi hhiB)) (le_max_right _ _)
  set prodLo : ℚ := (n : ℚ) * logQ.lo * logDI.lo
  set amgmLo : ℚ := 2 * (sqrtRat prodLo prec).lo - logDI.hi
  set boxLo : ℚ := ((numGsaLo - 1 : ℕ) : ℚ) * logDI.lo + ((n : ℚ) * logQ.lo) / (numGsaHi : ℚ)
  set logNormLo : ℚ := max amgmLo boxLo
  have hnormLo : (logNormLo : ℝ) ≤ lgsaLogNorm0Real n q beta d' := by
    dsimp only [logNormLo]; rw [Rat.cast_max]; apply max_le
    · have hprodNn : 0 ≤ prodLo := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hlogQLoPos.le) hlogDLoPos.le
      have hsqC := sqrtRat_contains prodLo hprodNn prec
      have hprodLe : (prodLo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) * logDeltaReal beta := by
        dsimp only [prodLo]; push_cast
        have h1 : (n : ℝ) * (logQ.lo : ℝ) ≤ (n : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)
        exact mul_le_mul h1 hlogDC.1 (by exact_mod_cast hlogDLoPos.le) (by positivity)
      have hsqLe : ((sqrtRat prodLo prec).lo : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (q : ℝ) * logDeltaReal beta) :=
        le_trans hsqC.1 (Real.sqrt_le_sqrt hprodLe)
      have hamgm := sis_euclidean_min_norm_ge (n := n) (show 1 ≤ numGsa by exact le_max_left 1 _)
        (show 1 ≤ q by omega) hlogDPos.le
      unfold lgsaLogNorm0Real
      dsimp only
      have hdivEq : ((n : ℝ) * Real.log (q : ℝ)) / (numGsa : ℝ) = ((n : ℝ) / (numGsa : ℝ)) * Real.log (q : ℝ) := by
        ring
      change (amgmLo : ℝ) ≤ ((numGsa - 1 : ℕ) : ℝ) * logDeltaReal beta + ((n : ℝ) * Real.log (q : ℝ)) / (numGsa : ℝ)
      rw [hdivEq]
      dsimp only [amgmLo]; push_cast
      linarith [hlogDC.2]
    · unfold lgsaLogNorm0Real
      dsimp only [boxLo]; push_cast
      have ht1 : ((numGsaLo - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) ≤ ((numGsa - 1 : ℕ) : ℝ) * logDeltaReal beta :=
        mul_le_mul (by exact_mod_cast Nat.sub_le_sub_right hnumGsaLo 1) hlogDC.1
          (by exact_mod_cast hlogDLoPos.le) (Nat.cast_nonneg _)
      have hnumGsaPosR : (0 : ℝ) < (numGsa : ℝ) := by
        exact_mod_cast (show 0 < numGsa by exact le_max_left 1 _)
      have ht2 : ((n : ℝ) * (logQ.lo : ℝ)) / (numGsaHi : ℝ) ≤
          ((n : ℝ) * Real.log (q : ℝ)) / (numGsa : ℝ) := by
        calc ((n : ℝ) * (logQ.lo : ℝ)) / (numGsaHi : ℝ)
            ≤ ((n : ℝ) * (logQ.lo : ℝ)) / (numGsa : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) hnumGsaPosR (by exact_mod_cast hnumGsaHi)
          _ ≤ ((n : ℝ) * Real.log (q : ℝ)) / (numGsa : ℝ) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlogQ.1 (Nat.cast_nonneg n)) hnumGsaPosR.le
      linarith
  set logBHi := (logRat lenBound prec).hi
  set halfLogHalfGHi := (logRat ((gHi : ℚ) / 2) prec).hi / 2
  set logXHi : ℚ := logBHi + halfLogHalfGHi - logNormLo
  by_cases hbig : logXHi ≥ 18 / 10
  · rw [ite_eq_left hbig]; exact hbase
  rw [ite_eq_right hbig]; push Not at hbig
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
  set xReal : ℝ := (lenBound : ℝ) * Real.sqrt ((gReal : ℝ) / 2) / Real.exp (lgsaLogNorm0Real n q beta d')
  have hxRealPos : 0 < xReal := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    have hgR : (0 : ℝ) < (gReal : ℝ) / 2 := by
      have : (0 : ℝ) < (gReal : ℝ) := by exact_mod_cast (show 0 < gReal by omega)
      linarith
    exact div_pos (mul_pos hlenR (Real.sqrt_pos.mpr hgR)) (Real.exp_pos _)
  have hlogXBound : |(logXClamped : ℝ)| ≤ 1000000 := by
    have h1 : (-100 : ℚ) ≤ logXClamped := le_max_left _ _
    have h2 : logXClamped ≤ 18 / 10 := max_le (by norm_num) hbig.le
    rw [abs_le]
    exact ⟨by exact_mod_cast (by linarith : (-1000000 : ℚ) ≤ logXClamped),
           by exact_mod_cast (by linarith : logXClamped ≤ 1000000)⟩
  have hexpC := expRat_contains logXClamped hlogXBound prec
  have hlogXRealLe : Real.log xReal ≤ (logXClamped : ℝ) := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    have hgHalfPos : (0 : ℝ) < (gReal : ℝ) / 2 := by
      have : (0 : ℝ) < (gReal : ℝ) := by exact_mod_cast (show 0 < gReal by omega)
      linarith
    have hxEq : Real.log xReal = Real.log (lenBound : ℝ) +
        Real.log ((gReal : ℝ) / 2) / 2 - lgsaLogNorm0Real n q beta d' := by
      dsimp only [xReal]
      rw [Real.log_div (mul_pos hlenR (Real.sqrt_pos.mpr hgHalfPos)).ne' (Real.exp_pos _).ne',
          Real.log_mul hlenR.ne' (Real.sqrt_pos.mpr hgHalfPos).ne',
          Real.log_sqrt hgHalfPos.le, Real.log_exp]
    have hlogBC := logRat_contains lenBound hlenPos prec
    have hgHiHalfPosQ : (0 : ℚ) < (gHi : ℚ) / 2 := by
      have : (0 : ℚ) < (gHi : ℚ) := by exact_mod_cast (show 0 < gHi by exact le_max_left 1 _)
      linarith
    have hlogGC := logRat_contains ((gHi : ℚ) / 2) hgHiHalfPosQ prec
    have hlogGLe : Real.log ((gReal : ℝ) / 2) ≤ ((logRat ((gHi : ℚ) / 2) prec).hi : ℝ) := by
      have hle : (gReal : ℝ) / 2 ≤ (gHi : ℝ) / 2 := by
        have : (gReal : ℝ) ≤ (gHi : ℝ) := by exact_mod_cast hgHiGe
        linarith
      exact le_trans (Real.log_le_log hgHalfPos hle) (by simpa using hlogGC.2)
    have hleXHi : Real.log xReal ≤ (logXHi : ℝ) := by
      rw [hxEq]; dsimp only [logXHi, logBHi, halfLogHalfGHi]; push_cast
      linarith [hlogBC.2, hnormLo]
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
  have herfRealPos : 0 < sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d' :=
    erfReal_pos_of_pos hxRealPos
  have hlog2C := (point_contains erfHi).log2 (by simpa [point] using herfPos) prec
  have hlog2Le : Real.log (sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2 ≤ (log2ErfHi : ℝ) :=
    le_trans (div_le_div_of_nonneg_right (Real.log_le_log herfRealPos herfLe) hln2Pos.le) hlog2C.2
  have hlog2Neg : (log2ErfHi : ℝ) < 0 := by exact_mod_cast hbadLog
  have hprodLe : (gReal : ℝ) * (Real.log (sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2) ≤
      (gLo : ℝ) * (log2ErfHi : ℝ) := by
    have hgLoR : (gLo : ℝ) ≤ (gReal : ℝ) := by exact_mod_cast hgLoLe
    calc (gReal : ℝ) * (Real.log (sisInfLGSACoordProbReal n q (lenBound : ℝ) beta d') / Real.log 2)
        ≤ (gReal : ℝ) * (log2ErfHi : ℝ) := mul_le_mul_of_nonneg_left hlog2Le (Nat.cast_nonneg gReal)
      _ ≤ (gLo : ℝ) * (log2ErfHi : ℝ) := by nlinarith
  have hbLe : sievePoolExpReal model * (beta : ℝ) ≤ sievePoolExpReal model * (bHi : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hhiB) (sievePoolExpReal_nonneg model)
  have hexpSolLe : log2InfLGSAExpSolReal model n q (lenBound : ℝ) beta d' ≤
      ((min 0 ((gLo : ℚ) * log2ErfHi + sievePoolExp model * (bHi : ℚ)) : ℚ) : ℝ) := by
    unfold log2InfLGSAExpSolReal sievePoolExpReal at hbLe ⊢
    rw [Rat.cast_min, Rat.cast_zero]
    exact min_le_min le_rfl (by push_cast; linarith)
  have hrepLe : ((max 0 (targetProbLog2Lo - min 0 ((gLo : ℚ) * log2ErfHi + sievePoolExp model * (bHi : ℚ))) : ℚ) : ℝ) ≤
      sisRepLowerLog2Real (targetProb : ℝ) (log2InfLGSAExpSolReal model n q (lenBound : ℝ) beta d') := by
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
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound) (hdLo1 : 1 ≤ dLo)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (htpLo : (targetProbLog2Lo : ℝ) ≤ Real.log (targetProb : ℝ) / Real.log 2)
    (hcert : checkInfLGSA2DBox n logQ lenBound targetProbLog2Lo model targetBits bLo bHi dLo dHi prec = true) :
    ∀ beta d' : ℕ, bLo ≤ beta → beta ≤ bHi → dLo ≤ d' → d' ≤ dHi → beta ≤ d' →
      (targetBits : ℝ) ≤ log2InfLGSACostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
  unfold checkInfLGSA2DBox at hcert
  have hgo : ∀ (k loB hiB loD hiD : ℕ), (hiB - loB) + (hiD - loD) = k → 1 ≤ loD →
      checkInfLGSA2DBox.go n logQ lenBound targetProbLog2Lo model targetBits prec loB hiB loD hiD = true →
      ∀ beta d' : ℕ, loB ≤ beta → beta ≤ hiB → loD ≤ d' → d' ≤ hiD → beta ≤ d' →
        (targetBits : ℝ) ≤ log2InfLGSACostReal model n q (lenBound : ℝ) (targetProb : ℝ) beta d' := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro loB hiB loD hiD hk hloD1 hok beta d' hloB hhiB hloD hhiD hbd
      have hnotEmpty : ¬ (loB > hiB ∨ loD > hiD ∨ hiD < loB) := by omega
      rw [checkInfLGSA2DBox.go] at hok
      rw [ite_eq_right hnotEmpty] at hok
      dsimp only at hok
      set effLoD := max loD loB
      have heffLo : effLoD ≤ d' := max_le hloD (le_trans hloB hbd)
      have hnotEmpty2 : ¬ (effLoD > hiD) := by omega
      rw [ite_eq_right hnotEmpty2] at hok
      set lb := sisInfLGSABoxCostLower n logQ lenBound targetProbLog2Lo model loB hiB effLoD hiD prec
      by_cases hlb : targetBits ≤ lb
      · have hlbR : (targetBits : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hlb
        exact le_trans hlbR
          (sisInfLGSABoxCostLower_sound hq hprec hlenPos hlogQ htpLo hloB hhiB heffLo hhiD (le_trans hloD1 (le_max_left _ _)))
      · rw [ite_eq_right hlb] at hok
        by_cases hsp : hiB - loB ≥ hiD - effLoD
        · rw [ite_eq_left hsp] at hok
          by_cases heqB : loB = hiB
          · rw [ite_eq_left heqB] at hok; simp at hok
          · rw [ite_eq_right heqB] at hok
            simp only [Bool.and_eq_true] at hok
            set midB := (loB + hiB) / 2
            by_cases hbm : beta ≤ midB
            · exact ih ((midB - loB) + (hiD - effLoD)) (by omega) loB midB effLoD hiD rfl
                (le_trans hloD1 (le_max_left _ _)) hok.1 beta d' hloB hbm heffLo hhiD hbd
            · exact ih ((hiB - (midB + 1)) + (hiD - effLoD)) (by omega) (midB + 1) hiB effLoD hiD rfl
                (le_trans hloD1 (le_max_left _ _)) hok.2 beta d' (by omega) hhiB heffLo hhiD hbd
        · rw [ite_eq_right hsp] at hok
          simp only [Bool.and_eq_true] at hok
          set midD := (effLoD + hiD) / 2
          by_cases hdm : d' ≤ midD
          · exact ih ((hiB - loB) + (midD - effLoD)) (by omega) loB hiB effLoD midD rfl
              (le_trans hloD1 (le_max_left _ _)) hok.1 beta d' hloB hhiB heffLo hdm hbd
          · exact ih ((hiB - loB) + (hiD - (midD + 1))) (by omega) loB hiB (midD + 1) hiD rfl
              (by omega) hok.2 beta d' hloB hhiB (by omega) hhiD hbd
  exact hgo ((bHi - bLo) + (dHi - dLo)) bLo bHi dLo dHi rfl hdLo1 hcert

/-- **Kernel-Certified Unbounded `[Dilithium21]` LGSA `ℓ_∞`-SIS Soundness (ALL 31 `RedCostModel`s)**:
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
  rcases hbad with ⟨⟨⟨⟨⟨⟨_, hq2⟩, hlenPos⟩, _⟩, htpPos⟩, _⟩, hprec10⟩
  set bCut := model.unboundedBetaCutoff targetBits
  by_cases htail : bCut ≤ beta
  · have hbkz := log2CostReal_ge_of_ge_unboundedBetaCutoff model htail d'
    have hrepNn : 0 ≤ sisRepLowerLog2Real (targetProb : ℝ)
        (log2InfLGSAExpSolReal model params.n params.q (params.lengthBound : ℝ) beta d') := le_max_left _ _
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
    checkInfLGSA2DBox params.n (logRat (params.q : ℚ) prec) params.lengthBound
      (log2 (point targetProb) prec).lo model targetBits 2 (min 40 bMax) (params.n + 1) m prec
  by_cases hlow : lowOk = false
  · rw [show (!lowOk) = true by simp [hlow]] at hcert; simp at hcert
  have hlowT : lowOk = true := by cases h : lowOk <;> simp_all
  rw [show (!lowOk) = false by simp [hlowT]] at hcert
  by_cases hb40 : beta ≤ 40
  · have hnotLt2 : ¬ (bMax < 2) := by omega
    dsimp only [lowOk] at hlowT
    rw [ite_eq_right hnotLt2] at hlowT
    exact checkInfLGSA2DBox_sound hq2 hprec10 hlenPos (by omega) (by simpa using hlogQ) htpC.1 hlowT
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
        by_cases hbox : checkInfLGSA2DBox params.n (logRat (params.q : ℚ) prec) params.lengthBound
            (log2 (point targetProb) prec).lo model targetBits cur hi (max (params.n + 1) cur) m prec = true
        · rw [ite_eq_left hbox] at hsw
          by_cases hbb : beta ≤ hi
          · exact checkInfLGSA2DBox_sound hq2 hprec10 hlenPos (by omega) (by simpa using hlogQ) htpC.1 hbox
              beta d' hcurLe hbb (max_le hdLo' (le_trans hcurLe hbd')) hdHi' hbd'
          · exact ih (bMax + 1 - (hi + 1)) (by omega) (hi + 1) rfl (by omega) hsw (by omega)
        · rw [ite_eq_right hbox] at hsw; simp at hsw
    exact hsweep (bMax + 1 - 41) 41 rfl le_rfl hcert (by omega)

/-! ### 7. Provable-Profile (GH-Free & GSA-Free Blichfeldt–Stirling/Mordell BKZ Profile) `ℓ_∞`-SIS Model & Soundness of `certifyInfinityProvableUnbounded` -/

/-- Real provable (Blichfeldt–Stirling, GH-free) shortest-vector log-norm `log ‖b_0‖` on a
rank-`d'` `q`-ary SIS lattice of volume `q^n`. -/
def sisLiNguyenLogNorm0Real (n q beta d' : ℕ) : ℝ :=
  ((d' - 1 : ℕ) : ℝ) * logDeltaLiNguyenReal beta + ((n : ℝ) / (d' : ℝ)) * Real.log (q : ℝ)

/-- Arbitrary-profile `ℓ_∞`-SIS `log₂` cost for a basis with leading log-norm `logNorm0`,
combining the given BKZ profile with the Gaussian-coordinate `erf` and sieve-pool
(`2^{sievePoolExpReal(model) · β}`) `ℓ_∞` tail model. -/
def log2InfProfileCostReal (model : RedCostModel) (lengthBound targetProb : ℝ)
    (beta d' : ℕ) (logNorm0 : ℝ) : ℝ :=
  let coordProb := erfReal (lengthBound * Real.sqrt ((d' : ℝ) / 2) / Real.exp logNorm0)
  let expSol := min 0 ((d' : ℝ) * (Real.log coordProb / Real.log 2) + sievePoolExpReal model * (beta : ℝ))
  log2CostReal model beta d' + sisRepLowerLog2Real targetProb expSol

/-- Real provable-profile `ℓ_∞`-SIS `log₂` attack cost (GH-free & GSA-free Blichfeldt–Stirling
BKZ profile combined with Gaussian-coordinate `erf` and sieve-pool model). -/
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
  have hbLe : sievePoolExpReal model * (beta : ℝ) ≤ sievePoolExpReal model * (bHi : ℝ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hhiB) (sievePoolExpReal_nonneg model)
  unfold log2InfProvableCostReal log2InfProfileCostReal sisRepLowerLog2Real
  dsimp only
  have hexpSolLe : min 0 ((d' : ℝ) * (Real.log (erfReal xReal) / Real.log 2) + sievePoolExpReal model * (beta : ℝ)) ≤
      ((min 0 ((dLo : ℚ) * log2ErfHi + sievePoolExp model * (bHi : ℚ)) : ℚ) : ℝ) := by
    unfold sievePoolExpReal at hbLe ⊢
    rw [Rat.cast_min, Rat.cast_zero]
    exact min_le_min le_rfl (by push_cast; linarith)
  have hrepLe : ((max 0 (targetProbLog2Lo - min 0 ((dLo : ℚ) * log2ErfHi + sievePoolExp model * (bHi : ℚ))) : ℚ) : ℝ) ≤
      max 0 (Real.log (targetProb : ℝ) / Real.log 2 -
        min 0 ((d' : ℝ) * (Real.log (erfReal xReal) / Real.log 2) + sievePoolExpReal model * (beta : ℝ))) := by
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

/-- **Kernel-Certified Provable-Profile Unbounded `ℓ_∞`-SIS Soundness (ALL 31 Models)**:
Whenever `certifyInfinityProvableUnbounded params model targetBits targetProb blockStep prec = true`,
for EVERY `β ≥ 2` and EVERY `ζ < m - n` (`d' = m - ζ ≥ max (n + 1) β`), proves BOTH:
1. Direct lower bound `(targetBits : ℝ) ≤ log2InfProvableCostReal ...` under the **GH-free & GSA-free
   Blichfeldt–Stirling / Mordell BKZ profile** (`logDeltaLiNguyenReal`) combined with the
   Gaussian-coordinate `erf` and sieve-pool (`2^{sievePoolExpReal(model) · β}`) `ℓ_∞` tail model, AND
2. **GSA-Free `IsBKZMordellProfile` Corollary**: for ANY bound `C : ℝ`, if EVERY arbitrary
   GSA-free BKZ-`β`/Mordell basis `ℓ` of volume `q^n` satisfies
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

/-! ### 8. Real Shrinking-Modulus Wagner-`SIS_∞` Model (`ePrint 2025/575`) & Soundness of `certifyWagnerSISUnbounded` -/

/-- Exact real balanced shrinking-modulus tree-depth cap matching `Simulator.estimateWagnerSIS`
(`ePrint 2025/575`, Eq. 1): `r_cap = max 1 (Nat.log2 (max 1 (min ⌊B⌋ (q - 1))) - 1)`. -/
def wagnerSISMaxDepthReal (q : ℕ) (B : ℝ) : ℕ :=
  let sBound := max 1 (min (Int.toNat ⌊B⌋) (q - 1))
  max 1 (Nat.log2 sBound - 1)

/-- Exact real `ePrint 2025/575` shrinking-modulus harmonic denominator
`S(q, r) = ∑_{i=1}^r 1 / max(1, log₂ q - i)` for moduli `p_i = ⌊q / 2^i⌋`. -/
def wagnerShrinkingDenomReal (q r : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 r, (1 : ℝ) / max 1 (Real.log (q : ℝ) / Real.log 2 - (i : ℝ))

theorem wagnerShrinkingDenomReal_pos {q r : ℕ} (hr : 1 ≤ r) :
    0 < wagnerShrinkingDenomReal q r := by
  unfold wagnerShrinkingDenomReal
  apply Finset.sum_pos
  · intro i _
    exact div_pos (by norm_num) (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (le_max_left _ _))
  · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hr⟩⟩

/-- Exact real classical Ducas–Engelberts–Loyer (`ePrint 2025/575`) shrinking-modulus Wagner-`SIS_∞`
`log₂` cost at tree depth `r ≥ 1`: `r · log₂ 3 + n / S(q, min r r_cap)`.
Guaranteed `≤ Simulator.estimateWagnerSIS` on EVERY instance! -/
def wagnerSISClassicalLog2CostReal (n q : ℕ) (B : ℝ) (r : ℕ) : ℝ :=
  let rEff := min r (wagnerSISMaxDepthReal q B)
  (r : ℝ) * (Real.log 3 / Real.log 2) + (n : ℝ) / wagnerShrinkingDenomReal q rEff

/-- Exact real Wagner-`SIS_∞` `log₂` cost (classical or quantum Grover `1/2` factor) across ALL `r ≥ 1`. -/
def wagnerSISLog2CostReal (n q : ℕ) (B : ℝ) (r : ℕ) (quantum : Bool) : ℝ :=
  let c := wagnerSISClassicalLog2CostReal n q B r
  if quantum then c / 2 else c

/-- For every tree depth `r ≥ wagnerSISMaxDepthReal q B`, the shrinking-modulus denominator freezes
at `r_cap` while `r · log₂ 3` grows monotonically, so `cost(r_cap) ≤ cost(r)`. -/
theorem wagnerSIS_ge_at_cap {n q r : ℕ} {B : ℝ} (hr : wagnerSISMaxDepthReal q B ≤ r) :
    wagnerSISClassicalLog2CostReal n q B (wagnerSISMaxDepthReal q B) ≤
      wagnerSISClassicalLog2CostReal n q B r := by
  unfold wagnerSISClassicalLog2CostReal
  rw [min_eq_right hr, min_self]
  have hlog3 : 0 ≤ Real.log 3 / Real.log 2 :=
    div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
  have hrR : ((wagnerSISMaxDepthReal q B : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

private lemma wagnerSISMaxDepth_eq_real (q : ℕ) (lenBound : ℚ) :
    wagnerSISMaxDepth q lenBound = wagnerSISMaxDepthReal q (lenBound : ℝ) := by
  unfold wagnerSISMaxDepth wagnerSISMaxDepthReal
  have hfl : ⌊(lenBound : ℝ)⌋ = ratFloor lenBound :=
    le_antisymm (floor_le_ratFloor le_rfl) (ratFloor_le_floor le_rfl)
  rw [hfl]

private lemma wagnerSISMinLoop_sound {n q prec : ℕ} {lenBound log2QLo log2ThreeLo : ℚ}
    (hlog2Q : (log2QLo : ℝ) ≤ Real.log (q : ℝ) / Real.log 2)
    (hlog2Three : (log2ThreeLo : ℝ) ≤ Real.log 3 / Real.log 2)
    (i : ℕ) (denomHi : ℚ) (best : Option ℚ)
    (hi1 : 1 ≤ i) (hiCap : i ≤ wagnerSISMaxDepth q lenBound + 1)
    (hdenNn : 0 ≤ denomHi)
    (hdenGe : wagnerShrinkingDenomReal q (i - 1) ≤ (denomHi : ℝ))
    (hbest : ∀ b : ℚ, best = some b → ∀ k : ℕ, 1 ≤ k → k < i →
      (b : ℝ) ≤ wagnerSISClassicalLog2CostReal n q (lenBound : ℝ) k)
    (hnone : best = none → i = 1) :
    ∀ k : ℕ, 1 ≤ k → k ≤ wagnerSISMaxDepth q lenBound →
      ((wagnerSISMinLoop n (wagnerSISMaxDepth q lenBound) prec log2QLo log2ThreeLo i denomHi best : ℚ) : ℝ) ≤
        wagnerSISClassicalLog2CostReal n q (lenBound : ℝ) k := by
  set rCap := wagnerSISMaxDepth q lenBound
  have hrCapPos : 1 ≤ rCap := le_max_left _ _
  have hrCapEq : rCap = wagnerSISMaxDepthReal q (lenBound : ℝ) := wagnerSISMaxDepth_eq_real q lenBound
  suffices hmain : ∀ (rem : ℕ) (i : ℕ) (denomHi : ℚ) (best : Option ℚ),
      rCap + 1 - i = rem → 1 ≤ i → i ≤ rCap + 1 → 0 ≤ denomHi →
      wagnerShrinkingDenomReal q (i - 1) ≤ (denomHi : ℝ) →
      (∀ b : ℚ, best = some b → ∀ k : ℕ, 1 ≤ k → k < i →
        (b : ℝ) ≤ wagnerSISClassicalLog2CostReal n q (lenBound : ℝ) k) →
      (best = none → i = 1) →
      ∀ k : ℕ, 1 ≤ k → k ≤ rCap →
        ((wagnerSISMinLoop n rCap prec log2QLo log2ThreeLo i denomHi best : ℚ) : ℝ) ≤
          wagnerSISClassicalLog2CostReal n q (lenBound : ℝ) k from
    hmain (rCap + 1 - i) i denomHi best rfl hi1 hiCap hdenNn hdenGe hbest hnone
  intro rem
  induction rem with
  | zero =>
    intro i denomHi best hrem hi1 hiCap _ _ hbest hnone k hk1 hkCap
    have hiEq : i = rCap + 1 := by omega
    conv_lhs => rw [wagnerSISMinLoop, ite_eq_left (by omega : i > rCap)]
    cases best with
    | none => exact False.elim (by have := hnone rfl; omega)
    | some b =>
      simpa using hbest b rfl k hk1 (by omega)
  | succ rem' ih =>
    intro i denomHi best hrem hi1 hiCap hdenNn hdenGe hbest hnone k hk1 hkCap
    have hiLeCap : i ≤ rCap := by omega
    conv_lhs => rw [wagnerSISMinLoop, ite_eq_right (by omega : ¬ i > rCap)]
    dsimp only
    set mLo : ℚ := max 1 (log2QLo - (i : ℚ))
    set nextDenomHi : ℚ := ceilDyadic prec (denomHi + 1 / mLo)
    set costLo : ℚ := (i : ℚ) * log2ThreeLo + (n : ℚ) / nextDenomHi
    set nextBest : Option ℚ := match best with | none => some costLo | some b => some (min b costLo)
    have hmLoGe1 : (1 : ℚ) ≤ mLo := le_max_left _ _
    have hmLoPos : (0 : ℚ) < mLo := lt_of_lt_of_le (by norm_num) hmLoGe1
    have hmLoLeReal : (mLo : ℝ) ≤ max 1 (Real.log (q : ℝ) / Real.log 2 - (i : ℝ)) := by
      dsimp only [mLo]; rw [Rat.cast_max, Rat.cast_one]
      apply max_le_max le_rfl
      push_cast; linarith
    have htermLe : (1 : ℝ) / max 1 (Real.log (q : ℝ) / Real.log 2 - (i : ℝ)) ≤ 1 / (mLo : ℝ) :=
      div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hmLoPos) hmLoLeReal
    have hsumStep : wagnerShrinkingDenomReal q i =
        wagnerShrinkingDenomReal q (i - 1) +
          (1 : ℝ) / max 1 (Real.log (q : ℝ) / Real.log 2 - (i : ℝ)) := by
      unfold wagnerShrinkingDenomReal
      have hIcc : Finset.Icc 1 i = insert i (Finset.Icc 1 (i - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotMem : i ∉ Finset.Icc 1 (i - 1) := by simp; omega
      rw [hIcc, Finset.sum_insert hnotMem, add_comm]
    have hnextDenGe : wagnerShrinkingDenomReal q i ≤ (nextDenomHi : ℝ) := by
      rw [hsumStep]
      have hceil : ((denomHi + 1 / mLo : ℚ) : ℝ) ≤ (nextDenomHi : ℝ) := by
        exact_mod_cast le_ceilDyadic prec (denomHi + 1 / mLo)
      push_cast at hceil
      linarith
    have hnextDenPos : (0 : ℚ) < nextDenomHi := by
      have h1 : (0 : ℚ) < denomHi + 1 / mLo := by positivity
      exact lt_of_lt_of_le h1 (le_ceilDyadic prec (denomHi + 1 / mLo))
    have hcostLeI : (costLo : ℝ) ≤ wagnerSISClassicalLog2CostReal n q (lenBound : ℝ) i := by
      unfold wagnerSISClassicalLog2CostReal
      rw [← hrCapEq, min_eq_left hiLeCap]
      have hdenPosI : 0 < wagnerShrinkingDenomReal q i := wagnerShrinkingDenomReal_pos hi1
      have hdivLe : (n : ℝ) / (nextDenomHi : ℝ) ≤ (n : ℝ) / wagnerShrinkingDenomReal q i :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg n) hdenPosI hnextDenGe
      have hmulLe : (i : ℝ) * (log2ThreeLo : ℝ) ≤ (i : ℝ) * (Real.log 3 / Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog2Three (Nat.cast_nonneg i)
      dsimp only [costLo]; push_cast; linarith
    cases best with
    | none =>
      have hiEq1 : i = 1 := hnone rfl
      have hnb : ∀ b : ℚ, some costLo = some b → ∀ j : ℕ, 1 ≤ j → j < i + 1 →
          (b : ℝ) ≤ wagnerSISClassicalLog2CostReal n q (lenBound : ℝ) j := by
        intro b hb j hj1 hji
        injection hb with hbEq; subst hbEq
        have hjEq1 : j = 1 := by omega
        subst hjEq1; rw [← hiEq1]; exact hcostLeI
      exact ih (i + 1) nextDenomHi (some costLo) (by omega) (by omega) (by omega) hnextDenPos.le
        (by simpa using hnextDenGe) hnb (by simp) k hk1 hkCap
    | some b0 =>
      have hnb : ∀ b : ℚ, some (min b0 costLo) = some b → ∀ j : ℕ, 1 ≤ j → j < i + 1 →
          (b : ℝ) ≤ wagnerSISClassicalLog2CostReal n q (lenBound : ℝ) j := by
        intro b hb j hj1 hji
        injection hb with hbEq; subst hbEq
        rw [Rat.cast_min]
        rcases (show j < i ∨ j = i by omega) with hjLt | rfl
        · exact le_trans (min_le_left _ _) (hbest b0 rfl j hj1 hjLt)
        · exact le_trans (min_le_right _ _) hcostLeI
      exact ih (i + 1) nextDenomHi (some (min b0 costLo)) (by omega) (by omega) (by omega) hnextDenPos.le
        (by simpa using hnextDenGe) hnb (by simp) k hk1 hkCap

/-- **Kernel-Certified Unbounded Shrinking-Modulus Wagner-`SIS_∞` Soundness (`ePrint 2025/575`,
Classical & Quantum)**:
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
    set log2ThreeI := log2 (point 3) prec
    have hqPosQ : (0 : ℚ) < (params.q : ℚ) := by exact_mod_cast (show 0 < params.q by omega)
    have hlog2QC : log2QI.Contains (Real.log (params.q : ℝ) / Real.log 2) := by
      have h := (point_contains (params.q : ℚ)).log2 (by simpa [point] using hqPosQ) prec
      simpa [log2QI, ofNat, Rat.cast_natCast] using h
    have hlog2ThreeC : log2ThreeI.Contains (Real.log 3 / Real.log 2) := by
      have h := (point_contains (3 : ℚ)).log2 (by norm_num [point]) prec
      simpa [log2ThreeI] using h
    by_cases hlo : (decide (log2QI.lo ≤ 0) || decide (log2ThreeI.lo ≤ 0)) = true
    · rw [ite_eq_left hlo]
      have hclsNn : 0 ≤ wagnerSISClassicalLog2CostReal params.n params.q (params.lengthBound : ℝ) r := by
        unfold wagnerSISClassicalLog2CostReal
        have hlog3 : 0 ≤ Real.log 3 / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
        have hrEff1 : 1 ≤ min r (wagnerSISMaxDepthReal params.q (params.lengthBound : ℝ)) :=
          le_min hr (le_max_left _ _)
        have hdenPos := wagnerShrinkingDenomReal_pos (q := params.q) hrEff1
        have hdivNn : 0 ≤ (params.n : ℝ) / wagnerShrinkingDenomReal params.q _ :=
          div_nonneg (Nat.cast_nonneg _) hdenPos.le
        have hmulNn : 0 ≤ (r : ℝ) * (Real.log 3 / Real.log 2) := mul_nonneg (Nat.cast_nonneg _) hlog3
        linarith
      cases quantum <;> simp <;> linarith
    rw [ite_eq_right hlo]
    set rCap := wagnerSISMaxDepth params.q params.lengthBound
    have hrCapEq : rCap = wagnerSISMaxDepthReal params.q (params.lengthBound : ℝ) :=
      wagnerSISMaxDepth_eq_real params.q params.lengthBound
    have hrCap1 : 1 ≤ rCap := le_max_left _ _
    have hloop := wagnerSISMinLoop_sound (n := params.n) (q := params.q) (prec := prec)
      (lenBound := params.lengthBound) hlog2QC.1 hlog2ThreeC.1 1 0 none le_rfl (by omega) le_rfl
      (by simp [wagnerShrinkingDenomReal]) (by intro b hb; simp at hb) (fun _ => rfl)
    have hclsLe : ((wagnerSISMinLoop params.n rCap prec log2QI.lo log2ThreeI.lo 1 0 none : ℚ) : ℝ) ≤
        wagnerSISClassicalLog2CostReal params.n params.q (params.lengthBound : ℝ) r := by
      by_cases hrLeCap : r ≤ rCap
      · exact hloop r hr hrLeCap
      · push Not at hrLeCap
        exact le_trans (hloop rCap hrCap1 le_rfl)
          (by rw [hrCapEq]; exact wagnerSIS_ge_at_cap (by omega))
    cases quantum <;> simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_ofNat]
    · exact hclsLe
    · linarith
  exact le_trans (Rat.cast_le.mpr htLe) hminLe

/-! ### 9. Real Split-Sieve Model (`ePrint 2026/3399` + Quantum Grover) & Soundness of `certifySplitSieveUnbounded` -/

/-- Effective BKZ sieve block size for Split-Sieve (`2026/3399` §5.2):
subtracts `⌊d4fReal β⌋` when `useD4f = true` and `model` does not already subtract `d4f` natively. -/
def splitSieveEffBetaReal (model : RedCostModel) (useD4f : Bool) (beta : ℕ) : ℕ :=
  if useD4f && !hasNativeD4f model then
    max 2 (beta - Int.toNat ⌊d4fReal beta⌋)
  else
    beta

/-- Exact real Z-shape leading `q`-plateau count `k_q ∈ [0, n]` of a rank-`m` `q`-ary lattice
of volume `q^n` (`n < m`) under BKZ-`β`: peeling fewer than `k_q` rows leaves unpeeled `q`-vectors
inside Zone-1. -/
def zshapeKqReal (n q beta m : ℕ) : ℕ :=
  let ds := min m (max (m - n)
    (Int.toNat ⌊Real.sqrt (((m - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta)⌋ + 1))
  m - ds

/-- Real Ramakrishna (`ePrint 2026/3399`, §4.2 Fig. 6 + Prop. 4.2 + Lemma 4.1–4.3) Split-Sieve
`log₂` cost lower bound across ALL `β ≥ 2`, peeled rows `k1 ∈ [zshapeKq, n - 1]`, merge-tree
depth `t ∈ {1, 2, 3, 4}`, and classical/quantum Grover overflow (`quantum = true` halves the
collision-tree search overflow!), using sieve pool `(max 2 t) · sievePoolExpReal(model) · β`
(fixing `.GDD26`!). Guaranteed conservative against `Simulator.estimateSplitSieve` and
`SIS.estimateQuantumSplitSieve` on ML-DSA-44/65/87! -/
def splitSieveLog2CostReal (model : RedCostModel) (n q m : ℕ) (B : ℝ)
    (useD4f : Bool) (beta k1 t : ℕ) (quantum : Bool := false) : ℝ :=
  let betaEff := splitSieveEffBetaReal model useD4f beta
  let p1 := min 1 ((2 * B + 1) / (q : ℝ))
  let z1PerRow := ((splitSieveZ1Coeff t : ℚ) : ℝ) * (-(Real.log p1 / Real.log 2) / 2)
  let z1Bits := (k1 : ℝ) * z1PerRow
  let n2 := n - k1
  let m2 := m - k1
  let logNorm := sisGSALogNorm0Real n2 q beta m2
  let z2CoordProb := erfReal (B * Real.sqrt ((m2 : ℝ) / 2) / Real.exp logNorm)
  let z2Bits := -(m2 : ℝ) * (Real.log z2CoordProb / Real.log 2)
  let treePool := ((max 2 t : ℕ) : ℝ) * sievePoolExpReal model * (beta : ℝ)
  let log2ExpSol := min 0 (-(z1Bits + z2Bits / (2 : ℝ) ^ t) + treePool)
  log2CostReal model betaEff m +
    (if quantum then (1 / 2 : ℝ) else 1) * max 0 (-log2ExpSol)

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

private lemma splitSieveZ1Coeff_nonneg (t : ℕ) : (0 : ℚ) ≤ splitSieveZ1Coeff t := by
  unfold splitSieveZ1Coeff
  split <;> norm_num

private lemma erfReal_le_one_of_pos {x : ℝ} (hx : 0 < x) : erfReal x ≤ 1 := by
  unfold erfReal
  have h2 : ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2)) ≤ Real.sqrt Real.pi / 2 := by
    have hposInt : ∀ t, 0 ≤ Real.exp (-(t ^ 2)) := fun t => (Real.exp_pos _).le
    have hintIoi : MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2))) (Set.Ioi 0) MeasureTheory.volume :=
      (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn.congr_fun
        (fun t _ => by simp) measurableSet_Ioi
    have hIoc := intervalIntegral.integral_of_le (μ := MeasureTheory.volume) hx.le
      (f := fun t : ℝ => Real.exp (-(t ^ 2)))
    rw [hIoc]
    have hsub : Set.Ioc (0 : ℝ) x ⊆ Set.Ioi (0 : ℝ) := fun t ht => ht.1
    have hle := MeasureTheory.setIntegral_mono_set hintIoi
      (Filter.Eventually.of_forall hposInt) (Filter.Eventually.of_forall hsub)
    have hgauss : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ 2)) = Real.sqrt Real.pi / 2 := by
      simpa using integral_gaussian_Ioi (1 : ℝ)
    linarith
  have hsqPiPos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (-(t ^ 2))
      ≤ (2 / Real.sqrt Real.pi) * (Real.sqrt Real.pi / 2) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (by norm_num) hsqPiPos.le)
    _ = 1 := by field_simp [hsqPiPos.ne']

private lemma sisSplitSieveKqBlockLower_sound {n q m bLo beta bHi prec : ℕ} {logQ : Interval}
    (hprec : 10 ≤ prec) (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hlo : bLo ≤ beta) (hhi : beta ≤ bHi) :
    sisSplitSieveKqBlockLower n m bLo bHi logQ prec ≤ zshapeKqReal n q beta m := by
  unfold sisSplitSieveKqBlockLower
  dsimp only
  set logDI := sisLogDeltaBlock bLo bHi prec
  by_cases hguard : (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0) || decide (m ≤ n)) = true
  · rw [ite_eq_left hguard]; exact Nat.zero_le _
  rw [ite_eq_right hguard]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hguard
  rcases hguard with ⟨⟨hlogDLoPos, hlogQLoPos⟩, hnLtM⟩
  have hlogDC : logDI.Contains (logDeltaReal beta) := sisLogDeltaBlock_contains hlo hhi hprec
  have hlogDPos : 0 < logDeltaReal beta := lt_of_lt_of_le (by exact_mod_cast hlogDLoPos) hlogDC.1
  have hlogQPos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (by exact_mod_cast hlogQLoPos) hlogQ.1
  have hlogQHiNn : (0 : ℚ) ≤ logQ.hi := by
    have : (0 : ℝ) ≤ (logQ.hi : ℝ) := le_trans hlogQPos.le hlogQ.2
    exact_mod_cast this
  set sHi : ℚ := (((m - n : ℕ) : ℚ) * logQ.hi) / logDI.lo
  set S : ℝ := ((m - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta
  have hsHiNn : 0 ≤ sHi := div_nonneg (mul_nonneg (Nat.cast_nonneg _) hlogQHiNn) hlogDLoPos.le
  have hsHiGe : S ≤ (sHi : ℝ) := by
    dsimp only [sHi, S]; push_cast
    have hnum : ((m - n : ℕ) : ℝ) * Real.log (q : ℝ) ≤ ((m - n : ℕ) : ℝ) * (logQ.hi : ℝ) :=
      mul_le_mul_of_nonneg_left hlogQ.2 (Nat.cast_nonneg _)
    calc ((m - n : ℕ) : ℝ) * Real.log (q : ℝ) / logDeltaReal beta
        ≤ ((m - n : ℕ) : ℝ) * Real.log (q : ℝ) / (logDI.lo : ℝ) :=
          div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hlogQPos.le)
            (by exact_mod_cast hlogDLoPos) hlogDC.1
      _ ≤ ((m - n : ℕ) : ℝ) * (logQ.hi : ℝ) / (logDI.lo : ℝ) :=
          div_le_div_of_nonneg_right hnum (by exact_mod_cast hlogDLoPos.le)
  have hsqHiC := sqrtRat_contains sHi hsHiNn prec
  have hsqHiGe : Real.sqrt S ≤ ((sqrtRat sHi prec).hi : ℝ) :=
    le_trans (Real.sqrt_le_sqrt hsHiGe) hsqHiC.2
  have hflHi : Int.toNat ⌊Real.sqrt S⌋ ≤ (ratFloor (sqrtRat sHi prec).hi).toNat := by
    have := floor_le_ratFloor hsqHiGe; omega
  set dsHi : ℕ := min m (max (m - n) ((ratFloor (sqrtRat sHi prec).hi).toNat + 1))
  set ds : ℕ := min m (max (m - n) (Int.toNat ⌊Real.sqrt S⌋ + 1))
  have hdsLeHi : ds ≤ dsHi :=
    min_le_min le_rfl (max_le_max le_rfl (Nat.add_le_add_right hflHi 1))
  unfold zshapeKqReal
  change (if m > dsHi then m - dsHi else 0) ≤ m - ds
  split_ifs <;> omega

private theorem sisSplitSieveBoxCostLower_sound {n q m t bLo bHi kLo kHi beta k1 prec : ℕ}
    {logQ : Interval} {lenBound : ℚ} {model : RedCostModel} {useD4f quantum : Bool}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hloB : bLo ≤ beta) (hhiB : beta ≤ bHi) (hloK : kLo ≤ k1) (hhiK : k1 ≤ kHi) :
    ((sisSplitSieveBoxCostLower n q m logQ lenBound model useD4f quantum t bLo bHi kLo kHi prec : ℚ) : ℝ) ≤
      splitSieveLog2CostReal model n q m (lenBound : ℝ) useD4f beta k1 t quantum := by
  have hln2Pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold sisSplitSieveBoxCostLower
  dsimp only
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
    · rw [ite_eq_left hap, ite_eq_left hap]
      split_ifs with h40 heff
      · set d4fHi := (ratFloor (RedCostModel.d4fBlockUpper bLo bHi prec).hi).toNat
        set effLo := max 2 (bLo - d4fHi)
        have hd4fC := d4fBlockUpper_ge_d4fReal (prec := prec) (by omega : 40 ≤ bLo) hloB hhiB
        have hflLe : Int.toNat ⌊d4fReal beta⌋ ≤ d4fHi := by
          have := floor_le_ratFloor hd4fC; omega
        have heffLoLe : effLo ≤ max 2 (beta - Int.toNat ⌊d4fReal beta⌋) :=
          max_le_max le_rfl (by omega)
        have heffLeHi : max 2 (beta - Int.toNat ⌊d4fReal beta⌋) ≤ bHi := by omega
        exact unboundedCostBlockLower_sound model heff heffLoLe heffLeHi le_rfl
      · push_cast; exact log2CostReal_nonneg_all model _ m
      · push_cast; exact log2CostReal_nonneg_all model _ m
    · rw [ite_eq_right hap, ite_eq_right hap]
      split_ifs with h40
      · exact unboundedCostBlockLower_sound model h40 hloB hhiB le_rfl
      · push_cast; exact log2CostReal_nonneg_all model _ m
  have hbase : (bkzLo : ℝ) ≤ splitSieveLog2CostReal model n q m (lenBound : ℝ) useD4f beta k1 t quantum := by
    unfold splitSieveLog2CostReal
    exact le_add_of_le_of_nonneg hbkzSound
      (mul_nonneg (by cases quantum <;> norm_num) (le_max_left _ _))
  set logDI := sisLogDeltaBlock bLo bHi prec
  by_cases hguard : (decide (logDI.lo ≤ 0) || decide (logQ.lo ≤ 0) || decide (m ≤ n) ||
      decide (kHi < kLo) || decide (kHi ≥ n)) = true
  · rw [ite_eq_left hguard]; exact hbase
  rw [ite_eq_right hguard]
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le, not_lt] at hguard
  rcases hguard with ⟨⟨⟨⟨hlogDLoPos, hlogQLoPos⟩, hnLtM⟩, hkLoLeHi⟩, hkHiLtN⟩
  have hlogDC : logDI.Contains (logDeltaReal beta) := sisLogDeltaBlock_contains hloB hhiB hprec
  have hlogDPos : 0 < logDeltaReal beta := lt_of_lt_of_le (by exact_mod_cast hlogDLoPos) hlogDC.1
  have hlogQPos : 0 < Real.log (q : ℝ) := lt_of_lt_of_le (by exact_mod_cast hlogQLoPos) hlogQ.1
  -- 1. Zone-1 lower bound
  set p1 : ℚ := min 1 ((2 * lenBound + 1) / (q : ℚ))
  set negLog2P1Lo : ℚ := if p1 ≥ 1 || p1 ≤ 0 then 0 else max 0 (-(log2 (point p1) prec).hi)
  set z1Lo : ℚ := (kLo : ℚ) * splitSieveZ1Coeff t * (negLog2P1Lo / 2)
  have hp1Eq : (p1 : ℝ) = min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ)) := by
    dsimp only [p1]; push_cast; rfl
  have hp1PosR : 0 < min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ)) := by
    have hqPosR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    exact lt_min (by norm_num) (div_pos (by linarith) hqPosR)
  have hnegLog2P1Nn : 0 ≤ -(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) := by
    have := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hp1PosR.le (min_le_left _ _)) hln2Pos.le
    linarith
  have hnegLog2P1Le : (negLog2P1Lo : ℝ) ≤ -(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) := by
    dsimp only [negLog2P1Lo]
    split_ifs with hskip
    · rw [Rat.cast_zero]; exact hnegLog2P1Nn
    · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hskip
      rcases hskip with ⟨_, hp1PosQ⟩
      have hlog2C := (point_contains p1).log2 (by simpa [point] using hp1PosQ) prec
      rw [Rat.cast_max, Rat.cast_zero, Rat.cast_neg]
      exact max_le hnegLog2P1Nn (by rw [← hp1Eq]; linarith [hlog2C.2])
  have hz1Le : (z1Lo : ℝ) ≤
      (k1 : ℝ) * (((splitSieveZ1Coeff t : ℚ) : ℝ) *
        (-(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) / 2)) := by
    have hcNn : (0 : ℝ) ≤ ((splitSieveZ1Coeff t : ℚ) : ℝ) := by
      exact_mod_cast splitSieveZ1Coeff_nonneg t
    have hnlNn : (0 : ℝ) ≤ (negLog2P1Lo : ℝ) := by
      dsimp only [negLog2P1Lo]; split_ifs
      · norm_num
      · exact_mod_cast le_max_left (0 : ℚ) _
    have hkLoR : (kLo : ℝ) ≤ (k1 : ℝ) := by exact_mod_cast hloK
    dsimp only [z1Lo]; push_cast
    calc (kLo : ℝ) * ((splitSieveZ1Coeff t : ℚ) : ℝ) * ((negLog2P1Lo : ℝ) / 2)
        ≤ (k1 : ℝ) * ((splitSieveZ1Coeff t : ℚ) : ℝ) * ((negLog2P1Lo : ℝ) / 2) := by
          have : 0 ≤ ((splitSieveZ1Coeff t : ℚ) : ℝ) * ((negLog2P1Lo : ℝ) / 2) := by positivity
          nlinarith
      _ ≤ (k1 : ℝ) * (((splitSieveZ1Coeff t : ℚ) : ℝ) *
          (-(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) / 2)) := by
          have h1 : ((splitSieveZ1Coeff t : ℚ) : ℝ) * ((negLog2P1Lo : ℝ) / 2) ≤
              ((splitSieveZ1Coeff t : ℚ) : ℝ) * (-(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) hcNn
          nlinarith
  -- 2. Zone-2 lower bound
  set m2Lo : ℕ := m - kHi
  set m2Hi : ℕ := m - kLo
  set n2Lo : ℕ := n - kHi
  set n2 : ℕ := n - k1
  set m2 : ℕ := m - k1
  have hm2LoPos : 1 ≤ m2Lo := by omega
  have hm2LoLe : m2Lo ≤ m2 := by omega
  have hm2LeHi : m2 ≤ m2Hi := by omega
  have hn2LoLe : n2Lo ≤ n2 := by omega
  set prodLo : ℚ := (n2Lo : ℚ) * logQ.lo * logDI.lo
  set amgmLo : ℚ := 2 * (sqrtRat prodLo prec).lo - logDI.hi
  set boxLo : ℚ := ((m2Lo - 1 : ℕ) : ℚ) * logDI.lo + ((n2Lo : ℚ) / (m2Lo : ℚ)) * logQ.lo
  set logNormLo : ℚ := max amgmLo boxLo
  have hnormLo : (logNormLo : ℝ) ≤ sisGSALogNorm0Real n2 q beta m2 := by
    dsimp only [logNormLo]; rw [Rat.cast_max]; apply max_le
    · have hprodNn : 0 ≤ prodLo := mul_nonneg (mul_nonneg (Nat.cast_nonneg n2Lo) hlogQLoPos.le) hlogDLoPos.le
      have hsqC := sqrtRat_contains prodLo hprodNn prec
      have hprodLe : (prodLo : ℝ) ≤ (n2 : ℝ) * Real.log (q : ℝ) * logDeltaReal beta := by
        dsimp only [prodLo]; push_cast
        have h1 : (n2Lo : ℝ) * (logQ.lo : ℝ) ≤ (n2 : ℝ) * Real.log (q : ℝ) :=
          mul_le_mul (by exact_mod_cast hn2LoLe) hlogQ.1 (by exact_mod_cast hlogQLoPos.le) (Nat.cast_nonneg n2)
        exact mul_le_mul h1 hlogDC.1 (by exact_mod_cast hlogDLoPos.le) (by positivity)
      have hsqLe : ((sqrtRat prodLo prec).lo : ℝ) ≤ Real.sqrt ((n2 : ℝ) * Real.log (q : ℝ) * logDeltaReal beta) :=
        le_trans hsqC.1 (Real.sqrt_le_sqrt hprodLe)
      have hamgm := sis_euclidean_min_norm_ge (n := n2) (show 1 ≤ m2 by omega) (show 1 ≤ q by omega) hlogDPos.le
      unfold sisGSALogNorm0Real; dsimp only [amgmLo]; push_cast; linarith [hlogDC.2]
    · unfold sisGSALogNorm0Real; dsimp only [boxLo]; push_cast
      have ht1 : ((m2Lo - 1 : ℕ) : ℝ) * (logDI.lo : ℝ) ≤ ((m2 - 1 : ℕ) : ℝ) * logDeltaReal beta :=
        mul_le_mul (by exact_mod_cast Nat.sub_le_sub_right hm2LoLe 1) hlogDC.1
          (by exact_mod_cast hlogDLoPos.le) (Nat.cast_nonneg _)
      have hratioLe : (n2Lo : ℝ) / (m2Lo : ℝ) ≤ (n2 : ℝ) / (m2 : ℝ) := by
        have hm2LoPosR : (0 : ℝ) < (m2Lo : ℝ) := by exact_mod_cast (show 0 < m2Lo by omega)
        have hm2PosR : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast (show 0 < m2 by omega)
        have h1 : (n2Lo : ℝ) / (m2Lo : ℝ) = 1 - ((m - n : ℕ) : ℝ) / (m2Lo : ℝ) := by
          have hsub : (n2Lo : ℝ) = (m2Lo : ℝ) - ((m - n : ℕ) : ℝ) := by
            have : n2Lo + (m - n) = m2Lo := by omega
            have hcast : ((n2Lo + (m - n) : ℕ) : ℝ) = (m2Lo : ℝ) := by exact_mod_cast this
            push_cast at hcast; linarith
          rw [hsub]; field_simp [hm2LoPosR.ne']
        have h2 : (n2 : ℝ) / (m2 : ℝ) = 1 - ((m - n : ℕ) : ℝ) / (m2 : ℝ) := by
          have hsub : (n2 : ℝ) = (m2 : ℝ) - ((m - n : ℕ) : ℝ) := by
            have : n2 + (m - n) = m2 := by omega
            have hcast : ((n2 + (m - n) : ℕ) : ℝ) = (m2 : ℝ) := by exact_mod_cast this
            push_cast at hcast; linarith
          rw [hsub]; field_simp [hm2PosR.ne']
        rw [h1, h2]
        have hdiv := div_le_div_of_nonneg_left (Nat.cast_nonneg (m - n)) hm2LoPosR (show (m2Lo : ℝ) ≤ (m2 : ℝ) by exact_mod_cast hm2LoLe)
        linarith
      have ht2 : ((n2Lo : ℝ) / (m2Lo : ℝ)) * (logQ.lo : ℝ) ≤ ((n2 : ℝ) / (m2 : ℝ)) * Real.log (q : ℝ) :=
        mul_le_mul hratioLe hlogQ.1 (by exact_mod_cast hlogQLoPos.le) (by positivity)
      linarith
  set logBHi := (logRat lenBound prec).hi
  set halfLogHalfM2Hi := (logRat ((m2Hi : ℚ) / 2) prec).hi / 2
  set logXHi : ℚ := logBHi + halfLogHalfM2Hi - logNormLo
  set z2Lo : ℚ :=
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
          else (m2Lo : ℚ) * (-log2ErfHi)
  set xReal : ℝ := (lenBound : ℝ) * Real.sqrt ((m2 : ℝ) / 2) / Real.exp (sisGSALogNorm0Real n2 q beta m2)
  have hxRealPos : 0 < xReal := by
    have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
    have hm2R : (0 : ℝ) < (m2 : ℝ) / 2 := by
      have : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast (show 0 < m2 by omega)
      linarith
    exact div_pos (mul_pos hlenR (Real.sqrt_pos.mpr hm2R)) (Real.exp_pos _)
  have herfRealPos : 0 < erfReal xReal := erfReal_pos_of_pos hxRealPos
  have herfRealLe1 : erfReal xReal ≤ 1 := erfReal_le_one_of_pos hxRealPos
  have hz2Nn : 0 ≤ -(m2 : ℝ) * (Real.log (erfReal xReal) / Real.log 2) := by
    have h1 : Real.log (erfReal xReal) / Real.log 2 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos herfRealPos.le herfRealLe1) hln2Pos.le
    nlinarith [Nat.cast_nonneg (α := ℝ) m2]
  have hz2Le : (z2Lo : ℝ) ≤ -(m2 : ℝ) * (Real.log (erfReal xReal) / Real.log 2) := by
    dsimp only [z2Lo]
    by_cases hbig : logXHi ≥ 18 / 10
    · rw [ite_eq_left hbig, Rat.cast_zero]; exact hz2Nn
    rw [ite_eq_right hbig]; push Not at hbig
    set logXClamped : ℚ := max (-100) logXHi
    set xHiRaw : ℚ := (expRat logXClamped prec).hi
    by_cases hbadX : (decide (xHiRaw ≥ 6) || decide (xHiRaw ≤ 0)) = true
    · rw [ite_eq_left hbadX, Rat.cast_zero]; exact hz2Nn
    rw [ite_eq_right hbadX]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadX
    rcases hbadX with ⟨hxRawLt6, hxRawPos⟩
    set xHi : ℚ := min 6 (ceilDyadic (min prec 12) xHiRaw)
    set erfHi : ℚ := (erfRat xHi prec).hi
    by_cases hbadErf : (decide (erfHi ≥ 1) || decide (erfHi ≤ 0)) = true
    · rw [ite_eq_left hbadErf, Rat.cast_zero]; exact hz2Nn
    rw [ite_eq_right hbadErf]
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_le] at hbadErf
    rcases hbadErf with ⟨_, herfPos⟩
    set log2ErfHi : ℚ := (log2 (point erfHi) prec).hi
    by_cases hbadLog : log2ErfHi ≥ 0
    · rw [ite_eq_left hbadLog, Rat.cast_zero]; exact hz2Nn
    rw [ite_eq_right hbadLog]; push Not at hbadLog
    have hlogXBound : |(logXClamped : ℝ)| ≤ 1000000 := by
      have h1 : (-100 : ℚ) ≤ logXClamped := le_max_left _ _
      have h2 : logXClamped ≤ 18 / 10 := max_le (by norm_num) hbig.le
      rw [abs_le]
      exact ⟨by exact_mod_cast (by linarith : (-1000000 : ℚ) ≤ logXClamped),
             by exact_mod_cast (by linarith : logXClamped ≤ 1000000)⟩
    have hexpC := expRat_contains logXClamped hlogXBound prec
    have hlogXRealLe : Real.log xReal ≤ (logXClamped : ℝ) := by
      have hlenR : (0 : ℝ) < (lenBound : ℝ) := by exact_mod_cast hlenPos
      have hm2HalfPos : (0 : ℝ) < (m2 : ℝ) / 2 := by
        have : (0 : ℝ) < (m2 : ℝ) := by exact_mod_cast (show 0 < m2 by omega)
        linarith
      have hxEq : Real.log xReal = Real.log (lenBound : ℝ) +
          Real.log ((m2 : ℝ) / 2) / 2 - sisGSALogNorm0Real n2 q beta m2 := by
        dsimp only [xReal]
        rw [Real.log_div (mul_pos hlenR (Real.sqrt_pos.mpr hm2HalfPos)).ne' (Real.exp_pos _).ne',
            Real.log_mul hlenR.ne' (Real.sqrt_pos.mpr hm2HalfPos).ne',
            Real.log_sqrt hm2HalfPos.le, Real.log_exp]
      have hlogBC := logRat_contains lenBound hlenPos prec
      have hm2HiHalfPosQ : (0 : ℚ) < (m2Hi : ℚ) / 2 := by
        have : (0 : ℚ) < (m2Hi : ℚ) := by exact_mod_cast (show 0 < m2Hi by omega)
        linarith
      have hlogMC := logRat_contains ((m2Hi : ℚ) / 2) hm2HiHalfPosQ prec
      have hlogMLe : Real.log ((m2 : ℝ) / 2) ≤ ((logRat ((m2Hi : ℚ) / 2) prec).hi : ℝ) := by
        have hle : (m2 : ℝ) / 2 ≤ (m2Hi : ℝ) / 2 := by
          have : (m2 : ℝ) ≤ (m2Hi : ℝ) := by exact_mod_cast hm2LeHi
          linarith
        exact le_trans (Real.log_le_log hm2HalfPos hle) (by simpa using hlogMC.2)
      have hleXHi : Real.log xReal ≤ (logXHi : ℝ) := by
        rw [hxEq]; dsimp only [logXHi, logBHi, halfLogHalfM2Hi]; push_cast
        linarith [hlogBC.2, hnormLo]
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
    have hm2LoR : (m2Lo : ℝ) ≤ (m2 : ℝ) := by exact_mod_cast hm2LoLe
    push_cast
    nlinarith
  -- 3. Combine Zone-1 + Zone-2 / 2^t - treePool with classical / quantum Grover factor
  set treePoolHi : ℚ := ((max 2 t : ℕ) : ℚ) * sievePoolExp model * (bHi : ℚ)
  set needLo : ℚ := z1Lo + z2Lo / ((2 ^ t : ℕ) : ℚ)
  set ovLo : ℚ := max 0 (needLo - treePoolHi)
  have hpoolLe : ((max 2 t : ℕ) : ℝ) * sievePoolExpReal model * (beta : ℝ) ≤ (treePoolHi : ℝ) := by
    dsimp only [treePoolHi]; unfold sievePoolExpReal
    have hcast : (((((max 2 t : ℕ) : ℚ) * sievePoolExp model * (bHi : ℚ) : ℚ) : ℝ)) =
        ((max 2 t : ℕ) : ℝ) * (sievePoolExp model : ℝ) * (bHi : ℝ) := by
      rw [Rat.cast_mul, Rat.cast_mul, Rat.cast_natCast, Rat.cast_natCast]
    rw [hcast]
    have hbR : (beta : ℝ) ≤ (bHi : ℝ) := by exact_mod_cast hhiB
    have h1 : 0 ≤ ((max 2 t : ℕ) : ℝ) * (sievePoolExp model : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast sievePoolExp_nonneg model)
    exact mul_le_mul_of_nonneg_left hbR h1
  have hneedLe : (needLo : ℝ) ≤
      (k1 : ℝ) * (((splitSieveZ1Coeff t : ℚ) : ℝ) *
        (-(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) / 2)) +
      (-(m2 : ℝ) * (Real.log (erfReal xReal) / Real.log 2)) / (2 : ℝ) ^ t := by
    dsimp only [needLo]; push_cast
    have hpowPos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    have hdivLe : (z2Lo : ℝ) / (2 : ℝ) ^ t ≤
        (-(m2 : ℝ) * (Real.log (erfReal xReal) / Real.log 2)) / (2 : ℝ) ^ t :=
      div_le_div_of_nonneg_right hz2Le hpowPos.le
    linarith
  unfold splitSieveLog2CostReal
  dsimp only
  have hovLe : (ovLo : ℝ) ≤
      max 0 (-min 0
        (-((k1 : ℝ) * (((splitSieveZ1Coeff t : ℚ) : ℝ) *
            (-(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) / 2)) +
          (-(m2 : ℝ) * (Real.log (erfReal xReal) / Real.log 2)) / (2 : ℝ) ^ t) +
          ((max 2 t : ℕ) : ℝ) * sievePoolExpReal model * (beta : ℝ))) := by
    dsimp only [ovLo]
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
    apply max_le_max le_rfl
    have hnegMin : -min (0 : ℝ)
        (-((k1 : ℝ) * (((splitSieveZ1Coeff t : ℚ) : ℝ) *
            (-(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) / 2)) +
          (-(m2 : ℝ) * (Real.log (erfReal xReal) / Real.log 2)) / (2 : ℝ) ^ t) +
          ((max 2 t : ℕ) : ℝ) * sievePoolExpReal model * (beta : ℝ)) ≥
        ((k1 : ℝ) * (((splitSieveZ1Coeff t : ℚ) : ℝ) *
            (-(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) / 2)) +
          (-(m2 : ℝ) * (Real.log (erfReal xReal) / Real.log 2)) / (2 : ℝ) ^ t) -
          ((max 2 t : ℕ) : ℝ) * sievePoolExpReal model * (beta : ℝ) := by
      have := min_le_right (0 : ℝ)
        (-((k1 : ℝ) * (((splitSieveZ1Coeff t : ℚ) : ℝ) *
            (-(Real.log (min 1 ((2 * (lenBound : ℝ) + 1) / (q : ℝ))) / Real.log 2) / 2)) +
          (-(m2 : ℝ) * (Real.log (erfReal xReal) / Real.log 2)) / (2 : ℝ) ^ t) +
          ((max 2 t : ℕ) : ℝ) * sievePoolExpReal model * (beta : ℝ))
      linarith
    linarith
  cases quantum
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_add, one_mul]
    linarith
  · simp only [↓reduceIte, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
    linarith

private theorem checkSplitSieve2DBox_sound {n q m t bLo bHi kLo kHi prec : ℕ}
    {logQ : Interval} {lenBound targetBits : ℚ}
    {model : RedCostModel} {useD4f quantum : Bool}
    (hq : 2 ≤ q) (hprec : 10 ≤ prec) (hlenPos : 0 < lenBound)
    (hlogQ : logQ.Contains (Real.log (q : ℝ)))
    (hcert : checkSplitSieve2DBox n q m logQ lenBound model targetBits useD4f quantum t bLo bHi kLo kHi prec = true) :
    ∀ beta k1 : ℕ, bLo ≤ beta → beta ≤ bHi → kLo ≤ k1 → k1 ≤ kHi →
      (targetBits : ℝ) ≤ splitSieveLog2CostReal model n q m (lenBound : ℝ) useD4f beta k1 t quantum := by
  unfold checkSplitSieve2DBox at hcert
  have hgo : ∀ (rem loB hiB loK hiK : ℕ), (hiB - loB) + (hiK - loK) = rem →
      checkSplitSieve2DBox.go n q m logQ lenBound model targetBits useD4f quantum t prec loB hiB loK hiK = true →
      ∀ beta k1 : ℕ, loB ≤ beta → beta ≤ hiB → loK ≤ k1 → k1 ≤ hiK →
        (targetBits : ℝ) ≤ splitSieveLog2CostReal model n q m (lenBound : ℝ) useD4f beta k1 t quantum := by
    intro rem
    induction rem using Nat.strongRecOn with
    | ind rem ih =>
      intro loB hiB loK hiK hrem hok beta k1 hloB hhiB hloK hhiK
      have hnotEmpty : ¬ (loB > hiB ∨ loK > hiK) := by omega
      rw [checkSplitSieve2DBox.go] at hok
      rw [ite_eq_right hnotEmpty] at hok
      dsimp only at hok
      set lb := sisSplitSieveBoxCostLower n q m logQ lenBound model useD4f quantum t loB hiB loK hiK prec
      by_cases hlb : targetBits ≤ lb
      · have hlbR : (targetBits : ℝ) ≤ (lb : ℝ) := by exact_mod_cast hlb
        exact le_trans hlbR
          (sisSplitSieveBoxCostLower_sound hq hprec hlenPos hlogQ hloB hhiB hloK hhiK)
      · rw [ite_eq_right hlb] at hok
        by_cases hsp : hiB - loB ≥ hiK - loK
        · rw [ite_eq_left hsp] at hok
          by_cases heqB : loB = hiB
          · rw [ite_eq_left heqB] at hok; simp at hok
          · rw [ite_eq_right heqB] at hok
            simp only [Bool.and_eq_true] at hok
            set midB := (loB + hiB) / 2
            by_cases hbm : beta ≤ midB
            · exact ih ((midB - loB) + (hiK - loK)) (by omega) loB midB loK hiK rfl hok.1 beta k1 hloB hbm hloK hhiK
            · exact ih ((hiB - (midB + 1)) + (hiK - loK)) (by omega) (midB + 1) hiB loK hiK rfl hok.2 beta k1 (by omega) hhiB hloK hhiK
        · rw [ite_eq_right hsp] at hok
          simp only [Bool.and_eq_true] at hok
          set midK := (loK + hiK) / 2
          by_cases hkm : k1 ≤ midK
          · exact ih ((hiB - loB) + (midK - loK)) (by omega) loB hiB loK midK rfl hok.1 beta k1 hloB hhiB hloK hkm
          · exact ih ((hiB - loB) + (hiK - (midK + 1))) (by omega) loB hiB (midK + 1) hiK rfl hok.2 beta k1 hloB hhiB (by omega) hhiK
  exact hgo ((bHi - bLo) + (kHi - kLo)) bLo bHi kLo kHi rfl hcert

/-- **Kernel-Certified Unbounded Split-Sieve Soundness (`ePrint 2026/3399` + Quantum Grover, ALL 31 Models)**:
Whenever `certifySplitSieveUnbounded params model targetBits useD4f blockStep prec quantum = true`,
for EVERY `β ≥ 2`, EVERY valid peeled-row count `k1 ∈ [zshapeKqReal n q β m, n - 1]`, and EVERY
merge-tree depth `t ∈ [1, 4]`,
`(targetBits : ℝ) ≤ splitSieveLog2CostReal model params.n params.q params.effectiveM params.lengthBound useD4f β k1 t quantum`! -/
theorem certifySplitSieveUnbounded_sound {params : SISParams} {model : RedCostModel}
    {targetBits : ℚ} {useD4f : Bool} {blockStep prec : ℕ} {quantum : Bool}
    (hcert : certifySplitSieveUnbounded params model targetBits useD4f blockStep prec quantum = true) :
    ∀ beta k1 t : ℕ, 2 ≤ beta →
      zshapeKqReal params.n params.q beta params.effectiveM ≤ k1 →
      k1 < params.n →
      1 ≤ t → t ≤ 4 →
      (targetBits : ℝ) ≤
        splitSieveLog2CostReal model params.n params.q params.effectiveM
          (params.lengthBound : ℝ) useD4f beta k1 t quantum := by
  intro beta k1 t hb2 hk1Lo hk1Hi ht1 ht4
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
    have hovNn : 0 ≤ (if quantum then (1 / 2 : ℝ) else 1) * max 0 (-min 0
        (-((k1 : ℝ) * (((splitSieveZ1Coeff t : ℚ) : ℝ) *
            (-(Real.log (min 1 ((2 * (params.lengthBound : ℝ) + 1) / (params.q : ℝ))) / Real.log 2) / 2)) +
          (-((m - k1 : ℕ) : ℝ) * (Real.log (erfReal ((params.lengthBound : ℝ) * Real.sqrt (((m - k1 : ℕ) : ℝ) / 2) /
            Real.exp (sisGSALogNorm0Real (params.n - k1) params.q beta (m - k1)))) / Real.log 2)) / (2 : ℝ) ^ t) +
          ((max 2 t : ℕ) : ℝ) * sievePoolExpReal model * (beta : ℝ))) :=
      mul_nonneg (by cases quantum <;> norm_num) (le_max_left _ _)
    dsimp only; linarith
  have hlogQ := logRat_contains (params.q : ℚ) (by exact_mod_cast (show 0 < params.q by omega)) prec
  set bMax := bCut - 1
  have hbetaLeMax : beta ≤ bMax := by omega
  have hstripSound : ∀ lo hi : ℕ, lo ≤ beta → beta ≤ hi →
      (let kqLo := sisSplitSieveKqBlockLower params.n m lo hi (logRat (params.q : ℚ) prec) prec
       if kqLo ≥ params.n then true
       else
         checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 1 lo hi kqLo (params.n - 1) prec &&
         checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 2 lo hi kqLo (params.n - 1) prec &&
         checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 3 lo hi kqLo (params.n - 1) prec &&
         checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 4 lo hi kqLo (params.n - 1) prec) = true →
      (targetBits : ℝ) ≤
        splitSieveLog2CostReal model params.n params.q m (params.lengthBound : ℝ) useD4f beta k1 t quantum := by
    intro lo hi hlo hhi hst
    dsimp only at hst
    set kqLo := sisSplitSieveKqBlockLower params.n m lo hi (logRat (params.q : ℚ) prec) prec
    have hkqLoLe : kqLo ≤ k1 :=
      le_trans (sisSplitSieveKqBlockLower_sound hprec10 (by simpa using hlogQ) hlo hhi) hk1Lo
    have hnotGeN : ¬ kqLo ≥ params.n := by omega
    rw [ite_eq_right hnotGeN] at hst
    simp only [Bool.and_eq_true] at hst
    rcases hst with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have hcase : t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases hcase with rfl | rfl | rfl | rfl
    · exact checkSplitSieve2DBox_sound hq2 hprec10 hlenPos (by simpa using hlogQ) h1 beta k1 hlo hhi hkqLoLe (by omega)
    · exact checkSplitSieve2DBox_sound hq2 hprec10 hlenPos (by simpa using hlogQ) h2 beta k1 hlo hhi hkqLoLe (by omega)
    · exact checkSplitSieve2DBox_sound hq2 hprec10 hlenPos (by simpa using hlogQ) h3 beta k1 hlo hhi hkqLoLe (by omega)
    · exact checkSplitSieve2DBox_sound hq2 hprec10 hlenPos (by simpa using hlogQ) h4 beta k1 hlo hhi hkqLoLe (by omega)
  set lowOk := if bMax < 2 then true else
    (let kqLo := sisSplitSieveKqBlockLower params.n m 2 (min 40 bMax) (logRat (params.q : ℚ) prec) prec
     if kqLo ≥ params.n then true
     else
       checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 1 2 (min 40 bMax) kqLo (params.n - 1) prec &&
       checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 2 2 (min 40 bMax) kqLo (params.n - 1) prec &&
       checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 3 2 (min 40 bMax) kqLo (params.n - 1) prec &&
       checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 4 2 (min 40 bMax) kqLo (params.n - 1) prec)
  by_cases hlow : lowOk = false
  · rw [show (!lowOk) = true by simp [hlow]] at hcert; simp at hcert
  have hlowT : lowOk = true := by cases h : lowOk <;> simp_all
  rw [show (!lowOk) = false by simp [hlowT]] at hcert
  by_cases hb40 : beta ≤ 40
  · have hnotLt2 : ¬ (bMax < 2) := by omega
    dsimp only [lowOk] at hlowT
    rw [ite_eq_right hnotLt2] at hlowT
    exact hstripSound 2 (min 40 bMax) hb2 (by omega) hlowT
  · have hnotLe40 : ¬ (bMax ≤ 40) := by omega
    rw [ite_eq_right hnotLe40] at hcert
    set checkStrip : ℕ → ℕ → Bool := fun lo hi =>
      let kqLo := sisSplitSieveKqBlockLower params.n m lo hi (logRat (params.q : ℚ) prec) prec
      if kqLo ≥ params.n then true
      else
        checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 1 lo hi kqLo (params.n - 1) prec &&
        checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 2 lo hi kqLo (params.n - 1) prec &&
        checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 3 lo hi kqLo (params.n - 1) prec &&
        checkSplitSieve2DBox params.n params.q m (logRat (params.q : ℚ) prec) params.lengthBound model targetBits useD4f quantum 4 lo hi kqLo (params.n - 1) prec
    have hsweep : ∀ (rem cur : ℕ), bMax + 1 - cur = rem →
        certifySplitSieveUnbounded.sweep blockStep bMax checkStrip cur = true →
        cur ≤ beta →
        (targetBits : ℝ) ≤
          splitSieveLog2CostReal model params.n params.q m (params.lengthBound : ℝ) useD4f beta k1 t quantum := by
      intro rem
      induction rem using Nat.strongRecOn with
      | ind rem ih =>
        intro cur hrem hsw hcurLe
        have hnotGt : ¬ (cur > bMax) := by omega
        rw [certifySplitSieveUnbounded.sweep] at hsw
        rw [ite_eq_right hnotGt] at hsw
        dsimp only at hsw
        set hi := min bMax (cur + (blockStep - 1))
        by_cases hcb : checkStrip cur hi = true
        · rw [ite_eq_left hcb] at hsw
          by_cases hbb : beta ≤ hi
          · exact hstripSound cur hi hcurLe hbb hcb
          · exact ih (bMax + 1 - (hi + 1)) (by omega) (hi + 1) rfl hsw (by omega)
        · rw [ite_eq_right hcb] at hsw; simp at hsw
    exact hsweep (bMax + 1 - 41) 41 rfl hcert (by omega)

end

end FormalProof4FHE.LWE.Estimator.SIS
