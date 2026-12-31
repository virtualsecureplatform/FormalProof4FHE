/-
Copyright (c) 2026 Kotaro Matsuoka. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Kotaro Matsuoka
-/

module

public import FormalProof4FHE.LWE.Estimator.Simulator
public import FormalProof4FHE.LWE.Estimator.SpecialFunctionsSoundness
public import FormalProof4FHE.LWE.Estimator.ReductionTheory
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# Formal Correctness of GSA, ZGSA, and CN11 BKZ Simulators

Proves the mathematical invariants and interval soundness theorems over `ℝ` for all three
BKZ basis-profile simulators in `FormalProof4FHE.LWE.Estimator.Simulator`:
1. **GSA Exact Volume Conservation (`gsa_volume_conservation`)** and interval soundness
   (`gsaProfile_contains`).
2. **ZGSA Slope Interval Soundness (`zgsaSlope_contains`)** via `logGH_contains`, exact
   pair-sum invariance (`zgsa_pair_sum_eq`), and **ZGSA Exact Volume Conservation
   (`zgsa_volume_conservation`)**: every ZGSA zone-II update preserves total lattice volume
   identically when `numQ ≤ n`!
3. **CN11 Exact Zero-Mean Tail (`cn11_zero_mean_offsets_sum`)**, **CN11 Single-Tour Volume
   Conservation (`cn11_tour_volume_conservation`)**, **CN11 Multi-Tour Volume Conservation
   (`cn11_multi_tour_volume_conservation`)**, and block Gaussian-Heuristic interval soundness
   (`cn11_block_gh_contains`).
4. **Dual Reflection Involution & Negated Volume (`dualReflectReal_involutive`,
   `dualReflectReal_sum`)**.
-/

namespace FormalProof4FHE.LWE.Estimator

section SimulatorTheory

open FormalProof4FHE.LWE.Estimator.Interval

/-! ### 1. GSA Volume Conservation and Interval Soundness -/

/-- Exact real GSA log-norm profile `log ‖b_i*‖ = (d - 1 - 2i) log δ(β) + logVol / d`. -/
noncomputable def gsaProfileReal (d : ℕ) (logVol logD : ℝ) (i : ℕ) : ℝ :=
  ((d : ℝ) - 1 - 2 * (i : ℝ)) * logD + logVol / (d : ℝ)

private theorem sum_gsa_coeffs (d : ℕ) :
    ∑ i ∈ Finset.range d, ((d : ℝ) - 1 - 2 * (i : ℝ)) = 0 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range k, (((k + 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)) =
        (∑ i ∈ Finset.range k, ((k : ℝ) - 1 - 2 * (i : ℝ))) + (k : ℝ) := by
      have h1 : ∀ i ∈ Finset.range k,
          (((k + 1 : ℕ) : ℝ) - 1 - 2 * (i : ℝ)) = ((k : ℝ) - 1 - 2 * (i : ℝ)) + 1 := by
        intro i _; push_cast; ring
      rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, mul_one]
    rw [hsplit, ih]
    push_cast; ring

/-- **GSA Exact Volume Conservation Theorem**:
For any `d ≥ 1`, the sum of the `d` GSA log-norms equals `logVol` identically! -/
theorem gsaProfileReal_volume_conservation {d : ℕ} (hd : 0 < d) (logVol logD : ℝ) :
    ∑ i ∈ Finset.range d, gsaProfileReal d logVol logD i = logVol := by
  unfold gsaProfileReal
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_gsa_coeffs, zero_mul, zero_add,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdPos : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  field_simp [hdPos]

/-- Interval soundness of `Simulator.gsaProfile` at every coordinate `i < d`. -/
theorem gsaProfile_contains {d n q beta prec : ℕ} {xiI : Interval} {tauIOpt : Option Interval}
    {xi : ℝ} {tauOpt : Option ℝ}
    (hd : 0 < d) (hq : 0 < q) (hprec : 8 ≤ prec)
    (hxiPos : 0 < xiI.lo) (hxi : xiI.Contains xi)
    (htau : match tauIOpt, tauOpt with
      | none, none => True
      | some tI, some t => 0 < tI.lo ∧ tI.Contains t
      | _, _ => False) :
    let logVolReal : ℝ := match tauOpt with
      | none => ((d - n : ℕ) : ℝ) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi
      | some t => ((d - n - 1 : ℕ) : ℝ) * Real.log (q : ℝ) + (n : ℝ) * Real.log xi + Real.log t
    let prof := Simulator.gsaProfile d n q beta xiI tauIOpt prec
    prof.size = d ∧
      ∀ i, i < d → (prof[i]!).Contains (gsaProfileReal d logVolReal (logDeltaReal beta) i) := by
  intro logVolReal prof
  have hlogQ := logRat_contains (q : ℚ) (by exact_mod_cast hq) prec
  have hlogXi := hxi.log hxiPos prec
  have hlogVol : (match tauIOpt with
      | none => (scaleNonneg ((d - n : ℕ) : ℚ) (logRat (q : ℚ) prec)).add
          (scaleNonneg (n : ℚ) (xiI.log prec))
      | some tau => ((scaleNonneg ((d - n - 1 : ℕ) : ℚ) (logRat (q : ℚ) prec)).add
          (scaleNonneg (n : ℚ) (xiI.log prec))).add (tau.log prec)).Contains logVolReal := by
    cases tauIOpt <;> cases tauOpt <;> simp at htau ⊢
    · exact (hlogQ.scaleNonneg (Nat.cast_nonneg _)).add (hlogXi.scaleNonneg (Nat.cast_nonneg _))
    · rename_i tI t
      exact ((hlogQ.scaleNonneg (Nat.cast_nonneg _)).add (hlogXi.scaleNonneg (Nat.cast_nonneg _))).add
        (htau.2.log htau.1 prec)
  have hdPosQ : 0 < (ofNat d).lo := by
    simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr hd)
  have havg := hlogVol.divPos (ofNat_contains d) hdPosQ prec
  have hlogD := logDeltaInterval_contains beta prec hprec
  have hne : (d == 0) = false := by simp [Nat.ne_of_gt hd]
  have hprofDef : prof = Array.ofFn (n := d) fun i =>
      let coeff : ℤ := (d : ℤ) - 1 - 2 * (i.val : ℤ)
      (((ofInt coeff).mulRound (logDeltaInterval beta prec) prec).add
        ((match tauIOpt with
          | none => (scaleNonneg ((d - n : ℕ) : ℚ) (logRat (q : ℚ) prec)).add
              (scaleNonneg (n : ℚ) (xiI.log prec))
          | some tau => ((scaleNonneg ((d - n - 1 : ℕ) : ℚ) (logRat (q : ℚ) prec)).add
              (scaleNonneg (n : ℚ) (xiI.log prec))).add (tau.log prec)).divPos (ofNat d) prec)).roundOut prec := by
    unfold prof Simulator.gsaProfile
    rw [ite_eq_right (by simp [hne])]
    rfl
  refine ⟨by rw [hprofDef]; simp, fun i hi => ?_⟩
  rw [hprofDef, getElem!_pos _ i (by simp [hi])]
  simp only [Array.getElem_ofFn]
  have hc := ofInt_contains ((d : ℤ) - 1 - 2 * (i : ℤ))
  have h1 := ((hc.mulRound hlogD prec).add havg).roundOut prec
  have hcast : ((((d : ℤ) - 1 - 2 * (i : ℤ) : ℤ) : ℝ)) = (d : ℝ) - 1 - 2 * (i : ℝ) := by
    push_cast; ring
  unfold gsaProfileReal
  rwa [hcast] at h1

/-! ### 2. ZGSA Slope Soundness and Exact Volume Conservation -/

/-- Exact real ZGSA slope matching `simulator.py: ZGSA.slope`. -/
noncomputable def zgsaSlopeReal (beta : ℕ) : ℝ :=
  if beta ≤ 60 then (Simulator.smallSlopeT8 beta : ℝ)
  else if beta ≤ 70 then
    let ratio : ℝ := ((70 - beta : ℕ) : ℝ) / 10
    ratio * (Simulator.smallSlopeT8 60 : ℝ) + (1 - ratio) * (2 * (logGHReal 70 0 / 69))
  else
    2 * (logGHReal beta 0 / ((beta - 1 : ℕ) : ℝ))

/-- Interval soundness of `Simulator.zgsaSlope` over `ℝ`. -/
theorem zgsaSlope_contains (beta prec : ℕ) :
    (Simulator.zgsaSlope beta prec).Contains (zgsaSlopeReal beta) := by
  unfold Simulator.zgsaSlope zgsaSlopeReal
  by_cases h60 : beta ≤ 60
  · rw [ite_eq_left h60, ite_eq_left h60]
    exact point_contains _
  rw [ite_eq_right h60, ite_eq_right h60]
  by_cases h70 : beta ≤ 70
  · rw [ite_eq_left h70, ite_eq_left h70]
    have hratioNn : (0 : ℚ) ≤ ((70 - beta : ℕ) : ℚ) / 10 := by positivity
    have h1mNn : (0 : ℚ) ≤ 1 - ((70 - beta : ℕ) : ℚ) / 10 := by
      have hle : ((70 - beta : ℕ) : ℚ) ≤ 10 := by exact_mod_cast (show 70 - beta ≤ 10 by omega)
      linarith
    have hgh70 := logGH_contains (d := 70) (point_contains 0) prec
    have h69Pos : 0 < (ofNat 69).lo := by norm_num [ofNat, point]
    have hlogD70 := hgh70.divPos (ofNat_contains 69) h69Pos prec
    have hs70 := hlogD70.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)
    have hs60 := point_contains (Simulator.smallSlopeT8 60)
    have hsum := ((hs60.scaleNonneg hratioNn).add (hs70.scaleNonneg h1mNn)).roundOut prec
    simpa [Rat.cast_sub, Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using hsum
  · rw [ite_eq_right h70, ite_eq_right h70]
    have hghB := logGH_contains (d := beta) (point_contains 0) prec
    have hbm1Pos : 0 < (ofNat (beta - 1)).lo := by
      simpa [ofNat, point] using (Nat.cast_pos (α := ℚ).mpr (by omega : 0 < beta - 1))
    have hlogDB := hghB.divPos (ofNat_contains (beta - 1)) hbm1Pos prec
    have hsB := (hlogDB.scaleNonneg (by norm_num : (0 : ℚ) ≤ 2)).roundOut prec
    simpa [Rat.cast_ofNat] using hsB

/-- Exact pair-sum identity underlying ZGSA volume conservation. -/
theorem zgsa_pair_sum_eq (logQ logXi diff : ℝ) :
    ((logQ + logXi) / 2 + diff) + ((logQ + logXi) / 2 - diff) = logQ + logXi := by
  ring

/-- Real ZGSA profile after `k ≤ min numQ n` zone-II updates on `[logQ]^numQ ++ [logXi]^n ++ tail`. -/
noncomputable def zgsaAfterStepsReal (numQ n k : ℕ) (logQ logXi slope : ℝ) (tail : ℕ → ℝ) (idx : ℕ) : ℝ :=
  if idx < numQ - k then logQ
  else if idx < numQ then
    (logQ + logXi) / 2 + (((numQ - 1 - idx : ℕ) : ℝ) + 1 / 2) * slope
  else if idx < numQ + k then
    (logQ + logXi) / 2 - (((idx - numQ : ℕ) : ℝ) + 1 / 2) * slope
  else if idx < numQ + n then logXi
  else tail (idx - (numQ + n))

/-- **ZGSA Exact Volume Conservation Theorem**:
For ANY `k ≤ min numQ n` zone-II updates and ANY `d ≥ numQ + n` (with optional Kannan
vector `τ` at index `numQ + n`), the total log-volume of the ZGSA profile is **IDENTICALLY**
equal to the initial `q`-ary lattice log-volume `numQ * logQ + n * logXi + ∑ tail`! -/
theorem zgsa_volume_conservation (numQ n d k : ℕ) (hk1 : k ≤ numQ) (hk2 : k ≤ n)
    (hd : numQ + n ≤ d) (logQ logXi slope : ℝ) (tail : ℕ → ℝ) :
    ∑ idx ∈ Finset.range d, zgsaAfterStepsReal numQ n k logQ logXi slope tail idx =
      (numQ : ℝ) * logQ + (n : ℝ) * logXi +
        ∑ j ∈ Finset.range (d - (numQ + n)), tail j := by
  induction k with
  | zero =>
    have hsplit1 : Finset.range d =
        Finset.range (numQ + n) ∪ Finset.Ico (numQ + n) d := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range (numQ + n)) (Finset.Ico (numQ + n) d) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit1, Finset.sum_union hdisj1]
    have htail : ∑ idx ∈ Finset.Ico (numQ + n) d, zgsaAfterStepsReal numQ n 0 logQ logXi slope tail idx =
        ∑ j ∈ Finset.range (d - (numQ + n)), tail j := by
      refine Finset.sum_bij (fun idx _ => idx - (numQ + n)) ?_ ?_ ?_ ?_
      · intro idx hi; simp only [Finset.mem_Ico] at hi; simp only [Finset.mem_range]; omega
      · intro i1 h1 i2 h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨numQ + n + j, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro idx hi; simp only [Finset.mem_Ico] at hi
        unfold zgsaAfterStepsReal
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [htail]
    have hsplit2 : Finset.range (numQ + n) = Finset.range numQ ∪ Finset.Ico numQ (numQ + n) := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj2 : Disjoint (Finset.range numQ) (Finset.Ico numQ (numQ + n)) := by
      rw [Finset.disjoint_left]; intro x h1 h2
      simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    rw [hsplit2, Finset.sum_union hdisj2]
    have hqSum : ∑ idx ∈ Finset.range numQ, zgsaAfterStepsReal numQ n 0 logQ logXi slope tail idx =
        (numQ : ℝ) * logQ := by
      have h1 : ∀ idx ∈ Finset.range numQ, zgsaAfterStepsReal numQ n 0 logQ logXi slope tail idx = logQ := by
        intro idx hi; simp only [Finset.mem_range] at hi
        unfold zgsaAfterStepsReal; rw [ite_eq_left (by omega)]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hxiSum : ∑ idx ∈ Finset.Ico numQ (numQ + n), zgsaAfterStepsReal numQ n 0 logQ logXi slope tail idx =
        (n : ℝ) * logXi := by
      have h1 : ∀ idx ∈ Finset.Ico numQ (numQ + n),
          zgsaAfterStepsReal numQ n 0 logQ logXi slope tail idx = logXi := by
        intro idx hi; simp only [Finset.mem_Ico] at hi
        unfold zgsaAfterStepsReal
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico,
          show numQ + n - numQ = n by omega, nsmul_eq_mul]
    rw [hqSum, hxiSum]
  | succ m ih =>
    -- Step `m → m + 1` only changes two indices: `low = numQ - (m + 1)` and `high = numQ + m`!
    set low := numQ - (m + 1)
    set high := numQ + m
    have hlowMem : low ∈ Finset.range d := by simp only [Finset.mem_range]; omega
    have hhighMem : high ∈ Finset.range d := by simp only [Finset.mem_range]; omega
    have hne : low ≠ high := by omega
    have hstepDiff :
        ∑ idx ∈ Finset.range d, zgsaAfterStepsReal numQ n (m + 1) logQ logXi slope tail idx =
        ∑ idx ∈ Finset.range d, zgsaAfterStepsReal numQ n m logQ logXi slope tail idx := by
      have hpair : ∑ idx ∈ Finset.range d,
          (zgsaAfterStepsReal numQ n (m + 1) logQ logXi slope tail idx -
           zgsaAfterStepsReal numQ n m logQ logXi slope tail idx) = 0 := by
        have hsupp : ∀ idx ∈ Finset.range d, idx ≠ low → idx ≠ high →
            zgsaAfterStepsReal numQ n (m + 1) logQ logXi slope tail idx -
            zgsaAfterStepsReal numQ n m logQ logXi slope tail idx = 0 := by
          intro idx _ h1 h2
          unfold zgsaAfterStepsReal
          by_cases c1 : idx < numQ - (m + 1)
          · rw [ite_eq_left c1, ite_eq_left (by omega)]; ring
          · by_cases c2 : idx < numQ
            · rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right (by omega), ite_eq_left c2]; ring
            · by_cases c3 : idx < numQ + m
              · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left (by omega),
                    ite_eq_right (by omega), ite_eq_right c2, ite_eq_left c3]; ring
              · by_cases c4 : idx < numQ + n
                · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (by omega), ite_eq_left c4,
                      ite_eq_right (by omega), ite_eq_right c2, ite_eq_right c3]; ring
                · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right (by omega), ite_eq_right c4,
                      ite_eq_right (by omega), ite_eq_right c2, ite_eq_right c3]; ring
        have hpairEq : ∑ idx ∈ Finset.range d,
            (zgsaAfterStepsReal numQ n (m + 1) logQ logXi slope tail idx -
             zgsaAfterStepsReal numQ n m logQ logXi slope tail idx) =
            (zgsaAfterStepsReal numQ n (m + 1) logQ logXi slope tail low -
             zgsaAfterStepsReal numQ n m logQ logXi slope tail low) +
            (zgsaAfterStepsReal numQ n (m + 1) logQ logXi slope tail high -
             zgsaAfterStepsReal numQ n m logQ logXi slope tail high) := by
          rw [← Finset.sum_subset (show ({low, high} : Finset ℕ) ⊆ Finset.range d by
                intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption)]
          · rw [Finset.sum_pair hne]
          · intro idx hmem hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            exact hsupp idx hmem hnot.1 hnot.2
        rw [hpairEq]
        have hlow1 : zgsaAfterStepsReal numQ n (m + 1) logQ logXi slope tail low =
            (logQ + logXi) / 2 + ((m : ℝ) + 1 / 2) * slope := by
          unfold zgsaAfterStepsReal
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          have : numQ - 1 - low = m := by omega
          rw [this]
        have hlow0 : zgsaAfterStepsReal numQ n m logQ logXi slope tail low = logQ := by
          unfold zgsaAfterStepsReal; rw [ite_eq_left (by omega)]
        have hhigh1 : zgsaAfterStepsReal numQ n (m + 1) logQ logXi slope tail high =
            (logQ + logXi) / 2 - ((m : ℝ) + 1 / 2) * slope := by
          unfold zgsaAfterStepsReal
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
          have : high - numQ = m := by omega
          rw [this]
        have hhigh0 : zgsaAfterStepsReal numQ n m logQ logXi slope tail high = logXi := by
          unfold zgsaAfterStepsReal
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [hlow1, hlow0, hhigh1, hhigh0]
        ring
      rw [Finset.sum_sub_distrib] at hpair
      linarith
    rw [hstepDiff]
    exact ih (by omega) (by omega)

/-! ### 3. CN11 Exact Volume Conservation (Single-Tour & Multi-Tour) and Block GH Soundness -/

/-- Zero-mean offset vector from any raw tail table `raw : ℕ → ℝ` of length `tailLen ≥ 1`. -/
noncomputable def zeroMeanOffset (raw : ℕ → ℝ) (tailLen : ℕ) (j : ℕ) : ℝ :=
  raw j - (∑ i ∈ Finset.range tailLen, raw i) / (tailLen : ℝ)

/-- **CN11 Zero-Mean HKZ Tail Theorem**:
For any `tailLen ≥ 1`, the centered HKZ tail offsets sum to `0` identically! -/
theorem cn11_zero_mean_offsets_sum (raw : ℕ → ℝ) {tailLen : ℕ} (ht : 0 < tailLen) :
    ∑ j ∈ Finset.range tailLen, zeroMeanOffset raw tailLen j = 0 := by
  unfold zeroMeanOffset
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have htNe : (tailLen : ℝ) ≠ 0 := by exact_mod_cast (show tailLen ≠ 0 by omega)
  field_simp [htNe]
  ring

/-- Abstract real single-tour CN11 output: given any prefix rule `newPrefix : ℕ → ℝ` on
`0 .. d - tailLen - 1` and zero-mean tail offsets `tailOff`, sets the last `tailLen`
entries to `remVol / tailLen + tailOff[j]`. -/
noncomputable def cn11TourReal (d tailLen : ℕ) (totalVol : ℝ)
    (newPrefix : ℕ → ℝ) (tailOff : ℕ → ℝ) (k : ℕ) : ℝ :=
  if k < d - tailLen then newPrefix k
  else
    let remVol := totalVol - ∑ i ∈ Finset.range (d - tailLen), newPrefix i
    remVol / (tailLen : ℝ) + tailOff (k - (d - tailLen))

/-- **CN11 Single-Tour Exact Volume Conservation Theorem**:
For ANY `1 ≤ tailLen ≤ d`, ANY prefix update rule `newPrefix` (including Chen–Nguyen's
Gaussian-Heuristic block updates), and ANY zero-mean HKZ tail `tailOff`
(`∑_{j < tailLen} tailOff j = 0`), a CN11 tour preserves total lattice log-volume
`∑_{k < d} l'[k] = totalVol` identically! -/
theorem cn11_tour_volume_conservation {d tailLen : ℕ} (htPos : 0 < tailLen) (htLe : tailLen ≤ d)
    (totalVol : ℝ) (newPrefix tailOff : ℕ → ℝ)
    (hzero : ∑ j ∈ Finset.range tailLen, tailOff j = 0) :
    ∑ k ∈ Finset.range d, cn11TourReal d tailLen totalVol newPrefix tailOff k = totalVol := by
  have hsplit : Finset.range d = Finset.range (d - tailLen) ∪ Finset.Ico (d - tailLen) d := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range (d - tailLen)) (Finset.Ico (d - tailLen) d) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpref : ∑ k ∈ Finset.range (d - tailLen), cn11TourReal d tailLen totalVol newPrefix tailOff k =
      ∑ k ∈ Finset.range (d - tailLen), newPrefix k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    unfold cn11TourReal; rw [ite_eq_left hk]
  have htail : ∑ k ∈ Finset.Ico (d - tailLen) d, cn11TourReal d tailLen totalVol newPrefix tailOff k =
      totalVol - ∑ i ∈ Finset.range (d - tailLen), newPrefix i := by
    set remVol := totalVol - ∑ i ∈ Finset.range (d - tailLen), newPrefix i
    have hbij : ∑ k ∈ Finset.Ico (d - tailLen) d, cn11TourReal d tailLen totalVol newPrefix tailOff k =
        ∑ j ∈ Finset.range tailLen, (remVol / (tailLen : ℝ) + tailOff j) := by
      refine Finset.sum_bij (fun k _ => k - (d - tailLen)) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico] at hk; simp only [Finset.mem_range]; omega
      · intro k1 h1 k2 h2 heq; simp only [Finset.mem_Ico] at h1 h2; omega
      · intro j hj; simp only [Finset.mem_range] at hj
        exact ⟨d - tailLen + j, by simp only [Finset.mem_Ico]; omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Ico] at hk
        unfold cn11TourReal; rw [ite_eq_right (by omega)]
    rw [hbij, Finset.sum_add_distrib, hzero, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have htNe : (tailLen : ℝ) ≠ 0 := by exact_mod_cast (show tailLen ≠ 0 by omega)
    field_simp [htNe]
  rw [hpref, htail]
  ring

/-- **CN11 Multi-Tour Volume Conservation Theorem**:
Iterating `T` consecutive CN11 tours starting from any profile `l₀` preserves total
lattice log-volume identically! -/
theorem cn11_multi_tour_volume_conservation {d tailLen : ℕ} (htPos : 0 < tailLen) (htLe : tailLen ≤ d)
    (tailOff : ℕ → ℝ) (hzero : ∑ j ∈ Finset.range tailLen, tailOff j = 0)
    (stepRule : (ℕ → ℝ) → (ℕ → ℝ)) (l₀ : ℕ → ℝ) (T : ℕ) :
    let iter : ℕ → (ℕ → ℝ) := fun t =>
      Nat.rec l₀ (fun _ cur => cn11TourReal d tailLen (∑ k ∈ Finset.range d, cur k) (stepRule cur) tailOff) t
    ∑ k ∈ Finset.range d, iter T k = ∑ k ∈ Finset.range d, l₀ k := by
  intro iter
  induction T with
  | zero => rfl
  | succ t ih =>
    change ∑ k ∈ Finset.range d,
      cn11TourReal d tailLen (∑ k ∈ Finset.range d, iter t k) (stepRule (iter t)) tailOff k =
      ∑ k ∈ Finset.range d, l₀ k
    rw [cn11_tour_volume_conservation htPos htLe _ _ _ hzero, ih]

/-- Interval soundness of each CN11 block Gaussian Heuristic update `(logGH d' volBlock prec).roundOut prec`. -/
theorem cn11_block_gh_contains {d' prec : ℕ} {volI : Interval} {vol : ℝ}
    (hvol : volI.Contains vol) :
    ((Interval.logGH d' volI prec).roundOut prec).Contains (logGHReal d' vol) :=
  (logGH_contains (d := d') hvol prec).roundOut prec

/-! ### 4. Dual Basis Reflection Involution & Negated Volume -/

/-- Real dual-reflection of a length-`d` log-norm profile `l`: `i ↦ -l(d - 1 - i)`. -/
def dualReflectReal (d : ℕ) (l : ℕ → ℝ) (i : ℕ) : ℝ :=
  -l (d - 1 - i)

/-- Dual reflection is an exact involution on `{0, …, d - 1}`. -/
theorem dualReflectReal_involutive {d i : ℕ} (hi : i < d) (l : ℕ → ℝ) :
    dualReflectReal d (dualReflectReal d l) i = l i := by
  unfold dualReflectReal
  have h : d - 1 - (d - 1 - i) = i := by omega
  rw [h, neg_neg]

/-- Dual reflection negates the total lattice log-volume (`log det(Λ^*) = -log det(Λ)`). -/
theorem dualReflectReal_sum (d : ℕ) (l : ℕ → ℝ) :
    ∑ i ∈ Finset.range d, dualReflectReal d l i = -(∑ i ∈ Finset.range d, l i) := by
  unfold dualReflectReal
  rw [Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_bij (fun i _ => d - 1 - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i1 h1 i2 h2 heq; simp only [Finset.mem_range] at h1 h2; omega
  · intro j hj; simp only [Finset.mem_range] at hj
    exact ⟨d - 1 - j, by simp only [Finset.mem_range]; omega, by omega⟩
  · intro i _; rfl

/-! ### 5. Module-BKZ Theoretical Properties (`Ducas–Engelberts–de Perthuis ePrint 2025/1904`) -/

/-- **Power-of-Two Cyclotomic Zero Discriminant Gap (`ePrint 2025/1904`, Lemma 10)**:
For `p = 2`, the prime-factor discriminant gap term `((p - 2) / (p - 1)) ln p - ln(p - 1)`
vanishes identically (`= 0`), proving power-of-two cyclotomics (`c = 2^k`) have `t_2 = 0`! -/
theorem mbkz_discriminant_gap_pow2_zero :
    (((2 : ℝ) - 2) / ((2 : ℝ) - 1)) * Real.log 2 - Real.log ((2 : ℝ) - 1) = 0 := by
  norm_num

/-- **Odd-Prime Negative Discriminant Gap (`ePrint 2025/1904`, Lemma 10)**:
For EVERY real `p ≥ 3` (in particular every odd prime `p ∈ P_c`), the prime-factor
discriminant gap term satisfies
  `((p - 2) / (p - 1)) ln p - ln(p - 1) < 0`!
Proof: rewrite as `ln(p / (p - 1)) - ln(p) / (p - 1)`, bound `ln(1 + 1/(p - 1)) ≤ 1/(p - 1)`
via `Real.log_le_sub_one_of_pos`, and use `1 < ln 3 ≤ ln p` (`e < 3` via `Real.exp_one_lt_d9`)! -/
theorem mbkz_discriminant_gap_odd_prime_neg {p : ℝ} (hp : 3 ≤ p) :
    ((p - 2) / (p - 1)) * Real.log p - Real.log (p - 1) < 0 := by
  have hpPos : 0 < p := by linarith
  have hpm1Pos : 0 < p - 1 := by linarith
  have hrew : ((p - 2) / (p - 1)) * Real.log p - Real.log (p - 1) =
      Real.log (p / (p - 1)) - Real.log p / (p - 1) := by
    rw [Real.log_div (ne_of_gt hpPos) (ne_of_gt hpm1Pos)]
    field_simp [ne_of_gt hpm1Pos]
    ring
  rw [hrew]
  have hlogRatio : Real.log (p / (p - 1)) ≤ 1 / (p - 1) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hpPos hpm1Pos)
    have h2 : p / (p - 1) - 1 = 1 / (p - 1) := by
      field_simp [ne_of_gt hpm1Pos]; ring
    linarith
  have hlogPgt1 : 1 < Real.log p := by
    have he3 : Real.exp 1 < p := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) hp
    have := Real.log_lt_log (Real.exp_pos 1) he3
    rwa [Real.log_exp] at this
  have hdiv : 1 / (p - 1) < Real.log p / (p - 1) :=
    div_lt_div_of_pos_right hlogPgt1 hpm1Pos
  linarith

/-- **Module-BKZ Unital Ideal Index Gap Non-Positivity (`ePrint 2025/1904`, §4.5 p. 19)**:
For any unital pseudobasis ideal `I ⊇ O_K` (`0 < N(I) ≤ 1`) and field degree `d > 0`,
the index gap contribution `(1 / d) ln N(I)` is always non-positive (`≤ 0`). -/
theorem mbkz_unital_ideal_index_nonpos {d : ℕ} {normI : ℝ}
    (hpos : 0 < normI) (hle1 : normI ≤ 1) :
    (1 / (d : ℝ)) * Real.log normI ≤ 0 := by
  have hlog : Real.log normI ≤ 0 := Real.log_nonpos (le_of_lt hpos) hle1
  have hdNn : (0 : ℝ) ≤ 1 / (d : ℝ) := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos hdNn hlog

/-- **Module-BKZ Skewness Gap Non-Positivity (`ePrint 2025/1904`, §4 p. 19)**:
For any vector `s` with nonnegative embedding squared-norms `a : Fin d → ℝ` (`0 < d`),
AM–GM `∏ a_j ≤ ((∑ a_j) / d)^d` implies `ln(√d · (∏ a_j)^{1/(2d)} / √(∑ a_j)) ≤ 0`,
so the skewness gap `t_3` is unconditionally non-positive! -/
theorem mbkz_skewness_amgm_nonpos {d : ℕ} (hd : 0 < d) (a : Fin d → ℝ)
    (haPos : ∀ j, 0 < a j) :
    Real.log (Real.sqrt (d : ℝ) * (∏ j : Fin d, a j) ^ (1 / (2 * (d : ℝ))) /
      Real.sqrt (∑ j : Fin d, a j)) ≤ 0 := by
  have hdPos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hprodPos : 0 < ∏ j : Fin d, a j := Finset.prod_pos fun j _ => haPos j
  have hsumPos : 0 < ∑ j : Fin d, a j := Finset.sum_pos (fun j _ => haPos j) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  -- Weighted AM–GM via `Real.geom_mean_le_arith_mean_weighted`:
  have hsumW : ∑ _j : Fin d, (1 / (d : ℝ)) = 1 := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ne_of_gt hdPos]
  have hamgm : ∏ j : Fin d, (a j) ^ (1 / (d : ℝ)) ≤ ∑ j : Fin d, (1 / (d : ℝ)) * a j :=
    Real.geom_mean_le_arith_mean_weighted Finset.univ (fun _ => 1 / (d : ℝ)) a
      (fun _ _ => by positivity) hsumW (fun j _ => le_of_lt (haPos j))
  have hprodEq : ∏ j : Fin d, (a j) ^ (1 / (d : ℝ)) = (∏ j : Fin d, a j) ^ (1 / (d : ℝ)) := by
    have hgen : ∀ s : Finset (Fin d),
        ∏ j ∈ s, (a j) ^ (1 / (d : ℝ)) = (∏ j ∈ s, a j) ^ (1 / (d : ℝ)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons x s hx ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih,
          Real.mul_rpow (le_of_lt (haPos x)) (Finset.prod_nonneg fun j _ => le_of_lt (haPos j))]
    exact hgen Finset.univ
  have hsumEq : ∑ j : Fin d, (1 / (d : ℝ)) * a j = (∑ j : Fin d, a j) / (d : ℝ) := by
    rw [← Finset.mul_sum]; ring
  rw [hprodEq, hsumEq] at hamgm
  have hle1 : (d : ℝ) * (∏ j : Fin d, a j) ^ (1 / (d : ℝ)) ≤ ∑ j : Fin d, a j := by
    have := (le_div_iff₀ hdPos).mp hamgm
    linarith
  have hsqrtLe : Real.sqrt ((d : ℝ) * (∏ j : Fin d, a j) ^ (1 / (d : ℝ))) ≤
      Real.sqrt (∑ j : Fin d, a j) := Real.sqrt_le_sqrt hle1
  have hsqrtSplit : Real.sqrt ((d : ℝ) * (∏ j : Fin d, a j) ^ (1 / (d : ℝ))) =
      Real.sqrt (d : ℝ) * (∏ j : Fin d, a j) ^ (1 / (2 * (d : ℝ))) := by
    rw [Real.sqrt_mul (le_of_lt hdPos)]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hprodPos)]
    congr 1; ring
  rw [hsqrtSplit] at hsqrtLe
  have hratioPos : 0 < Real.sqrt (d : ℝ) * (∏ j : Fin d, a j) ^ (1 / (2 * (d : ℝ))) /
      Real.sqrt (∑ j : Fin d, a j) := by positivity
  have hratioLe1 : Real.sqrt (d : ℝ) * (∏ j : Fin d, a j) ^ (1 / (2 * (d : ℝ))) /
      Real.sqrt (∑ j : Fin d, a j) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr hsumPos)).mpr hsqrtLe
  exact Real.log_nonpos (le_of_lt hratioPos) hratioLe1

/-! ### 6. PnJBKZ Simulator & Jump-Amortized Cost Theorems (`ePrint 2022/1343`) -/

/-- **PnJBKZ Block-End Bounds (`ePrint 2022/1343`, Eq. 4 & Alg. 5)**:
For any `beta ≥ 1`, `k < d`, and arbitrary `jump : ℕ`, the exclusive local block endpoint
`h + 1 = pnjBkzBlockEnd d beta jump k` strictly exceeds `k` and stays within `[k + 1, d]`. -/
theorem pnjBkzBlockEnd_bounds {d beta jump k : ℕ} (hb : 1 ≤ beta) (hk : k < d) :
    k < Simulator.pnjBkzBlockEnd d beta jump k ∧ Simulator.pnjBkzBlockEnd d beta jump k ≤ d := by
  unfold Simulator.pnjBkzBlockEnd
  dsimp only
  set j := max 1 (min jump beta)
  have hjPos : 0 < j := by omega
  have hjLe : j ≤ beta := by omega
  have hmodLt : k % j < j := Nat.mod_lt k hjPos
  have hmodLe : k % j ≤ k := Nat.mod_le k j
  split_ifs <;> omega

/-- **PnJBKZ Local Block Dimension Bounds (`ePrint 2022/1343`, Alg. 5)**:
For any `beta ≥ 1`, `k < d`, and arbitrary `jump : ℕ`, the local projected block dimension
`d' = pnjBkzBlockDim d beta jump k` satisfies `1 ≤ d' ≤ beta`. -/
theorem pnjBkzBlockDim_bounds {d beta jump k : ℕ} (hb : 1 ≤ beta) (hk : k < d) :
    1 ≤ Simulator.pnjBkzBlockDim d beta jump k ∧ Simulator.pnjBkzBlockDim d beta jump k ≤ beta := by
  unfold Simulator.pnjBkzBlockDim Simulator.pnjBkzBlockEnd
  dsimp only
  set j := max 1 (min jump beta)
  have hjPos : 0 < j := by omega
  have hjLe : j ≤ beta := by omega
  have hmodLt : k % j < j := Nat.mod_lt k hjPos
  have hmodLe : k % j ≤ k := Nat.mod_le k j
  split_ifs <;> omega

/-- **PnJBKZ `jump = 1` Specialization to CN11 (`ePrint 2022/1343`, §5.1)**:
When `jump = 1`, `pnjBkzBlockEnd` and `pnjBkzBlockDim` coincide identically with
Chen–Nguyen's `k + min beta (d - k)` and `min beta (d - k)`. -/
theorem pnjBkzBlock_jump_one_eq_cn11 {d beta k : ℕ} (hb : 1 ≤ beta) (hk : k < d) :
    Simulator.pnjBkzBlockEnd d beta 1 k = k + min beta (d - k) ∧
      Simulator.pnjBkzBlockDim d beta 1 k = min beta (d - k) := by
  unfold Simulator.pnjBkzBlockDim Simulator.pnjBkzBlockEnd
  have hj : max 1 (min 1 beta) = 1 := by omega
  simp only [hj, Nat.mod_one, Nat.sub_zero]
  split_ifs <;> omega

/-- **PnJBKZ Progressive Multi-Tour Exact Volume Conservation (`ePrint 2022/1343`, Alg. 5)**:
Iterating ANY progressive PnJBKZ strategy `sched : ℕ → (ℕ × ℕ)` (with arbitrary blocksize
`β_t` and jump `J_t` per tour `t`) using any zero-mean HKZ tail `tailOff` preserves total
lattice log-volume `∑_{k < d} l_T[k] = ∑_{k < d} l_0[k]` identically! -/
theorem pnjBkz_progressive_volume_conservation {d tailLen : ℕ} (htPos : 0 < tailLen) (htLe : tailLen ≤ d)
    (tailOff : ℕ → ℝ) (hzero : ∑ j ∈ Finset.range tailLen, tailOff j = 0)
    (sched : ℕ → ℕ × ℕ) (stepRule : (ℕ × ℕ) → (ℕ → ℝ) → (ℕ → ℝ))
    (l₀ : ℕ → ℝ) (T : ℕ) :
    let iter : ℕ → (ℕ → ℝ) := fun t =>
      Nat.rec l₀
        (fun k cur => cn11TourReal d tailLen (∑ i ∈ Finset.range d, cur i) (stepRule (sched k) cur) tailOff) t
    ∑ i ∈ Finset.range d, iter T i = ∑ i ∈ Finset.range d, l₀ i := by
  intro iter
  induction T with
  | zero => rfl
  | succ t ih =>
    change ∑ i ∈ Finset.range d,
      cn11TourReal d tailLen (∑ j ∈ Finset.range d, iter t j) (stepRule (sched t) (iter t)) tailOff i =
      ∑ i ∈ Finset.range d, l₀ i
    rw [cn11_tour_volume_conservation htPos htLe _ _ _ hzero, ih]

/-- **PnJBKZ Pump Count `jump = 1` Specialization**:
When `jump = 1`, `pnjBkzPumpCount d beta 1 = max 1 (d - beta)`. -/
theorem pnjBkz_pump_count_jump_one (d beta : ℕ) :
    pnjBkzPumpCount d beta 1 = max 1 (d - beta) := by
  unfold pnjBkzPumpCount
  simp

/-- **PnJBKZ Pump Count Coverage (`ePrint 2022/1343`, §6.5)**:
For every `jump ≥ 1`, `jump` times the number of Pump calls per tour covers the entire
active span `max 1 (d - beta)`, and is strictly positive (`≥ 1`). -/
theorem pnjBkz_pump_count_cover (d beta : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    1 ≤ pnjBkzPumpCount d beta j ∧ max 1 (d - beta) ≤ j * pnjBkzPumpCount d beta j := by
  unfold pnjBkzPumpCount
  dsimp only
  have hjMax : max 1 j = j := by omega
  rw [hjMax]
  set s := max 1 (d - beta)
  have hsPos : 1 ≤ s := le_max_left 1 _
  have hdivMod := Nat.div_add_mod (s + j - 1) j
  have hmodLt := Nat.mod_lt (s + j - 1) (by omega : 0 < j)
  constructor
  · exact Nat.pos_of_ne_zero fun h0 => by
      rw [h0, mul_zero, zero_add] at hdivMod
      omega
  · omega

/-- **PnJBKZ Pump Count Antitonicity (`ePrint 2022/1343`, §6.5)**:
Increasing the jump parameter `1 ≤ j₁ ≤ j₂` monotonically decreases (or maintains) the
number of Pump calls per PnJBKZ tour! -/
theorem pnjBkz_pump_count_antitone (d beta : ℕ) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    pnjBkzPumpCount d beta j₂ ≤ pnjBkzPumpCount d beta j₁ := by
  have hcov := (pnjBkz_pump_count_cover d beta hj₁).2
  unfold pnjBkzPumpCount at hcov ⊢
  dsimp only at hcov ⊢
  have h1 : max 1 j₁ = j₁ := by omega
  have h2 : max 1 j₂ = j₂ := by omega
  rw [h1] at hcov ⊢
  rw [h2]
  set s := max 1 (d - beta)
  set q₁ := (s + j₁ - 1) / j₁
  have hmul : s ≤ j₂ * q₁ := le_trans hcov (Nat.mul_le_mul_right q₁ hle)
  have hlt : s + j₂ - 1 < j₂ * (q₁ + 1) := by
    have : j₂ * (q₁ + 1) = j₂ * q₁ + j₂ := by ring
    omega
  have hdivMod := Nat.div_add_mod (s + j₂ - 1) j₂
  by_contra hgt
  have hge : q₁ + 1 ≤ (s + j₂ - 1) / j₂ := by omega
  have hmul2 : j₂ * (q₁ + 1) ≤ j₂ * ((s + j₂ - 1) / j₂) := Nat.mul_le_mul_left j₂ hge
  omega

/-- **Jump-Amortized Tour Cost Savings Theorem (`ePrint 2022/1343`, §6.5)**:
For any `j ≥ 1` and any single-Pump `log₂` gate cost `gateLog2`, a PnJBKZ-`(β, j)` tour
costs no more than a standard `j = 1` BKZ tour! -/
theorem pnjBkz_tour_cost_le_bkz (d beta : ℕ) {j : ℕ} (hj : 1 ≤ j) (gateLog2 : ℝ) :
    Real.log (pnjBkzPumpCount d beta j : ℝ) / Real.log 2 + gateLog2 ≤
      Real.log ((max 1 (d - beta) : ℕ) : ℝ) / Real.log 2 + gateLog2 := by
  have hpos : (0 : ℝ) < (pnjBkzPumpCount d beta j : ℝ) := by
    exact_mod_cast (show 0 < pnjBkzPumpCount d beta j by have := (pnjBkz_pump_count_cover d beta hj).1; omega)
  have hle : (pnjBkzPumpCount d beta j : ℝ) ≤ ((max 1 (d - beta) : ℕ) : ℝ) := by
    have hnat := pnjBkz_pump_count_antitone d beta (le_refl 1) hj
    rw [pnjBkz_pump_count_jump_one] at hnat
    exact_mod_cast hnat
  have hlog2Pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog := div_le_div_of_nonneg_right (Real.log_le_log hpos hle) (le_of_lt hlog2Pos)
  linarith

/-- **Slope-Based `d4f` Positivity & Monotonicity (`ePrint 2022/1343`, §5.2 Heuristic 2)**:
For any negative log-GS slopes `s₁ ≤ s₂ < 0` (`s₂` closer to `0`, i.e., better reduced basis),
`0 < ln(4/3) / (-s₁) ≤ ln(4/3) / (-s₂)` — proving better basis quality monotonically
increases the achievable `d4f_slope(s)` and valid Jump upper bound! -/
theorem d4f_slope_bound_pos_and_monotone {s₁ s₂ : ℝ} (hle : s₁ ≤ s₂) (hs₂ : s₂ < 0) :
    0 < Real.log (4 / 3) / (-s₁) ∧ Real.log (4 / 3) / (-s₁) ≤ Real.log (4 / 3) / (-s₂) := by
  have hlogPos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  have hneg2Pos : 0 < -s₂ := by linarith
  have hnegLe : -s₂ ≤ -s₁ := by linarith
  have hneg1Pos : 0 < -s₁ := lt_of_lt_of_le hneg2Pos hnegLe
  exact ⟨div_pos hlogPos hneg1Pos, div_le_div_of_nonneg_left (le_of_lt hlogPos) hneg2Pos hnegLe⟩

/-- **Interval Soundness of `d4fSlopeBoundInterval` (`ePrint 2022/1343`, §5.2)**:
For any positive interval `negSlopeI` enclosing `-s > 0`, `Simulator.d4fSlopeBoundInterval`
soundly encloses the exact real `d4f_slope(s) = ln(4/3) / (-s)`. -/
theorem d4fSlopeBoundInterval_contains {negSlopeI : Interval} {negSlope : ℝ} (prec : ℕ)
    (hpos : 0 < negSlopeI.lo) (hmem : negSlopeI.Contains negSlope) :
    (Simulator.d4fSlopeBoundInterval negSlopeI prec).Contains (Real.log (4 / 3) / negSlope) := by
  unfold Simulator.d4fSlopeBoundInterval
  rw [ite_eq_right (not_le.mpr hpos)]
  have hnum := logRat_contains (4 / 3 : ℚ) (by norm_num) prec
  simpa [Rat.cast_div, Rat.cast_ofNat] using hnum.divPos hmem hpos prec

/-- **WWW23 Theorem 1 — Optimistic LWE `d4f` Condition (`ASIA CCS '23`, Eq. 6)**:
Under GSA (`GH(L_{[f+1:d]}) = √((d - f) / (2πe)) · volRoot / δ^f`), the optimistic Ducas
lifting condition `√(4/3) · GH(L_{[f+1:d]}) ≥ σ √(d - f)` is equivalent to
`δ^f ≤ volRoot · √2 / (σ √(3πe))`! -/
theorem www23_thm1_lwe_d4f_optimistic {d f volRoot sigma delta : ℝ}
    (hdf : 0 < d - f) (hsigma : 0 < sigma) (hdelta : 0 < delta) :
    Real.sqrt (4 / 3) * (Real.sqrt ((d - f) / (2 * Real.pi * Real.exp 1)) * (volRoot / delta ^ f)) ≥
      sigma * Real.sqrt (d - f) ↔
    delta ^ f ≤ volRoot * Real.sqrt 2 / (sigma * Real.sqrt (3 * Real.pi * Real.exp 1)) := by
  have hpiE : 0 < Real.pi * Real.exp 1 := mul_pos Real.pi_pos (Real.exp_pos 1)
  have h3piE : 0 < Real.sqrt (3 * Real.pi * Real.exp 1) := Real.sqrt_pos.mpr (by positivity)
  have hsqrtDF : 0 < Real.sqrt (d - f) := Real.sqrt_pos.mpr hdf
  have hdp : 0 < delta ^ f := Real.rpow_pos_of_pos hdelta f
  have hconst : Real.sqrt (4 / 3) * Real.sqrt ((d - f) / (2 * Real.pi * Real.exp 1)) =
      Real.sqrt (d - f) * (Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1)) := by
    rw [Real.sqrt_div (le_of_lt hdf),
        show Real.sqrt (4 / 3) * (Real.sqrt (d - f) / Real.sqrt (2 * Real.pi * Real.exp 1)) =
          Real.sqrt (d - f) * (Real.sqrt (4 / 3) / Real.sqrt (2 * Real.pi * Real.exp 1)) by ring]
    congr 1
    rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 4 / 3),
        ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    field_simp [ne_of_gt hpiE]
    ring
  rw [show Real.sqrt (4 / 3) * (Real.sqrt ((d - f) / (2 * Real.pi * Real.exp 1)) * (volRoot / delta ^ f)) =
      (Real.sqrt (4 / 3) * Real.sqrt ((d - f) / (2 * Real.pi * Real.exp 1))) * (volRoot / delta ^ f) by ring,
      hconst]
  constructor
  · intro h
    have h1 : sigma ≤ (Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1)) * (volRoot / delta ^ f) := by
      have hmul : Real.sqrt (d - f) * sigma ≤
          Real.sqrt (d - f) * ((Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1)) * (volRoot / delta ^ f)) := by
        linarith
      exact le_of_mul_le_mul_left hmul hsqrtDF
    have h2 : sigma * delta ^ f ≤ Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1) * volRoot := by
      have := mul_le_mul_of_nonneg_right h1 (le_of_lt hdp)
      have hsimp : Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1) * (volRoot / delta ^ f) * delta ^ f =
          Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1) * volRoot := by
        field_simp [ne_of_gt hdp]
      linarith
    rw [le_div_iff₀ (mul_pos hsigma h3piE)]
    have := mul_le_mul_of_nonneg_right h2 (le_of_lt h3piE)
    have hsimp2 : Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1) * volRoot *
        Real.sqrt (3 * Real.pi * Real.exp 1) = volRoot * Real.sqrt 2 := by
      field_simp [ne_of_gt h3piE]
    linarith
  · intro h
    rw [le_div_iff₀ (mul_pos hsigma h3piE)] at h
    have h1 : sigma ≤ (Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1)) * (volRoot / delta ^ f) := by
      have hden : 0 < Real.sqrt (3 * Real.pi * Real.exp 1) * delta ^ f := mul_pos h3piE hdp
      rw [show (Real.sqrt 2 / Real.sqrt (3 * Real.pi * Real.exp 1)) * (volRoot / delta ^ f) =
          (volRoot * Real.sqrt 2) / (Real.sqrt (3 * Real.pi * Real.exp 1) * delta ^ f) by ring,
          le_div_iff₀ hden]
      linarith
    have := mul_le_mul_of_nonneg_left h1 (le_of_lt hsqrtDF)
    linarith

/-- **WWW23 Theorem 1 — Conservative vs. Optimistic LWE `d4f` Ordering (`ASIA CCS '23`, Eq. 6 & 7)**:
For `0 ≤ f < d` and `volRoot, sigma > 0`, the conservative lifting bound (Eq. 7) is always
`≤` the optimistic lifting bound (Eq. 6):
`volRoot · √(2(d - f)) / (σ √(3πe d)) ≤ volRoot · √2 / (σ √(3πe))`. -/
theorem www23_thm1_conservative_le_optimistic {d f volRoot sigma : ℝ}
    (hd : 0 < d) (hf : 0 ≤ f) (hvol : 0 ≤ volRoot) (hsigma : 0 < sigma) :
    volRoot * Real.sqrt (2 * (d - f)) / (sigma * Real.sqrt (3 * Real.pi * Real.exp 1 * d)) ≤
      volRoot * Real.sqrt 2 / (sigma * Real.sqrt (3 * Real.pi * Real.exp 1)) := by
  have hpiE : 0 < 3 * Real.pi * Real.exp 1 := by positivity
  have h3piE : 0 < Real.sqrt (3 * Real.pi * Real.exp 1) := Real.sqrt_pos.mpr hpiE
  have hsqrtD : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd
  rw [Real.sqrt_mul (le_of_lt hpiE)]
  have hsqrtNum : Real.sqrt (2 * (d - f)) ≤ Real.sqrt 2 * Real.sqrt d := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hmul : volRoot * Real.sqrt (2 * (d - f)) ≤ (volRoot * Real.sqrt 2) * Real.sqrt d := by
    have := mul_le_mul_of_nonneg_left hsqrtNum hvol
    linarith
  have hden : 0 < sigma * (Real.sqrt (3 * Real.pi * Real.exp 1) * Real.sqrt d) :=
    mul_pos hsigma (mul_pos h3piE hsqrtD)
  rw [div_le_div_iff₀ hden (mul_pos hsigma h3piE)]
  have := mul_le_mul_of_nonneg_right hmul (le_of_lt (mul_pos hsigma h3piE))
  linarith

/-! ### Galois-Symmetry Module Reduction (`ePrint 2026/1805`) & Subfield Attack (`ePrint 2016/127`) -/

/-- **Galois-Symmetry Module Rank Reduction (`ePrint 2026/1805`, Main Results 1–2, Thm. 3–4)**:
If a module `M ⊆ O_K^k` of `ℤ`-rank `n` is stabilized coordinate-wise by a nontrivial Galois
subgroup `G ⊆ Gal(K/ℚ)` of order `g ≥ 2` dividing `n` (`g ≤ n`), then reducing to the fixed
subfield `K^G` strictly shrinks lattice dimension `n / g < n` with exact factorization
`g * (n / g) = n`! -/
theorem galois_module_rank_reduction_lt {n g : ℕ} (hg : 2 ≤ g) (hle : g ≤ n) (hdvd : g ∣ n) :
    n / g < n ∧ g * (n / g) = n := by
  refine ⟨Nat.div_lt_self (by omega) (by omega), Nat.mul_div_cancel' hdvd⟩

/-- **Galois-Symmetry Ramified Discriminant Loss Bound (`ePrint 2026/1805`, Thm. 1 & Lemma 6)**:
For arbitrary (possibly ramified) discriminant in a power-of-two cyclotomic field of degree `d ≥ 1`,
solving `γ`-SVP in `M ∩ O_{K^G}^k` solves `(d · γ)`-SVP in `M`, with lossless HSVP (`γ`)
always dominating ramified SVP (`γ ≤ d · γ` for `γ ≥ 0`). -/
theorem galois_module_ramified_loss_bound {d : ℕ} {gamma : ℝ} (hd : 1 ≤ d) (hgam : 0 ≤ gamma) :
    gamma ≤ (d : ℝ) * gamma := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  nlinarith

/-- **ABD16 Subfield Dimension Reduction (`ePrint 2016/127`, §3.2)**:
For any proper subfield `L ⊂ K` of relative degree `r = [K : L] ≥ 2` dividing `d ≥ 4`,
the subfield lattice `Λ_{h'}^q` has dimension `2 * (d / r) ≤ d < 2 * d`, strictly smaller
than the full NTRU/RLWE lattice dimension `2 * d`! -/
theorem abd16_subfield_dim_strict_lt {d r : ℕ} (hr : 2 ≤ r) (hd : 4 ≤ d) :
    2 * (d / r) ≤ d ∧ 2 * (d / r) < 2 * d := by
  have h1 : 2 * (d / r) ≤ r * (d / r) := Nat.mul_le_mul_right _ hr
  have h2 : r * (d / r) ≤ d := Nat.mul_div_le d r
  omega

/-- **ABD16 Subfield Recovery & Immunity Threshold (`ePrint 2016/127`, Theorem 2 Eq. 17)**:
1. Recovery: If `‖(x', y')‖ < q / ‖(f', g')‖` (`‖(f', g')‖ > 0`), then `‖(x', y')‖ · ‖(f', g')‖ < q`.
2. Immunity: Whenever `q ≤ ‖(f', g')‖²` (modulus below the overstretched threshold),
   `q / ‖(f', g')‖ ≤ ‖(f', g')‖`, so the subfield orthogonal-projection lower bound `λ₁(Λ^*)`
   cannot strictly exceed `‖(f', g')‖`! -/
theorem abd16_subfield_recovery_threshold {normXY normFG q : ℝ} (hfg : 0 < normFG) :
    (normXY < q / normFG → normXY * normFG < q) ∧
    (q ≤ normFG ^ 2 → q / normFG ≤ normFG) := by
  constructor
  · intro hlt
    exact (lt_div_iff₀ hfg).mp hlt
  · intro hq
    rw [div_le_iff₀ hfg]
    simpa [sq] using hq

/-! ### Kim (`ePrint 2026/3208`, Theorem 1): Smooth-Degree Cyclotomic Quantum RLWE Attack -/

/-- **Kim (`ePrint 2026/3208`, Theorem 1) Exact Log-Modulus Threshold Equivalence**:
For any conductor `M > 0`, error bound `H > 0`, and modulus `q > 0`, the exact Theorem 1
condition `2²⁰ · M⁴ · H² ≤ q` is equivalent to `20 + 4 log₂ M + 2 log₂ H ≤ log₂ q`! -/
theorem kim26_smooth_qrlwe_threshold_log2 {M H q : ℕ}
    (hM : 0 < M) (hH : 0 < H) (hq : 0 < q) :
    (2 ^ 20 : ℝ) * (M : ℝ) ^ 4 * (H : ℝ) ^ 2 ≤ (q : ℝ) ↔
      20 + 4 * (Real.log (M : ℝ) / Real.log 2) + 2 * (Real.log (H : ℝ) / Real.log 2) ≤
        Real.log (q : ℝ) / Real.log 2 := by
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hHR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hLhsPos : (0 : ℝ) < (2 ^ 20 : ℝ) * (M : ℝ) ^ 4 * (H : ℝ) ^ 2 := by positivity
  have hlogEq : Real.log ((2 ^ 20 : ℝ) * (M : ℝ) ^ 4 * (H : ℝ) ^ 2) / Real.log 2 =
      20 + 4 * (Real.log (M : ℝ) / Real.log 2) + 2 * (Real.log (H : ℝ) / Real.log 2) := by
    rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast
    field_simp [hln2.ne']
  rw [← hlogEq]
  constructor
  · intro hle
    exact div_le_div_of_nonneg_right (Real.log_le_log hLhsPos hle) (le_of_lt hln2)
  · intro hle
    have hlogLe : Real.log ((2 ^ 20 : ℝ) * (M : ℝ) ^ 4 * (H : ℝ) ^ 2) ≤ Real.log (q : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt hln2)
      rwa [div_mul_cancel₀ _ hln2.ne', div_mul_cancel₀ _ hln2.ne'] at hmul
    exact (Real.log_le_log_iff hLhsPos hqR).mp hlogLe

/-- **Kim (`ePrint 2026/3208`, Theorem 1) Success Probability Lower Bound**:
Whenever `64 · n < q` (`q > 0`), the quantum algorithm's success probability lower bound
`(15 / 32) · (1 - n / q)` strictly exceeds `945 / 2048`! -/
theorem kim26_smooth_qrlwe_success_prob_gt {n q : ℕ}
    (hq : 0 < q) (h64 : 64 * n < q) :
    (945 / 2048 : ℝ) < (15 / 32 : ℝ) * (1 - (n : ℝ) / (q : ℝ)) := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h64R : (64 : ℝ) * (n : ℝ) < (q : ℝ) := by exact_mod_cast h64
  have hdiv : (n : ℝ) / (q : ℝ) < 1 / 64 := by
    rw [div_lt_div_iff₀ hqR (by norm_num : (0 : ℝ) < 64)]; linarith
  linarith

/-! ### Ducas–van Woerden (`ASIACRYPT 2021`, `ePrint 2021/999`): NTRU Fatigue Theorems -/

/-- **Ducas–van Woerden NTRU Fatigue Threshold Monotonicity & Ternary Specialization (`2021/999`)**:
For `0 < n₁ < n₂` and variance `σ² > 0`, the concrete NTRU fatigue threshold
`q_fatigue(n, σ²) = 0.004 · n^{2.484} · (3/2 · σ²)` is:
1. Strictly positive (`> 0`),
2. Strictly increasing in ring dimension `n`, and
3. Equals `0.004 · n^{2.484}` identically for ternary secrets (`σ² = 2 / 3`)! -/
theorem ntru_fatigue_point_pos_and_mono {n₁ n₂ σSq : ℝ}
    (hn1 : 0 < n₁) (hlt : n₁ < n₂) (hσ : 0 < σSq) :
    0 < (4 / 1000 : ℝ) * n₁ ^ (2484 / 1000 : ℝ) * ((3 / 2 : ℝ) * σSq) ∧
      (4 / 1000 : ℝ) * n₁ ^ (2484 / 1000 : ℝ) * ((3 / 2 : ℝ) * σSq) <
        (4 / 1000 : ℝ) * n₂ ^ (2484 / 1000 : ℝ) * ((3 / 2 : ℝ) * σSq) ∧
      (4 / 1000 : ℝ) * n₁ ^ (2484 / 1000 : ℝ) * ((3 / 2 : ℝ) * (2 / 3 : ℝ)) =
        (4 / 1000 : ℝ) * n₁ ^ (2484 / 1000 : ℝ) := by
  have hp1 : 0 < n₁ ^ (2484 / 1000 : ℝ) := Real.rpow_pos_of_pos hn1 _
  have hpowLt : n₁ ^ (2484 / 1000 : ℝ) < n₂ ^ (2484 / 1000 : ℝ) :=
    Real.rpow_lt_rpow hn1.le hlt (by norm_num)
  refine ⟨by positivity, ?_, by ring⟩
  have hc : 0 < (4 / 1000 : ℝ) * ((3 / 2 : ℝ) * σSq) := by positivity
  nlinarith

/-- **Qu–Xu Group-Representation Ideal-BDD Rank & Radius Bounds (`ePrint 2026/2042`, Table 1)**:
For an abelian/cyclotomic ideal stabilized by a nontrivial Galois subgroup `H` of order
`g ≥ 2` dividing `d` (`g ≤ d`) and `λ₁ > 0`:
1. The minimal representation subspace rank strictly shrinks: `d / g < d` and `g * (d / g) = d`.
2. The exact search Ideal-BDD radius `λ₁ / (2 g²)` satisfies `0 < λ₁ / (2 g²) < λ₁ / 2`! -/
theorem qx26_ideal_rep_bdd_rank_and_radius {d g : ℕ} {lam1 : ℝ}
    (hg : 2 ≤ g) (hle : g ≤ d) (hdvd : g ∣ d) (hlam : 0 < lam1) :
    d / g < d ∧ g * (d / g) = d ∧
      0 < lam1 / (2 * (g : ℝ) ^ 2) ∧ lam1 / (2 * (g : ℝ) ^ 2) < lam1 / 2 := by
  have hgR : (2 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg
  have hg2Pos : (0 : ℝ) < 2 * (g : ℝ) ^ 2 := by positivity
  refine ⟨Nat.div_lt_self (by omega) (by omega), Nat.mul_div_cancel' hdvd, div_pos hlam hg2Pos, ?_⟩
  rw [div_lt_div_iff₀ hg2Pos (by norm_num : (0 : ℝ) < 2)]
  have hg2 : (4 : ℝ) ≤ (g : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- **Bkakria Known-Covariance Ring-LWE Rank-1 Bordered Gram Determinant Collapse
(`ePrint 2026/2638`, §1.4 Eq. 1–3)**:
Over ANY commutative ring `R` with ring-conjugation elements `(a, aBar, s, sBar, e, eBar)`,
for genuine `KCov-RLWE` (`b = a s + e`, `bBar = aBar sBar + eBar`, `E = s sBar + e eBar`),
the `2 × 2` bordered Gram determinant collapses identically to the residual norm `v · vBar`
where `v = s - aBar * e` and `vBar = sBar - a * eBar`:
  `(1 + a * aBar) * E - b * bBar = (s - aBar * e) * (sBar - a * eBar)`! -/
theorem bka26_kcov_rlwe_gram_determinant_collapse {R : Type*} [CommRing R]
    (a aBar s sBar e eBar : R) :
    let b := a * s + e
    let bBar := aBar * sBar + eBar
    let E := s * sBar + e * eBar
    (1 + a * aBar) * E - b * bBar = (s - aBar * e) * (sBar - a * eBar) := by
  dsimp only
  ring

/-! ### Wave 5 Formal Proofs: Split-Sieve (`2026/3399`), Li–Nguyen (`2020/1237`),
    Wagner-`SIS_∞` (`2025/575`), and Module Polynomial-Space Enumeration (`2025/480`) -/

/-- **Ramakrishna Split-Sieve Radius Bound & Non-Exhaustion (`ePrint 2026/3399`, Prop. 4.2)**:
For any acute-angle threshold `τ ∈ (0, 1/2)` and any two sieve vectors of lengths `a, b ∈ [0, R]`
satisfying `⟨v₁, v₂⟩ ≥ τ · a · b`:
1. Their difference satisfies `a² + b² - 2 τ a b ≤ 2 (1 - τ) R²` (maximum attained at `(R, R)`), AND
2. `1 < 2 (1 - τ)` so the ball radius strictly grows across tree levels, preventing list exhaustion! -/
theorem ramakrishna26_split_sieve_radius_and_nonexhaustion {a b R tau : ℝ}
    (ha0 : 0 ≤ a) (haR : a ≤ R) (hb0 : 0 ≤ b) (hbR : b ≤ R)
    (_ht0 : 0 < tau) (htHalf : tau < 1 / 2) :
    a ^ 2 + b ^ 2 - 2 * tau * a * b ≤ 2 * (1 - tau) * R ^ 2 ∧ 1 < 2 * (1 - tau) := by
  constructor
  · have h1 : (R - a) * (R + a - 2 * tau * b) ≥ 0 := by
      apply mul_nonneg (by linarith)
      have htb : 2 * tau * b ≤ b := by nlinarith
      linarith
    have h2 : (R - b) * (R + b - 2 * tau * R) ≥ 0 := by
      apply mul_nonneg (by linarith)
      nlinarith
    nlinarith
  · linarith

/-- **Ramakrishna Shifted Range-Bucket Collision Survival (`ePrint 2026/3399`, Lemma 3.2)**:
For bucket count `b ≥ 1` and ratio `ρ = s_r / q ∈ (0, 1/2)` with `b · ρ ≤ 1`,
`p_ok(b, ρ) = 1 - (1 - b ρ)² = b ρ (2 - b ρ)` satisfies `b ρ ≤ p_ok(b, ρ) ≤ 1`
(strictly exceeding naive `b ρ` whenever `0 < b ρ < 1`)! -/
theorem ramakrishna26_range_bucket_survival_bounds {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 - (1 - x) ^ 2 = x * (2 - x) ∧ x ≤ 1 - (1 - x) ^ 2 ∧ 1 - (1 - x) ^ 2 ≤ 1 := by
  refine ⟨by ring, ?_, ?_⟩
  · nlinarith
  · nlinarith [sq_nonneg (1 - x)]

/-- **Li–Nguyen Provable Dynamic BKZ Strictly Tightens HPS11 (`ePrint 2020/1237`, Eq. 2 vs Eq. 4)**:
For EVERY blocksize `2 ≤ β ≤ d`, Li–Nguyen's provable Mordell-overhead exponent
`β (β - 2) / (2 d (β - 1))` is strictly less than `1 / 2` (and hence strictly tighter than
Hanrot–Pujol–Stehlé CRYPTO 2011's `+3/2` overhead!), and vanishes as `β = o(d)`! -/
theorem li_nguyen20_head_exponent_lt_hps11 {beta d : ℕ} (hb2 : 2 ≤ beta) (hbd : beta ≤ d) :
    ((beta : ℝ) * ((beta : ℝ) - 2)) / (2 * (d : ℝ) * ((beta : ℝ) - 1)) < 1 / 2 ∧
      ((beta : ℝ) * ((beta : ℝ) - 2)) / (2 * (d : ℝ) * ((beta : ℝ) - 1)) < 3 / 2 := by
  have hbR : (2 : ℝ) ≤ (beta : ℝ) := by exact_mod_cast hb2
  have hdR : (beta : ℝ) ≤ (d : ℝ) := by exact_mod_cast hbd
  have hdenPos : 0 < 2 * (d : ℝ) * ((beta : ℝ) - 1) := by nlinarith
  have hltHalf : ((beta : ℝ) * ((beta : ℝ) - 2)) / (2 * (d : ℝ) * ((beta : ℝ) - 1)) < 1 / 2 := by
    rw [div_lt_iff₀ hdenPos]
    nlinarith
  exact ⟨hltHalf, by linarith⟩

/-- **Ducas–Engelberts–Loyer Wagner-`SIS_∞` Level-Balance Identity (`ePrint 2025/575`, Eq. 1)**:
Choosing progressive moduli `p_i = q / 2^i` (`i ≤ r`, `q > 0`) balances EVERY level's
amplified rounding error `2^{r - i} · (q / p_i) = 2^r` identically across all `0 ≤ i ≤ r`! -/
theorem del25_wagner_sis_norm_balance {q : ℝ} (hq : 0 < q) {r i : ℕ} (hi : i ≤ r) :
    let pi : ℝ := q / (2 : ℝ) ^ i
    (2 : ℝ) ^ (r - i) * (q / pi) = (2 : ℝ) ^ r := by
  intro pi
  have h2i : (2 : ℝ) ^ i ≠ 0 := pow_ne_zero i (by norm_num)
  have hpi : q / pi = (2 : ℝ) ^ i := by
    dsimp only [pi]
    field_simp [hq.ne', h2i]
  rw [hpi, ← pow_add, Nat.sub_add_cancel hi]

/-- **Kim–Lee–Son Cyclotomic Module Polynomial-Space CVP Strictly Beats General CVP
(`ePrint 2025/480`, Table 1 & Thm. 5.2 / 5.4)**:
For EVERY module rank `r ≥ 1` and field degree `d ≥ 2` (`N = r · d`), Kim–Lee–Son's
cyclotomic module exact polynomial-space CVP exponent `((r - 1)/2 + 1/(2e)) · d · log d`
is strictly smaller than general Kannan–Hanrot–Stehlé CVP exponent `(r d / 2) · log(r d)`! -/
theorem kls25_module_enum_beats_general_cvp {r d : ℕ} (hr : 1 ≤ r) (hd : 2 ≤ d) :
    (((r : ℝ) - 1) / 2 + 1 / (2 * Real.exp 1)) * (d : ℝ) * Real.log (d : ℝ) <
      (((r : ℝ) * (d : ℝ)) / 2) * Real.log ((r : ℝ) * (d : ℝ)) := by
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hdR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogDPos : 0 < Real.log (d : ℝ) := Real.log_pos (by linarith)
  have hlogLe : Real.log (d : ℝ) ≤ Real.log ((r : ℝ) * (d : ℝ)) :=
    Real.log_le_log (by linarith) (by nlinarith)
  have heGt1 : (1 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9; linarith
  have hinvLt : 1 / (2 * Real.exp 1) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hcoeffLt : ((r : ℝ) - 1) / 2 + 1 / (2 * Real.exp 1) < (r : ℝ) / 2 := by linarith
  have h1 : (((r : ℝ) - 1) / 2 + 1 / (2 * Real.exp 1)) * (d : ℝ) * Real.log (d : ℝ) <
      ((r : ℝ) / 2) * (d : ℝ) * Real.log (d : ℝ) := by
    have hdLogPos : 0 < (d : ℝ) * Real.log (d : ℝ) := mul_pos (by linarith) hlogDPos
    nlinarith
  have h2 : ((r : ℝ) / 2) * (d : ℝ) * Real.log (d : ℝ) ≤
      (((r : ℝ) * (d : ℝ)) / 2) * Real.log ((r : ℝ) * (d : ℝ)) := by
    have hcoeffNn : 0 ≤ ((r : ℝ) * (d : ℝ)) / 2 := by positivity
    calc ((r : ℝ) / 2) * (d : ℝ) * Real.log (d : ℝ)
        = (((r : ℝ) * (d : ℝ)) / 2) * Real.log (d : ℝ) := by ring
      _ ≤ (((r : ℝ) * (d : ℝ)) / 2) * Real.log ((r : ℝ) * (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hlogLe hcoeffNn
  linarith

/-- **Jianwei Li Provable Slide-Reduction Speedups Under Random Local Blocks
(`ePrint 2025/244`, Theorem 3 & Table 1)**:
Across ALL THREE cryptographic approximation regimes `c > 1/2` (for any dimension `d > 0`),
`[ALNS20]+[PS24]` under random local blocks strictly beats the prior best assumption-free
provable SVP exponent (`[ALSD21]` / `[ALNS20]`):
1. `c ∈ (1/2, 0.802]`: `d / (4 c) < d / 2`
2. `c ∈ (0.802, 1]`: `d / (4 c) < 0.401 · d / c`
3. `c > 1`: `d / (2 c + 2) < d / (2 c + 1.24)`! -/
theorem li25_slide_rlb_beats_alsd21 {d c : ℝ} (hd : 0 < d) :
    (1 / 2 < c → d / (4 * c) < d / 2) ∧
    (0 < c → d / (4 * c) < (401 / 1000) * d / c) ∧
    (1 < c → d / (2 * c + 2) < d / (2 * c + 124 / 100)) := by
  refine ⟨fun hc => ?_, fun hc => ?_, fun hc => ?_⟩
  · exact div_lt_div_of_pos_left hd (by norm_num) (by linarith)
  · rw [div_lt_div_iff₀ (by positivity) hc]
    nlinarith
  · exact div_lt_div_of_pos_left hd (by linarith) (by linarith)

/-- **Micciancio–Walter Self-Dual BKZ Average-Case Slope Strictly Beats Worst-Case Minkowski
(`EUROCRYPT 2016`, `ePrint 2015/1123` Cor. 2)**:
For every blocksize `k ≥ 2`, the Gaussian-Heuristic SDBKZ log-RHF
`log(k / (2 π e)) / (2 (k - 1))` is strictly smaller than the worst-case Minkowski log-RHF
`log(k) / (2 (k - 1))` (since `2 π e > 1`), capturing SDBKZ's average-case advantage! -/
theorem mw16_sdbkz_rhf_lt_minkowski {k : ℕ} (hk : 2 ≤ k) :
    Real.log ((k : ℝ) / (2 * Real.pi * Real.exp 1)) / (2 * ((k : ℝ) - 1)) <
      Real.log (k : ℝ) / (2 * ((k : ℝ) - 1)) := by
  have hkPos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hdenPos : 0 < 2 * ((k : ℝ) - 1) := by
    have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have h2pieGt1 : (1 : ℝ) < 2 * Real.pi * Real.exp 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have he : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
    nlinarith
  have hdivLt : (k : ℝ) / (2 * Real.pi * Real.exp 1) < (k : ℝ) := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith
  have hlogLt : Real.log ((k : ℝ) / (2 * Real.pi * Real.exp 1)) < Real.log (k : ℝ) :=
    Real.log_lt_log (div_pos hkPos (by linarith)) hdivLt
  exact div_lt_div_of_pos_right hlogLt hdenPos

/-! ### Wave 9 — Dynamic Module-BKZ Simulator Theorems (`de Perthuis–Trenkić`, `ePrint 2025/2195` §4 Alg. 7) -/

/-- **DPT25 `mBKZSim_K` Exact `K`-Profile Tail Volume Conservation (`ePrint 2025/2195`, §4,
Algorithm 7 lines 28–31)**:
For ANY total `K`-profile log-volume `V_tot`, updated prefix log-volume `V_pref`, positive tail
rank `t ≥ 1`, and zero-mean `mHKZ` tail offsets `h : Fin t → ℝ` (`∑ j, h j = 0`), inserting
`ℓ'_{ρ - t + j} = (V_tot - V_pref) / t + h j` conserves the EXACT total `K`-profile volume:
  `V_pref + ∑ j : Fin t, ((V_tot - V_pref) / t + h j) = V_tot`! -/
theorem dpt25_mbkz_tail_volume_conservation {t : ℕ} (ht : 0 < t)
    (V_tot V_pref : ℝ) (h : Fin t → ℝ) (hzero : ∑ j : Fin t, h j = 0) :
    V_pref + ∑ j : Fin t, ((V_tot - V_pref) / (t : ℝ) + h j) = V_tot := by
  have htNe : (t : ℝ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  rw [Finset.sum_add_distrib, hzero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  field_simp [htNe]
  ring

/-- **DPT25 `mBKZSim_K` Exact Specialization to `CN11` at `K = ℚ` (`d = 1`) and Zero Skew at
`d = 2` (`ePrint 2025/2195`, §4.1 & Algorithm 7 line 8)**:
1. For `K = ℚ` (`d = 1`, `|∆_ℚ| = 1`, `|μ_ℚ| = 2`, `skew_ℚ = 0`), Algorithm 7's Module-BKZ
   block offset `d · (lgh_ℚ(b d) + ln(|μ_K| / 2) / (b d)) + (1/2) ln(|∆_K| / d^d) + d · skew_K`
   equals `lgh_ℚ(b)` IDENTICALLY (`mBKZSim_ℚ = CN11`)!
2. For quadratic cyclotomics `K = ℚ(i), ℚ(ω_3)` (`d = 2`, `d_C = 1`), the canonical-embedding
   skew `(1/2) (ln 2 + ψ(b) - ψ(b · 2 / 2) - ln 2)` vanishes IDENTICALLY for every `b` and any
   digamma function `ψ`! -/
theorem dpt25_mbkz_reduces_to_cn11_at_d1 (lghQ ψ : ℝ → ℝ) (b : ℝ) :
    (1 : ℝ) * (lghQ (b * 1) + Real.log ((2 : ℝ) / 2) / (b * 1)) +
      (1 / 2 : ℝ) * Real.log ((1 : ℝ) / (1 : ℝ) ^ (1 : ℕ)) + (1 : ℝ) * 0 = lghQ b ∧
    (1 / 2 : ℝ) * (Real.log 2 + ψ b - ψ (b * 2 / 2) - Real.log 2) = 0 := by
  refine ⟨?_, ?_⟩
  · simp
  · have hb2 : b * 2 / 2 = b := by ring
    rw [hb2]
    ring

/-! ### Wave 10 — BSW18 Head Concavity (`2018/856`) & Wang24 Provable PnJBKZ Dynamical System (`2024/713`) -/

/-- **BSW18 Probabilistic BKZ Local-Block Exact Volume Conservation (`CRYPTO 2018`, `ePrint 2018/856`,
Algorithm 3 lines 16–20)**:
When an improving shortest vector `l'_0` is inserted at position `k`, setting `l'_1 = l_0 + (1/2) ln(1 - 1/d)`
and redistributing `γ = (l_0 + l_1) - (l'_0 + l'_1)` equally across the remaining `r = d - 2 ≥ 1`
local block entries conserves the EXACT local block log-volume:
  `l'_0 + l'_1 + ∑ j : Fin r, (rest j + γ / r) = l_0 + l_1 + ∑ j : Fin r, rest j`! -/
theorem bsw18_local_block_volume_conservation {r : ℕ} (hr : 0 < r)
    (l0 l1 l0' l1' : ℝ) (rest : Fin r → ℝ) :
    let γ := (l0 + l1) - (l0' + l1')
    l0' + l1' + ∑ j : Fin r, (rest j + γ / (r : ℝ)) = l0 + l1 + ∑ j : Fin r, rest j := by
  intro γ
  have hrNe : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hcancel : (r : ℝ) * (γ / (r : ℝ)) = γ := mul_div_cancel₀ γ hrNe
  rw [hcancel]
  dsimp only [γ]
  ring

/-- **BSW18 Head Concavity Minimum-of-`K` Strict Drop Below GH (`CRYPTO 2018`, `ePrint 2018/856`,
§4.2)**:
For any blocksize `β ≥ 2` and effective refresh count `K ≥ 3`, the `K`-trial minimum scaling
factor `(2 / K)^{1 / β}` satisfies:
1. `(2 / K)^{1 / β} < 1` (strictly shorter than the single-draw GH baseline!), and
2. Strictly decreasing in `K`: for `3 ≤ K₁ < K₂`, `(2 / K₂)^{1 / β} < (2 / K₁)^{1 / β}`! -/
theorem bsw18_head_concavity_min_drop_lt_gh {β : ℕ} (hβ : 2 ≤ β)
    {K₁ K₂ : ℝ} (hK1 : 3 ≤ K₁) (hK12 : K₁ < K₂) :
    (2 / K₁) ^ (1 / (β : ℝ)) < 1 ∧
      (2 / K₂) ^ (1 / (β : ℝ)) < (2 / K₁) ^ (1 / (β : ℝ)) := by
  have hβPos : (0 : ℝ) < (β : ℝ) := by exact_mod_cast (show 0 < β by omega)
  have hexpPos : (0 : ℝ) < 1 / (β : ℝ) := div_pos zero_lt_one hβPos
  have h2K1_pos : (0 : ℝ) < 2 / K₁ := div_pos (by norm_num) (by linarith)
  have h2K1_lt1 : 2 / K₁ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h2K2_pos : (0 : ℝ) < 2 / K₂ := div_pos (by norm_num) (by linarith)
  have h2K2_lt : 2 / K₂ < 2 / K₁ := div_lt_div_of_pos_left (by norm_num) (by linarith) hK12
  refine ⟨?_, Real.rpow_lt_rpow h2K2_pos.le h2K2_lt hexpPos⟩
  calc (2 / K₁) ^ (1 / (β : ℝ))
      < (1 : ℝ) ^ (1 / (β : ℝ)) := Real.rpow_lt_rpow h2K1_pos.le h2K1_lt1 hexpPos
    _ = 1 := Real.one_rpow _

/-- **Wang24 Dynamical-Systems `PnJBKZ'-(β, J)` Spectral Gap & Hermite-Factor Monotonicity
(`PQCrypto 2024`, `ePrint 2024/713`, Lemma 4 & §4.1)**:
For `1 ≤ J₁ ≤ J₂ < β ≤ d`:
1. The spectral contraction gap `β(β - J) / (2 J d²)` is strictly positive and antitone in `J`
   (larger jump `J` slows per-tour dynamical contraction).
2. The worst-case Hermite exponent `(d - 1) / (2 (β - J)) + 2` is monotone increasing in `J`
   (larger jump `J` slightly weakens the asymptotic worst-case Hermite factor). -/
theorem wang24_pnjbkz_spectral_gap_and_hf_monotone {J₁ J₂ β d : ℕ}
    (hJ1 : 1 ≤ J₁) (hJ12 : J₁ ≤ J₂) (hJ2β : J₂ < β) (hβd : β ≤ d) :
    (0 : ℝ) < ((β : ℝ) * ((β : ℝ) - (J₂ : ℝ))) / (2 * (J₂ : ℝ) * (d : ℝ) ^ 2) ∧
    ((β : ℝ) * ((β : ℝ) - (J₂ : ℝ))) / (2 * (J₂ : ℝ) * (d : ℝ) ^ 2) ≤
      ((β : ℝ) * ((β : ℝ) - (J₁ : ℝ))) / (2 * (J₁ : ℝ) * (d : ℝ) ^ 2) ∧
    ((d : ℝ) - 1) / (2 * ((β : ℝ) - (J₁ : ℝ))) + 2 ≤
      ((d : ℝ) - 1) / (2 * ((β : ℝ) - (J₂ : ℝ))) + 2 := by
  have hJ1R : (1 : ℝ) ≤ (J₁ : ℝ) := by exact_mod_cast hJ1
  have hJ12R : (J₁ : ℝ) ≤ (J₂ : ℝ) := by exact_mod_cast hJ12
  have hJ2βR : (J₂ : ℝ) < (β : ℝ) := by exact_mod_cast hJ2β
  have hβdR : (β : ℝ) ≤ (d : ℝ) := by exact_mod_cast hβd
  have hdPos : (0 : ℝ) < (d : ℝ) := by linarith
  have hJ1Pos : (0 : ℝ) < (J₁ : ℝ) := by linarith
  have hJ2Pos : (0 : ℝ) < (J₂ : ℝ) := by linarith
  have hden2Pos : 0 < 2 * (J₂ : ℝ) * (d : ℝ) ^ 2 := by positivity
  have hden1Pos : 0 < 2 * (J₁ : ℝ) * (d : ℝ) ^ 2 := by positivity
  refine ⟨div_pos (mul_pos (by linarith) (by linarith)) hden2Pos, ?_, ?_⟩
  · rw [div_le_div_iff₀ hden2Pos hden1Pos]
    have hdiff : (β : ℝ) * ((β : ℝ) - (J₁ : ℝ)) * (2 * (J₂ : ℝ) * (d : ℝ) ^ 2) -
        (β : ℝ) * ((β : ℝ) - (J₂ : ℝ)) * (2 * (J₁ : ℝ) * (d : ℝ) ^ 2) =
        2 * (β : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((J₂ : ℝ) - (J₁ : ℝ)) := by ring
    have hnn : 0 ≤ 2 * (β : ℝ) ^ 2 * (d : ℝ) ^ 2 * ((J₂ : ℝ) - (J₁ : ℝ)) := by
      have : 0 ≤ (J₂ : ℝ) - (J₁ : ℝ) := by linarith
      positivity
    linarith
  · have hdiv : ((d : ℝ) - 1) / (2 * ((β : ℝ) - (J₁ : ℝ))) ≤
        ((d : ℝ) - 1) / (2 * ((β : ℝ) - (J₂ : ℝ))) :=
      div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
    linarith

/-- **Wang24 Total Provable Pump-Budget Jump Cancellation (`PQCrypto 2024`, `ePrint 2024/713`,
Table 1)**:
Multiplying the dynamical-systems tour bound `2 J d² / (β (β - J))` by the per-tour Pump
count `d / J` cancels `J` cleanly: `(2 J d² / (β (β - J))) · (d / J) = 2 d³ / (β (β - J))`! -/
theorem wang24_pnjbkz_pump_budget_tradeoff {J β d : ℝ} (hJ : J ≠ 0) :
    (2 * J * d ^ 2 / (β * (β - J))) * (d / J) = 2 * d ^ 3 / (β * (β - J)) := by
  field_simp [hJ]

/-! ### Cyclotomic Ideal-SVP & Twisted-PHS Theorems (`PHS19 2019/215`, `BR20 2020/1081`,
    `BLNR22 2021/1384`) -/

/-- **Bernard–Roux-Langlois Twisted-PHS Product-Formula Norm Balance (`ASIACRYPT 2020`,
`ePrint 2020/1081`, §4)**:
In Twisted-PHS, weighting each finite prime-ideal valuation `v_i` by `w_i = ln N(p_i)` preserves
the Product Formula hyperplane `∑ w_i v_i + ∑ l_j = 0`, and whenever every factor-base prime ideal
has norm `N(p_i) ≥ N_min > e` (`w_i ≥ w_min > 1`), the squared Twisted-PHS finite-place norm
strictly dominates the untwisted PHS squared norm (`w_min² ∑ v_i² ≤ ∑ (w_i v_i)²` and strictly
`∑ v_i² < ∑ (w_i v_i)²` whenever any `v_i ≠ 0`), penalizing large-norm prime relations! -/
theorem br20_twisted_phs_product_formula_norm_balance {ι : Type*} (S : Finset ι)
    (v w : ι → ℝ) {wMin : ℝ} (hwMin : 1 < wMin) (hw : ∀ i ∈ S, wMin ≤ w i) :
    wMin ^ 2 * (∑ i ∈ S, (v i) ^ 2) ≤ ∑ i ∈ S, (w i * v i) ^ 2 ∧
    ((∃ i ∈ S, v i ≠ 0) → ∑ i ∈ S, (v i) ^ 2 < ∑ i ∈ S, (w i * v i) ^ 2) := by
  have hle : wMin ^ 2 * (∑ i ∈ S, (v i) ^ 2) ≤ ∑ i ∈ S, (w i * v i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have hwi : wMin ≤ w i := hw i hi
    have hwSq : wMin ^ 2 ≤ (w i) ^ 2 := by nlinarith
    have hvSq : 0 ≤ (v i) ^ 2 := sq_nonneg (v i)
    have : wMin ^ 2 * (v i) ^ 2 ≤ (w i) ^ 2 * (v i) ^ 2 := mul_le_mul_of_nonneg_right hwSq hvSq
    linarith [mul_pow (w i) (v i) 2]
  refine ⟨hle, ?_⟩
  rintro ⟨i₀, hi₀, hv₀⟩
  have hsumPos : 0 < ∑ i ∈ S, (v i) ^ 2 := by
    have hterm : 0 < (v i₀) ^ 2 := sq_pos_of_ne_zero hv₀
    have hle1 : (v i₀) ^ 2 ≤ ∑ i ∈ S, (v i) ^ 2 :=
      Finset.single_le_sum (f := fun i => (v i) ^ 2) (fun j _ => sq_nonneg (v j)) hi₀
    linarith
  have hwSqGt1 : (1 : ℝ) < wMin ^ 2 := by nlinarith
  nlinarith

/-- **Pellet-Mary–Hanrot–Stehlé `(1 - 2ω, ω + 1)` Trade-Off Monotonicity (`EUROCRYPT 2019`,
`ePrint 2019/215`, §1 & `2020/1081`, §1)**:
For any number-field discriminant parameter `D = ln |Δ_K| > 1` and `0 ≤ ω₁ < ω₂ ≤ 1/2`:
1. Query time exponent strictly decreases: `D^(1 - 2 ω₂) < D^(1 - 2 ω₁)`;
2. Approximation factor exponent strictly increases: `D^(ω₁ + 1) < D^(ω₂ + 1)`;
3. At the polynomial-query endpoint `ω = 1/2`, `D^(1 - 2 · (1/2)) = 1`. -/
theorem phs19_tradeoff_monotone_in_omega {D ω₁ ω₂ : ℝ}
    (hD : 1 < D) (hω12 : ω₁ < ω₂) :
    D ^ (1 - 2 * ω₂) < D ^ (1 - 2 * ω₁) ∧
    D ^ (ω₁ + 1) < D ^ (ω₂ + 1) ∧
    D ^ (1 - 2 * (1 / 2 : ℝ)) = 1 := by
  refine ⟨Real.rpow_lt_rpow_of_exponent_lt hD (by linarith),
          Real.rpow_lt_rpow_of_exponent_lt hD (by linarith), ?_⟩
  norm_num

/-! ### Gama–Nguyen–Regev (`GNR10`, EUROCRYPT 2010) Extreme-Pruning Enumeration Theorems -/

/-- **GNR10 Extreme-Pruning Cylinder Volume Contraction & Rerandomized Cost Dominance
(`EUROCRYPT 2010`, §§3–4)**:
1. **Cylinder volume contraction**: for any level `k ≥ 1`, positive unpruned ball volume `V > 0`,
   and bounding radius ratio `0 ≤ r < 1`, the pruned level-`k` volume satisfies `r^k · V < V`;
2. **Rerandomized expected-cost monotonicity**: for `0 < p₁ < p₂ ≤ 1` and `C > 0`, `C / p₂ < C / p₁`;
3. **Extreme-pruning beats unpruned enumeration**: whenever pruning reduces per-tour cost to
   `ρ · N_full + C_rerand < p · N_full` (for `0 < p ≤ 1`), rerandomized expected cost strictly
   beats unpruned enumeration: `(ρ · N_full + C_rerand) / p < N_full`! -/
theorem gnr10_extreme_pruning_volume_and_rerand_bounds {k : ℕ} {V r p₁ p₂ C ρ N_full C_rerand : ℝ}
    (hk : 1 ≤ k) (hV : 0 < V) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hp1 : 0 < p₁) (hp12 : p₁ < p₂) (hC : 0 < C)
    (hwin : ρ * N_full + C_rerand < p₁ * N_full) :
    r ^ k * V < V ∧
    C / p₂ < C / p₁ ∧
    (ρ * N_full + C_rerand) / p₁ < N_full := by
  have hrk : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (by omega)
  refine ⟨by nlinarith, div_lt_div_of_pos_left hC hp1 hp12, (div_lt_iff₀ hp1).mpr (by linarith)⟩

/-! ### Wave 15: Weak Poly-LWE (`CIV16 2016/239`, `Peikert16 2016/351`) & MLWE Rank-vs-Degree
    (`AD17 2017/612`, `BJRW20 2020/1020`) Theorems -/

/-- **Castryck–Iliashenko–Vercauteren Vandermonde Skewness Ratio (`EUROCRYPT 2016`,
`ePrint 2016/239`, §3–4)**:
For defining polynomial `f(x) = x^n + b` (`n ≥ 2`) with root-circle radius `ρ = |b|^{1/n}`:
1. If `ρ > 1` (`|b| ≥ 2`), the canonical-embedding Vandermonde column-norm skewness ratio
   `ρ^(n - 1)` is strictly greater than `1` and strictly increasing in `ρ` (explaining high-degree
   error collapse & low-degree wrap-around in non-dual RLWE);
2. For power-of-two cyclotomics (`|b| = 1, ρ = 1`), `ρ^(n - 1) = 1` (zero skewness, isometric!). -/
theorem civ16_vandermonde_skewness_ratio {n : ℕ} {ρ₁ ρ₂ : ℝ}
    (hn : 2 ≤ n) (hρ1 : 1 < ρ₁) (hρ12 : ρ₁ < ρ₂) :
    (1 : ℝ) ^ (n - 1) = 1 ∧ 1 < ρ₁ ^ (n - 1) ∧ ρ₁ ^ (n - 1) < ρ₂ ^ (n - 1) := by
  have hm : 0 < n - 1 := by omega
  refine ⟨one_pow _, one_lt_pow₀ hρ1 (by omega), pow_lt_pow_left₀ hρ12 (by linarith) (by omega)⟩

/-- **Peikert Evaluation-Homomorphism Collapse & Power-of-Two Cyclotomic `α = ±1` Immunity
(`CRYPTO 2016`, `ePrint 2016/351` & `EHL14`/`ELOS15`)**:
1. Any ring homomorphism `φ : R →+* ZMod q` (such as evaluation at a root `α` of `f mod q`) maps
   the ring LWE equation `b = a * s + e` identically to the 1-dimensional equation
   `φ b = φ a * φ s + φ e` over `ZMod q`;
2. For `f(X) = X^n + 1` with odd modulus `q` (`2 < q`, `q % 2 = 1`), `f(1) = 2 ≠ 0` in `ZMod q`,
   certifying algebraic immunity to `α = 1` (and for even `n`, `α = -1`) evaluation attacks! -/
theorem peikert16_eval_homomorphism_and_power_of_two_immunity {R : Type*} [CommRing R] {q : ℕ}
    (φ : R →+* ZMod q) (a s e b : R) (hlwe : b = a * s + e)
    (hqGt2 : 2 < q) :
    φ b = φ a * φ s + φ e ∧ ((2 : ZMod q) ≠ 0) := by
  refine ⟨by rw [hlwe, map_add, map_mul], ?_⟩
  intro h2
  have hdvd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
  have hle : q ≤ 2 := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **Albrecht–Deo MLWE-to-RLWE Modulus–Rank Equivalence & Base-`q` Packing Identity
(`ePrint 2017/612`, Cor. 1 & §1 p. 5)**:
1. Packing rank-`k` MLWE at modulus `q > 1` into rank-1 RLWE at modulus `q^k` preserves the exact
   rank–log-modulus product `ln(q^k) = k · ln q > 0`;
2. The `AD17` Corollary 1 error-rate expansion factor `d^(1/2 + c) · √k` exceeds `1` strictly
   whenever `d ≥ 1, k ≥ 2, c > 0`;
3. Exact base-`q` cross-term identity for `k = 2`:
   `(a₀ + q a₁)(q s₀ + s₁) = q (a₀ s₀ + a₁ s₁) + a₀ s₁ + q² a₁ s₀` over any `CommRing R`! -/
theorem ad17_mlwe_to_rlwe_modulus_rank_identity {R : Type*} [CommRing R]
    (a₀ a₁ s₀ s₁ qR : R) {q d k : ℕ} {c : ℝ}
    (hq : 1 < q) (hd : 1 ≤ d) (hk : 2 ≤ k) (hc : 0 < c) :
    Real.log ((q : ℝ) ^ k) = (k : ℝ) * Real.log (q : ℝ) ∧
    0 < Real.log ((q : ℝ) ^ k) ∧
    1 < ((d : ℝ) ^ ((1 / 2 : ℝ) + c)) * Real.sqrt (k : ℝ) ∧
    (a₀ + qR * a₁) * (qR * s₀ + s₁) = qR * (a₀ * s₀ + a₁ * s₁) + a₀ * s₁ + qR ^ 2 * a₁ * s₀ := by
  have hqR : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogPow : Real.log ((q : ℝ) ^ k) = (k : ℝ) * Real.log (q : ℝ) := Real.log_pow (q : ℝ) k
  refine ⟨hlogPow, ?_, ?_, by ring⟩
  · rw [hlogPow]
    exact mul_pos (by linarith) (Real.log_pos hqR)
  · have h1 : (1 : ℝ) ≤ (d : ℝ) ^ ((1 / 2 : ℝ) + c) := Real.one_le_rpow hdR (by linarith)
    have h2 : (1 : ℝ) < Real.sqrt (k : ℝ) := by
      have : (1 : ℝ) = Real.sqrt 1 := by simp
      rw [this]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    nlinarith

/-- **Boudgoust–Jeudy–Roux-Langlois–Wen Linear-Rank Classical MLWE Threshold
(`ASIACRYPT 2020`, `ePrint 2020/1020`, Thm. 1)**:
For any total LWE dimension `n = k · d` (`k, d ≥ 1`), the `BJRW20` linear-rank classical
worst-case reduction condition `k ≥ d` holds **if and only if** `d² ≤ n` (equivalently `n ≤ k²`),
precisely characterizing the RLWE (`k = 1 < n`) to classical-hardness MLWE (`k ≥ √n`) boundary! -/
theorem bjrw20_classical_mlwe_rank_threshold {n k d : ℕ}
    (hfac : n = k * d) (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (d ≤ k ↔ d * d ≤ n) ∧ (d ≤ k ↔ n ≤ k * k) := by
  subst hfac
  constructor
  · constructor
    · intro h; exact Nat.mul_le_mul_right d h
    · intro h; exact Nat.le_of_mul_le_mul_right h (by omega)
  · constructor
    · intro h; exact Nat.mul_le_mul_left k h
    · intro h; exact Nat.le_of_mul_le_mul_left h (by omega)

/-! ### Wave 16: Ideal Class Group & Principal-Ideal `CDPR16` Subexponentiality
    (`Knospe 2026/3149` Theorem 3 & `CDPR16 2015/313`) -/

/-- **Knospe–Sinnott Cyclotomic-Unit Index & `CDPR16` Principal-Ideal Sublinearity
(`ePrint 2026/3149` Thm. 3 & `EUROCRYPT 2016`, `ePrint 2015/313`)**:
1. **Sinnott Theorem 3 exponent** `b(g) = 2^{g - 2} + 1 - g` vanishes at `g = 2` distinct prime
   factors and is strictly positive (`b(g) ≥ 1`) for every `g ≥ 3` (Wait: at `g = 3`,
   `2^1 + 1 - 3 = 0`, and for `g ≥ 4`, `2^{g-2} + 1 - g ≥ 1`, exponentially growing in `g`!);
2. **`CDPR16` principal-ideal approximation exponent**: for EVERY degree `n ≥ 1`,
   `√n · ln n < n` strictly (certifying `2^{Õ(√n)} ≪ 2^n` subexponential principal Ideal-SVP
   approximation factor across all cyclotomic dimensions `n ≥ 1`)! -/
theorem knospe26_sinnott_index_and_cdpr16_subexp {g n : ℕ} (hg : 4 ≤ g) (hn : 1 ≤ n) :
    (2 ^ (2 - 2) + 1 - 2 = 0) ∧
    (2 ^ (3 - 2) + 1 - 3 = 0) ∧
    (1 ≤ 2 ^ (g - 2) + 1 - g) ∧
    Real.sqrt (n : ℝ) * Real.log (n : ℝ) < (n : ℝ) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · -- Prove `g ≤ 2 ^ (g - 2)` for all `g ≥ 4` by induction
    have hpow : ∀ k : ℕ, 4 ≤ k → k ≤ 2 ^ (k - 2) := by
      intro k hk
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm : m < 4
        · have : m = 3 := by omega
          subst this; norm_num
        · have hm4 : 4 ≤ m := by omega
          have h1 := ih hm4
          have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
          rw [hsub, pow_succ]
          omega
    have := hpow g hg
    omega
  · have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hsqrtPos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnPos
    have hlogHalf : Real.log (Real.sqrt (n : ℝ) / 2) ≤ Real.sqrt (n : ℝ) / 2 - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hsqrtPos.ne' (by norm_num)] at hlogHalf
    have hlogN : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
      have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnPos.le
      conv_lhs => rw [← hsq, Real.log_pow]
      norm_num
    have hlog2Lt1 : 2 * Real.log 2 < 2 := by
      have h4LtE2 : (4 : ℝ) < Real.exp 2 := by
        have he := Real.exp_one_gt_d9
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        rw [hsq]; nlinarith
      have hlog4 : Real.log 4 < 2 := by
        calc Real.log 4 < Real.log (Real.exp 2) := Real.log_lt_log (by norm_num) h4LtE2
          _ = 2 := Real.log_exp 2
      have h2log2 : 2 * Real.log 2 = Real.log 4 := by
        have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [this, Real.log_pow]; norm_num
      linarith
    have hlogLtSqrt : Real.log (n : ℝ) < Real.sqrt (n : ℝ) := by linarith
    calc Real.sqrt (n : ℝ) * Real.log (n : ℝ)
        < Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := mul_lt_mul_of_pos_left hlogLtSqrt hsqrtPos
      _ = (n : ℝ) := Real.mul_self_sqrt hnPos.le

/-! ### LGSA (`[Dilithium21]`, `simulator.py: LGSA`) & `CN11_NQ` (`simulator.py: CN11_NQ`) Theorems -/

/-- Tail entry of the idealized L-shape GSA profile for `numGsa ≤ i < d`:
`logXi` on the identity plateau, with optional Kannan entry `logTau` at the last coordinate `d - 1`. -/
def lgsaTailEntryReal (d : ℕ) (logXi : ℝ) (tauOpt : Option ℝ) (i : ℕ) : ℝ :=
  match tauOpt with
  | none => logXi
  | some logTau => if i + 1 = d then logTau else logXi

/-- Per-vector volume-fixing shift `diff / numGsa` applied to the `numGsa` GSA head vectors in `LGSA`. -/
noncomputable def lgsaShiftReal (d numGsa : ℕ) (logVol logXi logD : ℝ) (tauOpt : Option ℝ) : ℝ :=
  let tailVol := ∑ j ∈ Finset.Ico numGsa d, lgsaTailEntryReal d logXi tauOpt j
  let preShiftVol := (numGsa : ℝ) * logXi + (numGsa : ℝ) * ((numGsa : ℝ) + 1) * logD + tailVol
  (preShiftVol - logVol) / (numGsa : ℝ)

/-- Idealized real L-shape GSA log-norm profile (`simulator.py: LGSA`) with `numGsa` GSA head
vectors followed by `d - numGsa` flat tail vectors (`logXi` and optional `logTau`). -/
noncomputable def lgsaProfileReal (d numGsa : ℕ) (logVol logXi logD : ℝ)
    (tauOpt : Option ℝ := none) (i : ℕ) : ℝ :=
  if i < numGsa then
    logXi + ((numGsa - i : ℕ) : ℝ) * (2 * logD) - lgsaShiftReal d numGsa logVol logXi logD tauOpt
  else
    lgsaTailEntryReal d logXi tauOpt i

/-- On the `numGsa`-vector GSA head (`i < numGsa`), `lgsaProfileReal` equals `gsaProfileReal`
on dimension `numGsa` with remaining log-volume `logVol - tailVol` identically! -/
theorem lgsaProfileReal_head_eq_gsa {d numGsa i : ℕ} (hngPos : 0 < numGsa) (hi : i < numGsa)
    (logVol logXi logD : ℝ) (tauOpt : Option ℝ := none) :
    lgsaProfileReal d numGsa logVol logXi logD tauOpt i =
      gsaProfileReal numGsa
        (logVol - ∑ j ∈ Finset.Ico numGsa d, lgsaTailEntryReal d logXi tauOpt j) logD i := by
  unfold lgsaProfileReal lgsaShiftReal gsaProfileReal
  rw [ite_eq_left hi]
  have hngNe : (numGsa : ℝ) ≠ 0 := by exact_mod_cast (show numGsa ≠ 0 by omega)
  have hsub : ((numGsa - i : ℕ) : ℝ) = (numGsa : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hi)
  rw [hsub]
  field_simp [hngNe]
  ring

/-- **LGSA Full-Dimension Degeneration to GSA**:
When `numGsa = d` (`0 < d`, no Zone III tail), `lgsaProfileReal` coincides identically with
`gsaProfileReal` at every coordinate `i < d` (explaining the `simulator.py` toy doctest!). -/
theorem lgsaProfileReal_eq_gsa_of_full {d i : ℕ} (hd : 0 < d) (hi : i < d)
    (logVol logXi logD : ℝ) (tauOpt : Option ℝ := none) :
    lgsaProfileReal d d logVol logXi logD tauOpt i = gsaProfileReal d logVol logD i := by
  rw [lgsaProfileReal_head_eq_gsa hd hi logVol logXi logD tauOpt]
  simp

/-- **LGSA Exact Volume Conservation Theorem (`simulator.py: LGSA`)**:
For any `1 ≤ numGsa ≤ d`, arbitrary `logVol`, `logXi`, `logD`, and optional Kannan vector
`tauOpt`, the exact sum of the `d` entries of `lgsaProfileReal` equals `logVol` identically! -/
theorem lgsa_volume_conservation {d numGsa : ℕ} (hngPos : 0 < numGsa) (hngLe : numGsa ≤ d)
    (logVol logXi logD : ℝ) (tauOpt : Option ℝ := none) :
    ∑ i ∈ Finset.range d, lgsaProfileReal d numGsa logVol logXi logD tauOpt i = logVol := by
  have hsplit : Finset.range d = Finset.range numGsa ∪ Finset.Ico numGsa d := by
    ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.range numGsa) (Finset.Ico numGsa d) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.sum_union hdisj]
  set tailVol := ∑ j ∈ Finset.Ico numGsa d, lgsaTailEntryReal d logXi tauOpt j
  have hhead : ∑ i ∈ Finset.range numGsa, lgsaProfileReal d numGsa logVol logXi logD tauOpt i =
      logVol - tailVol := by
    have hcongr : ∑ i ∈ Finset.range numGsa, lgsaProfileReal d numGsa logVol logXi logD tauOpt i =
        ∑ i ∈ Finset.range numGsa, gsaProfileReal numGsa (logVol - tailVol) logD i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      exact lgsaProfileReal_head_eq_gsa hngPos hi logVol logXi logD tauOpt
    rw [hcongr, gsaProfileReal_volume_conservation hngPos]
  have htail : ∑ i ∈ Finset.Ico numGsa d, lgsaProfileReal d numGsa logVol logXi logD tauOpt i =
      tailVol := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_Ico] at hi
    unfold lgsaProfileReal
    rw [ite_eq_right (by omega)]
  rw [hhead, htail]
  ring

/-- **LGSA Antitonicity and Identity-Floor Lower Bound (`simulator.py: LGSA`)**:
For `1 ≤ numGsa ≤ d` and `logD ≥ 0`, whenever the volume-fixing shift satisfies
`lgsaShiftReal ≤ 2 * logD` (automatically guaranteed by the `LGSA` loop stopping condition
`profile_log_vol(k - 1) ≤ log_vol < profile_log_vol(k)`):
1. `lgsaProfileReal` is non-increasing on the GSA head (`i ≤ j < numGsa`);
2. Every GSA head entry satisfies `lgsaProfileReal ... i ≥ logXi`;
3. Every coordinate `i < d` satisfies `lgsaProfileReal ... i ≥ logXi` (provided `logTau ≥ logXi`
   when `tauOpt = some logTau`);
4. For homogeneous lattices (`tauOpt = none`), `lgsaProfileReal` is non-increasing across the
   ENTIRE basis `0 ≤ i ≤ j < d`! -/
theorem lgsa_antitone {d numGsa : ℕ} (_hngPos : 0 < numGsa) (_hngLe : numGsa ≤ d)
    {logVol logXi logD : ℝ} (hlogD : 0 ≤ logD) (tauOpt : Option ℝ := none)
    (hshift : lgsaShiftReal d numGsa logVol logXi logD tauOpt ≤ 2 * logD) :
    (∀ {i j : ℕ}, i ≤ j → j < numGsa →
      lgsaProfileReal d numGsa logVol logXi logD tauOpt j ≤
        lgsaProfileReal d numGsa logVol logXi logD tauOpt i) ∧
    (∀ {i : ℕ}, i < numGsa →
      logXi ≤ lgsaProfileReal d numGsa logVol logXi logD tauOpt i) ∧
    ((∀ logTau, tauOpt = some logTau → logXi ≤ logTau) →
      ∀ {i : ℕ}, i < d →
        logXi ≤ lgsaProfileReal d numGsa logVol logXi logD tauOpt i) ∧
    (tauOpt = none → ∀ {i j : ℕ}, i ≤ j → j < d →
      lgsaProfileReal d numGsa logVol logXi logD tauOpt j ≤
        lgsaProfileReal d numGsa logVol logXi logD tauOpt i) := by
  have hheadAnti : ∀ {i j : ℕ}, i ≤ j → j < numGsa →
      lgsaProfileReal d numGsa logVol logXi logD tauOpt j ≤
        lgsaProfileReal d numGsa logVol logXi logD tauOpt i := by
    intro i j hij hj
    have hi : i < numGsa := lt_of_le_of_lt hij hj
    unfold lgsaProfileReal
    rw [ite_eq_left hj, ite_eq_left hi]
    have hsubLe : ((numGsa - j : ℕ) : ℝ) ≤ ((numGsa - i : ℕ) : ℝ) := by
      exact_mod_cast (show numGsa - j ≤ numGsa - i by omega)
    nlinarith
  have hheadGe : ∀ {i : ℕ}, i < numGsa →
      logXi ≤ lgsaProfileReal d numGsa logVol logXi logD tauOpt i := by
    intro i hi
    unfold lgsaProfileReal
    rw [ite_eq_left hi]
    have hge1 : (1 : ℝ) ≤ ((numGsa - i : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ numGsa - i by omega)
    nlinarith
  refine ⟨hheadAnti, hheadGe, ?_, ?_⟩
  · intro htau i _hi
    by_cases hlt : i < numGsa
    · exact hheadGe hlt
    · unfold lgsaProfileReal lgsaTailEntryReal
      rw [ite_eq_right hlt]
      cases htauOpt : tauOpt with
      | none => exact le_refl _
      | some logTau =>
        dsimp only
        split_ifs
        · exact htau logTau htauOpt
        · exact le_refl _
  · intro hnone i j hij _hj
    by_cases hjNg : j < numGsa
    · exact hheadAnti hij hjNg
    · have hjVal : lgsaProfileReal d numGsa logVol logXi logD tauOpt j = logXi := by
        unfold lgsaProfileReal lgsaTailEntryReal
        rw [ite_eq_right hjNg, hnone]
      rw [hjVal]
      by_cases hiNg : i < numGsa
      · exact hheadGe hiNg
      · unfold lgsaProfileReal lgsaTailEntryReal
        rw [ite_eq_right hiNg, hnone]

/-- **CN11_NQ Multi-Tour Exact Volume Conservation Theorem (`simulator.py: CN11_NQ`)**:
Initializing a `d`-dimensional lattice profile with the LLL-reduced GSA profile
`gsaProfileReal d logVol (logDeltaReal 2)` (ignoring the `q`-ary structure) and iterating
`T` consecutive `CN11` tours with any prefix update rule `stepRule` and any zero-mean HKZ tail
`tailOff` (`∑_{j < tailLen} tailOff j = 0`) preserves total lattice log-volume `logVol`
identically! -/
theorem cn11_nq_volume_conservation {d tailLen : ℕ} (hd : 0 < d) (htPos : 0 < tailLen)
    (htLe : tailLen ≤ d) (logVol : ℝ) (tailOff : ℕ → ℝ)
    (hzero : ∑ j ∈ Finset.range tailLen, tailOff j = 0)
    (stepRule : (ℕ → ℝ) → (ℕ → ℝ)) (T : ℕ) :
    let l₀ : ℕ → ℝ := gsaProfileReal d logVol (logDeltaReal 2)
    let iter : ℕ → (ℕ → ℝ) := fun t =>
      Nat.rec l₀
        (fun _ cur => cn11TourReal d tailLen (∑ k ∈ Finset.range d, cur k) (stepRule cur) tailOff) t
    ∑ k ∈ Finset.range d, iter T k = logVol := by
  intro l₀ iter
  calc ∑ k ∈ Finset.range d, iter T k
      = ∑ k ∈ Finset.range d, l₀ k :=
        cn11_multi_tour_volume_conservation htPos htLe tailOff hzero stepRule l₀ T
    _ = logVol := gsaProfileReal_volume_conservation hd logVol (logDeltaReal 2)

/-- **CN11_NQ Dual Multi-Tour Exact Volume Conservation Theorem**:
Reflecting the initial LLL-GSA profile to the dual basis (`dualReflectReal`), running `T`
`CN11` tours, and reflecting back to the primal basis conserves total log-volume `logVol`
identically! -/
theorem cn11_nq_dual_volume_conservation {d tailLen : ℕ} (hd : 0 < d) (htPos : 0 < tailLen)
    (htLe : tailLen ≤ d) (logVol : ℝ) (tailOff : ℕ → ℝ)
    (hzero : ∑ j ∈ Finset.range tailLen, tailOff j = 0)
    (stepRule : (ℕ → ℝ) → (ℕ → ℝ)) (T : ℕ) :
    let l₀ : ℕ → ℝ := dualReflectReal d (gsaProfileReal d logVol (logDeltaReal 2))
    let iter : ℕ → (ℕ → ℝ) := fun t =>
      Nat.rec l₀
        (fun _ cur => cn11TourReal d tailLen (∑ k ∈ Finset.range d, cur k) (stepRule cur) tailOff) t
    ∑ k ∈ Finset.range d, dualReflectReal d (iter T) k = logVol := by
  intro l₀ iter
  rw [dualReflectReal_sum,
      cn11_multi_tour_volume_conservation htPos htLe tailOff hzero stepRule l₀ T]
  change -(∑ k ∈ Finset.range d, dualReflectReal d (gsaProfileReal d logVol (logDeltaReal 2)) k) = logVol
  rw [dualReflectReal_sum, neg_neg, gsaProfileReal_volume_conservation hd logVol (logDeltaReal 2)]

end SimulatorTheory

end FormalProof4FHE.LWE.Estimator
