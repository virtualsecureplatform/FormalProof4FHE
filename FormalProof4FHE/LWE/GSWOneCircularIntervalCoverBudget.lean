import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverParameters

/-! # Correctness and validation margins for the fresh noise family -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

noncomputable def budget (k : ℕ) : Polynomial ℕ :=
  Polynomial.C (2^(scale k ^ 2 - bits k - scale k) - 1)

variable {k : ℕ} (hk : Ready k)
include hk

theorem key : keyBound (budget k) k = radiusAt k := by
  have ht := hk.2
  have hs : 2 * scale k ≤ scale k ^ 2 := by
    have := hk.1
    unfold scale
    nlinarith
  have hp : 0 < 2^(scale k ^ 2 - bits k - scale k) := by positivity
  rw [keyBound, budget, Polynomial.eval_C, Nat.add_sub_of_le hp,
    radius, ← pow_add, Nat.sub_add_cancel (by omega)]
  rfl

theorem budget_ok :
    lookupModulus k * postNandBound (budget k) k < modulus k := by
  calc
    _ ≤ (budgetPolynomial (budget k)).eval k * radius k := budget_le_polynomial _ _
    _ = (budgetPolynomial 0).eval k * radiusAt k := by
      rw [budgetPolynomial_eval, budgetPolynomial_eval, Polynomial.eval_zero, add_zero,
        mul_one, Nat.mul_assoc, ← keyBound, key hk]
    _ < factorBits k * radiusAt k := by
      apply Nat.mul_lt_mul_of_pos_right
      · have := (factor_bounds k).1; omega
      · unfold radiusAt; positivity
    _ = _ := radius_factor hk

theorem noise_bound (x : ZMod (modulus k)) (hx : x ∈ support (noise k)) :
    (LatticeCrypto.centeredRepr x).natAbs ≤ keyBound (budget k) k := by
  rw [key hk]
  exact UniformInterval.sample_support_centered_bound _ _ _ _ hx

theorem public_ok :
    publicSamples k * radiusAt k ≤ outputBound (budget k) k := by
  have h := Nat.mul_le_mul_left (1 + (budget k).eval k)
    (publicEncryptionBound_le_outputBound 0 k)
  simp only [outputBound, keyBound, Polynomial.eval_zero, add_zero, one_mul] at h
  rw [← key hk, outputBound, keyBound]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

theorem validation :
    2^dimension k * (2*(radiusAt k:ℝ)+1)^count k / (modulus k:ℝ)^count k ≤ (1/2:ℝ)^k := by
  have hm : dimension k + k ≤ count k := by
    have h : dimension k + 1 ≤ growth k :=
      Nat.le_mul_of_pos_right _ (by unfold scale; positivity)
    unfold count errorCount publicSamples
    omega
  have hw : 2 * (2 * radiusAt k + 1) ≤ modulus k := by
    have hp : 0 < radiusAt k := by unfold radiusAt; positivity
    have h : 8 * radiusAt k ≤ modulus k := by
      rw [← radius_factor hk]
      exact Nat.mul_le_mul_right _ (by have := (factor_bounds k).1; omega)
    omega
  have hq : 0 < modulus k := by unfold modulus; positivity
  rw [div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
    mul_right_comm, ← pow_add]
  exact_mod_cast (Nat.mul_le_mul_right ((2 * radiusAt k + 1)^count k)
    (Nat.pow_le_pow_right (by decide : 0 < 2) hm)).trans
      (by rw [← mul_pow]; exact Nat.pow_le_pow_left hw _)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
