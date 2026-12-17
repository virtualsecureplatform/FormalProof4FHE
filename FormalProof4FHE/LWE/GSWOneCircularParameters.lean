import FormalProof4FHE.LWE.GSWQuadraticPreimageParameters

/-! # Wider fresh error for the joint GSW game
The multiplier varies with the security parameter. Only the remaining
budget factor is bounded by a fixed polynomial. -/

open OracleComp
open scoped ENNReal Topology FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def weight (k : ℕ) := 2 ^ (scale k ^ 2 - 2 * scale k)
def wideRadius (k : ℕ) := weight k * radius k
def fresh (k : ℕ) := UniformInterval.sample (modulus k) (wideRadius k) (retries k)

theorem fresh_bound (k : ℕ) (x : ZMod (modulus k)) (h : x ∈ support (fresh k)) :
    (LatticeCrypto.centeredRepr x).natAbs ≤ wideRadius k :=
  UniformInterval.sample_support_centered_bound _ _ _ _ h

noncomputable def multiplier (k : ℕ) : Polynomial ℕ := Polynomial.C (weight k - 1)

theorem multiplier_eval (k : ℕ) : 1 + (multiplier k).eval k = weight k := by
  rw [multiplier, Polynomial.eval_C]
  have : 0 < weight k := by unfold weight; positivity
  omega

theorem keyBound_eq (k : ℕ) : keyBound (multiplier k) k = wideRadius k := by
  rw [keyBound, multiplier_eval, wideRadius]

theorem public_bound (k : ℕ) :
    publicSamples k * wideRadius k ≤ outputBound (multiplier k) k := by
  have h := Nat.mul_le_mul_left (weight k) (publicEncryptionBound_le_outputBound 0 k)
  simp only [outputBound, keyBound, Polynomial.eval_zero, add_zero, one_mul] at h
  rw [outputBound, keyBound_eq, wideRadius]
  simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h

theorem radius_eq (k : ℕ) (hk : 1 ≤ k) : 2 ^ scale k * wideRadius k = modulus k := by
  unfold wideRadius weight radius modulus
  rw [← pow_add, ← pow_add]
  congr 1
  have : 2 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  omega

theorem eventually_polynomial_lt (P : Polynomial ℕ) :
    ∀ᶠ parameter in Filter.atTop, P.eval parameter < 2 ^ parameter := by
  have hn := negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible P
  have hz : Filter.Tendsto
      (fun parameter ↦ ((P.eval parameter : ℕ) : ℝ≥0∞) *
        ENNReal.ofReal ((1 / 2 : ℝ) ^ parameter)) Filter.atTop (nhds 0) := by
    simpa only [pow_zero, one_mul] using hn 0
  have hevent := hz.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 1))
  filter_upwards [hevent] with parameter hparameter
  have hr : ((P.eval parameter : ℕ) : ℝ) * (1 / 2 : ℝ) ^ parameter < 1 := by
    have hc : ENNReal.ofReal (((P.eval parameter : ℕ) : ℝ) *
        (1 / 2 : ℝ) ^ parameter) < ENNReal.ofReal 1 := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      exact hparameter
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)).mp hc
  rw [div_pow, one_pow, mul_one_div] at hr
  have hreal := (div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ parameter)).mp hr
  have hnat : P.eval parameter < 2 ^ parameter := by
    have hc : P.eval parameter < 1 * 2 ^ parameter := by exact_mod_cast hreal
    simpa only [one_mul] using hc
  exact hnat

theorem eventually_wide_budget :
    ∀ᶠ parameter in Filter.atTop,
      lookupModulus parameter * postNandBound (multiplier parameter) parameter < modulus parameter := by
  filter_upwards [eventually_polynomial_lt (budgetPolynomial 0), Filter.eventually_ge_atTop 1]
    with parameter hnat hk
  calc
    _ ≤ _ := budget_le_polynomial (multiplier parameter) parameter
    _ = (budgetPolynomial 0).eval parameter * wideRadius parameter := by
      rw [budgetPolynomial_eval, budgetPolynomial_eval, multiplier_eval, Polynomial.eval_zero,
        add_zero, mul_one, wideRadius, Nat.mul_assoc]
    _ < 2 ^ scale parameter * wideRadius parameter := by
      apply Nat.mul_lt_mul_of_pos_right
      · exact hnat.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      · unfold wideRadius weight radius
        positivity
    _ = _ := radius_eq parameter hk

end FormalProof4FHE.LWE.GSWOneCircular
