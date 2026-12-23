import FormalProof4FHE.LWE.GSWOneCircularIntervalCoverBound

/-! # A polynomial modulus-to-noise ratio with the reusable GSW budget -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
open GSWSampling GSWStoredSecurityView Prediction Reduction WeakCompiler BoundedMoment

open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def bound (k : ℕ) :=
  let f := RecursiveFeatureBootstrapParameters.featureRows k
  let g := RecursiveFeatureBootstrapParameters.growth k
  (16*f)^2 * f * g * (g+1) + 4 * count k + 8

noncomputable def poly : Polynomial ℕ := budgetPolynomial 0 + 4 * rowPolynomial + 8

theorem poly_eval (k : ℕ) : poly.eval k = bound k := by
  simp [poly, bound, budgetPolynomial_eval, rowPolynomial_eval, count]

def bits (k : ℕ) := Nat.clog 2 (bound k)
def factorBits (k : ℕ) := 2 ^ bits k
def radiusAt (k : ℕ) := 2 ^ (scale k ^ 2 - bits k)
def levelAt (k : ℕ) := scale k ^ 2 - 2 * bits k
def precision (k : ℕ) := 2 ^ (scale k ^ 2 - 4 * bits k)
def slack (k : ℕ) := narrowPrecision k + 2 ^ levelAt k
def noise (k : ℕ) := UniformInterval.sample (modulus k) (radiusAt k) (retries k)

theorem factor_bounds (k : ℕ) :
    (budgetPolynomial 0).eval k + 4 * count k + 8 ≤ factorBits k ∧
      factorBits k ≤ 2 * poly.eval k := by
  have h : 1 < bound k := by unfold bound; dsimp; omega
  have he : (budgetPolynomial 0).eval k + 4 * count k + 8 = bound k := by
    simp [bound, budgetPolynomial_eval]
  rw [he, poly_eval]
  refine ⟨Nat.le_pow_clog (by decide : 1 < 2) _, ?_⟩
  have hp : 0 < bits k := Nat.clog_pos (by decide) h
  have ht : 2 ^ (bits k).pred < bound k :=
    Nat.pow_pred_clog_lt_self (by decide : 1 < 2) h
  unfold factorBits
  conv_lhs => rw [← Nat.succ_pred_eq_of_pos hp, pow_succ']
  exact Nat.mul_le_mul_left _ ht.le

def Ready (k : ℕ) : Prop := 7 ≤ k ∧ 4 * bits k ≤ scale k

theorem eventually_ready : ∀ᶠ k in Filter.atTop, Ready k := by
  filter_upwards [eventually_polynomial_lt ((2 * poly)^4), Filter.eventually_ge_atTop 7]
    with k hp hk
  simp only [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_ofNat] at hp
  have h : 2 ^ (bits k * 4) < 2 ^ k := by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (factor_bounds k).2 4).trans_lt hp
  have hb : bits k * 4 < k := lt_of_not_ge fun hle ↦ h.not_ge
    (Nat.pow_le_pow_right (by decide) hle)
  exact ⟨hk, by unfold scale; omega⟩

variable {k : ℕ} (hk : Ready k)

include hk

theorem radius_factor : factorBits k * radiusAt k = modulus k := by
  have ht := hk.2
  have he : scale k ≤ scale k ^ 2 := Nat.le_self_pow (by decide) _
  unfold factorBits radiusAt modulus
  rw [← pow_add, Nat.add_sub_of_le (by omega)]

theorem accuracy : factorBits k ^ 4 * precision k = modulus k := by
  have ht := hk.2
  have he : scale k ≤ scale k ^ 2 := Nat.le_self_pow (by decide) _
  unfold factorBits precision modulus
  rw [← pow_mul, ← pow_add, Nat.mul_comm (bits k) 4, Nat.add_sub_of_le (by omega)]

theorem polynomial_accuracy : modulus k ≤ ((2 * poly)^4).eval k * precision k := by
  rw [← accuracy hk, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_ofNat]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (factor_bounds k).2 _)

theorem radius_ge : wideRadius k ≤ radiusAt k := by
  have ht := hk.2
  unfold wideRadius weight radius radiusAt
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have := hk.1
  have hh : 2 * scale k ≤ scale k ^ 2 := by unfold scale; nlinarith
  omega

theorem fits : 2 * count k * slack k ≤ radiusAt k := by
  have ht := hk.2
  have he : scale k ≤ scale k ^ 2 := Nat.le_self_pow (by decide) _
  have hl : narrowPrecision k ≤ 2 ^ levelAt k :=
    (SingleScale.tolerance_bound k hk.1).trans
      (Nat.pow_le_pow_right (by decide) (by unfold levelAt; omega))
  calc
    _ ≤ 2 * count k * (2 ^ levelAt k + 2 ^ levelAt k) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_right hl _)
    _ = (4 * count k) * 2 ^ levelAt k := by ring
    _ ≤ factorBits k * 2 ^ levelAt k :=
      Nat.mul_le_mul_right _ (by have := (factor_bounds k).1; omega)
    _ = radiusAt k := by
      unfold factorBits levelAt radiusAt
      rw [← pow_add, show bits k + (scale k ^ 2 - 2 * bits k) = scale k ^ 2 - bits k by omega]

theorem stretch (j : Fin (native k).levels) :
    2^(j.val - levelAt k) * precision k ≤ 2 ^ levelAt k := by
  have ht := hk.2
  have he : scale k ≤ scale k ^ 2 := Nat.le_self_pow (by decide) _
  have hj : j.val < scale k ^ 2 := j.isLt
  unfold precision levelAt
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

end FormalProof4FHE.LWE.GSWOneCircular.IntervalCover
