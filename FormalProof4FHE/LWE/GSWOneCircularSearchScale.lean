import FormalProof4FHE.LWE.GSWOneCircularRecovery

/-! # Choosing polynomial query budgets for the parity decoder -/

open Filter
open scoped FormalProof4FHE ENNReal Topology

namespace FormalProof4FHE.LWE.GSWOneCircular.Query
open RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def budget (p k : ℕ) := (dimension k + 1) * k^(2*p) * (k+1)

def depth (p k : ℕ) := Nat.log 2 (budget p k + 1) + 1

noncomputable def poly (p : ℕ) : Polynomial ℕ :=
  let t := Polynomial.X + 1
  8 * ((2*t^5 + 1) * Polynomial.X^(2*p) * t + 1)

theorem poly_eval (p k : ℕ) : (poly p).eval k = 8 * (budget p k + 1) := by
  simp [poly, budget, dimension, RecursiveFeatureBootstrapParameters.dimension,
    RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]

theorem depth_lower (p k : ℕ) : budget p k + 1 < 2 ^ depth p k :=
  Nat.lt_pow_succ_log_self Nat.one_lt_two _

theorem depth_upper (p k : ℕ) : 4 * 2 ^ depth p k ≤ (poly p).eval k := by
  have h := Nat.pow_log_le_self 2 (Nat.add_one_ne_zero (budget p k))
  rw [depth, pow_succ, poly_eval]
  omega

theorem scaled_bound (p k d : ℕ) (hd : d ≤ dimension k) (b u : ℝ) (hu : 0 ≤ u)
    (he : (2*b)^2 ≤ d / (2:ℝ)^(depth p k) + 4*2^(depth p k)*u) :
    ((k:ℝ)^p * b)^2 ≤ 1 / ((k:ℝ)+1) + (k:ℝ)^(2*p) * ((poly p).eval k * u) := by
  have hl : (k:ℝ)^(2*p) * (d / (2:ℝ)^(depth p k)) ≤ 1 / ((k:ℝ)+1) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm _ (d:ℝ)]
    have h : d * k^(2*p) * (k+1) ≤ 2^(depth p k) :=
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (hd.trans (Nat.le_succ _)))).trans
        ((Nat.le_succ _).trans (depth_lower p k).le)
    exact_mod_cast h
  have ht : 4 * (2:ℝ)^(depth p k) ≤ (poly p).eval k := by exact_mod_cast depth_upper p k
  rw [mul_pow, ← pow_mul, Nat.mul_comm p 2]
  refine le_trans (b := (k:ℝ)^(2*p) * (d / (2:ℝ)^(depth p k) + (poly p).eval k * u)) ?_ ?_
  · exact mul_le_mul_of_nonneg_left
      ((show b^2 ≤ (2*b)^2 by nlinarith).trans
        (he.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ht hu)))) (by positivity)
  · rw [mul_add]
    exact add_le_add hl le_rfl

theorem decay {d : ℕ → ℕ} (hd : ∀ k, d k ≤ dimension k) (b : ℕ → ℝ) (u : ℕ → ℕ → ℝ)
    (hb : ∀ k, 0 ≤ b k) (hu : ∀ p k, 0 ≤ u p k)
    (he : ∀ p k, (2*b k)^2 ≤ d k / (2:ℝ)^(depth p k) + 4*2^(depth p k)*u p k)
    (hn : ∀ p, negligible (fun k ↦ ENNReal.ofReal (u p k))) :
    negligible (fun k ↦ ENNReal.ofReal (b k)) := by
  rw [negligible_ofReal_iff hb]
  intro p
  have hm : negligible (fun k ↦ ENNReal.ofReal ((poly p).eval k * u p k)) := by
    simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast] using
      negligible_polynomial_mul (hn p) (poly p)
  have hm' := (negligible_ofReal_iff
    (fun k ↦ mul_nonneg (Nat.cast_nonneg ((poly p).eval k)) (hu p k))).mp hm (2*p)
  have hs : Tendsto (fun k : ℕ ↦ 1 / ((k:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun k : ℕ ↦ show (k:ℝ) ≤ k + 1 by linarith) tendsto_natCast_atTop_atTop)
  have ht := hs.add hm'
  rw [zero_add] at ht
  have hsq := squeeze_zero (fun k : ℕ ↦ sq_nonneg ((k:ℝ)^p * b k))
    (fun k ↦ scaled_bound p k (d k) (hd k) _ _ (hu p k) (he p k)) ht
  have hh := hsq.sqrt
  simpa only [Real.sqrt_zero, Real.sqrt_sq (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (hb _))]
    using hh

end FormalProof4FHE.LWE.GSWOneCircular.Query
