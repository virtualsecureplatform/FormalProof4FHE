import FormalProof4FHE.LWE.GSWOneCircularTriangleGame

/-! # Hashing and flooding costs for the triangular source -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Triangle
open Recycle Reduction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def samples (k : ℕ) := (dimension k).choose 2

theorem enough (k : ℕ) (hk : 1 ≤ k) : publicSamples k ≤ samples k := by
  have ht : 2 ≤ scale k := by unfold scale; omega
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have ht2 : scale k ≤ scale k ^ 2 := by nlinarith
  have hl : 8 * scale k ^ 2 ≤ scale k ^ 5 := by
    have h3 : 8 ≤ scale k ^ 3 := Nat.pow_le_pow_left ht 3
    rw [show 5 = 3 + 2 by decide, pow_add]
    exact Nat.mul_le_mul_right _ h3
  have hd : 4 * scale k ^ 2 ≤ dimension k - 1 := by omega
  have hx : k < scale k := Nat.lt_succ_self _
  unfold samples publicSamples growth
  rw [Nat.choose_two_right, Nat.le_div_iff_mul_le (by decide)]
  nlinarith [Nat.mul_le_mul_left (dimension k) hd,
    Nat.mul_le_mul_right (scale k ^ 2) (show 4 ≤ dimension k by omega)]

theorem hash_bound_of_margin (k r N : ℕ)
    (h : N * 2^(2*k) ≤ 2^r) :
    cost r (count k) N ≤ count k * (1 / 2 : ℝ)^k := by
  have hmargin : (N : ℝ) * 2^(2*k) ≤ (2 : ℝ)^r := by exact_mod_cast h
  unfold cost
  refine mul_le_mul_of_nonneg_left ((div_le_self (Real.sqrt_nonneg _) (by norm_num)).trans ?_)
    (Nat.cast_nonneg _)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ 1 / (2 : ℝ) ^ (2 * k) := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      simpa only [one_mul] using hmargin
    _ = _ := by rw [div_pow, one_pow, div_pow, one_pow, ← pow_mul, Nat.mul_comm k 2]

theorem hash_bound (k : ℕ) (hk : 1 ≤ k) (N : ℕ)
    (hN : N ≤ modulus k ^ (dimension k + 1)) :
    cost (samples k) (count k) N ≤ count k * (1 / 2 : ℝ)^k := by
  exact hash_bound_of_margin k _ _ ((Nat.mul_le_mul_right (2^(2*k)) hN).trans
    ((masking_cardinality_margin k).trans (Nat.pow_le_pow_right (by decide) (enough k hk))))

theorem hash_negligible (N : ℕ → ℕ) (hN : ∀ k, N k ≤ modulus k ^ (dimension k + 1)) :
    negligible (fun k ↦ ENNReal.ofReal (cost (samples k) (count k) (N k))) := by
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible rowPolynomial)
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  rw [rowPolynomial_eval, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (hash_bound k hk (N k) (hN k))

noncomputable def floodCost (k : ℕ) :=
  loss (count k) (wideRadius k) (retries k)
    (samples k * (narrowPrecision k + weight k) + weight k)

theorem flood_negligible : negligible (fun k ↦ ENNReal.ofReal (floodCost k)) := by
  let P : Polynomial ℕ := (2 * (Polynomial.X + 1)^5)^2 + 1
  refine negligible_of_le ?_ (negligible_polynomial_mul native_overhead_negligible P)
  intro k
  have hp : P.eval k = dimension k ^ 2 + 1 := by
    simp [P, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale]
  have hs : samples k ≤ dimension k ^ 2 := by
    unfold samples
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [hp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  unfold floodCost overhead loss
  rw [mul_left_comm (↑(dimension k ^ 2 + 1 : ℕ) : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  conv_rhs => rw [mul_add, ← mul_div_assoc]
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Nat.cast_mul]
    apply Nat.cast_le.mpr
    rw [add_mul, one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hs) (Nat.le_add_left _ _)
  · exact le_mul_of_one_le_left (by positivity) (by norm_cast; omega)

end FormalProof4FHE.LWE.GSWOneCircular.Triangle
