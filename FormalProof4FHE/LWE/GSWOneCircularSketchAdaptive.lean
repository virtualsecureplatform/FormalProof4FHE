import FormalProof4FHE.LWE.GSWOneCircularSketchTree

/-! # Statistical security for adaptively selected body queries -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Sketch
open GSWSampling Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

theorem budget (k d : ℕ) (hk : 3 ≤ k) (hd : d ≤ scale k ^ 3) :
    scale k ^ 2 * d + (k*d + k)*2 ≤ dimension k := by
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  rw [hn]
  have hl : scale k ^ 2 * d ≤ scale k ^ 5 := by
    have he := Nat.mul_le_mul_left (scale k ^ 2) hd
    rw [← pow_add] at he
    exact he
  have hh : 2*k + 2*k ≤ scale k ^ 2 := by unfold scale; nlinarith
  have ho : 1 ≤ scale k ^ 3 := one_le_pow₀ (by unfold scale; omega)
  have hc := Nat.mul_le_mul_right (scale k ^ 3) hh
  rw [← pow_add] at hc
  nlinarith [Nat.mul_le_mul_left (2*k) hd, Nat.mul_le_mul_left (2*k) ho]

theorem adaptive_margin (k d N : ℕ) (hk : 3 ≤ k) (hd : d ≤ scale k ^ 3)
    (hi : N ≤ 2^k) :
    (N:ℝ)^d * Real.sqrt ((modulus k:ℝ)^d / (2:ℝ)^dimension k) ≤ (1/2:ℝ)^k := by
  have hn : (N:ℝ)^d ≤ 2^(k*d) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hi) _
  refine le_trans (mul_le_mul_of_nonneg_right hn (Real.sqrt_nonneg _)) ?_
  unfold modulus
  rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
  have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (budget k d hk hd)
  refine le_trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left (by positivity) (by positivity) he)) (by positivity)) ?_
  rw [pow_add, pow_mul (2:ℝ) (k*d+k) 2, ← div_div, div_self (by positivity),
    Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_sq (by positivity),
    pow_add, div_pow, one_pow]
  exact le_of_eq (by field_simp)

variable {d : ℕ → ℕ} {C I : ℕ → Type} [∀ k, Fintype (C k)] [∀ k, Fintype (I k)]
  (χ : ∀ k, ProbComp (ZMod (modulus k))) (D : ∀ k, ViewObserver k)
  (L : ∀ k, I k → Vec (modulus k) (count k) →+ ZMod (modulus k))
  (coins : ∀ k, ProbComp (C k))
  (T : ∀ k, Mask (modulus k) (dimension k) (count k) → C k →
    Tree (I k) (ZMod (modulus k)) (d k))

theorem circular_adaptive
    (hi : ∀ᶠ k in Filter.atTop, Fintype.card (I k) ≤ 2^k)
    (hd : ∀ᶠ k in Filter.atTop, d k ≤ scale k ^ 3)
    (h : ∀ᶠ k in Filter.atTop, adaptive (native k) (publicSamples k) (D k) (L k) (coins k) (T k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (χ k) (D k))) := by
  refine negligible_of_eventuallyLE ?_ DiscreteGaussianTail.half_pow_negligible
  filter_upwards [hi, hd, h, Filter.eventually_ge_atTop 3] with k hm hr he hk
  apply ENNReal.ofReal_le_ofReal
  refine (adaptive_bound (native k) (publicSamples k) (D k) (L k) (coins k) (T k) (χ k) he).trans ?_
  rw [ZMod.card]
  exact adaptive_margin k (d k) _ hk hr hm

def coordinate (k : ℕ) (i : Fin (count k)) : Vec (modulus k) (count k) →+ ZMod (modulus k) where
  toFun b := b i
  map_zero' := rfl
  map_add' _ _ := rfl

theorem circular_coordinates
    (U : ∀ k, Mask (modulus k) (dimension k) (count k) → C k →
      Tree (Fin (count k)) (ZMod (modulus k)) (d k))
    (hd : ∀ᶠ k in Filter.atTop, d k ≤ scale k ^ 3)
    (h : ∀ᶠ k in Filter.atTop, adaptive (native k) (publicSamples k) (D k)
      (coordinate k) (coins k) (U k)) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (χ k) (D k))) := by
  refine circular_adaptive χ D coordinate coins U ?_ hd h
  filter_upwards [eventually_polynomial_lt rowPolynomial] with k hk
  rw [Fintype.card_fin, count, ← rowPolynomial_eval]
  exact hk.le

end FormalProof4FHE.LWE.GSWOneCircular.Sketch
