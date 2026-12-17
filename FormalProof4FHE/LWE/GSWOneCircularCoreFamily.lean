import FormalProof4FHE.LWE.GSWOneCircularCoreGame

/-! # A triangular input with only 2t² + 3 secret bits -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Core
open Recycle Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def width (k : ℕ) := min (dimension k) (2 * scale k ^ 2 + 3)
def samples (k : ℕ) := (width k).choose 2

def splitAt (k : ℕ) : Fin (width k) ⊕ Fin (dimension k - width k) ≃ Fin (dimension k) :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (min_le_left _ _)))

theorem width_eq (k : ℕ) (hk : 1 ≤ k) : width k = 2 * scale k ^ 2 + 3 := by
  have ht : 2 ≤ scale k := by unfold scale; omega
  have hn : dimension k = 2 * scale k ^ 5 := by
    simp [dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension]
  have hl : 8 * scale k ^ 2 ≤ scale k ^ 5 := by
    rw [show 5 = 3 + 2 by decide, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ht 3)
  exact min_eq_right (by nlinarith)

theorem samples_eq (k : ℕ) (hk : 1 ≤ k) :
    samples k = (2 * scale k ^ 2 + 3) * (scale k ^ 2 + 1) := by
  unfold samples
  rw [width_eq k hk, Nat.choose_two_right,
    show 2 * scale k ^ 2 + 3 - 1 = (scale k ^ 2 + 1) * 2 by omega, ← mul_assoc]
  exact Nat.mul_div_cancel _ (by decide)

theorem margin (k : ℕ) (hk : 1 ≤ k) :
    modulus k ^ (width k + 1) * 2^(2*k) ≤ 2^samples k := by
  unfold modulus
  rw [← pow_mul, ← pow_add, samples_eq k hk, width_eq k hk]
  apply Nat.pow_le_pow_right (by decide)
  unfold scale
  nlinarith [Nat.zero_le (k^2)]

theorem larger_margin (k : ℕ) (hk : 1 ≤ k) {j : ℕ} (hj : width k ≤ j) :
    modulus k ^ (j + 1) * 2^(2*k) ≤ 2^(j.choose 2) := by
  induction j, hj using Nat.le_induction with
  | base => exact margin k hk
  | succ j hj ih =>
    have h : modulus k ≤ 2^j := by
      rw [width_eq k hk] at hj
      unfold modulus
      exact Nat.pow_le_pow_right (by decide) (by omega)
    conv_rhs => rw [Nat.choose_succ_succ, Nat.choose_one_right, pow_add, mul_comm]
    rw [pow_succ (modulus k) (j+1), mul_right_comm]
    exact Nat.mul_le_mul ih h

variable {d : ℕ → ℕ}

theorem hash_negligible (lo : ∀ᶠ k in Filter.atTop, width k ≤ d k)
    (N : ℕ → ℕ) (hN : ∀ k, N k ≤ modulus k ^ (d k + 1)) :
    negligible (fun k ↦ ENNReal.ofReal (cost ((d k).choose 2) (count k) (N k))) := by
  refine negligible_of_eventuallyLE ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible rowPolynomial)
  filter_upwards [Filter.eventually_ge_atTop 1, lo] with k hk hl
  rw [rowPolynomial_eval, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (Triangle.hash_bound_of_margin k _ _
    ((Nat.mul_le_mul_right _ (hN k)).trans (larger_margin k hk hl)))

noncomputable def floodCost (d : ℕ → ℕ) (k : ℕ) :=
  Reduction.loss (count k) (wideRadius k) (retries k)
    ((d k).choose 2 * (narrowPrecision k + weight k) + weight k)

theorem flood_negligible (hi : ∀ k, d k ≤ dimension k) :
    negligible (fun k ↦ ENNReal.ofReal (floodCost d k)) := by
  refine negligible_of_le ?_ Triangle.flood_negligible
  intro k
  apply ENNReal.ofReal_le_ofReal
  have hs : (d k).choose 2 ≤ Triangle.samples k := Nat.choose_le_choose 2 (hi k)
  unfold floodCost Triangle.floodCost Reduction.loss
  gcongr

variable (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k)

noncomputable def tableGap (k : ℕ) := gap (e k) (cutoff k) (native k)
  (publicSamples k) (narrow k) (wideRadius k) (retries k) (D k)

theorem negligible_difference
    (lo : ∀ᶠ k in Filter.atTop, width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal |SingleScale.fullGap D k - tableGap e D k|) := by
  have hv := hash_negligible lo (fun k ↦ Fintype.card (Vec (modulus k) (d k))) (by
    intro k
    simp only [Vec, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact Nat.pow_le_pow_right (NeZero.pos _) (Nat.le_succ _))
  have hc := hash_negligible lo (fun k ↦ Fintype.card (Col (modulus k) (d k))) (by
    intro k
    simp only [Col, Vec, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ZMod.card, pow_succ, le_refl])
  have hw := Restriction.wide_negligible (r := dimension)
    (fun k ↦ liftObserver (native k) (dimension k) (publicSamples k) (D k)) hz
  refine negligible_of_eventuallyLE ?_ (negligible_ofReal_add
    (negligible_ofReal_add (flood_negligible hi) hv) (negligible_ofReal_add hc hw))
  filter_upwards [Filter.eventually_ge_atTop 7] with k hk
  exact ENNReal.ofReal_le_ofReal (comparison (e k) (cutoff k) (native k) (publicSamples k)
    (narrow k) (wideRadius k) (retries k) (D k) (tolerance k) (narrowPrecision k)
    rfl (Product.scale_bound k (by omega)) (narrow_support_bound k)
    (SingleScale.tolerance_bound k hk))

theorem circular_iff_block
    (lo : ∀ᶠ k in Filter.atTop, width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (tableGap e D k)) := by
  have h := negligible_difference e D lo hi hz
  change negligible (fun k ↦ ENNReal.ofReal (SingleScale.fullGap D k)) ↔ _
  constructor
  · intro hf
    refine negligible_of_le ?_ (negligible_ofReal_add hf h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [neg_le_abs (SingleScale.fullGap D k - tableGap e D k)])
  · intro hg
    refine negligible_of_le ?_ (negligible_ofReal_add hg h)
    intro k
    exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (SingleScale.fullGap D k - tableGap e D k)])

theorem circular_iff_core
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (tableGap splitAt D k)) :=
  circular_iff_block splitAt D (Filter.Eventually.of_forall (fun _ ↦ le_rfl))
    (fun _ ↦ min_le_left _ _) hz

end FormalProof4FHE.LWE.GSWOneCircular.Core
