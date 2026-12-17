import FormalProof4FHE.LWE.GSWOneCircularDigit

/-! # One high-bit prediction obligation for the original stored-key game -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.High
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

def digits (k : ℕ) := 2 * scale k

instance (k : ℕ) : NeZero (digits k) :=
  ⟨by have := scale_pos k; unfold digits; positivity⟩

theorem vanish (k : ℕ) : (2 : ZMod (modulus k)) ^ (cutoff k + digits k) = 0 := by
  have h : scale k ^ 2 ≤ cutoff k + digits k := by unfold cutoff digits; omega
  have hq : (2 : ZMod (modulus k))^(scale k ^ 2) = 0 := by
    have h' := ZMod.natCast_self (modulus k)
    conv_lhs at h' => arg 1; unfold modulus
    simpa using h'
  obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h
  rw [hu, pow_add, hq, zero_mul]

variable {d h : ℕ → ℕ}
  (e : ∀ k, Fin (d k) ⊕ Fin (dimension k - d k) ≃ Fin (dimension k))
  (D : ∀ k, ViewObserver k) (hh : ∀ k, h k ≤ d k)

noncomputable def suffixCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (h k) ((d k).choose 2) (narrow k))
    (suffixTest (hh k) (cutoff k) (observer e D k) ((h k).choose 2))

noncomputable def digitBias (h : ℕ → ℕ) (k : ℕ) :=
  predictionBias (cutoff k) (narrow k) (observer e D k) (h k) (digits k)

def factor (h : ℕ → ℕ) (k : ℕ) := ((h k).choose 2 + 1) * digits k

noncomputable def factorPolynomial : Polynomial ℕ :=
  ((2 * (Polynomial.X + 1)^5)^2 + 1) * (2 * (Polynomial.X + 1))

theorem factor_bounds (k : ℕ) (hi : h k ≤ dimension k) :
    1 ≤ factor h k ∧ factor h k ≤ factorPolynomial.eval k := by
  have hp : factorPolynomial.eval k = (dimension k ^ 2 + 1) * digits k := by
    simp [factorPolynomial, dimension, RecursiveFeatureBootstrapParameters.dimension,
      RecursiveFeaturePublicKeyParameters.dimension, binaryDimension, scale, digits]
  rw [hp]
  have hs : (h k).choose 2 ≤ dimension k ^ 2 := by
    rw [Nat.choose_two_right, sq]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hi ((Nat.sub_le _ _).trans hi))
  exact ⟨Nat.mul_pos (Nat.succ_pos _) (NeZero.pos _), Nat.mul_le_mul_right _ (Nat.succ_le_succ hs)⟩

theorem digit_bound (k : ℕ) :
    |Core.tableGap e D k - (factor h k : ℝ) * digitBias e D h k| ≤ suffixCost e D hh k :=
  digit_comparison (cutoff k) (narrow k) (observer e D k) (h k) (digits k) (hh k) (vanish k)

theorem circular_iff_digit
    (lo : ∀ᶠ k in Filter.atTop, Core.width k ≤ d k) (hi : ∀ k, d k ≤ dimension k)
    (hz : negligible (fun k ↦ ENNReal.ofReal (zeroCost D k)))
    (hb : negligible (fun k ↦ ENNReal.ofReal (suffixCost e D hh k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal (digitBias e D h k)) := by
  rw [Core.circular_iff_block e D lo hi hz]
  have hp (k : ℕ) := factor_bounds (h := h) k ((hh k).trans (hi k))
  constructor
  · intro ht
    refine negligible_of_le ?_ (negligible_ofReal_add ht hb)
    intro k
    apply ENNReal.ofReal_le_ofReal
    have hpos : 0 ≤ digitBias e D h k := abs_nonneg _
    refine (le_mul_of_one_le_left hpos
      (show (1 : ℝ) ≤ factor h k by exact_mod_cast (hp k).1)).trans ?_
    linarith [(abs_le.mp (digit_bound e D hh k)).1]
  · intro hr
    have hm : negligible (fun k ↦ ENNReal.ofReal
        ((factor h k : ℝ) * digitBias e D h k)) := by
      refine negligible_of_le ?_ (negligible_polynomial_mul hr factorPolynomial)
      intro k
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hp k).2) (by positivity)
    refine negligible_of_le ?_ (negligible_ofReal_add hm hb)
    intro k
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (digit_bound e D hh k)).2]

end FormalProof4FHE.LWE.GSWOneCircular.High
