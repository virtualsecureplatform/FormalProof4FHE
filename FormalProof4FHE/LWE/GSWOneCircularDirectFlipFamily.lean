import FormalProof4FHE.LWE.GSWOneCircularDirectTicket

/-! # The initial mismatch interval as one averaged bit prediction problem -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip
open Interaction Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable (D : ∀ k, ViewObserver k)

noncomputable def total (k : ℕ) :=
  ∑ j ∈ Finset.range (Square.start k), layerBias (native k) (publicSamples k) (wideRadius k) (D k) j

noncomputable def average (k : ℕ) := total D k / (Square.start k : ℝ)

theorem ticket_bound (k : ℕ) :
    |Square.initial D k - total D k| ≤ 4 * (Security.count k : ℝ) * (1/2:ℝ)^retries k := by
  have hh : Square.start k ≤ dimension k := by
    have := Interaction.fits k
    unfold Square.start
    omega
  rw [Square.initial_eq, total, sum_layer _ _ _ _ _ hh, response, fresh, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add
    (curve_distance (native k) (publicSamples k) (wideRadius k) (retries k) (D k) ∅)
    (mean_distance (native k) (publicSamples k) (wideRadius k) (retries k) (D k)
      (Square.start k))).trans_eq ?_)
  unfold Security.count
  ring

theorem ticket_decay :
    negligible (fun k ↦ ENNReal.ofReal |Square.initial D k - total D k|) := by
  refine negligible_of_le ?_
    (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (4*rowPolynomial))
  intro k
  rw [Polynomial.eval_mul, Polynomial.eval_ofNat, rowPolynomial_eval,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul,
    Nat.cast_ofNat]
  apply ENNReal.ofReal_le_ofReal
  refine (ticket_bound D k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
  unfold retries scale
  nlinarith

theorem circular_iff_predict
    (hc : negligible (fun k ↦ ENNReal.ofReal (Square.cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |average D k|) := by
  rw [Square.circular_iff_initial D hc, Internal.Shuffle.transfer _ _ (ticket_decay D)]
  have hp (k : ℕ) : 1 ≤ Square.start k := by
    have hx : 0 < sourceDimension k := pow_pos (scale_pos k) _
    unfold Square.start
    omega
  constructor
  · intro ht
    refine negligible_of_le ?_ ht
    intro k
    rw [average, abs_div, abs_of_nonneg (Nat.cast_nonneg (Square.start k) : (0:ℝ) ≤ _)]
    exact ENNReal.ofReal_le_ofReal
      (div_le_self (abs_nonneg _) (by exact_mod_cast hp k))
  · intro ht
    let P : Polynomial ℕ := (Polynomial.X + 1)^3
    refine negligible_of_le ?_ (negligible_polynomial_mul ht P)
    intro k
    have hx : Square.start k ≤ P.eval k := by
      have h : P.eval k = sourceDimension k := by simp [P, sourceDimension, scale]
      rw [h, Square.start]
      omega
    have hn : (0:ℝ) < Square.start k := by exact_mod_cast hp k
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      average, abs_div, abs_of_pos hn]
    apply ENNReal.ofReal_le_ofReal
    exact le_trans (mul_div_cancel₀ |total D k| hn.ne').symm.le
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip
