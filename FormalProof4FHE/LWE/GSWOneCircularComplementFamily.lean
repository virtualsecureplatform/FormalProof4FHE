import FormalProof4FHE.LWE.GSWOneCircularComplementGame

/-! # An original-key comparison without any simulated auxiliary input -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters Extrapolate

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)

def tester (k : ℕ) := pooled (native k) (publicSamples k) (D k) (h k)

noncomputable def doubleCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k + count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (tester h D k))

noncomputable def sensitivity (k : ℕ) :=
  difference (fresh k) (native k) (publicSamples k) (D k) (h k)

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (deviation (fresh k) (native k) (publicSamples k) (D k) (d k))) := by
  have ht : negligible (fun k ↦ ENNReal.ofReal (overhead (count k + count k) k)) := by
    simpa only [Polynomial.eval_add, rowPolynomial_eval] using
      overhead_negligible (rowPolynomial + rowPolynomial)
  have hw : negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (d k) (count k + count k) (fresh k)) (tester h D k))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hc ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    refine (zero_narrow (d k) (narrow k) (wideRadius k) (retries k)
      (narrow_support_bound k) (tester h D k)).trans (add_le_add le_rfl ?_)
    unfold overhead Reduction.loss
    gcongr
    exact Nat.le_add_right _ _
  have hn : negligible (fun k ↦ ENNReal.ofReal
      (norm (fresh k) (native k) (publicSamples k) (D k) (d k))) := by
    refine SearchFiber.decay_of_square _ (fun k ↦ Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) ?_
    refine negligible_of_le ?_ (negligible_polynomial_mul hw (16 * (Flip.Original.size+1)))
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat,
      Flip.Original.size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      Nat.cast_mul 16, Nat.cast_ofNat, Nat.cast_add (dimension k), Nat.cast_one]
    apply ENNReal.ofReal_le_ofReal
    refine (norm_bound (fresh k) (native k) (publicSamples k) (D k) (h k)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (Nat.cast_le.mpr (h k)) le_rfl) (by norm_num)) (by rw [advantage_eq_boolDistAdvantage]; exact abs_nonneg _)
  have he : negligible (fun k ↦ ENNReal.ofReal (2 * ((count k:ℝ) * (1/2:ℝ)^retries k))) := by
    refine negligible_of_le ?_
      (negligible_polynomial_mul DiscreteGaussianTail.half_pow_negligible (2 * rowPolynomial))
    intro k
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat, rowPolynomial_eval, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_mul 2, Nat.cast_ofNat, mul_assoc]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    unfold retries scale
    nlinarith
  refine negligible_of_le ?_ (negligible_ofReal_add hn he)
  intro k
  exact ENNReal.ofReal_le_ofReal
    (distance (native k) (publicSamples k) (D k) (wideRadius k) (retries k) (h k))

theorem circular_iff_complement
    (hc : negligible (fun k ↦ ENNReal.ofReal (doubleCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |sensitivity h D k|) := by
  let x := fun k ↦ score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
    score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)
  change negligible (fun k ↦ ENNReal.ofReal |x k|) ↔ _
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (decay h D hc)
  intro k
  exact ENNReal.ofReal_le_ofReal
    (comparison (fresh k) (native k) (publicSamples k) (D k) (h k))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Complement
