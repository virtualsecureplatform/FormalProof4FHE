import FormalProof4FHE.LWE.GSWOneCircularDirectOriginalShared

/-! # Moving the prediction cutoff below the binary LWE dimension -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {d : ℕ → ℕ} (h : ∀ k, d k ≤ dimension k) (D : ∀ k, ViewObserver k)

def tester (k : ℕ) := double (native k) (publicSamples k) (D k) (h k)

noncomputable def narrowCost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (d k) (count k + count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (tester h D k))

noncomputable def second (d : ℕ → ℕ) (k : ℕ) :=
  energy (native k) (publicSamples k) (D k) (fresh k) (d k)

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (narrowCost h D k))) :
    negligible (fun k ↦ ENNReal.ofReal (second D d k)) := by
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
  refine negligible_of_le ?_ (negligible_polynomial_mul hw 16)
  intro k
  rw [second, bound _ _ _ _ (h k), Polynomial.eval_ofNat, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), Nat.cast_ofNat]
  exact le_rfl

variable {j : ℕ → ℕ} (hj : ∀ k, j k ≤ dimension k)

include h in
theorem cutoff_bound (k : ℕ) (hle : j k ≤ d k) :
    (2 * cost hj D k)^2 ≤ (2:ℝ)^(d k - j k) * second D d k := by
  rw [cost, PrefixGame.identity _ _ _ _ (hj k) _ le_rfl]
  exact (mean_square _).trans
    (stage_bound (native k) (publicSamples k) (D k) (fresh k) hle (h k))

theorem cutoff_decay (hc : negligible (fun k ↦ ENNReal.ofReal (narrowCost h D k)))
    (hle : ∀ k, j k ≤ d k) (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, 2^(d k - j k) ≤ P.eval k) :
    negligible (fun k ↦ ENNReal.ofReal |2 * cost hj D k|) := by
  refine SearchFiber.decay_of_square _ (fun _ ↦ abs_nonneg _) ?_
  refine negligible_of_eventuallyLE ?_ (negligible_polynomial_mul (decay h D hc) P)
  filter_upwards [hp] with k hk
  rw [sq_abs, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  refine (cutoff_bound h D hj k (hle k)).trans (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact_mod_cast hk
  · exact Finset.expect_nonneg fun _ _ ↦ Finset.expect_nonneg fun _ _ ↦ sq_nonneg _

theorem circular_iff_shorter
    (hc : negligible (fun k ↦ ENNReal.ofReal (narrowCost h D k)))
    (hle : ∀ k, j k ≤ d k) (P : Polynomial ℕ)
    (hp : ∀ᶠ k in Filter.atTop, 2^(d k - j k) ≤ P.eval k) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |accumulated hj D k|) := by
  simp_rw [← origin]
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (negligible_ofReal_add (error_decay hj D)
    (cutoff_decay h D hj hc hle P hp))
  intro k
  apply ENNReal.ofReal_le_ofReal
  change |response D k ∅ - accumulated hj D k| ≤
    |response D k ∅ - 2 * cost hj D k - accumulated hj D k| + |2 * cost hj D k|
  generalize response D k ∅ = a, accumulated hj D k = b, 2 * cost hj D k = c
  simpa only [sub_right_comm a c b, sub_add_cancel] using abs_add_le (a - c - b) c

theorem logarithmic (hc : negligible (fun k ↦ ENNReal.ofReal (narrowCost h D k)))
    (c : ℕ) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal
      |accumulated (d := fun t ↦ d t - c * Nat.log 2 (t+1))
        (fun t ↦ (Nat.sub_le _ _).trans (h t)) D k|) := by
  apply circular_iff_shorter h D _ hc (fun _ ↦ Nat.sub_le _ _) ((Polynomial.X + 1)^c)
  filter_upwards with k
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  calc
    2^(d k - (d k - c * Nat.log 2 (k+1))) ≤ 2^(c * Nat.log 2 (k+1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ (k+1)^c := by
      rw [mul_comm c, pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Flip.Original.PrefixGame.Shared
