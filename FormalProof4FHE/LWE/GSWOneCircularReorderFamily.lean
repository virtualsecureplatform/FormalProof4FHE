import FormalProof4FHE.LWE.GSWOneCircularReorderLaw

/-! # Reduction to reordering the original complete stored controls -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder
open GSWSampling Prediction Interaction Extrapolate GSWStoredSecurityView
  Direct.Complement Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

section Finite
variable {q n : ℕ} [NeZero q] (χ : ProbComp (ZMod q)) (g : GSWGadget.Parameters q)
  (p : ℕ) (D : Observer g n p)

def mixed : Observer g n p :=
  letI := Internal.Shuffle.permSampler n
  Color.mix fun π : Equiv.Perm (Fin n) ↦ fun X ↦ D (permute g p π X)

noncomputable def difference :=
  score (real g n p χ) D - score (real g n p χ) (mixed g p D)

theorem comparison :
    |(score (real g n p χ) D - score (zero g n p χ) D) - difference χ g p D| ≤
      discrepancy χ g p D := by
  let _ := Internal.Shuffle.permSampler n
  rw [difference,sub_sub_sub_cancel_left,zero_score,mixed,Square.mix_score]
  simp_rw [real_score,score,probOutput_congr rfl (law χ g p _ D _)]
  rw [Finset.expect_comm]
  rw [← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans (Finset.expect_le_expect fun s _ ↦ ?_)
  change |(𝔼 π : Equiv.Perm (Fin n), score (Twin.fixed χ (errorCount g n p) s)
      (mark g p D (s ∘ π))) - score (Twin.fixed χ (errorCount g n p) s) (liftObserver g n p D)| ≤ _
  rw [← Finset.expect_const (Finset.univ_nonempty (α := Equiv.Perm (Fin n)))
    (score (Twin.fixed χ (errorCount g n p) s) (liftObserver g n p D)),← Finset.expect_sub_distrib]
  exact Finset.abs_expect_le _ _

end Finite

variable (D : ∀ k, ViewObserver k)

def trial (k : ℕ) := tester (native k) (publicSamples k) (D k)

noncomputable def cost (k : ℕ) :=
  LearningWithErrors.realAdvantage (binary (dimension k) (Security.count k + Security.count k) (narrow k))
    (NoiseFlooding.reduction (fresh k) (trial D k))

noncomputable def gap (k : ℕ) :=
  difference (fresh k) (native k) (publicSamples k) (D k)

theorem decay (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal
      (discrepancy (fresh k) (native k) (publicSamples k) (D k))) := by
  have ht : negligible (fun k ↦ ENNReal.ofReal (overhead (Security.count k + Security.count k) k)) := by
    simpa only [Polynomial.eval_add, rowPolynomial_eval] using
      overhead_negligible (rowPolynomial + rowPolynomial)
  have hw : negligible (fun k ↦ ENNReal.ofReal (LearningWithErrors.realAdvantage
      (binary (dimension k) (Security.count k + Security.count k) (fresh k)) (trial D k))) := by
    refine negligible_of_le ?_ (negligible_ofReal_add hc ht)
    intro k
    apply ENNReal.ofReal_le_ofReal
    refine (zero_narrow (dimension k) (narrow k) (wideRadius k) (retries k)
      (narrow_support_bound k) (trial D k)).trans (add_le_add le_rfl ?_)
    unfold overhead Reduction.loss
    gcongr
    exact Nat.le_add_right _ _
  refine SearchFiber.decay_of_square _ (fun _ ↦ Finset.expect_nonneg fun _ _ ↦
    Finset.expect_nonneg fun _ _ ↦ abs_nonneg _) ?_
  refine negligible_of_le ?_ (negligible_polynomial_mul hw (16 * (Flip.Original.size+1)))
  intro k
  rw [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat,
    Flip.Original.size_eq, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    Nat.cast_mul 16, Nat.cast_ofNat, Nat.cast_add (dimension k), Nat.cast_one]
  exact ENNReal.ofReal_le_ofReal (bound (fresh k) (native k) (publicSamples k) (D k))

theorem circular_iff_reorder
    (hc : negligible (fun k ↦ ENNReal.ofReal (cost D k))) :
    negligible (fun k ↦ ENNReal.ofReal (advantage (native k) (dimension k)
      (publicSamples k) (fresh k) (D k))) ↔
    negligible (fun k ↦ ENNReal.ofReal |gap D k|) := by
  let x := fun k ↦ score (real (native k) (dimension k) (publicSamples k) (fresh k)) (D k) -
    score (zero (native k) (dimension k) (publicSamples k) (fresh k)) (D k)
  change negligible (fun k ↦ ENNReal.ofReal |x k|) ↔ _
  apply Internal.Shuffle.transfer
  refine negligible_of_le ?_ (decay D hc)
  intro k
  exact ENNReal.ofReal_le_ofReal
    (comparison (fresh k) (native k) (publicSamples k) (D k))

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct.Reorder
