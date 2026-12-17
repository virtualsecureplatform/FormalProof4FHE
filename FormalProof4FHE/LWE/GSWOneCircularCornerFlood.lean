import FormalProof4FHE.LWE.GSWOneCircularCornerComplete

/-! # Paying the statistical distance outside the independent-set multiplier -/

open Matrix OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSampling GSWStoredSecurityView Restriction

variable {q d n l : ℕ} [NeZero q] (I : List (Triangle.Index d))
  (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ η : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p

theorem real_distance :
    (real g n p χ >>= D).boolDistAdvantage (real g n p η >>= D) ≤
      (M : ℝ) * tvDist χ η := by
  refine (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le D _ _).trans ?_)
  unfold tvDist
  rw [real_normalized, real_normalized]
  apply tvDist_bind_left_le_const'
  intro s
  refine (tvDist_bind_right_le _ _ _).trans ?_
  unfold fixedRealView GSWBinaryRandomization.realView
  apply tvDist_bind_left_le_const'
  intro A
  refine (tvDist_bind_right_le _ _ _).trans ?_
  simpa [ProbComp.sampleIID] using
    (FiniteProduct.tvDist_fin_mOfFn_le_sum M (fun _ ↦ χ) (fun _ ↦ η))

theorem exact_flood (r m : ℕ) (K : BatchTranscript (ZMod q) r m → ProbComp Bool) :
    LearningWithErrors.realAdvantage (binary r m (NoiseFlooding.convolution χ η)) K =
      LearningWithErrors.realAdvantage (binary r m χ) (NoiseFlooding.reduction η K) := by
  have he (ξ : ProbComp (ZMod q)) (A : BatchTranscript (ZMod q) r m → ProbComp Bool) :
      LearningWithErrors.realAdvantage (binary r m ξ) A =
      LearningWithErrors.realAdvantage
        (batchProblem r m (GSWSelfKey.binaryEmbed <$> ($ᵗ (Fin r → Bool))) ξ) A := by
    rw [advantage_eq_boolDistAdvantage, advantage_eq_boolDistAdvantage]
    simp [LearningWithErrors.realExperiment, LearningWithErrors.randomExperiment,
      LearningWithErrors.distr, LearningWithErrors.uniformDistr, batchProblem, binary,
      embeddedBatchProblem, monad_norm]
  rw [he, he]
  exact NoiseFlooding.advantage_convolution_eq _ _ _ _ _ (by simp) _

theorem narrow_bound (hall : ∀ u, u ∈ I) :
    advantage g n p η D ≤
      (M : ℝ) * tvDist η (NoiseFlooding.convolution χ η) +
      Real.sqrt (4 * 2^d * LearningWithErrors.realAdvantage
        (binary d (M+M) χ) (NoiseFlooding.reduction η (graphTest I e g p D)) / ((d:ℝ)+1)) +
      LearningWithErrors.realAdvantage (binary n M η) (liftObserver g n p D) := by
  refine (advantage_le g n p η D).trans (add_le_add ?_ le_rfl)
  let ξ := NoiseFlooding.convolution χ η
  have he := complete_bound I e g p ξ D hall
  unfold ξ at he
  rw [exact_flood] at he
  have h := Real.le_sqrt_of_sq_le ((le_div_iff₀ (by positivity : 0 < (d:ℝ)+1)).mpr
    ((mul_comm _ _).le.trans he))
  refine le_trans ?_ (add_le_add (real_distance g p η ξ D) h)
  exact abs_sub_le _ _ _

theorem interval_bound (hall : ∀ u, u ∈ I) (R rounds B : ℕ)
    (hχ : ∀ x ∈ support χ, (LatticeCrypto.centeredRepr x).natAbs ≤ B) :
    let wide := UniformInterval.sample q R rounds
    advantage g n p wide D ≤
      Reduction.loss M R rounds B +
      Real.sqrt (4 * 2^d * LearningWithErrors.realAdvantage
        (binary d (M+M) χ) (NoiseFlooding.reduction wide (graphTest I e g p D)) / ((d:ℝ)+1)) +
      (LearningWithErrors.realAdvantage (binary n M χ)
        (NoiseFlooding.reduction wide (liftObserver g n p D)) + Reduction.loss M R rounds B) := by
  intro wide
  refine (narrow_bound I e g p χ wide D hall).trans
    (add_le_add (add_le_add ?_ le_rfl) (zero_narrow n χ R rounds hχ _))
  rw [tvDist_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg M)
  have ht : tvDist (NoiseFlooding.convolution χ wide) (χ >>= fun _ ↦ wide) ≤
      (B : ℝ) / (2 * R + 1) + 2 * (1 / 2 : ℝ) ^ rounds := by
    apply tvDist_bind_left_le_const
    intro x hx
    have hx' := hχ x hx
    have hi := UniformInterval.sample_shift_le_centered q R rounds x
    simp only [FiniteProduct.addShiftDistance, map_eq_bind_pure_comp, Function.comp_def] at hi
    refine hi.trans ?_
    gcongr
  have hc := SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero χ (by simp) wide
  unfold tvDist at ht ⊢
  rw [hc] at ht
  exact ht

end FormalProof4FHE.LWE.GSWOneCircular.Corner
