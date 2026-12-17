import FormalProof4FHE.LWE.GSWOneCircularPrediction

/-! # Predicting a bit from a stored view with its control withheld -/

open OracleComp Matrix
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Prediction
open GSWSampling GSWStoredSecurityView GSWSelfKey

variable {q n : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)

local notation "M" => errorCount g n p
local notation "Batch" => BatchTranscript (ZMod q) n M

def stamp (r : Bits n) : Batch :=
  (maskShift (jointLayout g n p) (jointMessages g r),
    bodyShift (jointLayout g n p) (jointMessages g r))

def view (x : Bits n × Batch) (r : Bits n) := storeTranscript g (x.2 + stamp g p r)

def observer (X : Batch) : ProbComp Bool := do
  let r ← $ᵗ Bits n
  D (storeTranscript g (X + stamp g p r))

def sequence (j : ℕ) := stage (Pair.instanceDraw n M χ) Prod.fst (view g p) D j

theorem initial :
    evalDist (sequence g p χ D 0) = evalDist (real g n p χ >>= D) := by
  refine Eq.trans ?_ (SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (real_normalized g n p χ) D).symm
  have hz (s r : Bits n) : mix 0 s r = s := by funext i; simp [mix]
  simp only [sequence, stage, Pair.instanceDraw, fixedRealView,
    GSWBinaryRandomization.realView, bind_assoc, pure_bind, hz]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  let E := Equiv.addRight (maskShift (jointLayout g n p) (jointMessages g s))
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  rw [SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp)]
  change evalDist (D (storeTranscript g (freshTranscript (jointLayout g n p)
    (binaryEmbed s) (jointMessages g s) A f))) = _
  rw [freshTranscript_eq_normalized, normalizedTranscript, jointPhase_eq_signal]
  rfl

theorem final_law :
    evalDist (sequence g p χ D n) =
      evalDist (LearningWithErrors.realExperiment (binary n M χ) (observer g p D)) := by
  have hn (s r : Bits n) : mix n s r = r := by funext i; simp [mix, i.isLt]
  simp only [sequence, stage, Pair.instanceDraw, LearningWithErrors.realExperiment,
    LearningWithErrors.distr, binary, embeddedBatchProblem, bind_assoc, pure_bind, hn]
  exact evalDist_bind_bind_swap _ _ _

theorem independent_uniform :
    evalDist (LearningWithErrors.randomExperiment (binary n M χ) (observer g p D)) =
      evalDist (ideal g n p >>= D) := by
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary n M χ) = ($ᵗ Batch) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  simp only [observer, ideal, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits n) (by simp)]
  refine evalDist_bind_congr' _ fun r ↦ ?_
  let E := Equiv.addRight (stamp g p r)
  exact evalDist_bind_bijective_uniform_cross E E.bijective (liftObserver g n p D)

def withheld (i : Fin n) :=
  source (Pair.instanceDraw n M χ) Prod.fst (view g p) i

noncomputable def totalBias := ∑ i : Fin n,
  ((Pr[= true | BinaryGuessCheck.game (withheld g p χ i) true (check D)]).toReal - 1/2)

theorem total_eq :
    totalBias g p χ D = (Pr[= true | real g n p χ >>= D]).toReal -
      (Pr[= true | LearningWithErrors.realExperiment (binary n M χ) (observer g p D)]).toReal := by
  rw [← probOutput_congr rfl (initial g p χ D), ← probOutput_congr rfl (final_law g p χ D)]
  exact sum_bias (Pair.instanceDraw n M χ) Prod.fst (view g p) D

theorem circular_le_bias :
    advantage g n p χ D ≤ |totalBias g p χ D| +
      LearningWithErrors.realAdvantage (binary n M χ) (observer g p D) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  refine (advantage_le g n p χ D).trans (add_le_add ?_ le_rfl)
  rw [total_eq, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (independent_uniform g p χ D)]
  exact abs_sub_le _ _ _

theorem bias_le_circular :
    |totalBias g p χ D| ≤ advantage g n p χ D +
      (LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) +
      LearningWithErrors.realAdvantage (binary n M χ) (observer g p D)) := by
  rw [total_eq, ← zero_advantage, advantage_eq_boolDistAdvantage]
  unfold advantage ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (independent_uniform g p χ D)]
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  rw [abs_sub_comm (Pr[= true | LearningWithErrors.realExperiment _ _]).toReal]
  exact abs_sub_le _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.Prediction
