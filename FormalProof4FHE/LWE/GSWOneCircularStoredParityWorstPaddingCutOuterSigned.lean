import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterCrop

/-! # Only the all-zero omitted secret contributes to the projected advantage -/

open OracleComp Matrix Filter
open scoped FormalProof4FHE ENNReal BigOperators Classical
namespace FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
open GSWSelfKey GSWSampling Prediction Restriction Extrapolate
open Tangent.Clique.Direct.Reorder.Block.Fixed.Circuit
open Tangent.Clique.Direct.MaskCell.Block (Dimension.same Dimension.test)
open Security RecursiveQuadraticParameters GSWQuadraticPreimageParameters

variable {q n d m w : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (χ : ProbComp (ZMod q))
local notation "BigBatch" => BatchTranscript (ZMod q) n m
local notation "SubBatch" => BatchTranscript (ZMod q) d m

theorem crop_ignore (K : SubBatch → ProbComp Bool)
    (hk : ∀ X, evalDist (K X) = evalDist (K (X.1,0))) :
    evalDist (LearningWithErrors.realExperiment (binary d m χ) K) =
      evalDist (LearningWithErrors.randomExperiment (binary d m χ) K) := by
  let G := fun X : SubBatch ↦ K (X.1,0)
  have he (P : ProbComp SubBatch) : evalDist (P >>= K) = evalDist (P >>= G) :=
    evalDist_bind_congr' _ hk
  unfold LearningWithErrors.realExperiment LearningWithErrors.randomExperiment
  rw [he,he (LearningWithErrors.uniformDistr _)]
  simp only [LearningWithErrors.distr,LearningWithErrors.uniformDistr,binary,
    embeddedBatchProblem,bind_assoc,G]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  have hc {α : Type} (P : ProbComp α) (T : ProbComp Bool) :
      evalDist (P >>= fun _ ↦ T) = evalDist T :=
    SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _
  change evalDist (($ᵗ Bits d) >>= fun _ ↦ ProbComp.sampleIID m χ >>= fun _ ↦ K (A,0)) =
    evalDist (($ᵗ (Fin m → ZMod q)) >>= fun _ ↦ K (A,0))
  rw [hc,hc,hc]

noncomputable def cropProb {α : Type} (P : ProbComp α) (K : α → ProbComp Bool) :=
  (Pr[= true | P >>= K]).toReal

theorem crop_average (P : ProbComp SubBatch) (f : SubBatch → Bool) :
    cropProb P (Dimension.test e (f ∘ cropBatch e)) =
      𝔼 t, cropProb P (cropRead (n := n) f t) := by
  unfold cropProb
  rw [show Dimension.test e (f ∘ cropBatch e) = _ from funext (crop_test e f)]
  rw [probOutput_bind_bind_swap,BlockBinary.probOutput_bind_uniform_fintype_toReal,
    Fintype.expect_eq_sum_div_card]

theorem crop_signed (f : SubBatch → Bool) :
    let R := LearningWithErrors.distr (binary d m χ)
    let U := LearningWithErrors.uniformDistr (binary d m χ)
    let F := Dimension.test e (f ∘ cropBatch e)
    let g := fun x ↦ (pure (f x) : ProbComp Bool)
    cropProb R F - cropProb U F =
      (cropProb R g - cropProb U g) / (2:ℝ)^(n-d) := by
  intro R U F g
  unfold F
  rw [crop_average,crop_average,← Finset.expect_sub_distrib,Fintype.expect_eq_sum_div_card]
  rw [Finset.sum_eq_single (fun _ ↦ false)]
  · have he (P : ProbComp SubBatch) :
        cropProb P (cropRead (n := n) f (fun _ ↦ false)) = cropProb P g := by
      unfold cropProb
      rw [probOutput_congr rfl (evalDist_bind_congr' P (crop_zero (n := n) f))]
    rw [he,he]
    simp [Bits]
  · intro t _ ht
    have he := crop_ignore χ _ (crop_hide (n := n) f t ht)
    exact sub_eq_zero.mpr (congrArg ENNReal.toReal (probOutput_congr rfl he))
  simp

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
