import FormalProof4FHE.LWE.GSWOneCircularStoredParityWorstPaddingCutOuterSigned

/-! # Ordinary binary LWE tolerates omission of logarithmically many coordinates -/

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

theorem crop_advantage (f : SubBatch → Bool) :
    LearningWithErrors.realAdvantage (binary d m χ) (fun x ↦ pure (f x)) =
      (2:ℝ)^(n-d) * LearningWithErrors.realAdvantage (binary n m χ)
        (fun x ↦ pure ((f ∘ cropBatch e) x)) := by
  rw [Dimension.same e χ,advantage_eq_boolDistAdvantage,advantage_eq_boolDistAdvantage]
  let R := LearningWithErrors.distr (binary d m χ)
  let U := LearningWithErrors.uniformDistr (binary d m χ)
  let F := Dimension.test e (f ∘ cropBatch e)
  let g := fun x ↦ (pure (f x) : ProbComp Bool)
  change |cropProb R g - cropProb U g| = (2:ℝ)^(n-d) * |cropProb R F - cropProb U F|
  have ht : cropProb R F - cropProb U F =
      (cropProb R g - cropProb U g)/(2:ℝ)^(n-d) := crop_signed e χ f
  rw [ht,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^(n-d))]
  field_simp

open Correction.Affine.Rigidity.Public.Rows.Projection.Lift.Full.Leakage.Slice.Cycle (scaled)

theorem drop_coordinates {r : ℕ → ℕ} (hr : ∀ i, r i ≤ dimension i)
    (P : Polynomial ℕ) (hp : ∀ᶠ i in atTop, 2^(dimension i - r i) ≤ P.eval i)
    (hl : Hard dimension) : Hard r := by
  intro J f hf
  let F := fun i ↦ f i ∘ cropBatch (Prefix.splitAt (hr i))
  have hg (i) : Builds (inputs dimension i) {F i} (J.eval i) :=
    crop_gates (Prefix.splitAt (hr i)) (hf i)
  refine negligible_of_eventuallyLE ?_ (scaled P (hl J F hg))
  filter_upwards [hp] with i hi'
  apply ENNReal.ofReal_le_ofReal
  have he : cost r i (f i) = (2:ℝ)^(dimension i - r i) * cost dimension i (F i) :=
    crop_advantage (Prefix.splitAt (hr i)) (narrow i) (f i)
  rw [he]
  apply mul_le_mul_of_nonneg_right (by exact_mod_cast hi')
  unfold cost
  rw [advantage_eq_boolDistAdvantage]
  exact abs_nonneg _

end FormalProof4FHE.LWE.GSWOneCircular.StoredParity.Circuit.Correction.Worst.Padding
