import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleDegree

/-! # A common random guess on an additional set of coordinates -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  Tangent Tangent.Clique

variable {q n d : ℕ} [NeZero q] (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "K" => liftObserver g n p D

def anchor (W S T : Groups n) (s : Bits n) :=
  Color.mix fun y : Bits n ↦ control g p D S T (replace W s y)

noncomputable def changeAt (W S T : Groups n) :=
  𝔼 s, (score (Twin.fixed χ M s) (anchor g p D W S T s) - score (Twin.fixed χ M s) K)

theorem empty (S T : Groups n) :
    changeAt g p χ D ∅ S T = gap g p χ D S T := by
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  have he (y : Bits n) : replace ∅ s y = s := by funext i; simp [replace]
  rw [anchor, Direct.Square.mix_score]
  simp only [he, Finset.expect_const Finset.univ_nonempty]

def padded (W S T : Groups n) : Prefix.Test q d M :=
  if hs : d ≤ W.card then Prefix.padWith (layout hs) (anchor g p D W S T)
  else base h g p D

theorem padded_eq (W S T : Groups n) (hs : d ≤ W.card) :
    let L := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    delta L U (padded h g p D W S T) - delta L U (base h g p D) = changeAt g p χ D W S T := by
  have hr := Prefix.realWith (layout hs) χ (anchor g p D W S T) (by
    intro x y
    unfold anchor
    simp_rw [independent hs x y])
  have hb := Prefix.real_law h χ (fun _ ↦ K) (fun _ _ ↦ rfl)
  have hu : evalDist (LearningWithErrors.randomExperiment (binary d M χ)
      (Prefix.padWith (layout hs) (anchor g p D W S T))) =
      evalDist (LearningWithErrors.randomExperiment (binary d M χ) (base h g p D)) := by
    rw [base, Prefix.uniformWith, Prefix.uniform_law]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    unfold anchor Color.mix
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bits n) (by simp)]
    refine evalDist_bind_congr' _ fun _ ↦ ?_
    unfold control Color.mix
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ (Bits n × Bits n)) (by simp)]
    exact evalDist_bind_congr' _ fun _ ↦ uniform_law _ _ _ _ _
  have he (T : Bits n → Raw → ProbComp Bool) :
      evalDist (Pair.instanceDraw n M χ >>= fun x ↦ T x.1 x.2) =
        evalDist (do
          let s ← $ᵗ Bits n
          Twin.fixed χ M s >>= T s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  dsimp only
  rw [padded, dite_eq_left hs, changeAt]
  unfold LearningWithErrors.realExperiment at hr hb
  unfold LearningWithErrors.randomExperiment at hu
  unfold delta score
  rw [probOutput_congr rfl hu, sub_sub_sub_cancel_right, base,
    probOutput_congr rfl (hr.trans (he _)), probOutput_congr rfl (hb.trans (he (fun _ ↦ K))),
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Shared
