import FormalProof4FHE.LWE.GSWOneCircularMaskTransportRectangleParity

/-! # A shared guess resampled conditionally on pair parities -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate
  Tangent Tangent.Clique

variable {q n d l : ℕ} [NeZero q] (e : Fin l ⊕ Fin l ≃ Fin n) (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "K" => liftObserver g n p D

def anchor (W : Groups l) (S T : Groups n) (s : Bits n) :=
  Color.mix fun y : Bits l ↦ control g p D S T (refresh e W s y)

noncomputable def changeAt (W : Groups l) (S T : Groups n) :=
  𝔼 s, (score (Twin.fixed χ M s) (anchor e g p D W S T s) - score (Twin.fixed χ M s) K)

theorem empty (S T : Groups n) :
    changeAt e g p χ D ∅ S T = gap g p χ D S T := by
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  rw [anchor, Direct.Square.mix_score]
  simp only [unchanged, Finset.expect_const Finset.univ_nonempty]

def padded (W : Groups l) (S T : Groups n) : Prefix.Test q d M :=
  if hs : d ≤ W.card then Prefix.padWith (layout hs) (extend e (anchor e g p D W S T))
  else base h g p D

theorem padded_eq (W : Groups l) (S T : Groups n) (hs : d ≤ W.card) :
    let L := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    delta L U (padded e h g p D W S T) - delta L U (base h g p D) = changeAt e g p χ D W S T := by
  have hr := Prefix.realWith (layout hs) χ (extend e (anchor e g p D W S T)) (by
    intro x y
    funext X
    unfold extend anchor
    simp_rw [refreshed, independent hs x y])
  have hr := hr.trans (real e χ _)
  have hb := Prefix.real_law h χ (fun _ ↦ K) (fun _ _ ↦ rfl)
  have hu : evalDist (LearningWithErrors.randomExperiment (binary d M χ)
      (Prefix.padWith (layout hs) (extend e (anchor e g p D W S T)))) =
      evalDist (LearningWithErrors.randomExperiment (binary d M χ) (base h g p D)) := by
    rw [base, Prefix.uniformWith, Prefix.uniform_law]
    rw [SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bits (n-d)) (by simp)]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bits (l-d)) (by simp)]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    rw [uniform]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bits l) (by simp)]
    refine evalDist_bind_congr' _ fun _ ↦ ?_
    unfold anchor Color.mix
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bits l) (by simp)]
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

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Transport.Rectangle.Grid.Paired
