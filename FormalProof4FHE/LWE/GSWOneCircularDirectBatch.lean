import FormalProof4FHE.LWE.GSWOneCircularDirectPolar

/-! # A common binary LWE challenge for both branches -/

open OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct
open Recycle Restriction GSWSelfKey GSWSampling Prediction Interaction Extrapolate

variable {q n d : ℕ} [NeZero q] (h : d ≤ n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "K" => liftObserver g n p D

def control (S : Groups n) (s : Bits n) :=
  Color.mix fun y : Bits n ↦ translate g p D (replace S s y)

def single (S : Groups n) : Prefix.Test q d M :=
  if hs : d ≤ S.card then Prefix.padWith (layout hs) (control g p D S)
  else base h g p D

theorem conditional (S : Groups n) (s : Bits n) :
    score (Twin.fixed χ M s) (control g p D S s) - score (Twin.fixed χ M s) K =
      𝔼 T : Groups n, (score (Twin.fixed χ M s) (observe g p D s (S ∩ T)) -
        score (Twin.fixed χ M s) K) := by
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  congr 1
  have he : score (Twin.fixed χ M s) (control g p D S s) =
      𝔼 y, score (Twin.fixed χ M s) (translate g p D (replace S s y)) := by
    unfold score control Color.mix
    rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
      Fintype.expect_eq_sum_div_card]
  rw [he]
  symm
  refine Fintype.expect_equiv (guessAt s) _ _ fun T ↦ ?_
  rw [Grid.selected]
  exact congrArg ENNReal.toReal (probOutput_congr rfl (real_law g p χ D s (S ∩ T))).symm

theorem single_eq (S : Groups n) (hs : d ≤ S.card) :
    let L := LearningWithErrors.distr (binary d M χ)
    let U := LearningWithErrors.uniformDistr (binary d M χ)
    delta L U (single h g p D S) - delta L U (base h g p D) = Grid.thin (curve g p χ D) S := by
  have hr := Prefix.realWith (layout hs) χ (control g p D S) (by
    intro x y
    unfold control
    simp_rw [independent hs x y])
  have hb := Prefix.real_law h χ (fun _ ↦ K) (fun _ _ ↦ rfl)
  have hu : evalDist (LearningWithErrors.randomExperiment (binary d M χ)
      (Prefix.padWith (layout hs) (control g p D S))) =
      evalDist (LearningWithErrors.randomExperiment (binary d M χ) (base h g p D)) := by
    rw [base, Prefix.uniformWith, Prefix.uniform_law]
    refine evalDist_bind_congr' _ fun b ↦ ?_
    unfold control Color.mix
    rw [evalDist_bind_bind_swap]
    conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
      ($ᵗ Bits n) (by simp)]
    exact evalDist_bind_congr' _ fun _ ↦ uniform_law _ _ _ _
  have he (T : Bits n → Raw → ProbComp Bool) :
      evalDist (Pair.instanceDraw n M χ >>= fun x ↦ T x.1 x.2) =
        evalDist (do
          let s ← $ᵗ Bits n
          Twin.fixed χ M s >>= T s) := by
    simp only [Pair.instanceDraw, Twin.fixed, bind_assoc, pure_bind]
  dsimp only
  rw [Grid.thin, single, dite_eq_left hs]
  unfold curve
  rw [Finset.expect_comm]
  simp_rw [← conditional]
  unfold LearningWithErrors.realExperiment at hr hb
  unfold LearningWithErrors.randomExperiment at hu
  unfold delta score
  rw [probOutput_congr rfl hu, sub_sub_sub_cancel_right, base,
    probOutput_congr rfl (hr.trans (he _)), probOutput_congr rfl (hb.trans (he (fun _ ↦ K))),
    BlockBinary.probOutput_bind_uniform_fintype_toReal,
    BlockBinary.probOutput_bind_uniform_fintype_toReal, Finset.expect_sub_distrib,
    Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]

end FormalProof4FHE.LWE.GSWOneCircular.Tangent.Clique.Direct
