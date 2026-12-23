import FormalProof4FHE.LWE.GSWOneCircularMaskCutoffFamily

/-! # Simulating the exterior products in the original n-bit mask coordinates -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block
open Restriction Prediction GSWSelfKey GSWSampling Tangent.Clique Extrapolate

variable {q d n : ℕ} [NeZero q] (e : Fin d ⊕ Fin (n-d) ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "Raw" => BatchTranscript (ZMod q) n M
local notation "S" => LearningWithErrors.distr (binary d M χ)
local notation "U" => LearningWithErrors.uniformDistr (binary d M χ)
local notation "Z" => (fun s : Bits n ↦ Direct.signal g p s ∅)

def inside (s : Bits n) := internal e g p (((join e Bool).symm s).1)

def exterior (s : Bits n) := Direct.signal g p s ∅ - inside e g p s

theorem inside_zero : inside e g p (fun _ ↦ false) = 0 := by
  have hz : (Restriction.hidden (q := q) e (fun _ ↦ false)) = 0 := by
    funext i
    obtain ⟨v,rfl⟩ := e.surjective i
    cases v <;> simp [Restriction.hidden, join, binaryEmbed]
  change Layout.cross g n p (Restriction.hidden e (fun _ ↦ false)) = 0
  rw [hz]
  funext j
  unfold Layout.cross
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) j <;> simp <;> rfl

theorem exterior_law :
    evalDist (S >>= reduce e g p D) = evalDist (do
      let s ← $ᵗ Bits n
      let A ← $ᵗ Mat
      let f ← ProbComp.sampleIID M χ
      liftObserver g n p D (A, vecMul (binaryEmbed s) A + exterior e g p s + f)) := by
  refine (erased e g p χ D).symm.trans ?_
  simp only [game, reduce]
  conv_rhs => rw [← split_draw (join e Bool)]
  refine evalDist_bind_congr' _ fun a ↦ ?_
  rw [rotate]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  let E := (masks (q := q) (m := M) e).trans (Equiv.subRight (shift e g p b))
  conv_rhs => rw [← split_draw E]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun B ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  let s := join e Bool (a,b)
  have he : Direct.signal g p s ∅ = vecMul (binaryEmbed s) (Layout.affine g n p) +
      Layout.cross g n p (binaryEmbed s) := by
    have h := Shear.quadratic g p s
    unfold Shear.missing at h
    exact (sub_eq_iff_eq_add'.mp h)
  rw [extend_eq, exterior, inside, Equiv.symm_apply_apply, he, internal, Pi.zero_apply, add_zero]
  rw [add_assoc _ (vecMul _ (Layout.affine _ _ _)), add_sub_assoc]
  rfl

def base := Prefix.padWith e (fun _ ↦ liftObserver g n p D)
def test := Extrapolate.signed 0 (reduce e g p D) (base e g p D)
noncomputable def gap := delta S U (test e g p D)

theorem base_real : evalDist (S >>= base e g p D) =
    evalDist (LearningWithErrors.distr (binary n M χ) >>= liftObserver g n p D) := by
  have h := Prefix.realWith e χ (fun _ ↦ liftObserver g n p D) (fun _ _ ↦ rfl)
  unfold LearningWithErrors.realExperiment at h
  refine h.trans ?_
  simp only [Pair.instanceDraw, LearningWithErrors.distr, binary, embeddedBatchProblem,
    bind_assoc, pure_bind]
  exact (evalDist_bind_bind_swap _ _ _).symm

theorem base_uniform : evalDist (U >>= base e g p D) = evalDist (ideal g n p >>= D) := by
  have h := Prefix.uniformWith e χ (fun _ ↦ liftObserver g n p D)
  unfold LearningWithErrors.randomExperiment at h
  refine h.trans ?_
  simp only [ideal, map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem gap_eq : 2 * gap e g p χ D =
    𝔼 A : Mat, offsetMean (exterior e g p) (smooth g p χ D A) A := by
  have hu : score U (reduce e g p D) = score U (base e g p D) := by
    unfold score
    exact congrArg ENNReal.toReal (probOutput_congr (rfl : true = true)
      ((Restriction.uniform e g p χ D).trans (base_uniform e g p χ D).symm))
  have hb : score S (base e g p D) =
      score (LearningWithErrors.distr (binary n M χ)) (liftObserver g n p D) :=
    congrArg ENNReal.toReal (probOutput_congr (rfl : true = true) (base_real e g p χ D))
  have hr : score S (reduce e g p D) =
      𝔼 A : Mat, 𝔼 s, smooth g p χ D A (vecMul (binaryEmbed s) A + exterior e g p s) := by
    rw [Finset.expect_comm]
    unfold score
    rw [probOutput_congr rfl (exterior_law e g p χ D),
      BlockBinary.probOutput_bind_uniform_fintype_toReal, ← Fintype.expect_eq_sum_div_card]
    refine Finset.expect_congr rfl fun s _ ↦ ?_
    rw [BlockBinary.probOutput_bind_uniform_fintype_toReal, Fintype.expect_eq_sum_div_card]
    rfl
  rw [gap, test, delta_signed, delta, delta, hu, hb, hr, Shear.score_zero]
  simp only [offsetMean, contrast, Finset.expect_sub_distrib]
  ring

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block
