import FormalProof4FHE.LWE.GSWOneCircularCorner

/-! # A binary LWE test for independent signed perturbations on the original layout -/

open Matrix OracleComp
open scoped FormalProof4FHE
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open GSWSelfKey GSWSampling Restriction Orbit

variable {q d n l : ℕ} [NeZero q] (T : Table q d)
  (e : Fin d ⊕ Fin l ≃ Fin n) (g : GSWGadget.Parameters q) (p : ℕ)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) d (errorCount g n p)

def simulate (X : Raw) : ProbComp Bool := do
  let w ← $ᵗ Tape d
  reduce e g p D (X.1 + offset T e g p w, X.2 + spread e g p (base T w))

def perturbed : ProbComp Bool := do
  let s ← $ᵗ (Fin d → Bool)
  let w ← $ᵗ Tape d
  let A ← $ᵗ Masks q d M
  let f ← ProbComp.sampleIID M χ
  reduce e g p D (A, vecMul (binaryEmbed s) A + internal e g p s +
    spread e g p (deviation T s w) + f)

/-- For fixed masks, error tape and both secret blocks, only the pivots change. -/
theorem coupling (hg : 0 < g.levels) (s : Fin d → Bool) (w : Tape d)
    (A : Masks q d M) (f : Fin M → ZMod q) (b : Fin l → Bool) (B : Masks q l M) :
    let y := vecMul (binaryEmbed s) A + internal e g p s
    let X := extend e g p b B (A, y + f)
    let z := deviation T s w
    extend e g p b B (A, y + spread e g p z + f) =
      complete e g p hg X (extract e g p hg X.2 + z) := by
  dsimp only
  rw [translation]
  apply Prod.ext
  · exact (add_zero _).symm
  · simp only [extend, Prod.snd_add]
    abel

theorem real_law (h : Valid T) :
    evalDist (LearningWithErrors.realExperiment (binary d M χ) (simulate T e g p D)) =
      evalDist (perturbed T e g p χ D) := by
  simp only [LearningWithErrors.realExperiment, LearningWithErrors.distr, binary,
    embeddedBatchProblem, bind_assoc, pure_bind, perturbed, simulate]
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [rotate]
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross (shuffle s) (shuffle s).bijective]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let E := Equiv.addRight (offset T e g p w)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  refine evalDist_bind_congr' _ fun f ↦ ?_
  simp only [E, Equiv.coe_addRight, vecMul_add, ← translated T e g p h s w]
  congr 2
  abel

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary d M χ) (simulate T e g p D)) =
      evalDist (ideal g n p >>= D) := by
  rw [← uniform e g p χ D]
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary d M χ) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  unfold simulate
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Tape d) (by simp)]
  refine evalDist_bind_congr' _ fun w ↦ ?_
  let E := Equiv.addRight ((offset T e g p w, spread e g p (base T w)) : Raw)
  exact evalDist_bind_bijective_uniform_cross E E.bijective (reduce e g p D)

noncomputable def gap :=
  (real g n p χ >>= D).boolDistAdvantage (perturbed T e g p χ D)

theorem comparison (h : Valid T) :
    |advantage g n p χ D - gap T e g p χ D| ≤
      LearningWithErrors.realAdvantage (binary d M χ) (simulate T e g p D) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  rw [advantage_eq_boolDistAdvantage, ← zero_advantage]
  unfold gap advantage ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (real_law T e g p χ D h),
    probOutput_congr rfl (uniform_law T e g p χ D)]
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  rw [abs_sub_comm (Pr[= true | zero g n p χ >>= D]).toReal]
  exact abs_sub_le _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.Corner
