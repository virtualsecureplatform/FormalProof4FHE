import FormalProof4FHE.LWE.GSWOneCircularCornerTest

/-! # Exact cost of restoring any specified list in the fresh GSW game -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators
namespace FormalProof4FHE.LWE.GSWOneCircular.Corner
open Orbit Extrapolate GSWSelfKey GSWSampling Restriction

variable {q d n l : ℕ} [NeZero q] (e : Fin d ⊕ Fin l ≃ Fin n)
  (g : GSWGadget.Parameters q) (p : ℕ) (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p

noncomputable def response (z : Pivots q d) :=
  (Pr[= true | game e g p χ D (fun s ↦ internal e g p s +
    spread e g p (fun i ↦ sign (input s i) * z i))]).toReal - score (ideal g n p) D

theorem avg_eq (T : Table q d) :
    avg (response e g p χ D) T =
      (Pr[= true | perturbed T e g p χ D]).toReal - score (ideal g n p) D := by
  unfold avg response
  rw [Finset.expect_sub_distrib, Finset.expect_const Finset.univ_nonempty]
  unfold perturbed
  rw [probOutput_bind_bind_swap, BlockBinary.probOutput_bind_uniform_fintype_toReal,
    ← Fintype.expect_eq_sum_div_card]
  simp only [game, base, add_assoc]
  rfl

theorem simulation_delta (T : Table q d) (h : Valid T) :
    delta (LearningWithErrors.distr (binary d M χ))
      (LearningWithErrors.uniformDistr (binary d M χ)) (simulate T e g p D) =
      avg (response e g p χ D) T := by
  have hr := real_law T e g p χ D h
  have hu := uniform_law T e g p χ D
  unfold LearningWithErrors.realExperiment at hr
  unfold LearningWithErrors.randomExperiment at hu
  rw [avg_eq]
  unfold delta score
  rw [probOutput_congr rfl hr, probOutput_congr rfl hu]

def keep (q : ℕ) (I : List (Triangle.Index d)) : Table q d :=
  fun i ↦ if i ∈ I then 0 else quarter q d i

omit [NeZero q] in
theorem ready_keep (I : List (Triangle.Index d)) : Ready I (keep q I) := by
  constructor
  · intro i hi; simp [keep, hi]; rfl
  · intro i hi; simp [keep, hi, quarter]

def restoreTest (I : List (Triangle.Index d)) :=
  compileRows (fun T ↦ simulate T e g p D) I (keep q I)

theorem exact_cost (I : List (Triangle.Index d)) (hn : I.Nodup) :
    (perturbed (keep q I) e g p χ D).boolDistAdvantage (ideal g n p >>= D) =
      2^I.length * LearningWithErrors.realAdvantage (binary d M χ) (restoreTest e g p D I) := by
  have he := compile_eq _ _ _ _ (simulation_delta e g p χ D) I hn _ (ready_keep I)
  rw [avg_eq] at he
  rw [advantage_eq_boolDistAdvantage, ← abs_of_nonneg (show (0:ℝ) ≤ 2^I.length by positivity),
    restoreTest]
  unfold ProbComp.boolDistAdvantage
  rw [← abs_mul]
  exact congrArg abs he.symm

theorem restore_bound (I : List (Triangle.Index d)) (hn : I.Nodup) :
    |advantage g n p χ D - gap (keep q I) e g p χ D| ≤
      2^I.length * LearningWithErrors.realAdvantage (binary d M χ) (restoreTest e g p D I) +
      LearningWithErrors.realAdvantage (binary n M χ) (liftObserver g n p D) := by
  rw [← exact_cost e g p χ D I hn, ← zero_advantage]
  unfold gap advantage ProbComp.boolDistAdvantage
  refine (abs_abs_sub_abs_le _ _).trans ?_
  rw [sub_sub_sub_cancel_left]
  rw [abs_sub_comm (Pr[= true | zero g n p χ >>= D]).toReal]
  exact abs_sub_le _ _ _

theorem full_cost (I : List (Triangle.Index d)) (hn : I.Nodup) (hall : ∀ i, i ∈ I) :
    (real g n p χ >>= D).boolDistAdvantage (ideal g n p >>= D) =
      2^I.length * LearningWithErrors.realAdvantage (binary d M χ) (restoreTest e g p D I) := by
  have hz : keep q I = 0 := by funext i; simp [keep, hall]
  have he := compile_eq _ _ _ _ (simulation_delta e g p χ D) I hn _ (ready_keep I)
  conv_rhs at he => rw [hz]
  have hs (s : Fin d → Bool) (w : Tape d) :
      (fun i ↦ sign (input s i) * base (0 : Table q d) w i) = (0 : Pivots q d) := by
    funext i; simp [base]
  simp only [avg, response, hs, spread_zero, add_zero, Finset.expect_const Finset.univ_nonempty,
    probOutput_congr rfl (full e g p χ D)] at he
  rw [advantage_eq_boolDistAdvantage, ← abs_of_nonneg (show (0:ℝ) ≤ 2^I.length by positivity),
    restoreTest]
  unfold ProbComp.boolDistAdvantage
  rw [← abs_mul]
  exact congrArg abs he.symm

end FormalProof4FHE.LWE.GSWOneCircular.Corner
