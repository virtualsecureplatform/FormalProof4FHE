import FormalProof4FHE.LWE.GSWOneCircularPrefix

/-! # Discharging the suffix of the prediction hybrid with binary LWE -/

open OracleComp
open scoped FormalProof4FHE ENNReal

namespace FormalProof4FHE.LWE.GSWOneCircular.Prefix
open Prediction GSWSampling BinaryGuessCheck

variable {q d n m : ℕ} [NeZero q] (h : d ≤ n) (χ : ProbComp (ZMod q))

abbrev Test (q d m : ℕ) := BatchTranscript (ZMod q) d m → ProbComp Bool

def contrast (A B : Test q d m) : Test q d m := fun X ↦ signedChoice (A X) (B X)

theorem contrast_eq (A B : Test q d m) (U V : ProbComp Bool)
    (ha : evalDist (LearningWithErrors.realExperiment (binary d m χ) A) = evalDist U)
    (hb : evalDist (LearningWithErrors.realExperiment (binary d m χ) B) = evalDist V)
    (hu : evalDist (LearningWithErrors.randomExperiment (binary d m χ) A) =
      evalDist (LearningWithErrors.randomExperiment (binary d m χ) B)) :
    U.boolDistAdvantage V = 2 * LearningWithErrors.realAdvantage (binary d m χ) (contrast A B) := by
  rw [advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage LearningWithErrors.realExperiment
    LearningWithErrors.randomExperiment contrast
  unfold LearningWithErrors.realExperiment at ha hb
  unfold LearningWithErrors.randomExperiment at hu
  rw [probOutput_congr rfl (evalDist_bind_signedChoice _ A B),
    probOutput_congr rfl (evalDist_bind_signedChoice _ A B),
    probOutput_true_signedChoice, probOutput_true_signedChoice,
    probOutput_congr rfl ha, probOutput_congr rfl hb, probOutput_congr rfl hu]
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

variable (g : GSWGadget.Parameters q) (p : ℕ) (D : Observer g n p)
local notation "M" => errorCount g n p

def reduce := contrast (pad h (control g p D d)) (pad h (fun _ ↦ liftObserver g n p D))

theorem exact_suffix :
    (sequence g p χ D d).boolDistAdvantage (zero g n p χ >>= D) =
    2 * LearningWithErrors.realAdvantage (binary d M χ) (reduce h g p D) :=
  contrast_eq χ _ _ _ _ (later h χ g p D d le_rfl) (plain h χ g p D) (common h χ g p D d)

def stepTest (i : Fin n) :=
  contrast (pad h (control g p D i.val)) (pad h (control g p D (i.val+1)))

def success (i : Fin n) := game (punctured g p χ i) true (fun b X ↦ D (insert g p i X b))

theorem signed (i : Fin n) :
    (Pr[= true | success χ g p D i]).toReal - 1/2 =
      (Pr[= true | sequence g p χ D i.val]).toReal -
      (Pr[= true | sequence g p χ D (i.val+1)]).toReal := by
  have hs : game (withheld g p χ i) true (check D) = success χ g p D i := by
    rw [public_offers]
    simp [game, tester, check, success, monad_norm]
  rw [← hs]
  exact bias_eq (Pair.instanceDraw n M χ) Prod.fst (view g p) D i

theorem step_eq (i : Fin n) (hi : d ≤ i.val) :
    |(Pr[= true | success χ g p D i]).toReal - 1/2| =
      2 * LearningWithErrors.realAdvantage (binary d M χ) (stepTest h g p D i) := by
  rw [signed]
  exact contrast_eq χ _ _ _ _ (later h χ g p D _ hi)
    (later h χ g p D (i.val+1) (by omega))
    ((common h χ g p D _).trans (common h χ g p D _).symm)

noncomputable def remaining : ℝ :=
  |∑ i : Fin d, ((Pr[= true | success χ g p D (Fin.castLE h i)]).toReal - 1/2)|

theorem remaining_eq :
    remaining h χ g p D = (real g n p χ >>= D).boolDistAdvantage (sequence g p χ D d) := by
  unfold remaining ProbComp.boolDistAdvantage
  rw [← probOutput_congr rfl (initial g p χ D)]
  simp_rw [signed]
  congr 1
  let f := fun j ↦ (Pr[= true | sequence g p χ D j]).toReal
  rw [Finset.sum_fin_eq_sum_range, ← Finset.sum_range_sub' f d]
  apply Finset.sum_congr rfl
  intro j hj
  rw [dite_eq_left (Finset.mem_range.mp hj)]
  rfl

theorem main_bound :
    advantage g n p χ D ≤ remaining h χ g p D +
      2 * LearningWithErrors.realAdvantage (binary d M χ) (reduce h g p D) := by
  rw [remaining_eq, ← exact_suffix]
  exact ProbComp.boolDistAdvantage_triangle _ _ _

theorem reverse_bound :
    remaining h χ g p D ≤ advantage g n p χ D +
      2 * LearningWithErrors.realAdvantage (binary d M χ) (reduce h g p D) := by
  rw [remaining_eq, ← exact_suffix]
  unfold advantage ProbComp.boolDistAdvantage
  rw [abs_sub_comm (Pr[= true | sequence g p χ D d]).toReal]
  exact abs_sub_le _ _ _

end FormalProof4FHE.LWE.GSWOneCircular.Prefix
