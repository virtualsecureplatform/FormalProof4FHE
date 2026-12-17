import FormalProof4FHE.LWE.GSWOneCircularMaskPairFamily
import FormalProof4FHE.LWE.GSWOneCircularOrbitGame

/-! # Combining simulations on overlapping blocks of the original key -/

open Matrix OracleComp
open scoped FormalProof4FHE BigOperators ENNReal
namespace FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
open Restriction Prediction GSWSampling GSWSelfKey Tangent.Clique Extrapolate BinaryGuessCheck

abbrev LayoutAt (d n : ℕ) := Fin d ⊕ Fin (n-d) ≃ Fin n

variable {q d n : ℕ} [NeZero q] (e : LayoutAt d n)
  (g : GSWGadget.Parameters q) (p : ℕ) (hg : 0 < g.levels)
  (χ : ProbComp (ZMod q)) (D : Observer g n p)
local notation "M" => errorCount g n p
local notation "Mat" => Masks q n M
local notation "V" => (Fin M → ZMod q)
local notation "S" => LearningWithErrors.distr (binary d M χ)
local notation "U" => LearningWithErrors.uniformDistr (binary d M χ)

set_option maxHeartbeats 600000 in
theorem covered :
    Direct.curve g p χ (Orbit.randomize e g p hg D) ∅ =
      2 * gap e g p χ (Orbit.randomize e g p hg D) := by
  rw [Mask.signed, gap_eq]
  refine Finset.expect_congr rfl fun A _ ↦ Finset.expect_congr rfl fun s _ ↦ ?_
  unfold contrast
  apply congrArg (fun z : ℝ ↦ z - smooth g p χ (Orbit.randomize e g p hg D) A (vecMul (binaryEmbed s) A))
  have h (x : V) : smooth g p χ (Orbit.randomize e g p hg D) A (x + inside e g p s) =
      smooth g p χ (Orbit.randomize e g p hg D) A x := by
    unfold smooth
    apply congrArg ENNReal.toReal
    apply probOutput_congr rfl
    refine evalDist_bind_congr' _ fun f ↦ ?_
    rw [add_right_comm]
    exact congrArg evalDist (Orbit.stable e g p hg D (((join e Bool).symm s).1) (A, x + f))
  specialize h (vecMul (binaryEmbed s) A + exterior e g p s)
  rw [add_assoc, exterior, sub_add_cancel] at h
  exact h

def residual (hg : 0 < g.levels) (D : Observer g n p) :=
  Extrapolate.signed 0 D (Orbit.randomize e g p hg D)

theorem smooth_residual (A : Mat) (x : V) :
    smooth g p χ (residual e g p hg D) A x =
      (smooth g p χ D A x + 1 - smooth g p χ (Orbit.randomize e g p hg D) A x) / 2 := by
  unfold smooth
  rw [← probOutput_true_signedChoice, ← probOutput_congr rfl
    (evalDist_bind_signedChoice (ProbComp.sampleIID M χ)
      (fun f ↦ liftObserver g n p D (A, x + f))
      (fun f ↦ liftObserver g n p (Orbit.randomize e g p hg D) (A, x + f)))]
  rfl

theorem split_gap :
    Direct.curve g p χ D ∅ = 2 * gap e g p χ (Orbit.randomize e g p hg D) +
      2 * Direct.curve g p χ (residual e g p hg D) ∅ := by
  rw [← covered, Mask.signed, Mask.signed, Mask.signed, Finset.mul_expect,
    ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun A _ ↦ ?_
  rw [offsetMean, offsetMean, offsetMean, Finset.mul_expect, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun s _ ↦ ?_
  simp only [contrast, smooth_residual]
  ring

local notation "Test" => BatchTranscript (ZMod q) d M → ProbComp Bool

def rest (hg : 0 < g.levels) : List (LayoutAt d n) → Observer g n p → Observer g n p
  | [], F => F
  | a :: l, F => rest hg l (residual a g p hg F)

/-- The accumulator holds the earlier tests in a single branch of the final coin flip. -/
def mix (hg : 0 < g.levels) (f : LayoutAt d n) :
    List (LayoutAt d n) → Observer g n p → Test → Test
  | [], F, B => draw ![test f g p F, B]
  | a :: l, F, B => mix hg f l (residual a g p hg F)
      (draw ![test a g p (Orbit.randomize a g p hg F), B])

theorem mix_eq (f : LayoutAt d n) (l : List (LayoutAt d n)) (B : Test) :
    Direct.curve g p χ D ∅ + 2 * delta S U B =
      4 * 2^l.length * delta S U (mix g p hg f l D B) +
      2^l.length * (Direct.curve g p χ (rest g p hg l D) ∅ -
        2 * gap f g p χ (rest g p hg l D)) := by
  induction l generalizing D B with
  | nil =>
    rw [mix, delta_draw, Fin.sum_univ_two]
    simp only [rest, List.length_nil, Matrix.cons_val_zero, Matrix.cons_val_one, gap]
    norm_num
    ring
  | cons a l ih =>
    rw [mix, rest, List.length_cons, pow_succ, split_gap a g p hg χ D]
    have h := ih (residual a g p hg D) (draw ![test a g p (Orbit.randomize a g p hg D), B])
    rw [delta_draw, Fin.sum_univ_two] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
    unfold gap at *
    linear_combination 2 * h

def pooled (hg : 0 < g.levels) (f : LayoutAt d n) (l : List (LayoutAt d n))
    (F : Observer g n p) := mix g p hg f l F (fun _ ↦ pure false)

variable (f : LayoutAt d n) (l : List (LayoutAt d n))

theorem exact_gap :
    Direct.curve g p χ D ∅ - 2^l.length * (Direct.curve g p χ (rest g p hg l D) ∅ -
      2 * gap f g p χ (rest g p hg l D)) =
      4 * 2^l.length * delta S U (pooled g p hg f l D) := by
  have h := mix_eq g p hg χ D f l (fun _ ↦ pure false)
  have hz : delta S U (fun _ ↦ pure false) = 0 := by simp [delta, score]
  rw [hz, mul_zero, add_zero] at h
  exact sub_eq_iff_eq_add.mpr h

theorem bound :
    |Direct.curve g p χ D ∅ - 4 * 2^l.length * delta S U (pooled g p hg f l D)| ≤
      2^l.length * ∑ u, PairRank.loss f g p χ (rest g p hg l D) u := by
  rw [← exact_gap, sub_sub_cancel, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2^l.length)]
  exact mul_le_mul_of_nonneg_left (PairRank.bound _ _ _ _ _) (by positivity)

end FormalProof4FHE.LWE.GSWOneCircular.Mask.Block.Pool
