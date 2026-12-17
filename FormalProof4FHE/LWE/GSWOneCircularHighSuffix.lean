import FormalProof4FHE.LWE.GSWOneCircularHighMask

/-! # One ordinary LWE bound for a suffix still containing product samples -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.High
open GSWSelfKey Recycle Restriction Prediction

variable {q d h : ℕ} [NeZero q] (hh : h ≤ d) (a : ℕ) (χ : ProbComp (ZMod q))
  (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool) (j : ℕ)
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)

def translated (s : Bits d) (X : Raw) :=
  applyShift a K j (X.1 + adjust a j s, X.2)

def suffixTest := Prefix.pad hh (translated a K j)

theorem translated_law :
    evalDist (Pair.instanceDraw d N χ >>= fun x ↦ translated a K j x.1 x.2) =
      evalDist (stage a χ K j) := by
  simp only [Pair.instanceDraw, stage, Triangle.source, bind_assoc, pure_bind]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  let E := (Equiv.addRight (adjust (q := q) a j s)).trans rows.symm
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  unfold translated applyShift
  let Z := Equiv.addRight (offset (q := q) s)
  conv_lhs => rw [← evalDist_bind_bijective_uniform_cross Z Z.bijective]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  have hA : rows (E A) = A + adjust a j s := rows.apply_symm_apply _
  rw [show Z z = z + offset s from rfl, ← adjust_phase]
  simp only [encode, batch, hA, vecMul_add]
  congr 2
  abel

theorem suffix_real (hj : h.choose 2 ≤ j) :
    evalDist (LearningWithErrors.realExperiment (binary h N χ) (suffixTest hh a K j)) =
      evalDist (stage a χ K j) := by
  refine Eq.trans (Prefix.real_law hh χ (translated a K j) ?_) (translated_law a χ K j)
  intro x b
  funext X
  unfold translated
  rw [adjust_known a j hh hj]

theorem suffix_uniform :
    evalDist (LearningWithErrors.randomExperiment (binary h N χ) (suffixTest hh a K j)) =
      evalDist (($ᵗ Raw) >>= K) := by
  unfold suffixTest
  rw [Prefix.uniform_law]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Bits (d-h)) (by simp)]
  refine evalDist_bind_congr' _ fun b ↦ ?_
  unfold translated applyShift
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q N) (by simp)]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  let s := join (Prefix.splitAt hh) Bool (fun _ ↦ false, b)
  let E := Equiv.addRight ((adjust a j s, shift a j z) : Raw)
  exact evalDist_bind_bijective_uniform_cross E E.bijective K

theorem suffix_cost (hj : h.choose 2 ≤ j) :
    (stage a χ K j).boolDistAdvantage (($ᵗ Raw) >>= K) =
      LearningWithErrors.realAdvantage (binary h N χ) (suffixTest hh a K j) := by
  rw [advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (suffix_real hh a χ K j hj),
    probOutput_congr rfl (suffix_uniform hh a χ K j)]

def firstStage (h : ℕ) (i : ℕ) := stage a χ K (min i (h.choose 2))

noncomputable def firstStep (h : ℕ) :=
  (adjacent (h.choose 2) (firstStage a χ K h) 0).boolDistAdvantage
    (adjacent (h.choose 2) (firstStage a χ K h) 1)

theorem first_comparison :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
      ((h.choose 2+1 : ℕ) : ℝ) * firstStep a χ K h| ≤
    LearningWithErrors.realAdvantage (binary h N χ) (suffixTest hh a K (h.choose 2)) := by
  unfold firstStep
  rw [← telescope, ← suffix_cost hh a χ K _ le_rfl]
  simp only [firstStage, Nat.zero_min, min_eq_right (Nat.le_succ _)]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (start a χ K)]
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left])

end FormalProof4FHE.LWE.GSWOneCircular.High
