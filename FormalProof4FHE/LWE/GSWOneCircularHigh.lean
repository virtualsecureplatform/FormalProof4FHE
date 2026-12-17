import FormalProof4FHE.LWE.GSWOneCircularCoreFamily

/-! # Randomizing the high digits of the triangular bodies -/

open Matrix OracleComp
open scoped FormalProof4FHE

namespace FormalProof4FHE.LWE.GSWOneCircular.High
open GSWSelfKey Recycle Restriction

variable {q d : ℕ} [NeZero q] (a : ℕ) (χ : ProbComp (ZMod q))
local notation "N" => d.choose 2
local notation "Raw" => BatchTranscript (ZMod q) d (d.choose 2)
variable (K : BatchTranscript (ZMod q) d (d.choose 2) → ProbComp Bool)

def offset (s : Fin d → Bool) (c : Triangle.Index d) : ZMod q :=
  if ∃ i j : Fin d, ∃ h : i < j, Triangle.rank i j h = c ∧ s i = true ∧ s j = true
    then -1 else 0

def shift (j : ℕ) (z : Vec q N) : Vec q N :=
  fun i ↦ if i.val < j then 2^a * z i else 0

omit [NeZero q] in
theorem unchanged (j : ℕ) (z : Vec q N) (i : Triangle.Index d) (hi : i.val ≠ j) :
    shift a j z i = shift a (j+1) z i := by
  unfold shift
  split_ifs <;> first | rfl | omega

omit [NeZero q] in
theorem changed (z : Vec q N) (i : Triangle.Index d) :
    shift a (i.val+1) z i - shift a i.val z i = 2^a * z i := by
  simp [shift]

def applyShift (j : ℕ) (X : Raw) : ProbComp Bool := do
  let z ← $ᵗ Vec q N
  K (X.1, X.2 + shift a j z)

def stage (j : ℕ) := Triangle.source a χ d >>= applyShift a K j

def reduction := applyShift a K (N+1)

omit [NeZero q] in
theorem absorb (s : Fin d → Bool) (z : Vec q N) :
    shift a (N+1) (z + offset s) = Triangle.signal a s + shift a (N+1) z := by
  funext i
  simp only [shift, Pi.add_apply, ite_eq_left (Nat.lt_succ_of_lt i.isLt), Triangle.signal, offset]
  split <;> ring

theorem start :
    evalDist (stage a χ K 0) = evalDist (Triangle.source a χ d >>= K) := by
  unfold stage applyShift
  refine evalDist_bind_congr' _ fun X ↦ ?_
  have h (z : Vec q N) : shift a 0 z = 0 := by funext i; simp [shift]
  simp only [h, add_zero, Prod.mk.eta]
  exact SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero _ (by simp) _

theorem finish :
    evalDist (stage a χ K (N+1)) =
      evalDist (LearningWithErrors.realExperiment (binary d N χ) (reduction a K)) := by
  simp only [stage, Triangle.source, LearningWithErrors.realExperiment, LearningWithErrors.distr,
    binary, embeddedBatchProblem, bind_assoc, pure_bind]
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun s ↦ ?_
  conv_rhs => rw [evalDist_bind_bind_swap]
  refine evalDist_bind_congr' _ fun f ↦ ?_
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross rows rows.bijective]
  refine evalDist_bind_congr' _ fun A ↦ ?_
  unfold reduction applyShift
  let E := Equiv.addRight (offset (q := q) s)
  conv_rhs => rw [← evalDist_bind_bijective_uniform_cross E E.bijective]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  rw [show E z = z + offset s from rfl, absorb]
  simp only [encode, batch, add_assoc]

theorem uniform_law :
    evalDist (LearningWithErrors.randomExperiment (binary d N χ) (reduction a K)) =
      evalDist (($ᵗ Raw) >>= K) := by
  unfold LearningWithErrors.randomExperiment
  rw [show LearningWithErrors.uniformDistr (binary d N χ) = ($ᵗ Raw) from
    AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
  unfold reduction applyShift
  rw [evalDist_bind_bind_swap]
  conv_rhs => rw [← SharedRandomness.evalDist_bind_const_of_probFailure_eq_zero
    ($ᵗ Vec q N) (by simp)]
  refine evalDist_bind_congr' _ fun z ↦ ?_
  let E := Equiv.addRight ((0, shift a (N+1) z) : Raw)
  have h (X : Raw) : E X = (X.1, X.2 + shift a (N+1) z) := by
    simp [E, Prod.ext_iff]
  simpa only [h] using evalDist_bind_bijective_uniform_cross E E.bijective K

noncomputable def step :=
  (adjacent N (stage a χ K) 0).boolDistAdvantage (adjacent N (stage a χ K) 1)

theorem comparison :
    |(Triangle.source a χ d >>= K).boolDistAdvantage (($ᵗ Raw) >>= K) -
      ((N+1 : ℕ) : ℝ) * step a χ K| ≤
    LearningWithErrors.realAdvantage (binary d N χ) (reduction a K) := by
  unfold step
  rw [← telescope, advantage_eq_boolDistAdvantage]
  unfold ProbComp.boolDistAdvantage
  rw [probOutput_congr rfl (start a χ K), probOutput_congr rfl (finish a χ K),
    probOutput_congr rfl (uniform_law a χ K)]
  exact (abs_abs_sub_abs_le _ _).trans (by rw [sub_sub_sub_cancel_left])

end FormalProof4FHE.LWE.GSWOneCircular.High
