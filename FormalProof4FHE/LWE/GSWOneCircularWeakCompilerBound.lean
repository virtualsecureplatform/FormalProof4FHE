import FormalProof4FHE.LWE.GSWOneCircularWeakCompiler

/-! # Charging unsuccessful compiler tapes only in proportion to the target probability -/

open Matrix OracleComp
open scoped FormalProof4FHE ENNReal BigOperators

namespace FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
open GSWSampling GSWStoredSecurityView GSWMixedStoredView Prediction Reduction
  GSWBinaryRandomization BoundedMoment

variable {q n r : ℕ} [NeZero q] (g : GSWGadget.Parameters q) (p R rounds : ℕ)
local notation "M" => errorCount g n p
local notation "Raw" => BatchTranscript (ZMod q) n (errorCount g n p)
local notation "U" => UniformInterval.draw q R
local notation "W" => UniformInterval.sample q R rounds
local notation "T" => target g n p
variable (D : Observer g n p)
local notation "K" => liftObserver g n p D


theorem weighted {α : Type} [Fintype α] (P : ProbComp α) (badEvent : α → Prop)
    (F : α → ProbComp Bool) (v err : ℝ) (he : 0 ≤ err)
    (h : ∀ x, ¬badEvent x → v ≤ (Pr[= true | F x]).toReal + err) :
    (1 - Pr[badEvent | P].toReal) * v ≤ (Pr[= true | P >>= F]).toReal + err := by
  classical
  let b := fun x ↦ if badEvent x then (1:ℝ) else 0
  have hb : Pr[badEvent | P].toReal = expectation P b := by
    rw [probEvent_eq_sum_fintype_ite, ENNReal.toReal_sum]
    · unfold expectation
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases hx : badEvent x <;> simp [b, hx]
    · intro x _
      split
      · exact probOutput_ne_top
      · simp
  rw [hb, sub_mul, one_mul, sub_le_iff_le_add, PartialSearch.event,
    mul_comm (expectation P b), ← expectation_const_mul,
    ← expectation_const P err, ← expectation_add, ← expectation_add]
  conv_lhs => rw [← expectation_const P v]
  refine Span.mono_E _ fun x ↦ ?_
  by_cases hx : badEvent x
  · simp only [b, hx, ite_true, mul_one]
    exact le_add_of_nonneg_left (add_nonneg ENNReal.toReal_nonneg he)
  · simpa [b, hx] using h x hx

variable (C : GSWTranscriptCompiler.Compiler (ZMod q) n r (errorCount g n p))
  (χ : ProbComp (ZMod q)) (B : ℕ)

def test := reduce C R rounds (retarget g p D)

noncomputable def rate :=
  1 - Pr[bad C T B | tapes χ n r M].toReal

theorem lower :
    rate g p C χ B * (Pr[= true | real g n p W >>= D]).toReal ≤
      (Pr[= true | LearningWithErrors.realExperiment (binary n (r+M) χ)
        (test g p R rounds D C)]).toReal +
      (loss M R rounds B + 2 * ((M:ℝ) * (1/2:ℝ)^rounds)) := by
  have hr := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
    (normalized C T χ R rounds) (retarget g p D)
  simp only [bind_assoc] at hr
  unfold LearningWithErrors.realExperiment test reduce
  rw [probOutput_congr rfl hr, rate]
  refine weighted _ _ _ _ _ (by unfold loss; positivity) fun t ht ↦ ?_
  have ha := retarget_le g p R rounds D t.1
  have hb := (abs_probOutput_toReal_sub_le_tvDist _ _).trans
    ((tvDist_bind_right_le (retarget g p D) _ _).trans (good C T R rounds B t ht))
  linarith [(abs_le.mp hb).1]

theorem upper :
    rate g p C χ B * (Pr[= true | real g n p W >>= D]).toReal ≤
      LearningWithErrors.realAdvantage (binary n (r+M) χ) (test g p R rounds D C) +
      (Pr[= true | ideal g n p >>= D]).toReal +
      (loss M R rounds B + 2 * ((M:ℝ) * (1/2:ℝ)^rounds)) := by
  refine (lower g p R rounds D C χ B).trans (add_le_add ?_ le_rfl)
  have hu : evalDist (LearningWithErrors.randomExperiment (binary n (r+M) χ)
      (test g p R rounds D C)) = evalDist (ideal g n p >>= D) := by
    unfold LearningWithErrors.randomExperiment
    rw [show LearningWithErrors.uniformDistr (binary n (r+M) χ) =
      ($ᵗ BatchTranscript (ZMod q) n (r+M)) from
        AffineCircular.ordinary_uniformDistr_eq_uniformSample _ _ _ _ _]
    have h := SharedRandomness.evalDist_bind_eq_of_evalDist_eq
      (Reduction.uniform C R rounds) (retarget g p D)
    rw [bind_assoc] at h
    exact h.trans (uniform g p D)
  rw [advantage_eq_boolDistAdvantage, ← probOutput_congr rfl hu]
  exact sub_le_iff_le_add.mp (le_abs_self _)

end FormalProof4FHE.LWE.GSWOneCircular.WeakCompiler
