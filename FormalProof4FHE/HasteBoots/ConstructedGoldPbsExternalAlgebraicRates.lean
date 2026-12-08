module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalProgramRisk
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
open ClassicalGoldRoleBundle (Bundle)
open NativeRootMessage (Digest)
open OracleProgram (Program run bind)
open InputIndexedOracle (World law)
open MeasureTheory
noncomputable section

/-- The four non-root reference failures share one budget on an arbitrary
oracle program, even when earlier verifier calls have contributed to its log. -/
theorem program_reference_risk {A : Type} (p : Program A) :
    law {w | GlobalReferenceBad.OtherBad p w} ≤
      (1/(2 : ENNReal)^159) * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law := by
  let T : ℕ := 2^160
  let size := fun w => (observationWork (run p w).run.2 : ENNReal)
  have sm : Measurable size := OracleExecutionLaw.score_measurable (OracleProgram.run_replay p)
    (fun packet => (observationWork packet.2 : ENNReal))
  have sub : {w | GlobalReferenceBad.OtherBad p w} ⊆ {w | (T : ENNReal) ≤ size w} ∪
      {w | ReferenceLowProbability.Low p T w} := by
    intro w bad
    by_cases high : (T : ENNReal) ≤ size w
    · exact Or.inl high
    obtain ⟨pos,hit⟩ := (ReferenceLowProbability.other_iff p w).mp bad
    have prefixLog := OracleProgramMachine.log_prefix_run pos p w
    rw [OracleProgramMachine.take_run] at prefixLog
    have small : observationWork (run p w).run.2 < T := Nat.cast_lt.mp (lt_of_not_ge high)
    exact Or.inr ⟨pos,⟨(prefixLog.length_le.trans (Nat.le_add_right _ _)).trans_lt small,
      ((ReferenceLowProbability.inputWork_mono prefixLog).trans (Nat.le_add_left _ _)).trans_lt small⟩,hit⟩
  have low : law {w | ReferenceLowProbability.Low p T w} ≤ ReferenceRiskBudget.rate T * ∫⁻ w, size w ∂law := by
    apply (ReferenceLowProbability.bound p T).trans
    rw [←lintegral_const_mul _ sm]
    apply lintegral_mono
    intro w
    apply (ReferenceRiskBudget.total_le_log p T w).trans
    rw [mul_comm]
    exact mul_le_mul' le_rfl (Nat.cast_le.mpr (Nat.le_add_right _ _))
  have high := meas_ge_le_lintegral_div (μ := law) sm.aemeasurable (by positivity : (T : ENNReal) ≠ 0) (ENNReal.natCast_ne_top T)
  apply (((measure_mono sub).trans (measure_union_le _ _)).trans (add_le_add high low)).trans
  rw [div_eq_mul_inv,mul_comm _ (T : ENNReal)⁻¹,←add_mul,←one_div]
  exact mul_le_mul' PrivateCoinReferenceProbability.rate_160 le_rfl

theorem selected_bytes_bound {A : Type} (p : Program A) (r : ENNReal) :
    (∫⁻ w, ScalarEquationWork.totalBytes p w * r ∂law) ≤ r * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law := by
  rw [←lintegral_const_mul _ (OracleExecutionLaw.score_measurable (OracleProgram.run_replay p)
    (fun packet => (observationWork packet.2 : ENNReal)))]
  apply lintegral_mono
  intro w
  change ScalarEquationWork.totalBytes p w * r ≤ r * (observationWork (run p w).run.2 : ENNReal)
  rw [mul_comm]
  exact mul_le_mul' le_rfl ((ScalarLogWork.program_bytes p w).trans (Nat.cast_le.mpr
    ((ByteScalarLogWork.bytes_le_inputWork _).trans (Nat.le_add_left _ _))))

theorem program_equality_risk {A : Type} {width vars : ℕ} (p : Program A) (dummy : Digest)
    (family : FirstReadMissKernel.Family width vars) (size : ∀ log input, (family log input).length ≤ input.length) :
    law {w | FirstReadMissKernel.Event family p w} ≤
      FirstReadMissKernel.rate width vars * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law :=
  (FirstReadMissKernel.bound family size p dummy).trans (selected_bytes_bound p _)

def extractionChecks {A : Type} (bundle : Bundle) (dummy : Digest) (p : Program A) (w : World) : Prop :=
  FirstReadMissKernel.Event (ConstructedGoldPbsAlgebraicWork.family bundle dummy NativeGoldKeySwitchTableDecoder.decodeTables) p w ∨
    (∃ pos, ConstructedGoldPbsHidingKernel.Hazard p bundle dummy pos w) ∨
    (∃ pos, ConstructedGoldPbsTailKernel.Hazard p bundle dummy pos w) ∨ GlobalReferenceBad.OtherBad p w

theorem extraction_continued {A B : Type} (bundle : Bundle) (dummy : Digest) (p : Program A) (k : A → Program B) (w : World)
    (h : extractionChecks bundle dummy p w) : extractionChecks bundle dummy (bind p k) w := by
  by_cases other : GlobalReferenceBad.OtherBad (bind p k) w
  · exact Or.inr (Or.inr (Or.inr other))
  have safe : ¬ProgramReceiptCoverage.Bad (bind p k) w := fun h => other (Or.inr (Or.inr (Or.inl h)))
  have noCollision : ¬ProgramReceiptCollision.Bad (bind p k) w := fun h => other (Or.inr (Or.inr (Or.inr h)))
  rcases h with h | ⟨pos,key,⟨v⟩⟩ | ⟨pos,key,round,⟨v⟩⟩ | h
  · exact Or.inl (FirstReadMissKernel.continued _ p k w h)
  · exact Or.inr (Or.inl ⟨pos,key,ConstructedGoldPbsHidingKernel.continued v k safe noCollision⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨pos,key,round,ConstructedGoldPbsTailKernel.continued v k safe noCollision⟩))
  · exact False.elim (other (ReferenceContinuation.other p k w h))

/-- Extraction equality, first-message hiding and tail checks use their
calibrated rates. Their shared reference event is paid only once. -/
theorem program_extraction_risk {A : Type} (bundle : Bundle) (dummy : Digest) (p : Program A) :
    law {w | extractionChecks bundle dummy p w} ≤
      (1/(2 : ENNReal)^158) * ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law := by
  let V := ∫⁻ w, (observationWork (run p w).run.2 : ENNReal) ∂law
  let family := ConstructedGoldPbsAlgebraicWork.family bundle dummy NativeGoldKeySwitchTableDecoder.decodeTables
  have eqn : law {w | FirstReadMissKernel.Event family p w} ≤ (1/(2 : ENNReal)^240) * V :=
    (program_equality_risk p dummy family (ConstructedGoldPbsAlgebraicWork.family_size bundle dummy _)).trans
      (mul_le_mul' (ConstructedGoldPbsAlgebraicWork.rate_le bundle) le_rfl)
  have hidden : law {w | ∃ pos, ConstructedGoldPbsHidingKernel.Hazard p bundle dummy pos w} ≤ (1/(2 : ENNReal)^240) * V :=
    (((CompletedFirstReadKernel.bound p _ _ (ConstructedGoldPbsHidingKernel.conditional p bundle dummy)).trans
      (selected_bytes_bound p _)).trans (mul_le_mul' ConstructedGoldPbsHidingKernel.rate_le le_rfl))
  have tail : law {w | ∃ pos, ConstructedGoldPbsTailKernel.Hazard p bundle dummy pos w} ≤ (1/(2 : ENNReal)^235) * V :=
    (((CompletedFirstReadKernel.bound p _ _ (ConstructedGoldPbsTailKernel.conditional p bundle dummy)).trans
      (selected_bytes_bound p _)).trans (mul_le_mul' ConstructedGoldPbsTailKernel.rate_le le_rfl))
  have last := (measure_union_le _ _).trans (add_le_add tail (program_reference_risk p))
  have mid := (measure_union_le _ _).trans (add_le_add hidden last)
  apply ((measure_union_le _ _).trans (add_le_add eqn mid)).trans
  change 1/2^240*V + (1/2^240*V + (1/2^235*V + 1/2^159*V)) ≤ (1/(2 : ENNReal)^158)*V
  rw [←add_mul,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsExternalVerifier
