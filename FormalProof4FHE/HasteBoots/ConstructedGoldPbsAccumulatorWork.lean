module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsForgedCases
public import FormalProof4FHE.HasteBoots.NativeGoldAccumulatorReceiptCoverage
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsAccumulatorWork
open ConstructedGoldPbsBlindSplit
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsForged (Setup Forged)
open ConstructedGoldPbsForgedCases (ForgedResidual)
open ConstructedGoldPbsIncrementSplit (nttRoot)
open ConstructedGoldClassicalStandardEntry (program original)
open ConstructedGoldClassicalKeySwitchEntry (Prefix)
open NativeGoldKeySwitchProgram (Reached)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldAccumulatorArithmeticKernel (Charged roundRate)
open ClassicalGoldRoleBundle (Bundle)
open NativeRootMessage (Digest)
open OracleProgram (run)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

def Remaining {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (source : Tables) : Prop :=
  let psi := nttRoot ctx.runtime.tables
  WrongLinkage source ctx ∨ WrongMonomialTransform psi source ∨ WrongMonomialProduct psi source ctx ∨
    WrongCoefficientDigits source ∨ WrongDigitTransform psi source ∨
    WrongProduct source ∨ WrongResultTransform psi source

/-- The seven remaining blind-rotation relations under the same setup and on the same run. -/
def Residual {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run M bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    let history := (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit witness.ctx execution.2 history reference ∧
      Remaining witness.ctx (tables dummy execution.2 history witness.ctx)

abbrev OpeningFailure (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :=
  PrivateCoinByteAnyProfile.Failure M code publicData privateData dummy
    (ClassicalGoldRoleBundle.target bundle (ClassicalGoldRoleBundle.roleIndex .coefficients))

theorem cases {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ForgedResidual (limit := limit) M bundle code publicData privateData dummy execution) :
    (∃ fuel, Charged M bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2) ∨
      OpeningFailure M bundle code publicData privateData dummy execution ∨ Residual (limit := limit) M bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,w,ref,setup,failed⟩ := failed
  obtain ⟨prior,reached,work,progress,verified⟩ := w.accepted
  by_cases remaining : Remaining w.ctx (tables dummy execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 w.ctx)
  · exact Or.inr (Or.inr ⟨fuel,w,ref,setup,remaining⟩)
  let source := tables dummy execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 w.ctx
  have either : WrongArithmetic source ∨ WrongDuplicate source := by
    rcases failed with arith | link | transform | product | duplicate | rest
    · exact Or.inl arith
    · exact (remaining (Or.inl link)).elim
    · exact (remaining (Or.inr (Or.inl transform))).elim
    · exact (remaining (Or.inr (Or.inr (Or.inl product)))).elim
    · exact Or.inr duplicate
    · exact (remaining (Or.inr (Or.inr (Or.inr rest)))).elim
  let native := ConstructedGoldClassicalAccumulatorEntry.nativeContext (original w.ctx).monomial.accumulator prior.prior.built prior.prior.radix
  have split : (∃ r ∈ prior.prior.progress.receipts, let runtime := r.call.context native.tables native.fieldFuel r.before
        ∃ prepared, ConstructedGoldNativeOpening.PublicWrong w.ctx.bundle .coefficients runtime dummy execution.2 r.work prepared
          (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2) ∨
      Charged M w.ctx.bundle dummy (privateProgram code publicData execution.1 privateData fuel) execution.2 := by
    rcases either with arith | duplicate
    · rcases NativeGoldAccumulatorArithmeticKernel.standard_event w.ctx w.memory execution.2 _ w.observed prior reached
        work progress verified dummy arith with ⟨r,member,_,wrong⟩ | charged
      · exact Or.inl ⟨r,member,wrong⟩
      · exact Or.inr charged
    · exact NativeGoldAccumulatorArithmeticKernel.duplicate_event w.ctx w.memory execution.2 _ w.observed prior reached
        work progress verified dummy duplicate
  rcases split with ⟨r,member,wrong⟩ | charged
  · have covered := NativeGoldAccumulatorReceiptCoverage.standard_witness w.ctx w.memory execution.2 _ w.observed
      prior reached work progress verified dummy r member wrong
    rw [w.calibrated] at covered
    refine Or.inr (Or.inl ⟨r.before.profile,fuel,?_⟩)
    rw [PrivateCoinByteLineage.history_run]
    exact covered
  · rw [w.calibrated] at charged
    exact Or.inl ⟨fuel,charged⟩

theorem forged_bound {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (139/1024 : ENNReal)*W + (2 : ENNReal)^128 *
        (W*(76*roundRate + 1/(2 : ENNReal)^159) +
          ((coins.prod law) {e | OpeningFailure M bundle code publicData privateData dummy e} +
           (coins.prod law) {e | Residual (limit := limit) M bundle code publicData privateData dummy e})) := by
  intro W
  apply (ConstructedGoldPbsForgedCases.forged_work_budget (limit := limit) coins M bundle code publicData privateData dummy).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (measure_mono (t := {e : Tape × World | ∃ fuel, Charged M bundle dummy
    (privateProgram code publicData e.1 privateData fuel) e.2} ∪
    ({e | OpeningFailure M bundle code publicData privateData dummy e} ∪ {e | Residual (limit := limit) M bundle code publicData privateData dummy e})) (fun e h => cases (limit := limit) M bundle code publicData privateData dummy e h)).trans
  exact (measure_union_le _ _).trans (add_le_add (NativeGoldAccumulatorArithmeticKernel.lifetime_bound M bundle dummy coins
    code publicData privateData) (measure_union_le _ _))

/-- Work budget after paying for the arithmetic polynomial and reference events. -/
theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (143/1024 : ENNReal)*W + (2 : ENNReal)^128 * (coins.prod law)
        {e | Residual (limit := limit) M bundle code publicData privateData dummy e} := by
  intro W
  apply (forged_bound (limit := limit) coins M bundle code publicData privateData dummy).trans
  rw [mul_add (2^128 : ENNReal) _ (_ + _),mul_add (2^128 : ENNReal) ((coins.prod law) _) ((coins.prod law) _),←add_assoc,←add_assoc]
  apply add_le_add_left
  have opening := PrivateCoinByteAnyProfile.scaled_lifetime_bound coins M code publicData privateData dummy
    (ClassicalGoldRoleBundle.target bundle (ClassicalGoldRoleBundle.roleIndex .coefficients))
  apply (add_le_add le_rfl opening).trans
  change 139/1024*W + 2^128*(W*_) + (9/4096)*W ≤ 143/1024*W
  rw [mul_comm W (76*roundRate + 1/2^159),←mul_assoc,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have small : (76 : ENNReal)*roundRate ≤ 2*(1/2^238) := by
    apply le_trans (mul_le_mul_of_nonneg_right (by norm_num : (76 : ENNReal) ≤ 2*64) (by positivity))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have bound := NativeGoldNttCompressionKernel.production_rate
    rw [NativeGoldNttCompressionKernel.production_rate_eq] at bound
    simpa only [roundRate,ZMod.card] using bound
  apply (add_le_add_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add_left small _) (by positivity))) _).trans
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsAccumulatorWork
