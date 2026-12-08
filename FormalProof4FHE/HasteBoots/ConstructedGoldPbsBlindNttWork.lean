module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsMonomialNttRows
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttWork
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
open NativeGoldBlindNttExposure (read)
open ClassicalGoldRoleBundle (Bundle)
open NativeRootMessage (Digest)
open OracleProgram (run)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open InterpreterScalarLifetime (privateProgram)
open MeasureTheory
noncomputable section

open PrivateCoinByteMachine (State)
open OracleProgram (Program bind)

/-- The first read of an NTT compression stream or failure of its receipt assumptions. -/
def Compression (bundle : Bundle) (dummy : Digest) (machine : Program State) (world : World) : Prop :=
  (∃ pos, NativeGoldNttCompressionKernel.Hazard machine (read bundle dummy) 8 4
      NativeGoldNttCompressionKernel.productionRoundRate pos world) ∨ GlobalReferenceBad.OtherBad machine world

theorem continued (bundle : Bundle) (dummy : Digest) (machine : Program State) (next : State → Program State)
    (world : World) (event : Compression bundle dummy machine world) : Compression bundle dummy (bind machine next) world := by
  by_cases bad : GlobalReferenceBad.OtherBad (bind machine next) world
  · exact Or.inr bad
  rcases event with ⟨pos,h⟩ | badBefore
  · exact Or.inl ⟨pos,NativeGoldNttCompressionKernel.hazard_continued next h
      (fun coverage => bad (Or.inr (Or.inr (Or.inl coverage))))
      (fun collision => bad (Or.inr (Or.inr (Or.inr collision))))⟩
  · exact Or.inr (ReferenceContinuation.other machine next world badBefore)

theorem compression_bound (bundle : Bundle) (dummy : Digest) (coins : Measure Tape) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) :
    (coins.prod law) {e : Tape × World | ∃ fuel, Compression bundle dummy (privateProgram code publicData e.1 privateData fuel) e.2} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*(1/(2 : ENNReal)^238+1/(2 : ENNReal)^159) := by
  apply CompletedFirstReadKernel.lifetime_bound _ (continued bundle dummy) coins code publicData privateData
  intro fuel
  rw [mul_add]
  apply (measure_union_le _ _).trans
  apply add_le_add
  · exact (NativeGoldNttCompressionKernel.prefix_bound (read bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate
      coins code publicData privateData fuel).trans (mul_le_mul' le_rfl NativeGoldNttCompressionKernel.production_rate)
  · exact (PrivateCoinReferenceProbability.prefix_bound coins code publicData privateData fuel (2^160) (by positivity)).trans
      (mul_le_mul' le_rfl PrivateCoinReferenceProbability.rate_160)

def Hazard (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (e : Tape × World) : Prop :=
  (∃ fuel, FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read bundle dummy) 10 11 4)
    (privateProgram code publicData e.1 privateData fuel) e.2) ∨
  ∃ fuel, Compression bundle dummy (privateProgram code publicData e.1 privateData fuel) e.2

theorem hazard_bound (bundle : Bundle) (dummy : Digest) (coins : Measure Tape) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) :
    (coins.prod law) {e | Hazard bundle code publicData privateData dummy e} ≤
      PrivateCoinByteWork.expectedWork coins code publicData privateData*
        (1/(2 : ENNReal)^242+(1/(2 : ENNReal)^238+1/(2 : ENNReal)^159)) := by
  rw [mul_add]
  exact (measure_union_le _ _).trans (add_le_add (NativeGoldBlindNttMiss.row_lifetime (read bundle dummy)
    coins code publicData privateData dummy) (compression_bound bundle dummy coins code publicData privateData))
def Remaining {M : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context M) (source : Tables) : Prop :=
  let psi := nttRoot ctx.runtime.tables
  WrongMonomialProduct psi source ctx ∨
    WrongCoefficientDigits source ∨ WrongProduct source

/-- The remaining blind-rotation relations under the same setup and on the same run. -/
def Residual {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World) : Prop :=
  ∃ fuel, ∃ witness : Run M bundle (privateProgram code publicData execution.1 privateData fuel) execution.2,
    let history := (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2
    ∃ reference, ConstructedGoldPbsForged.SetupWithin limit witness.ctx execution.2 history reference ∧
      Remaining witness.ctx (tables dummy execution.2 history witness.ctx)

open ConstructedGoldPbsAccumulatorWork (OpeningFailure)

theorem cases {limit : optParam (Option ℕ) none} (M : Type) (bundle : Bundle) (code : List Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) (execution : Tape × World)
    (failed : ConstructedGoldPbsCyclicWork.Residual (limit := limit) M bundle code publicData privateData dummy execution) :
    Hazard bundle code publicData privateData dummy execution ∨
      OpeningFailure M bundle code publicData privateData dummy execution ∨ Residual (limit := limit) M bundle code publicData privateData dummy execution := by
  obtain ⟨fuel,w,ref,setup,failed⟩ := failed
  obtain ⟨prior,reached,work,progress,verified⟩ := w.accepted
  by_cases remaining : Remaining w.ctx (tables dummy execution.2
      (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 w.ctx)
  · exact Or.inr (Or.inr ⟨fuel,w,ref,setup,remaining⟩)
  let source := tables dummy execution.2 (run (privateProgram code publicData execution.1 privateData fuel) execution.2).run.2 w.ctx
  let outer := privateProgram code publicData execution.1 privateData fuel
  have charged : (∃ profile, Nonempty (ClosedByteMachineExecutableSoundness.Witness M dummy
      (PrivateCoinByteAnyProfile.withProfile (ClassicalGoldRoleBundle.target w.ctx.bundle (ClassicalGoldRoleBundle.roleIndex .coefficients)) profile).ctx
      (ConstructedGoldArithmeticCalibration.radius .coefficients) execution.2 (run outer execution.2).run.2)) ∨
      FirstReadVectorKernel.Event (NativeGoldNttRowKernel.family (read w.ctx.bundle dummy) 10 11 4) outer execution.2 ∨
      (∃ pos, NativeGoldNttCompressionKernel.Hazard outer (read w.ctx.bundle dummy) 8 4 NativeGoldNttCompressionKernel.productionRoundRate pos execution.2) ∨
      ProgramReceiptCoverage.Bad outer execution.2 ∨ ProgramReceiptCollision.Bad outer execution.2 := by
    by_cases mono : WrongMonomialTransform (nttRoot w.ctx.runtime.tables) source
    · obtain ⟨r,member,co,ev,wrong⟩ := ConstructedGoldPbsMonomialNttRows.wrong_receipt w.ctx w.memory execution.2 prior _ verified dummy _ _ mono
      obtain ⟨frame,n,width,rv⟩ := ConstructedGoldPbsMonomialNttRows.framed_shape w.ctx w.memory execution.2 prior reached _ verified r member
      obtain ⟨checked,inside⟩ := ConstructedGoldPbsMonomialNttRows.observed w.ctx w.memory execution.2 prior _ verified r member
      let native := r.call.context prior.context.tables prior.work.start.shape prior.context.fieldFuel prior.context.workerFuel r.before
      let orig := original w.ctx
      have key := ConstructedGoldClassicalKeySwitchEntry.program_origin orig w.memory execution.2 prior _ verified
      have before := ConstructedGoldClassicalMonomialEntry.program_origin orig.monomial w.memory execution.2 prior.prior prior.context _ key.1
      have eqTables : native.tables = w.ctx.runtime.tables :=
        (ConstructedGoldClassicalMonomialEntry.nativeContext_spec _ _ _ before.2.1).1
      have event := NativeGoldBlindNttExposure.expose native w.ctx.batch r.memory outer execution.2 r.work r.completion
        w.ctx.bundle dummy checked (inside.trans w.observed) frame n width rv co ev (by rw [eqTables]; exact setup.setup.1.1)
        (by rw [eqTables]; exact wrong)
      exact event.imp_left (NativeGoldBlindNttOpening.witness native w.ctx.batch r.memory execution.2 r.work r.completion
        outer w.ctx.bundle dummy checked (inside.trans w.observed) frame n width co ev)
    have transform : WrongDigitTransform (nttRoot w.ctx.runtime.tables) source ∨ WrongResultTransform (nttRoot w.ctx.runtime.tables) source := by
      rcases failed with h | product | digit | image | ext | result
      · exact (mono h).elim
      · exact (remaining (Or.inl product)).elim
      · exact (remaining (Or.inr (Or.inl digit))).elim
      · exact Or.inl image
      · exact (remaining (Or.inr (Or.inr ext))).elim
      · exact Or.inr result
    apply (NativeGoldBlindNttExposure.standard_event w.ctx w.memory execution.2 outer w.observed prior reached work progress verified
      dummy setup.setup.1.1 transform).imp_left
    rintro ⟨r,member,n,width,co,ev,wrong⟩
    obtain ⟨frame,checked,observed⟩ := ConstructedGoldPbsBlindNttHistory.receipt w.ctx w.memory execution.2 prior reached _ verified r member
    let native := r.call.context w.ctx.runtime.tables prior.prior.shape w.ctx.runtime.fieldFuel w.ctx.runtime.workerFuel r.before
    exact NativeGoldBlindNttOpening.witness native w.ctx.batch r.memory execution.2 r.work r.completion
      outer w.ctx.bundle dummy checked (observed.trans w.observed) frame n width co ev wrong
  rcases charged with ⟨profile,covered⟩ | row | compress | coverage | collision
  · rw [w.calibrated] at covered
    refine Or.inr (Or.inl ⟨profile,fuel,?_⟩)
    rw [PrivateCoinByteLineage.history_run]
    exact covered
  · rw [w.calibrated] at row
    exact Or.inl (Or.inl ⟨fuel,row⟩)
  · rw [w.calibrated] at compress
    exact Or.inl (Or.inr ⟨fuel,Or.inl compress⟩)
  · exact Or.inl (Or.inr ⟨fuel,Or.inr (Or.inr (Or.inr (Or.inl coverage)))⟩)
  · exact Or.inl (Or.inr ⟨fuel,Or.inr (Or.inr (Or.inr (Or.inr collision)))⟩)

theorem forged_bound {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (151/1024 : ENNReal)*W + (2 : ENNReal)^128 *
        (W*(1/(2 : ENNReal)^242+(1/2^238+1/2^159)) +
          ((coins.prod law) {e | OpeningFailure M bundle code publicData privateData dummy e} +
           (coins.prod law) {e | Residual (limit := limit) M bundle code publicData privateData dummy e})) := by
  intro W
  apply (ConstructedGoldPbsCyclicWork.forged_work_budget (limit := limit) coins M bundle code publicData privateData dummy).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply (measure_mono (t := {e : Tape × World | Hazard bundle code publicData privateData dummy e} ∪
    ({e | OpeningFailure M bundle code publicData privateData dummy e} ∪ {e | Residual (limit := limit) M bundle code publicData privateData dummy e})) (fun e h => cases (limit := limit) M bundle code publicData privateData dummy e h)).trans
  exact (measure_union_le _ _).trans (add_le_add (hazard_bound bundle dummy coins
    code publicData privateData) (measure_union_le _ _))

/-- Work budget after paying for the nineteen monomial, digit and result transform links. -/
theorem forged_work_budget {limit : optParam (Option ℕ) none} (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (dummy : Digest) :
    let W := PrivateCoinByteWork.expectedWork coins code publicData privateData
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin limit M bundle code publicData privateData e} ≤
      (155/1024 : ENNReal)*W + (2 : ENNReal)^128 * (coins.prod law)
        {e | Residual (limit := limit) M bundle code publicData privateData dummy e} := by
  intro W
  apply (forged_bound (limit := limit) coins M bundle code publicData privateData dummy).trans
  rw [mul_add (2^128 : ENNReal) _ (_ + _),mul_add (2^128 : ENNReal) ((coins.prod law) _) ((coins.prod law) _),←add_assoc,←add_assoc]
  apply add_le_add_left
  have opening := PrivateCoinByteAnyProfile.scaled_lifetime_bound coins M code publicData privateData dummy
    (ClassicalGoldRoleBundle.target bundle (ClassicalGoldRoleBundle.roleIndex .coefficients))
  apply (add_le_add le_rfl opening).trans
  change 151/1024*W + 2^128*(W*_) + (9/4096)*W ≤ 155/1024*W
  rw [mul_comm W (1/2^242+(1/2^238+1/2^159)),←mul_assoc,←add_mul,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_pow,ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindNttWork
