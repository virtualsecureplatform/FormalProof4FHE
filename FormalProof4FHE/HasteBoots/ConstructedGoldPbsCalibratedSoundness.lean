module
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupProbability
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsBlindLookupCaller
@[expose] public section

namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsCalibratedSoundness
open ClassicalGoldRoleBundle (Bundle)
open InputIndexedOracle (Input World law)
open PrivateCoinReplay (Tape)
open PrivateCoinByteMachine (Instruction)
open NativeRootMessage (Digest)
open InterpreterScalarLifetime (privateProgram)
open ConstructedGoldPbsExperiment (Run)
open ConstructedGoldPbsForged (Forged)
open MeasureTheory
noncomputable section

theorem residual_covered (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) (dummy : Digest)
    (e : Tape × World)
    (failed : ConstructedGoldPbsBlindLookupWork.Residual (limit := some (2^14)) M bundle code pub priv dummy e) :
    ConstructedGoldPbsBlindLookupFamily.Failure M bundle code pub priv dummy e := by
  obtain ⟨fuel,w,ref,setup,prior,reached,work,progress,h,r,member,bad⟩ := failed
  have domain := ConstructedGoldPbsBlindLookupCaller.domain w.ctx w.memory e.2 prior reached work progress h r member
    setup.2
  obtain ⟨roots,caller,index,outside⟩ := ConstructedGoldPbsBlindLookupCaller.rebuilt w.ctx w.memory e.2
    prior reached work progress h r member _ w.observed domain dummy bad
  have family : ConstructedGoldPbsBlindLookupFamily.Failure M w.ctx.bundle code pub priv dummy e :=
    ⟨roots,_,fuel,caller,index,outside⟩
  rwa [w.calibrated] at family

/-- The forgery decision at a finite horizon depends only on its recorded observations. -/
theorem forgedWithin_measurable (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) :
    MeasurableSet {e | ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle code pub priv e} := by
  let onLog := fun log : List NativeTranscript.Observation =>
    ∃ (world : World) (ctx : ConstructedGoldClassicalStandardEntry.Context M) (memory : M),
      ctx.bundle = bundle ∧ ConstructedGoldPbsExperiment.Accepted ctx memory world ∧
      (OracleProgram.run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.2.Sublist log ∧
      ∃ ref, ConstructedGoldPbsForged.SetupWithin (some (2^14)) ctx world log ref
  have eqn : {e | ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle code pub priv e} =
      ⋃ fuel : ℕ, {e : Tape × World | onLog (OracleProgram.run (privateProgram code pub e.1 priv fuel) e.2).run.2} := by
    ext e
    simp only [ConstructedGoldPbsForged.ForgedWithin,Set.mem_ofPred_eq,Set.mem_iUnion]
    apply exists_congr
    intro fuel
    constructor
    · rintro ⟨w,ref,h⟩
      exact ⟨e.2,w.ctx,w.memory,w.calibrated,w.accepted,w.observed,ref,h⟩
    · rintro ⟨world,ctx,memory,calibrated,⟨prior,reached,work,progress,verified⟩,observed,ref,
        ⟨⟨primitive,decoded,wrong⟩,switching,committed⟩,small⟩
      have truthful := (OracleProgram.run_replay (privateProgram code pub e.1 priv fuel)).truthful e.2
      have same := (OracleProgram.run_replay (ConstructedGoldClassicalStandardEntry.program ctx memory)).replay world e.2
        (fun obs h => truthful obs (observed.subset h))
      exact ⟨⟨ctx,calibrated,memory,⟨prior,reached,work,progress,by rw [same]; exact verified⟩,
          by rw [same]; exact observed⟩,ref,
        ⟨⟨primitive,ConstructedGoldPbsSetup.setupDecoding_replay _ _ world e.2 _ truthful _ _ decoded,wrong⟩,
          switching,ConstructedGoldPbsForged.blindCommitted_replay _ _ world e.2 _ truthful _ _ committed⟩,small⟩
  rw [eqn]
  exact MeasurableSet.iUnion (fun fuel => PrivateCoinScores.event_measurable
    (fun tape => OracleProgram.run_replay (PrivateCoinByteMachine.take code pub tape fuel (PrivateCoinByteMachine.initialise code priv)))
    (PrivateCoinByteMachine.take_finiteResult code pub fuel (PrivateCoinByteMachine.initialise code priv))
    (fun result => onLog result.2))

/-- Combined charge before rounding to a unit work coefficient. -/
theorem forged_work_fraction (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) :
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle code pub priv e} ≤
      (171/1024 + 300/1024 : ENNReal) * PrivateCoinByteWork.expectedWork coins code pub priv := by
  let dummy : Digest := fun _ => 0
  have cover := measure_mono (μ := coins.prod law) (s :=
    {e | ConstructedGoldPbsBlindLookupWork.Residual (limit := some (2^14)) M bundle code pub priv dummy e}) (t :=
    {e | ConstructedGoldPbsBlindLookupFamily.Failure M bundle code pub priv dummy e})
    (fun e h => residual_covered M bundle code pub priv dummy e h)
  apply (ConstructedGoldPbsBlindLookupWork.forged_work_budget (limit := some (2^14)) coins M bundle code pub priv dummy).trans
  rw [add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left cover (by positivity)).trans
    (ConstructedGoldPbsBlindLookupProbability.scaled_bound coins M bundle code pub priv dummy))

/-- Expected specified work needed for an accepted incorrect calibrated PBS output. -/
theorem forged_work_128 (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) :
    (2 : ENNReal)^128 * (coins.prod law) {e | ConstructedGoldPbsForged.ForgedWithin (some (2^14)) M bundle code pub priv e} ≤
      PrivateCoinByteWork.expectedWork coins code pub priv := by
  apply (forged_work_fraction coins M bundle code pub priv).trans
  apply mul_le_of_le_one_left' _
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [div_eq_mul_inv,ENNReal.toReal_add,ENNReal.toReal_mul,ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,ENNReal.toReal_one]
  norm_num

/-- The standard public evaluator fails to extract a valid application trace
for an accepted statement with honestly committed keys and configured repetitions. -/
def ExtractionFailure (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) (e : Tape × World) : Prop :=
  ∃ fuel, ∃ w : Run M bundle (privateProgram code pub e.1 priv fuel) e.2,
    let history := (OracleProgram.run (privateProgram code pub e.1 priv fuel) e.2).run.2
    let psi := ConstructedGoldPbsIncrementSplit.nttRoot w.ctx.runtime.tables
    ∃ ref : ConstructedGoldPbsExperiment.Reference,
      IsPrimitiveRoot psi (2^(10+1)) ∧
      ConstructedGoldPbsSetup.SetupDecoding (ClassicalGoldRoleBundle.parameters w.ctx.bundle .finalCoefficients)
        psi e.2 history (ConstructedGoldPbsExperiment.publicFields w.ctx) ref ∧
      ConstructedGoldPbsBlindSetup.blindCommitted (ClassicalGoldRoleBundle.parameters w.ctx.bundle .coefficients)
        psi e.2 history w.ctx.binary.roots.val ref.key ∧
      w.ctx.repetitions.val ≤ 2^14 ∧ w.ctx.switchingRepetitions.val ≤ 2^14 ∧
      ¬∃ tr, CanonicalPBS.extract 8 5 ref.stride (by decide) ref.key ref.input
          (ConstructedGoldPbsExperiment.claimedOutput w.ctx.statement) = some tr ∧
        CanonicalPBS.Relation 8 5 ref.stride (by decide) ref.key ref.input
          (ConstructedGoldPbsExperiment.claimedOutput w.ctx.statement) tr

theorem extraction_failure_work_128 (coins : Measure Tape) (M : Type) (bundle : Bundle) (code : List Instruction)
    (pub : Input) (priv : ClosedByteMachine.Tape → Input) :
    (2 : ENNReal)^128 * (coins.prod law) {e | ExtractionFailure M bundle code pub priv e} ≤
      PrivateCoinByteWork.expectedWork coins code pub priv := by
  apply le_trans _ (forged_work_128 coins M bundle code pub priv)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply measure_mono
  rintro e ⟨fuel,w,ref,primitive,decoded,committed,small,switching,failed⟩
  refine ⟨fuel,w,ref,⟨⟨primitive,decoded,?_⟩,switching,committed⟩,small⟩
  intro equal
  exact failed ((CanonicalPBS.extraction_succeeds_iff 8 5 ref.stride (by decide) ref.key ref.input _).mpr equal.symm)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsCalibratedSoundness
