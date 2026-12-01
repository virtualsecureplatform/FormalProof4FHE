module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupSourceRoles
@[expose] public section

/-! Recover the native scalar terminal from the actual lookup context. Original
allocation routing is proved separately; no context object or registry is rebuilt. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldNativeScalarSource (Original)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open ConstructedGoldNativeScalarOpening (Terminal)
noncomputable section

variable {Memory : Type} (bundle : Bundle) (stage : Stage)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening))
    (chooseHelper : NativeGoldPcsProgram.Scheduler Memory) (chooseBatch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : InputIndexedOracle.World)
    (lookup : NativeGoldLookupVerification.Prepared Memory) (progress : NativeSharedSourceClaims.Progress)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (OracleProgram.run (NativeGoldLookupVerification.program ctx chooseHelper chooseBatch memory) world).run.1.phase =
      .batches lookup progress (.verification (.done after)))

def origin : LookupExecutionOrigin.Origin NativeGoldBlockCode.description.row ctx.registry ctx.helper
    ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world lookup.body :=
  Classical.choice (LookupExecutionOrigin.recover NativeGoldBlockCode.description.row ctx.registry ctx.helper
    ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world lookup.body
    (NativeGoldLookupSourceInvariant.prepared_native ctx chooseHelper memory world lookup
      (NativeGoldLookupVerification.program_batches_origin ctx chooseHelper chooseBatch memory world lookup progress
        (.verification (.done after)) executed).1))

local notation "O" => origin ctx chooseHelper chooseBatch memory world lookup progress after executed

/-- A recovered terminal keeps the actual original source row and both caller
query payloads, plus the first-original receipt owner's parameter/root data. -/
def Recovered (slot : Fin ctx.registry.val.length) (expectedRow : List NativeFieldRepresentation.GoldWord) : Prop :=
  ∃ receipt : NativeDeferredBatchVerification.Receipt Memory,
    receipt ∈ after.receipts ∧ receipt.call.oracle.parameters = parameters bundle stage ∧
    receipt.call.oracle.root = (ctx.registry.val.get slot).root ∧
    ∃ terminal : Terminal bundle stage receipt.work,
      terminal.rawPoint = lookup.body.terminal.point ∧ terminal.rawQuery = lookup.body.terminal.pulled ∧
      ctx.proof.sources.val[slot.val]? = some terminal.received ∧ terminal.received.val = expectedRow

variable (original : Original stage)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle stage))
include original roles

theorem source_terminal_no_bad (dummy : Digest) (history : List Observation)
    (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program ctx chooseHelper chooseBatch memory) world).run.2.Sublist history)
    (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index)
    (column : Fin ((O).ready.jobs.get index).tag.request.columns)
    (noBad : ¬NativeRootFamilyLifetime.Bad dummy history) :
    Recovered bundle stage ctx lookup after (job.slots.slot column) (List.ofFn (job.view.inputs column)) := by
  let slot := job.slots.slot column
  have nativeDimensions := (O).registry_dimensions slot
  have allocated := roles (ctx.registry.val.get slot) (List.get_mem _ _)
  have sourceDimension : lookup.body.sourceVariables = (parameters bundle stage).numVariables.val :=
    nativeDimensions.1.symm.trans (congrArg (fun p => p.numVariables.val) allocated)
  have width : 3+(O).padding = 4 := nativeDimensions.2.symm.trans
    ((congrArg (fun pp => pp.width.val) allocated).trans
      (ConstructedGoldRoleSourceDescriptors.source_width bundle stage original))
  have guarded := NativeSharedLookupGuard.guard_spec _ _ _ _ _ (O).guarded
  have built := guarded.query
  rw [(O).width,width,sourceDimension] at built
  obtain ⟨value,projected⟩ := NativeTerminalProjectionReceipts.job_projection job column
  have projectedFour : NativeGoldPostMap.project 4 lookup.body.terminal.pulled.post
      (List.ofFn (job.view.inputs column)) = some value :=
    (congrArg (fun n => NativeGoldPostMap.project n lookup.body.terminal.pulled.post
      (List.ofFn (job.view.inputs column))) width).symm.trans projected
  obtain ⟨row,rowAt,rowEq⟩ := job.opening column
  rw [←rowEq] at projectedFour
  obtain ⟨receipt,associated⟩ := LookupSourceParameterAssociation.associated_no_bad ctx chooseHelper chooseBatch memory
    world lookup progress after executed slot (job.used column) dummy history truthful observed noBad
  obtain ⟨member,sameParameters,sameRoot,_,_,batchIndex,received,inserted,receivedAt,queryAt,valueAt,matched,_⟩ := associated
  have receivedEq : received = row := Option.some.inj (receivedAt.symm.trans rowAt)
  rw [receivedEq] at matched
  have converted := (NativeGoldLookupVerification.prepare_spec _ lookup
    (NativeGoldLookupVerification.program_batches_origin ctx chooseHelper chooseBatch memory world lookup progress
      (.verification (.done after)) executed).1).2
  let terminal : Terminal bundle stage receipt.work :=
    ⟨batchIndex,lookup.body.terminal.point,lookup.body.terminal.pulled,built,lookup.query,converted,
      queryAt,inserted,row,valueAt,matched,value,projectedFour⟩
  exact ⟨receipt,member,sameParameters.trans allocated,sameRoot,terminal,rfl,rfl,rowAt,rowEq⟩

/-- The result retains an actual execution origin and covers every native
job and original source column, rather than requiring a job certificate. -/
def Terminals : Prop :=
  ∃ actual : LookupExecutionOrigin.Origin NativeGoldBlockCode.description.row ctx.registry ctx.helper
      ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world lookup.body,
    ∀ index : Fin actual.ready.jobs.length, ∃ job : LookupExecutionJob.Job actual index,
      ∀ column : Fin ((actual.ready.jobs.get index).tag.request.columns),
        Recovered bundle stage ctx lookup after (job.slots.slot column) (List.ofFn (job.view.inputs column))

include executed

theorem all_terminals_or_bad (dummy : Digest) (history : List Observation)
    (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program ctx chooseHelper chooseBatch memory) world).run.2.Sublist history) :
    Terminals bundle stage ctx world lookup after ∨ NativeRootFamilyLifetime.Bad dummy history := by
  classical
  by_cases bad : NativeRootFamilyLifetime.Bad dummy history
  · exact Or.inr bad
  left
  refine ⟨O,?_⟩
  intro index
  obtain ⟨job⟩ := LookupExecutionJob.recover O index
  exact ⟨job,fun column => source_terminal_no_bad bundle stage ctx chooseHelper chooseBatch memory world
    lookup progress after executed original roles dummy history truthful observed index job column bad⟩

end
noncomputable section

theorem radix {A Memory : Type} (bundle : Bundle) (stage : Stage) (original : Original stage)
    (dummy : Digest) (program : OracleProgram.Program A) (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : InputIndexedOracle.World) (reached : NativeGoldRadixProgram.Reached Memory)
    (result : NativeGoldLookupVerification.Outcome Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (computed : (OracleProgram.run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after)
    (observed : (OracleProgram.run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist
      (OracleProgram.run program world).run.2)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle stage)) :
    Terminals bundle stage (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared after.batches ∨
      NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2 := by
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have phase : (OracleProgram.run (NativeGoldLookupVerification.program (NativeGoldRadixProgram.lookupContext ctx reached)
      single batch reached.linear.memory) world).run.1.phase = .batches after.prepared after.sources (.verification (.done after.batches)) := by
    rw [actual.2.2.2.2.2]
    exact NativeGoldRadixProgram.completion_spec result after finished
  exact all_terminals_or_bad bundle stage (NativeGoldRadixProgram.lookupContext ctx reached) single batch reached.linear.memory world
    after.prepared after.sources after.batches phase original roles dummy (OracleProgram.run program world).run.2
    ((OracleProgram.run_replay program).truthful world)
    ((NativeGoldRadixFirstRead.lookup_log ctx single batch memory world reached result computed).trans observed)

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals
