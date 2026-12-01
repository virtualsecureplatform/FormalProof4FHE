module
public import FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarTerminals
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames
@[expose] public section

/-! Actual scalar terminals equal the allocated public-history decoder value,
or the same actual batch context has existing causal PCS coverage. -/
namespace FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldNativeScalarSource (Original)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open ConstructedGoldNativeScalarOpening (Terminal)
noncomputable section

def actualOrigin (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context)
    (same : runtime.parameters = parameters bundle stage) : CacheBackedCodeOrigin.Origin runtime :=
  let original := ConstructedGoldNativeOpening.origin bundle stage runtime
  ⟨original.request,original.config,original.reachable,original.result,original.finished,
    original.retained.trans (congrArg (fun pp => pp.code) same).symm⟩

theorem actualOrigin_data (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context)
    (same : runtime.parameters = parameters bundle stage) :
    (actualOrigin bundle stage runtime same).request = (ClassicalGoldRoleBundle.entry bundle (ClassicalGoldRoleBundle.roleIndex stage)).request ∧
      (actualOrigin bundle stage runtime same).config = (ClassicalGoldRoleBundle.entry bundle (ClassicalGoldRoleBundle.roleIndex stage)).config := ⟨rfl,rfl⟩

def Covered {A : Type} (bundle : Bundle) (stage : Stage) (program : OracleProgram.Program A)
    (world : InputIndexedOracle.World) (dummy : Digest) (runtime : NativeGoldBatchPcsProgram.Context) : Prop :=
  ∃ same : runtime.parameters = parameters bundle stage,
    AcceptedBatchAdaptiveCoverage.Covered program world dummy runtime (actualOrigin bundle stage runtime same)
      (ConstructedGoldArithmeticCalibration.role stage)

variable {Memory : Type} (bundle : Bundle) (stage : Stage)
    (ctx : NativeGoldHelperVerification.Context (Vector Opening))
    (chooseHelper : NativeGoldPcsProgram.Scheduler Memory) (chooseBatch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : InputIndexedOracle.World)
    (lookup : NativeGoldLookupVerification.Prepared Memory) (progress : NativeSharedSourceClaims.Progress)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (OracleProgram.run (NativeGoldLookupVerification.program ctx chooseHelper chooseBatch memory) world).run.1.phase =
      .batches lookup progress (.verification (.done after)))
    (original : Original stage)
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform ctx.registry (parameters bundle stage))

local notation "O" => OriginalGoldLookupScalarTerminals.origin ctx chooseHelper chooseBatch memory world lookup progress after executed

def ScalarOutcome {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (receipt : NativeDeferredBatchVerification.Receipt Memory) (terminal : Terminal bundle stage receipt.work) : Prop :=
  NativeFieldWire.goldExtensionValue terminal.output =
    ExtensionQuery.evaluate _ terminal.pointValue
      (ConstructedGoldNativeScalarSource.scalar bundle stage original dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) receipt.call.oracle.root
        (OracleProgram.run program world).run.2) ∨
  Covered bundle stage program world dummy (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)

def Verified {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (slot : Fin ctx.registry.val.length) (expectedRow : List NativeFieldRepresentation.GoldWord) : Prop :=
  ∃ receipt : NativeDeferredBatchVerification.Receipt Memory,
    receipt ∈ after.receipts ∧ receipt.call.oracle.parameters = parameters bundle stage ∧
    receipt.call.oracle.root = (ctx.registry.val.get slot).root ∧
    ∃ terminal : Terminal bundle stage receipt.work,
      terminal.rawPoint = lookup.body.terminal.point ∧ terminal.rawQuery = lookup.body.terminal.pulled ∧
      ctx.proof.sources.val[slot.val]? = some terminal.received ∧ terminal.received.val = expectedRow ∧
      ScalarOutcome bundle stage ctx world original program dummy receipt terminal

include executed roles

/-- Actual native receipt execution supplies acceptance, preparation and
challenge parsing. Only serialization/framing domains remain explicit here;
no terminal, decoder, source association or acceptance certificate is input. -/
theorem source_truth_or_covered {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program ctx chooseHelper chooseBatch memory) world).run.2.Sublist
      (OracleProgram.run program world).run.2)
    (frames : ConstructedGoldClassicalLookupReceiptFrames.Receipts ctx after)
    (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index)
    (column : Fin ((O).ready.jobs.get index).tag.request.columns)
    (noBad : ¬NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2) :
    Verified bundle stage ctx world lookup after original program dummy
      (job.slots.slot column) (List.ofFn (job.view.inputs column)) := by
  have framed := frames.1.2
  have responseFits : ∀ receipt ∈ after.receipts,
      (NativeGoldBatchResponseBinding.payload receipt.call.opening).length < TranscriptFrame.lengthLimit :=
    fun receipt member => (frames.2 receipt member).2
  have truthful := (OracleProgram.run_replay program).truthful world
  obtain ⟨receipt,member,sameParameters,sameRoot,terminal,pointEq,queryEq,receivedAt,rowEq⟩ :=
    OriginalGoldLookupScalarTerminals.source_terminal_no_bad bundle stage ctx chooseHelper chooseBatch memory world lookup progress after executed
      original roles dummy (OracleProgram.run program world).run.2 truthful observed index job column noBad
  let candidate := receipt.call.context ctx.tables ctx.fieldFuel receipt.before
  have borrowed : ConstructedGoldNativeOpening.context bundle stage candidate = candidate := by
    unfold ConstructedGoldNativeOpening.context
    rw [←sameParameters]
    rfl
  have preparation := SourceOpeningObligationLifetime.preparation ctx chooseHelper chooseBatch memory world lookup progress
    (.done after) executed receipt member
  have nativeAccepted := SourceOpeningLifetimeWitness.accepted ctx chooseHelper chooseBatch memory world lookup progress (.done after)
    executed receipt member (framed receipt member) (OracleProgram.run program world).run.2 observed
  obtain ⟨before,parent,valid,fits⟩ := framed receipt member
  obtain ⟨contextDigest,_,parsed,_,_⟩ := NativeGoldBatchPreparedChallenge.prepared_link candidate world receipt.work preparation
    before parent valid fits (responseFits receipt member)
  have preparedTarget : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
      (ConstructedGoldNativeOpening.context bundle stage candidate)) world).run.1 = .prepared receipt.work := by
    rw [borrowed]
    exact preparation
  have acceptedTarget : NativeGoldBatchAnySourceRisk.Accepted world (OracleProgram.run program world).run.2
      (ConstructedGoldNativeOpening.context bundle stage candidate) chooseBatch ctx.workerFuel receipt.memory receipt.work := by
    rw [borrowed]
    exact nativeAccepted
  have parsedTarget : NativeGoldBatchChallengeLink.parse (NativeGoldBatchColumnRequestLaw.input
      (ConstructedGoldNativeOpening.context bundle stage candidate) receipt.work world) =
        some (NativeGoldBatchPreparedChallenge.recovered candidate world receipt.work before contextDigest) := by
    rw [borrowed]
    exact parsed
  have covered := ConstructedGoldNativeScalarOpening.terminal_truth_or_covered bundle stage original candidate program dummy world
    receipt.work preparedTarget terminal chooseBatch ctx.workerFuel receipt.memory _ parsedTarget
    (responseFits receipt member) acceptedTarget
  have outcome : ScalarOutcome bundle stage ctx world original program dummy receipt terminal := by
    rcases covered with correct | failed
    · exact Or.inl correct
    right
    have actual : ∃ same : (ConstructedGoldNativeOpening.context bundle stage candidate).parameters = parameters bundle stage,
        AcceptedBatchAdaptiveCoverage.Covered program world dummy
          (ConstructedGoldNativeOpening.context bundle stage candidate)
          (actualOrigin bundle stage (ConstructedGoldNativeOpening.context bundle stage candidate) same)
          (ConstructedGoldArithmeticCalibration.role stage) := ⟨rfl,failed⟩
    rw [borrowed] at actual
    exact actual
  exact ⟨receipt,member,sameParameters,sameRoot,terminal,pointEq,queryEq,receivedAt,rowEq,outcome⟩

def Values {A : Type} (program : OracleProgram.Program A) (dummy : Digest) : Prop :=
  ∃ actual : LookupExecutionOrigin.Origin NativeGoldBlockCode.description.row ctx.registry ctx.helper
      ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world lookup.body,
    ∀ index : Fin actual.ready.jobs.length, ∃ job : LookupExecutionJob.Job actual index,
      ∀ column : Fin ((actual.ready.jobs.get index).tag.request.columns),
        Verified bundle stage ctx world lookup after original program dummy (job.slots.slot column) (List.ofFn (job.view.inputs column))

theorem all_values_or_bad {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program ctx chooseHelper chooseBatch memory) world).run.2.Sublist
      (OracleProgram.run program world).run.2)
    (frames : ConstructedGoldClassicalLookupReceiptFrames.Receipts ctx after) :
    Values bundle stage ctx world lookup after original program dummy ∨
      NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2 := by
  classical
  by_cases bad : NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2
  · exact Or.inr bad
  left
  refine ⟨O,?_⟩
  intro index
  obtain ⟨job⟩ := LookupExecutionJob.recover O index
  exact ⟨job,fun column => source_truth_or_covered bundle stage ctx chooseHelper chooseBatch memory world lookup progress after executed
    original roles program dummy observed frames index job column bad⟩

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
    (roles : ConstructedGoldClassicalLookupSourceRoles.Uniform reached.assembly.registry (parameters bundle stage))
    (frames : ConstructedGoldClassicalLookupReceiptFrames.Receipts (NativeGoldRadixProgram.lookupContext ctx reached) after.batches) :
    Values bundle stage (NativeGoldRadixProgram.lookupContext ctx reached) world after.prepared after.batches original program dummy ∨
      NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2 := by
  have actual := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have phase : (OracleProgram.run (NativeGoldLookupVerification.program (NativeGoldRadixProgram.lookupContext ctx reached)
      single batch reached.linear.memory) world).run.1.phase = .batches after.prepared after.sources (.verification (.done after.batches)) := by
    rw [actual.2.2.2.2.2]
    exact NativeGoldRadixProgram.completion_spec result after finished
  exact all_values_or_bad bundle stage (NativeGoldRadixProgram.lookupContext ctx reached) single batch reached.linear.memory world
    after.prepared after.sources after.batches phase original roles program dummy
    ((NativeGoldRadixFirstRead.lookup_log ctx single batch memory world reached result computed).trans observed) frames

end
end FormalProof4FHE.HasteBoots.OriginalGoldLookupScalarValues
