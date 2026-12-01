module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeScalarOpening
public import FormalProof4FHE.HasteBoots.NativeTerminalProjectionReceipts
public import FormalProof4FHE.HasteBoots.LookupSourceParameterAssociation
public import FormalProof4FHE.HasteBoots.SourceOpeningObligationLifetime
public import FormalProof4FHE.HasteBoots.CollectedBatchFramingRecovery
public import FormalProof4FHE.HasteBoots.OpeningReceiptProofSource
@[expose] public section

/-! Recover scalar-source terminal receipts from the actual complete native
lookup caller. Source aliases share one complete-history hash bad event;
raw post-map success, original query/value indices and allocated parameter
association are conclusions, not caller-supplied semantic certificates. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldNativeScalarSource (Original)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeGoldExtensionArithmetic (Word)
open ConstructedGoldNativeScalarOpening (Terminal)
noncomputable section

variable {Memory : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    (chooseHelper : NativeGoldPcsProgram.Scheduler Memory) (chooseBatch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : InputIndexedOracle.World)
    (lookup : NativeGoldLookupVerification.Prepared Memory) (progress : NativeSharedSourceClaims.Progress)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (OracleProgram.run (NativeGoldLookupVerification.program
      (ConstructedGoldNativeLookupContext.context bundle stage roots template) chooseHelper chooseBatch memory) world).run.1.phase =
        .batches lookup progress (.verification (.done after)))

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template

/-- The body origin is recovered from the actual completed caller. -/
def origin : LookupExecutionOrigin.Origin NativeGoldBlockCode.description.row (Ctx).registry (Ctx).helper
    (Ctx).parent (Ctx).requests (Ctx).proof (Ctx).lookupFuel (Ctx).equalityFuel (Ctx).scalarFuel world lookup.body :=
  Classical.choice (LookupExecutionOrigin.recover NativeGoldBlockCode.description.row (Ctx).registry (Ctx).helper
    (Ctx).parent (Ctx).requests (Ctx).proof (Ctx).lookupFuel (Ctx).equalityFuel (Ctx).scalarFuel world lookup.body
    (NativeGoldLookupSourceInvariant.prepared_native Ctx chooseHelper memory world lookup
      (NativeGoldLookupVerification.program_batches_origin Ctx chooseHelper chooseBatch memory world lookup progress
        (.verification (.done after)) executed).1))

local notation "O" => origin bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed

/-- A recovered terminal keeps the actual original source row and both caller
query payloads, plus the first-original receipt owner's parameter/root data. -/
def Recovered (slot : Fin (Ctx).registry.val.length) (expectedRow : List NativeFieldRepresentation.GoldWord) : Prop :=
  ∃ receipt : NativeDeferredBatchVerification.Receipt Memory,
    receipt ∈ after.receipts ∧ receipt.call.oracle.parameters = parameters bundle stage ∧
    receipt.call.oracle.root = ((Ctx).registry.val.get slot).root ∧
    ∃ terminal : Terminal bundle stage receipt.work,
      terminal.rawPoint = lookup.body.terminal.point ∧ terminal.rawQuery = lookup.body.terminal.pulled ∧
      (Ctx).proof.sources.val[slot.val]? = some terminal.received ∧ terminal.received.val = expectedRow

variable (original : Original stage)
include original

theorem source_terminal_no_bad (dummy : Digest) (history : List Observation)
    (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program Ctx chooseHelper chooseBatch memory) world).run.2.Sublist history)
    (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index)
    (column : Fin ((O).ready.jobs.get index).tag.request.columns)
    (noBad : ¬NativeRootFamilyLifetime.Bad dummy history) :
    Recovered bundle stage roots template lookup after (job.slots.slot column) (List.ofFn (job.view.inputs column)) := by
  let slot := job.slots.slot column
  have nativeDimensions := (O).registry_dimensions slot
  have allocated := ConstructedGoldNativeLookupContext.registry_parameters bundle stage roots slot
  have sourceDimension : lookup.body.sourceVariables = (parameters bundle stage).numVariables.val :=
    nativeDimensions.1.symm.trans (congrArg (fun p => p.numVariables.val) allocated)
  have width : 3+(O).padding = 4 := nativeDimensions.2.symm.trans
    (ConstructedGoldNativeLookupContext.source_width bundle stage original roots slot)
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
  obtain ⟨receipt,associated⟩ := LookupSourceParameterAssociation.associated_no_bad Ctx chooseHelper chooseBatch memory
    world lookup progress after executed slot (job.used column) dummy history truthful observed noBad
  obtain ⟨member,sameParameters,sameRoot,_,_,batchIndex,received,inserted,receivedAt,queryAt,valueAt,matched,_⟩ := associated
  have receivedEq : received = row := Option.some.inj (receivedAt.symm.trans rowAt)
  rw [receivedEq] at matched
  have converted := (NativeGoldLookupVerification.prepare_spec _ lookup
    (NativeGoldLookupVerification.program_batches_origin Ctx chooseHelper chooseBatch memory world lookup progress
      (.verification (.done after)) executed).1).2
  let terminal : Terminal bundle stage receipt.work :=
    ⟨batchIndex,lookup.body.terminal.point,lookup.body.terminal.pulled,built,lookup.query,converted,
      queryAt,inserted,row,valueAt,matched,value,projectedFour⟩
  exact ⟨receipt,member,sameParameters.trans allocated,sameRoot,terminal,rfl,rfl,rowAt,rowEq⟩

/-- One original recovered job at every native ordinal supplies all of its
source terminal receipts. The single shared hash bad event covers every
ordinal, original column, source root and later alias simultaneously. -/
theorem all_terminals_or_bad (dummy : Digest) (history : List Observation)
    (truthful : ObservationReplay.Agrees world history)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program Ctx chooseHelper chooseBatch memory) world).run.2.Sublist history) :
    (∀ index : Fin (O).ready.jobs.length, ∃ job : LookupExecutionJob.Job O index,
      ∀ column : Fin ((O).ready.jobs.get index).tag.request.columns,
        Recovered bundle stage roots template lookup after (job.slots.slot column) (List.ofFn (job.view.inputs column))) ∨
      NativeRootFamilyLifetime.Bad dummy history := by
  classical
  by_cases bad : NativeRootFamilyLifetime.Bad dummy history
  · exact Or.inr bad
  · left
    intro index
    obtain ⟨job⟩ := LookupExecutionJob.recover O index
    exact ⟨job,fun column => source_terminal_no_bad bundle stage roots template chooseHelper chooseBatch memory world
      lookup progress after executed original dummy history truthful observed index job column bad⟩

def ScalarOutcome {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (receipt : NativeDeferredBatchVerification.Receipt Memory) (terminal : Terminal bundle stage receipt.work) : Prop :=
  NativeFieldWire.goldExtensionValue terminal.output =
    ExtensionQuery.evaluate _ terminal.pointValue
      (ConstructedGoldNativeScalarSource.scalar bundle stage original dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) receipt.call.oracle.root
        (OracleProgram.run program world).run.2) ∨
  AcceptedBatchAdaptiveCoverage.Covered program world dummy
    (ConstructedGoldNativeOpening.context bundle stage (receipt.call.context (Ctx).tables (Ctx).fieldFuel receipt.before))
    (ConstructedGoldNativeOpening.origin bundle stage (receipt.call.context (Ctx).tables (Ctx).fieldFuel receipt.before))
    (ConstructedGoldArithmeticCalibration.role stage)

def Verified {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (slot : Fin (Ctx).registry.val.length) (expectedRow : List NativeFieldRepresentation.GoldWord) : Prop :=
  ∃ receipt : NativeDeferredBatchVerification.Receipt Memory,
    receipt ∈ after.receipts ∧ receipt.call.oracle.parameters = parameters bundle stage ∧
    receipt.call.oracle.root = ((Ctx).registry.val.get slot).root ∧
    ∃ terminal : Terminal bundle stage receipt.work,
      terminal.rawPoint = lookup.body.terminal.point ∧ terminal.rawQuery = lookup.body.terminal.pulled ∧
      (Ctx).proof.sources.val[slot.val]? = some terminal.received ∧ terminal.received.val = expectedRow ∧
      ScalarOutcome bundle stage roots template world original program dummy receipt terminal

/-- Actual native receipt execution supplies acceptance, preparation and
challenge parsing. Only serialization/framing domains remain explicit here;
no terminal, decoder, source association or acceptance certificate is input. -/
theorem source_truth_or_covered {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program Ctx chooseHelper chooseBatch memory) world).run.2.Sublist
      (OracleProgram.run program world).run.2)
    (framed : ∀ receipt ∈ after.receipts,
      NativeGoldBatchSourceRisk.Framed (receipt.call.context (Ctx).tables (Ctx).fieldFuel receipt.before))
    (responseFits : ∀ receipt ∈ after.receipts,
      (NativeGoldBatchResponseBinding.payload receipt.call.opening).length < TranscriptFrame.lengthLimit)
    (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index)
    (column : Fin ((O).ready.jobs.get index).tag.request.columns)
    (noBad : ¬NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2) :
    Verified bundle stage roots template world lookup after original program dummy
      (job.slots.slot column) (List.ofFn (job.view.inputs column)) := by
  have truthful := (OracleProgram.run_replay program).truthful world
  obtain ⟨receipt,member,sameParameters,sameRoot,terminal,pointEq,queryEq,receivedAt,rowEq⟩ :=
    source_terminal_no_bad bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed
      original dummy (OracleProgram.run program world).run.2 truthful observed index job column noBad
  let candidate := receipt.call.context (Ctx).tables (Ctx).fieldFuel receipt.before
  have borrowed : ConstructedGoldNativeOpening.context bundle stage candidate = candidate := by
    unfold ConstructedGoldNativeOpening.context
    rw [←sameParameters]
    rfl
  have preparation := SourceOpeningObligationLifetime.preparation Ctx chooseHelper chooseBatch memory world lookup progress
    (.done after) executed receipt member
  have nativeAccepted := SourceOpeningLifetimeWitness.accepted Ctx chooseHelper chooseBatch memory world lookup progress (.done after)
    executed receipt member (framed receipt member) (OracleProgram.run program world).run.2 observed
  obtain ⟨before,parent,valid,fits⟩ := framed receipt member
  obtain ⟨contextDigest,_,parsed,_,_⟩ := NativeGoldBatchPreparedChallenge.prepared_link candidate world receipt.work preparation
    before parent valid fits (responseFits receipt member)
  have preparedTarget : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
      (ConstructedGoldNativeOpening.context bundle stage candidate)) world).run.1 = .prepared receipt.work := by
    rw [borrowed]
    exact preparation
  have acceptedTarget : NativeGoldBatchAnySourceRisk.Accepted world (OracleProgram.run program world).run.2
      (ConstructedGoldNativeOpening.context bundle stage candidate) chooseBatch (Ctx).workerFuel receipt.memory receipt.work := by
    rw [borrowed]
    exact nativeAccepted
  have parsedTarget : NativeGoldBatchChallengeLink.parse (NativeGoldBatchColumnRequestLaw.input
      (ConstructedGoldNativeOpening.context bundle stage candidate) receipt.work world) =
        some (NativeGoldBatchPreparedChallenge.recovered candidate world receipt.work before contextDigest) := by
    rw [borrowed]
    exact parsed
  have covered := ConstructedGoldNativeScalarOpening.terminal_truth_or_covered bundle stage original candidate program dummy world
    receipt.work preparedTarget terminal chooseBatch (Ctx).workerFuel receipt.memory _ parsedTarget
    (responseFits receipt member) acceptedTarget
  exact ⟨receipt,member,sameParameters,sameRoot,terminal,pointEq,queryEq,receivedAt,rowEq,covered⟩

/-- The same complete caller and one shared hash bad event cover all original
source scalar terminals, including every aliased original occurrence. -/
theorem all_truth_or_covered_or_bad {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program Ctx chooseHelper chooseBatch memory) world).run.2.Sublist
      (OracleProgram.run program world).run.2)
    (framed : ∀ receipt ∈ after.receipts,
      NativeGoldBatchSourceRisk.Framed (receipt.call.context (Ctx).tables (Ctx).fieldFuel receipt.before))
    (responseFits : ∀ receipt ∈ after.receipts,
      (NativeGoldBatchResponseBinding.payload receipt.call.opening).length < TranscriptFrame.lengthLimit) :
    (∀ index : Fin (O).ready.jobs.length, ∃ job : LookupExecutionJob.Job O index,
      ∀ column : Fin ((O).ready.jobs.get index).tag.request.columns,
        Verified bundle stage roots template world lookup after original program dummy
          (job.slots.slot column) (List.ofFn (job.view.inputs column))) ∨
      NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2 := by
  classical
  by_cases bad : NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2
  · exact Or.inr bad
  · left
    intro index
    obtain ⟨job⟩ := LookupExecutionJob.recover O index
    exact ⟨job,fun column => source_truth_or_covered bundle stage roots template chooseHelper chooseBatch memory world
      lookup progress after executed original program dummy observed framed responseFits index job column bad⟩

/-- Serialized caller domains and the retained allocation derive all future
receipt framing and response-size obligations. No per-receipt domain or
acceptance certificates are supplied to the complete caller bridge. -/
theorem all_truth_or_covered_or_bad_of_domain {A : Type} (program : OracleProgram.Program A) (dummy : Digest)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program Ctx chooseHelper chooseBatch memory) world).run.2.Sublist
      (OracleProgram.run program world).run.2)
    (framed : NativeTranscriptFraming.Framed (Ctx).parent)
    (parentDomain : NativeLookupParentFraming.Domain (Ctx).registry.val (Ctx).requests)
    (registryFits : ∀ sources : Vector NativeCanonicalLookupWire.Source,
      (OracleProgram.run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row (Ctx).registry.val) world).run.1 = some sources.val →
        (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit)
    (proofDomain : SharedProofSerializationDomain.Domain (Ctx).proof) :
    (∀ index : Fin (O).ready.jobs.length, ∃ job : LookupExecutionJob.Job O index,
      ∀ column : Fin ((O).ready.jobs.get index).tag.request.columns,
        Verified bundle stage roots template world lookup after original program dummy
          (job.slots.slot column) (List.ofFn (job.view.inputs column))) ∨
      NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2 := by
  have helperWidth : (Ctx).helper.width.val ≤ 4 := by
    exact (le_of_eq (ConstructedGoldNativeLookupContext.helper_widths bundle stage).1).trans (by decide)
  have sourceSmall := ConstructedGoldNativeLookupContext.registry_small bundle stage original roots
  have receiptFraming := (CollectedBatchFramingRecovery.receipts_framed Ctx chooseHelper chooseBatch memory world
    lookup progress after executed helperWidth sourceSmall framed parentDomain registryFits proofDomain).2
  have responseFits := OpeningReceiptProofSource.source_response_fits Ctx chooseHelper chooseBatch memory world
    lookup progress after executed proofDomain
  exact all_truth_or_covered_or_bad bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed
    original program dummy observed receiptFraming responseFits

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts
