module
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLookupReceiptFrames
public import FormalProof4FHE.HasteBoots.ConstructedGoldClassicalLinearStoppingBound
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork
@[expose] public section

/-! Serialization domain of the shared lookup proof of a completed native
lookup verification, derived from the verifier's own checks.

Claimed: `lookup` gives `SharedProofSerializationDomain.Domain ctx.proof` for
any completed `NativeGoldLookupVerification.program` run with small requests,
at most `2^20` jobs and width/arity bounds on the registry and helper
parameters. Every source and helper opening packet of the proof is the
opening of an accepted receipt (`done_openings`, `calls_openings`), and the
scalar proof has the shape of the statement (`algebra_length`). `standard`
instantiates this at the final radix lookup of an accepted standard-entry
run.

Added hypothesis of `standard`: `ctx.switchingRepetitions.val ≤ 2^14`. It
bounds the job count by `64*2^14 = 2^20` and is used for `rootsFit`,
`algebraFits` and `terminalFits`. The other four fields do not use it.

Not claimed: any bound without the repetition budget; any statement about the
blind-rotation lookups; correspondence with a native deserializer. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupProofDomain
open ConstructedGoldClassicalKeySwitchEntry (Prefix nativeContext)
open ConstructedGoldClassicalStandardEntry (original)
open NativeGoldRadixProgram (lookupContext)
open NativeGoldKeySwitchExtraction (Work)
open NativeGoldRelationOpenings (Progress)
open NativeGoldHelperVerification (Context)
open NativeScalarBatchWire (Info Message)
open NativeScalarBatchPreflight (Instance FitsInfo)
open NativeLookupScalarCheckedFrames (repetitions)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem message_size (message : Message) (width : message.evaluations.val.length ≤ 5) :
    (NativeScalarBatchWire.messageCodec.encode message).length ≤ 149 := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeFieldWire.goldExtension message.evaluations.val 28
    (fun value _ => CheckedScalarStatementSize.gold_length value)
  have header := NativeUsizeMessage.encode_length (⟨message.evaluations.val.length,message.evaluations.property⟩ : Usize)
  rw [NativeScalarBatchWire.message_encode,List.length_append]
  change (NativePrefixCodec.usize.encode ⟨message.evaluations.val.length,message.evaluations.property⟩).length ≤ 9 at header
  omega

private theorem instance_size (info : Info) (certificate : Instance) (fits : FitsInfo info certificate)
    (degree : info.maxMultiplicands.val ≤ 4) (arity : info.numVariables.val < 64) :
    (ScalarProofFraming.instanceCodec.encode certificate).length ≤ 9+149*63 := by
  have body := CheckedPcsMetadataSize.flatMap_length_le NativeScalarBatchWire.messageCodec.encode certificate.val 149
    (fun message member => message_size message (by rw [fits.2.2 message member]; omega))
  have header := NativeUsizeMessage.encode_length (⟨certificate.val.length,certificate.property⟩ : Usize)
  have count : certificate.val.length ≤ 63 := by rw [fits.1]; omega
  have total := Nat.mul_le_mul_left 149 count
  change (NativeUsizeMessage.encode ⟨certificate.val.length,certificate.property⟩ ++
    certificate.val.flatMap NativeScalarBatchWire.messageCodec.encode).length ≤ _
  rw [List.length_append]
  omega

private theorem instances_size {infos : List Info} {instances : List Instance}
    (shapes : List.Forall₂ FitsInfo infos instances)
    (small : ∀ info ∈ infos, info.maxMultiplicands.val ≤ 4 ∧ info.numVariables.val < 64) :
    ∀ certificate ∈ instances, (ScalarProofFraming.instanceCodec.encode certificate).length ≤ 9+149*63 := by
  induction shapes with
  | nil => simp
  | @cons info certificate infos instances fits tail ih =>
      intro value member
      rcases List.mem_cons.mp member with same | later
      · subst value
        exact instance_size info certificate fits (small info List.mem_cons_self).1 (small info List.mem_cons_self).2
      · exact ih (fun info member => small info (List.mem_cons_of_mem _ member)) value later

/-- A scalar proof with the shape of a small statement has a bounded canonical encoding. -/
theorem algebra_length (statement : NativeScalarBatchWire.Statement) (proof : NativeScalarBatchPreflight.Proof)
    (small : NativeScalarCheckedFrameBounds.Small statement)
    (checked : NativeScalarBatchPreflight.proofShape statement proof = true) :
    (ScalarProofFraming.proofCodec.encode proof).length ≤ 9+(9+149*63)*2^21 := by
  have shapes := (NativeScalarBatchPreflight.proofShape_iff statement proof).mp checked
  have body := CheckedPcsMetadataSize.flatMap_length_le ScalarProofFraming.instanceCodec.encode proof.val (9+149*63)
    (instances_size shapes small.2)
  have header := NativeUsizeMessage.encode_length (⟨proof.val.length,proof.property⟩ : Usize)
  have count : proof.val.length ≤ 2^21 := shapes.length_eq.symm.le.trans small.1
  have total := Nat.mul_le_mul_left (9+149*63) count
  change (NativeUsizeMessage.encode ⟨proof.val.length,proof.property⟩ ++
    proof.val.flatMap ScalarProofFraming.instanceCodec.encode).length ≤ _
  rw [List.length_append]
  omega

/-- A deferred batch loop that finishes has an accepted receipt for every opening packet. -/
theorem done_openings {Memory : Type} {tables : NativeGoldBlockCode.Tables} {registry : Vector (Oracle NativeGoldBlockCode.Stored)}
    {state : NativeDeferredOpeningBatch.State} {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory}
    {workerFuel : ℕ} {world : World} {groups : List (Fin (NativeSourceRegistry.groupCount state.sources))}
    {openings : List Opening} {before : NativeDeferredBatchVerification.Progress Memory}
    {result : NativeDeferredBatchVerification.Result Memory} {log : List NativeTranscript.Observation}
    (trace : NativeDeferredBatchVerification.Trace tables registry state fieldFuel choose workerFuel world groups openings before result log) :
    ∀ after, result = .done after → (∀ receipt ∈ before.receipts, receipt ∈ after.receipts) ∧
      ∀ opening ∈ openings, ∃ receipt ∈ after.receipts, receipt.call.opening = opening := by
  induction trace with
  | done before =>
      intro after same
      cases same
      exact ⟨fun receipt member => member,fun opening member => by cases member⟩
  | packets groups openings before mismatch => intro after same; cases same
  | index group rest opening openings before missing => intro after same; cases same
  | stopped group rest opening openings before planned outcome log computed executed failed => intro after same; cases same
  | passed group rest opening openings before after planned outcome log result later computed executed advanced tail ih =>
      intro final same
      obtain ⟨kept,found⟩ := ih final same
      obtain ⟨work,completion,next,_,_,recorded⟩ := NativeDeferredBatchVerification.advance_spec before planned outcome after advanced
      have spec := NativeDeferredBatchVerification.call_spec registry state group opening planned computed
      refine ⟨fun receipt member => kept receipt (by rw [recorded]; exact List.mem_append_left _ member),?_⟩
      intro value member
      rcases List.mem_cons.mp member with head | later
      · subst value
        exact ⟨_,kept _ (by rw [recorded]; exact List.mem_append_right _ List.mem_cons_self),spec.2.2.2.2.2⟩
      · exact found value later

/-- With enough roots and claimed rows, every helper opening packet is the opening of a planned call. -/
theorem calls_openings {S : Type} (query : NativeGoldPcsWire.Query) (roots : List NativeRootMessage.Digest)
    (claimed : List NativeLookupRequestWire.Row) (openings : List S)
    (rootCount : openings.length ≤ roots.length) (claimedCount : openings.length ≤ claimed.length) :
    ∀ opening ∈ openings, ∃ call ∈ NativeSharedLookupHelpers.calls query roots claimed openings, call.opening = opening := by
  have projected : (NativeSharedLookupHelpers.calls query roots claimed openings).map (fun call => call.opening) = openings := by
    unfold NativeSharedLookupHelpers.calls
    rw [List.map_map]
    exact List.map_snd_zip (by rw [List.length_zip]; omega)
  intro opening member
  rw [← projected] at member
  obtain ⟨call,present,same⟩ := List.mem_map.mp member
  exact ⟨call,present,same⟩

/-- The proof of a completed native lookup verification with small requests,
at most `2^20` jobs and bounded parameters is in the serialization domain. -/
theorem lookup {Memory : Type} (ctx : Context (Vector Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches prepared sources (.verification (.done after)))
    (requests : NativeLookupCheckedMessageBounds.Small ctx.requests) (budget : repetitions ctx.requests ≤ 2^20)
    (count : ctx.registry.val.length ≤ 2^21)
    (helper : ctx.helper.width.val ≤ 4 ∧ ctx.helper.numVariables.val ≤ 21)
    (registry : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21) :
    SharedProofSerializationDomain.Domain ctx.proof := by
  have actual := NativeGoldLookupVerification.program_batches_origin ctx single batch memory world prepared sources
    (.verification (.done after)) executed
  have same := (NativeGoldLookupVerification.prepare_spec _ prepared actual.1).1
  have erased := congrArg Prod.fst (NativeRegisteredLookup.helpers_erasure ctx single memory world)
  have native : (run (NativeGoldHelperVerification.program ctx single memory) world).run.1 =
      .helpers prepared.body prepared.plan (.done prepared.helpers) := by rw [← erased,same]
  have helpers := NativeGoldHelperVerification.helpers_origin ctx single memory world prepared.body prepared.plan
    (.done prepared.helpers) native
  have body := congrArg Prod.fst helpers.native
  change (run (NativeSharedLookupHelpers.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1.1 = some (.bound prepared.body) at body
  rw [NativeSharedLookupHelpers.run_protocol] at body
  obtain ⟨origin⟩ := LookupExecutionOrigin.recover NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests
    ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world prepared.body body
  have geometry := NativeSharedLookupHelpers.completed_geometry NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
    ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world prepared.body body
  have accepted : NativeSharedLookupProofShape.Accepted (ctx.registry.val.map Oracle.geometry)
      (ctx.requests.val.map NativeLookupRequestWire.Request.toModel) origin.geometry ctx.proof.helperOpenings.val.length ctx.proof.values := by
    simpa only [NativeSharedLookupParent.models_list] using NativeSharedLookupProofShape.check_spec _ _ _ _ _ origin.shape
  have packet := NativeLookupCheckedMessageBounds.packet_domain _ ctx.requests origin.geometry ctx.proof accepted requests
  have width : origin.geometry.geometry.2.val ≤ 4 := by
    obtain ⟨first,head,_,sameWidth,_⟩ := NativeSharedLookupPreflight.registry_geometry _ _ _ _ origin.preflight
    have member : first ∈ ctx.registry.val.map Oracle.geometry := by
      cases values : ctx.registry.val.map Oracle.geometry with
      | nil => rw [values] at head; cases head
      | cons value rest => rw [values] at head; cases Option.some.inj head; exact List.mem_cons_self
    obtain ⟨source,present,sourceGeometry⟩ := List.mem_map.mp member
    obtain ⟨slot,slotAt⟩ := List.mem_iff_get.mp present
    rw [sameWidth,← sourceGeometry,← slotAt]
    exact (registry slot).1
  refine ⟨NativeLookupScalarCheckedFrames.roots_fit origin budget,?_,packet.1,packet.2,?_,?_,?_⟩
  · obtain ⟨bound,_,checked,_⟩ := NativeSharedLookupBody.finished_preflight _ _ _ _ _ _ origin.scalar
    have shape := ((NativeScalarBatchPreflight.beginVerify_ok_iff _ bound _ _).mp checked).1
    exact lt_of_le_of_lt (algebra_length _ _ (NativeLookupScalarCheckedFrames.statement_small origin budget) shape)
      (by decide +kernel : 9+(9+149*63)*2^21 < TranscriptFrame.lengthLimit)
  · exact lt_of_le_of_lt (NativeLookupChildCheckedFraming.terminal_size origin budget count width)
      (by decide +kernel : 18+45*2^21+28*2^20 < TranscriptFrame.lengthLimit)
  · intro opening member
    have counts := fun group => (SourceClaimGroupCardinality.collected_group_le_one ctx single batch memory world prepared sources
      after executed group).trans (by decide +kernel : 1 ≤ 2^21)
    have domains := NativeDeferredBatchReceiptDomains.program (NativeGoldLookupVerification.batchContext ctx sources)
      batch prepared.helpers.memory world (.done after) actual.2.2.1 registry counts
    have trace := (NativeDeferredBatchVerification.program_trace (NativeGoldLookupVerification.batchContext ctx sources)
      batch prepared.helpers.memory world (.done after) actual.2.2.1).2
    obtain ⟨receipt,present,sameOpening⟩ := (done_openings trace after rfl).2 opening member
    rw [← sameOpening]
    exact (domains receipt present).2
  · intro opening member
    have claimed : prepared.plan.values.val.length = ctx.proof.helpers.val.length := by
      rw [helpers.spec.vectors]
      exact List.length_map _
    obtain ⟨call,planned,sameOpening⟩ := calls_openings prepared.plan.query ctx.proof.roots.val prepared.plan.values.val
      ctx.proof.helperOpenings.val (by rw [geometry.2.2.2.2]) (by rw [claimed,geometry.2.2.2.1,geometry.2.2.2.2]) opening member
    rw [← helpers.spec.ordered,← (NativeGoldHelperVerification.helpers_order ctx single memory world prepared.body prepared.plan
      prepared.helpers native).1] at planned
    obtain ⟨receipt,present,sameCall⟩ := List.mem_map.mp planned
    have checked := (NativeGoldHelperVerification.helpers_receipts ctx single memory world prepared.body prepared.plan
      (.done prepared.helpers) native receipt present).1
    have started := (NativeGoldPcsProgram.completed_origin
      (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call) single ctx.workerFuel
      receipt.memory world receipt.work receipt.completion checked.1).prepared
    have domain := NativeGoldPcsCheckedFrames.prepared_domain
      (NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel receipt.before receipt.call) world receipt.work started
      helper.1 helper.2
    rw [← sameOpening,← sameCall]
    exact domain.2

/-- The comparison proof of the final radix lookup of an accepted
standard-entry run is in the serialization domain, when the switching
repetition count is at most `2^14`. -/
theorem standard {Memory : Type} (ctx : ConstructedGoldClassicalStandardEntry.Context Memory) (memory : Memory) (world : World)
    (prior : Prefix Memory) (reached : NativeGoldKeySwitchProgram.Reached Memory) (work : Work) (progress : Progress Memory)
    (computed : (run (ConstructedGoldClassicalStandardEntry.program ctx memory) world).run.1 =
      .verification prior (.verification reached (.verification work (.done progress))))
    (budget : ctx.switchingRepetitions.val ≤ 2^14) :
    SharedProofSerializationDomain.Domain (lookupContext reached.context reached.radix).proof := by
  have keySwitch := ConstructedGoldClassicalKeySwitchEntry.program_origin (original ctx) memory world prior _ computed
  have native := NativeGoldKeySwitchProgram.program_origin (nativeContext (original ctx) prior) ctx.single ctx.batch
    prior.progress.memory world reached _ keySwitch.2
  have context := NativeGoldKeySwitchProgram.radixContext_spec (nativeContext (original ctx) prior) reached.product reached.context native.context
  have config := NativeGoldKeySwitchLookupFrames.original_config (nativeContext (original ctx) prior) reached.product reached.context native.context
  have radix := NativeGoldRadixProgram.program_origin reached.context ctx.single ctx.batch reached.product.progress.memory world
    reached.radix reached.lookup native.radix
  have bound := NativeGoldRadixBinding.binding_origin reached.context.parent reached.context.input world reached.radix.bound radix.1
  have geometry := NativeGoldRadixBinding.geometry_spec reached.context.input reached.radix.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec reached.context.input reached.radix.bound reached.context.proof.borrowRoots
    reached.radix.assembly radix.2.1
  have bits : reached.context.input.config.bits.val ≤ 20 := by
    rw [(ConstructedGoldClassicalLinearStoppingBound.canonical ctx memory world prior reached work progress computed).2]
    decide +kernel
  have repeated : reached.context.input.config.repetitions.val ≤ 2^14 := by
    rw [config.2.2]
    exact budget
  have source : reached.context.input.source.parameters.width.val ≤ 4 ∧ reached.context.input.source.parameters.numVariables.val ≤ 21 := by
    rw [context.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width (original ctx).monomial.accumulator.radix.ntt.bundle (NativeGoldPbsParameters.stages 14),
      ClassicalGoldParameterBounds.stage_arity (original ctx).monomial.accumulator.radix.ntt.bundle (NativeGoldPbsParameters.stages 14)⟩
  have helper : reached.context.input.helper.width.val ≤ 4 ∧ reached.context.input.helper.numVariables.val ≤ 21 := by
    rw [context.2.2.2.2.1]
    exact ⟨ClassicalGoldParameterBounds.stage_width (original ctx).monomial.accumulator.radix.ntt.bundle (NativeGoldPbsParameters.stages 16),
      ClassicalGoldParameterBounds.stage_arity (original ctx).monomial.accumulator.radix.ntt.bundle (NativeGoldPbsParameters.stages 16)⟩
  have count : reached.radix.assembly.registry.val.length ≤ 2^21 := by
    rw [assembled.2.2.2.1,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have registry : ∀ slot : Fin reached.radix.assembly.registry.val.length,
      (reached.radix.assembly.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (reached.radix.assembly.registry.val.get slot).parameters.numVariables.val ≤ 21 := by
    intro slot
    let value := reached.radix.assembly.registry.val.get slot
    have member : value ∈ reached.radix.assembly.registry.val := List.get_mem reached.radix.assembly.registry.val slot
    change value.parameters.width.val ≤ 4 ∧ value.parameters.numVariables.val ≤ 21
    rw [assembled.2.2.2.1] at member
    rcases List.mem_append.mp member with digit | borrow
    · have same := geometry.2.2.2.2.2 _ digit
      rw [same.1,same.2]
      exact source
    · rw [assembled.2.1] at borrow
      obtain ⟨root,_,same⟩ := List.mem_map.mp borrow
      rw [← same]
      change reached.context.input.borrow.width.val ≤ 4 ∧ reached.context.input.borrow.numVariables.val ≤ 21
      rw [geometry.2.2.2.1,geometry.2.2.2.2.1]
      exact source
  have small := NativeGoldRadixFullExtension.requests_small_bounded reached.context.input.config reached.radix.requests radix.2.2.2.2.1 bits
  have jobs := NativeGoldRadixChildFrames.requests_repetitions reached.context.input.config reached.radix.requests radix.2.2.2.2.1
  have phase := (congrArg NativeGoldLookupVerification.Outcome.phase radix.2.2.2.2.2).trans
    (NativeGoldRadixProgram.completion_spec reached.lookup reached.completed native.completed)
  exact lookup (lookupContext reached.context reached.radix) ctx.single ctx.batch reached.radix.linear.memory world
    reached.completed.prepared reached.completed.sources reached.completed.batches phase small (by change repetitions reached.radix.requests ≤ 2^20; omega)
    count helper registry

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsLookupProofDomain
