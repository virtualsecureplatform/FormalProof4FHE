module
public import FormalProof4FHE.HasteBoots.NativeLookupCheckedMessageBounds
public import FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension
public import FormalProof4FHE.HasteBoots.SourceClaimGroupCardinality
@[expose] public section

/-! Actual lookup launch checks bound original multiplicity frames. The
retained parent extends through child finishing, original helpers, source
claims and deferred batches. Internal scalar-child framing is separate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension
open NativePrefixCodec (Vector)
open NativeLookupRequestWire (Request)
open NativeSharedLookupParent (Oracle)
open NativeBrakedownContext (Parameters RowDescription)
open NativeGoldBlockCode (Stored)
open NativeGoldHelperVerification (Context)
open NativeGoldLookupVerification (Prepared)
open NativeGoldBatchOpening (Opening)
open NativeTranscript (Transcript)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

private theorem protocol_domain {C S B : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : NativeSharedLookupBody.Bound)
    (executed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (small : NativeLookupCheckedMessageBounds.Small requests) (count : registry.val.length ≤ 2^21) : NativeLookupBodyFraming.Domain registry requests proof := by
  obtain ⟨geometry,launched,_,_,launch,_⟩ := NativeSharedLookupExecution.bound_origin row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result executed
  have original := NativeSharedLookupChild.launch_spec requests.property.le (NativeSharedLookupParent.models requests) .retain
    (registry.val.map Oracle.geometry) geometry proof lookupFuel equalityFuel _ world launched.1 launched.2 launch
  have accepted : NativeSharedLookupProofShape.Accepted (registry.val.map Oracle.geometry) (requests.val.map Request.toModel)
      geometry proof.helperOpenings.val.length proof.values := by
    simpa only [NativeSharedLookupParent.models_list] using original.2.1
  have packet := NativeLookupCheckedMessageBounds.packet_domain _ requests geometry proof accepted small
  have fits : 9+128*registry.val.length < TranscriptFrame.lengthLimit :=
    lt_of_le_of_lt (show 9+128*registry.val.length ≤ 9+128*2^21 by omega)
      (by decide +kernel : 9+128*2^21 < TranscriptFrame.lengthLimit)
  exact ⟨NativeLookupCheckedMessageBounds.domain registry.val requests small, fits, packet⟩

theorem protocol_parent {C S B : Type} (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : NativeSharedLookupBody.Bound)
    (executed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (small : NativeLookupCheckedMessageBounds.Small requests) (count : registry.val.length ≤ 2^21) : Extends parent result.parent :=
  NativeLookupBodyFraming.protocol_parent row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result executed
    (protocol_domain row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result executed small count)

theorem prepared_body {Memory : Type} (ctx : Context (Vector Opening)) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared Memory)
    (executed : NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx choose memory) world).run.1 = some prepared)
    (small : NativeLookupCheckedMessageBounds.Small ctx.requests) (count : ctx.registry.val.length ≤ 2^21) :
    Extends ctx.parent prepared.body.parent := by
  have same := (NativeGoldLookupVerification.prepare_spec _ prepared executed).1
  have erased := congrArg Prod.fst (NativeRegisteredLookup.helpers_erasure ctx choose memory world)
  have native : (run (NativeGoldHelperVerification.program ctx choose memory) world).run.1 =
      .helpers prepared.body prepared.plan (.done prepared.helpers) := by rw [← erased,same]
  have original := NativeGoldHelperVerification.helpers_origin ctx choose memory world prepared.body prepared.plan (.done prepared.helpers) native
  have body := congrArg Prod.fst original.native
  change (run (NativeSharedLookupHelpers.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1.1 = some (.bound prepared.body) at body
  rw [NativeSharedLookupHelpers.run_protocol] at body
  exact protocol_parent NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world prepared.body body small count

theorem prepared_body_avoiding {Memory : Type} (ctx : Context (Vector Opening)) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared Memory)
    (executed : NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx choose memory) world).run.1 = some prepared)
    (small : NativeLookupCheckedMessageBounds.Small ctx.requests) (count : ctx.registry.val.length ≤ 2^21)
    (marker : TranscriptFrame.Frame) (kind : marker.kind = 1)
    (safe : NativeLookupParentFraming.Marker marker) (grouped : marker.label ≠ NativeSharedLookupChild.groupedLabel)
    (flat : marker.label ≠ NativeSharedLookupChild.flatLabel) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent prepared.body.parent := by
  have same := (NativeGoldLookupVerification.prepare_spec _ prepared executed).1
  have erased := congrArg Prod.fst (NativeRegisteredLookup.helpers_erasure ctx choose memory world)
  have native : (run (NativeGoldHelperVerification.program ctx choose memory) world).run.1 =
      .helpers prepared.body prepared.plan (.done prepared.helpers) := by rw [← erased,same]
  have original := NativeGoldHelperVerification.helpers_origin ctx choose memory world prepared.body prepared.plan (.done prepared.helpers) native
  have body := congrArg Prod.fst original.native
  change (run (NativeSharedLookupHelpers.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1.1 = some (.bound prepared.body) at body
  rw [NativeSharedLookupHelpers.run_protocol] at body
  have domain := protocol_domain NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world prepared.body body small count
  exact NativeLookupBodyFraming.protocol_avoiding NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
    ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world prepared.body body domain marker kind safe grouped flat

theorem helpers_avoiding {Memory : Type} (ctx : Context (Vector Opening)) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared Memory)
    (executed : NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx choose memory) world).run.1 = some prepared)
    (small : NativeLookupCheckedMessageBounds.Small ctx.requests) (count : ctx.registry.val.length ≤ 2^21)
    (helper : ctx.helper.width.val ≤ 4 ∧ ctx.helper.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (kind : marker.kind = 1)
    (safe : NativeLookupParentFraming.Marker marker) (grouped : marker.label ≠ NativeSharedLookupChild.groupedLabel)
    (flat : marker.label ≠ NativeSharedLookupChild.flatLabel)
    (pcs : NativeGoldPcsTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent prepared.helpers.lastAccepted :=
  (prepared_body_avoiding ctx choose memory world prepared executed small count marker kind safe grouped flat).trans
    (NativeGoldHelperCheckedExtension.prepared_avoiding ctx choose memory world prepared executed helper.1 helper.2 marker pcs)

theorem completed {Memory : Type} (ctx : Context (Vector Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared Memory) (sources : NativeSharedSourceClaims.Progress)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches prepared sources (.verification (.done after)))
    (requests : NativeLookupCheckedMessageBounds.Small ctx.requests) (count : ctx.registry.val.length ≤ 2^21)
    (helper : ctx.helper.width.val ≤ 4 ∧ ctx.helper.numVariables.val ≤ 21)
    (registry : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21) : Extends ctx.parent after.parent := by
  have actual := NativeGoldLookupVerification.program_batches_origin ctx single batch memory world prepared sources
    (.verification (.done after)) executed
  have body := prepared_body ctx single memory world prepared actual.1 requests count
  have helpers := NativeGoldHelperCheckedExtension.prepared_extension ctx single memory world prepared actual.1 helper.1 helper.2
  have sourceSmall : AllocatedSourceClaimFraming.RegistrySmall ctx.registry := by
    intro slot
    exact ⟨(registry slot).1,lt_of_le_of_lt (registry slot).2 (by decide +kernel)⟩
  have claims := AllocatedSourceClaimFraming.program NativeGoldBlockCode.description.row ctx.registry sourceSmall ctx.requests prepared.query
    ctx.proof.sources (NativeGoldLookupVerification.initial prepared) world
  change Extends prepared.helpers.lastAccepted (run (NativeGoldLookupVerification.sourceProgram ctx prepared) world).run.1.progress.state.parent at claims
  rw [actual.2.1] at claims
  have batches := NativeDeferredBatchCheckedFrames.program (NativeGoldLookupVerification.batchContext ctx sources)
    batch prepared.helpers.memory world (.done after) actual.2.2.1 registry
    (fun group => (SourceClaimGroupCardinality.collected_group_le_one ctx single batch memory world prepared sources after executed group).trans
      (by decide +kernel : 1 ≤ 2^21))
  exact body.trans (helpers.trans (claims.trans batches.1))

structure Marker (marker : TranscriptFrame.Frame) : Prop where
  kind : marker.kind = 1
  parent : NativeLookupParentFraming.Marker marker
  grouped : marker.label ≠ NativeSharedLookupChild.groupedLabel
  flat : marker.label ≠ NativeSharedLookupChild.flatLabel
  single : NativeGoldPcsTranscriptExtension.Marker marker
  claim : marker.label ≠ NativeDeferredOpeningBatch.claimLabel
  sealLabel : marker.label ≠ NativeDeferredOpeningBatch.sealLabel
  batch : NativeGoldBatchTranscriptExtension.Marker marker

theorem completed_avoiding {Memory : Type} (ctx : Context (Vector Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared Memory) (sources : NativeSharedSourceClaims.Progress)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches prepared sources (.verification (.done after)))
    (requests : NativeLookupCheckedMessageBounds.Small ctx.requests) (count : ctx.registry.val.length ≤ 2^21)
    (helper : ctx.helper.width.val ≤ 4 ∧ ctx.helper.numVariables.val ≤ 21)
    (registry : ∀ slot : Fin ctx.registry.val.length, (ctx.registry.val.get slot).parameters.width.val ≤ 4 ∧
      (ctx.registry.val.get slot).parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (safe : Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker ctx.parent after.parent := by
  have actual := NativeGoldLookupVerification.program_batches_origin ctx single batch memory world prepared sources
    (.verification (.done after)) executed
  have helpers := helpers_avoiding ctx single memory world prepared actual.1 requests count helper
    marker safe.kind safe.parent safe.grouped safe.flat safe.single
  have sourceSmall : AllocatedSourceClaimFraming.RegistrySmall ctx.registry := by
    intro slot
    exact ⟨(registry slot).1,lt_of_le_of_lt (registry slot).2 (by decide +kernel)⟩
  have claims := AllocatedSourceClaimFraming.program_avoiding NativeGoldBlockCode.description.row ctx.registry sourceSmall ctx.requests prepared.query
    ctx.proof.sources (NativeGoldLookupVerification.initial prepared) world marker safe.claim
  change NativeTranscriptFraming.AvoidingExtension marker prepared.helpers.lastAccepted (run (NativeGoldLookupVerification.sourceProgram ctx prepared) world).run.1.progress.state.parent at claims
  rw [actual.2.1] at claims
  have batches := NativeDeferredBatchCheckedFrames.program_avoiding (NativeGoldLookupVerification.batchContext ctx sources)
    batch prepared.helpers.memory world (.done after) actual.2.2.1 registry
    (fun group => (SourceClaimGroupCardinality.collected_group_le_one ctx single batch memory world prepared sources after executed group).trans
      (by decide +kernel : 1 ≤ 2^21)) marker safe.sealLabel safe.batch
  exact helpers.trans (claims.trans batches)

end
end FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension
