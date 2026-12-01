module
public import FormalProof4FHE.HasteBoots.NativeLookupCheckedSeedAncestry
public import FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames
public import FormalProof4FHE.HasteBoots.ProgramSeedSourceReadCut
@[expose] public section

/-! Every original registry source is selected at the actual first read of
each completed scalar input, outside one whole-program seed-order event.
The containing program may expose those inputs before the native verifier. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead
open NativePrefixCodec (Vector)
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle)
open NativeLookupRequestWire (Request)
open NativeCanonicalLookupWire (Source)
open NativeTranscript (Transcript Observation)
open InputIndexedOracle (Input World)
open NativeSharedLookupBody (Bound)
open LookupExecutionOrigin (Origin childStart)
open NativeTranscriptFraming (Framed)
open NativeLookupScalarCheckedFrames (repetitions)
open NativeLookupCheckedSeedAncestry (seedInput)
open OracleProgram (Program run runPrefix)
noncomputable section

def AtFirst {A : Type} (program : Program A) (world : World) (input : Input) (key : Source) : Prop :=
  ∃ first : ProgramFirstStreamRead.First program world input,
    (key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) ∈
        ProgramSourceReadCut.entries program first.position world ∧
      SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
        SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2

def RegistryAtFirst {A C : Type} (program : Program A) (world : World) (row : RowDescription C)
    (registry : Vector (Oracle C)) (result : Bound) : Prop :=
  ∃ sources : Vector Source,
    (run (NativeSharedLookupParent.contexts row registry.val) world).run.1 = some sources.val ∧
    List.Forall₂ (fun entry source => (run (NativeBrakedownContext.context row entry.parameters) world).run.1 = some source.1 ∧
      source.2 = entry.root) registry.val sources.val ∧
    ∀ entry ∈ result.machine.completed, ∀ key ∈ sources.val,
      AtFirst program world entry.coefficients.phase.pending.input key

private theorem actual_machine {C S B : Type} {row : RowDescription C} {registry : Vector (Oracle C)} {helper : Parameters C}
    {parent : Transcript} {requests : Vector Request} {proof : NativeSharedLookupProofData.Proof S B}
    {lookupFuel equalityFuel scalarFuel : ℕ} {world : World} {result : Bound}
    (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result)) :
    result.machine = (NativeScalarBatchVerifier.execute origin.ready.statement proof.algebra scalarFuel
      (NativeScalarBatchVerifier.initial origin.ready.equality.transcript origin.ready.statement proof.algebra) world).1 := by
  obtain ⟨geometry,launched,_,preflight,executed,body⟩ := NativeSharedLookupExecution.bound_origin row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  have launch := NativeSharedLookupChild.launch_spec requests.property.le (NativeSharedLookupParent.models requests) .retain
    (registry.val.map Oracle.geometry) geometry proof lookupFuel equalityFuel _ world launched.1 launched.2 executed
  have actual := NativeSharedLookupBody.body_bound (NativeSharedLookupParent.models requests) (registry.val.map Oracle.geometry) geometry.geometry.2.val
    launched.1 launched.2 proof scalarFuel world result body
  let recovered : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result :=
    ⟨geometry,preflight,launched.2,launch.2.2.2,LookupExecutionOrigin.shape_complete _ _ _ _ _ launch.2.1,
      by rw [← actual.1]; exact actual.2.scalar,actual.2.guarded,actual.2.source⟩
  rw [LookupScalarTrace.origin_unique origin recovered]
  exact actual.1

theorem protocol {A C S B : Type} (dummy : NativeRootMessage.Digest) (program : Program A)
    (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C) (parent : Transcript)
    (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B) (lookupFuel equalityFuel scalarFuel : ℕ)
    (world : World) (result : Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (observed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.2.Sublist
      (run program world).run.2)
    (framed : Framed parent) (small : NativeLookupCheckedMessageBounds.Small requests)
    (count : registry.val.length ≤ 2^21) (budget : repetitions requests ≤ 2^20) :
    RegistryAtFirst program world row registry result ∨
      SeedQuoteOrder.Bad OracleProgramMachine.step program world := by
  by_cases bad : SeedQuoteOrder.Bad OracleProgramMachine.step program world
  · exact Or.inr bad
  obtain ⟨sources,contexts,ordered,realized⟩ := NativeLookupCheckedSeedAncestry.protocol_in program row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed observed framed small count
  let origin := Classical.choice (LookupExecutionOrigin.recover row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result computed)
  have logged := (LookupScalarTrace.logged_of_success origin computed).trans observed
  have headers := NativeLookupScalarCheckedFrames.scalar_headers origin budget
  have same := actual_machine origin computed
  left
  refine ⟨sources,contexts,ordered,?_⟩
  intro entry member key source
  have nativeMember : entry ∈ (NativeScalarBatchVerifier.execute origin.ready.statement proof.algebra scalarFuel
      (NativeScalarBatchVerifier.initial origin.ready.equality.transcript origin.ready.statement proof.algebra) world).1.completed := by
    rw [← same]
    exact member
  obtain ⟨position,offset,atPosition⟩ := LookupScalarTrace.completed_in origin (run program world).run.2 logged entry nativeMember
  have positive : InputIndexedOracle.bytes world entry.coefficients.phase.pending.input offset 8 ≠ [] :=
    List.ne_nil_of_length_pos (by rw [InputIndexedOracle.bytes_length]; decide +kernel)
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world entry.coefficients.phase.pending.input offset _ positive
    (List.mem_of_getElem? atPosition)
  obtain ⟨index,ancestry⟩ := realized key source
  have quoted : NativeChildSeedView.quote entry.coefficients.phase.pending.input =
      some (InputIndexedOracle.block world (seedInput row registry helper parent requests proof world) 0 64) :=
    (headers.2 entry nativeMember).quote
  rcases ProgramSeedSourceReadCut.owner dummy program world entry.coefficients.phase.pending.input first ancestry quoted key
      (by exact List.mem_singleton_self key) with selected | impossible
  · exact ⟨first,selected⟩
  · exact (bad impossible).elim


theorem completed {A Memory : Type} (dummy : NativeRootMessage.Digest) (program : Program A)
    (ctx : NativeGoldHelperVerification.Context (Vector NativeGoldBatchOpening.Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches prepared sources (.verification (.done after)))
    (observed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : Framed ctx.parent) (small : NativeLookupCheckedMessageBounds.Small ctx.requests)
    (count : ctx.registry.val.length ≤ 2^21) (budget : repetitions ctx.requests ≤ 2^20) :
    RegistryAtFirst program world NativeGoldBlockCode.description.row ctx.registry prepared.body ∨
      SeedQuoteOrder.Bad OracleProgramMachine.step program world := by
  have actual := NativeGoldLookupVerification.program_batches_origin ctx single batch memory world prepared sources
    (.verification (.done after)) computed
  have same := (NativeGoldLookupVerification.prepare_spec _ prepared actual.1).1
  have erased := congrArg Prod.fst (NativeRegisteredLookup.helpers_erasure ctx single memory world)
  have native : (run (NativeGoldHelperVerification.program ctx single memory) world).run.1 =
      .helpers prepared.body prepared.plan (.done prepared.helpers) := by rw [← erased,same]
  have original := NativeGoldHelperVerification.helpers_origin ctx single memory world prepared.body prepared.plan (.done prepared.helpers) native
  have body := congrArg Prod.fst original.native
  change (run (NativeSharedLookupHelpers.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1.1 = some (.bound prepared.body) at body
  rw [NativeSharedLookupHelpers.run_protocol] at body
  have nativeLog : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
      ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.2.Sublist
      (run (NativeGoldHelperVerification.program ctx single memory) world).run.2 := by
    rw [original.log]
    change List.Sublist _ ((run (NativeSharedLookupHelpers.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
      ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.2 ++ _)
    rw [NativeSharedLookupHelpers.run_protocol]
    exact List.sublist_append_left _ _
  exact protocol dummy program NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world prepared.body body
    (nativeLog.trans ((NativeGoldLookupVerification.program_helpers ctx single batch memory world).trans observed)) framed small count budget

end
end FormalProof4FHE.HasteBoots.NativeLookupScalarFirstRead
