module
public import FormalProof4FHE.HasteBoots.NativeLookupHelperDeclaration
public import FormalProof4FHE.HasteBoots.NativeLookupCommonFirstCut
@[expose] public section

/-! The original helper parameters and all original helper roots are fixed
at actual completed scalar readers' first-read cuts, outside the existing
whole-program seed-order and late-context events. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst
open NativePrefixCodec (Vector)
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle)
open NativeLookupRequestWire (Request)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open NativeSharedLookupBody (Bound)
open LookupExecutionOrigin (Origin)
open NativeTranscriptFraming (Framed)
open NativeLookupScalarCheckedFrames (repetitions)
open OracleProgram (Program run runPrefix)
noncomputable section

def Cached {A : Type} (program : Program A) (world : World)
    (helper : Parameters NativeGoldBlockCode.Stored) (roots : List NativeRootMessage.Digest) (result : Bound) : Prop :=
  ∃ digest, (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row helper) world).run.1 = some digest ∧
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row helper) world).run.2.Sublist (run program world).run.2 ∧
    ∀ entry ∈ result.machine.completed, ∀ root ∈ roots,
      NativeLookupContextAtFirst.CachedAtFirst program world entry.coefficients.phase.pending.input (digest,root) helper

def Cuts {A : Type} (program : Program A) (world : World)
    (helper : Parameters NativeGoldBlockCode.Stored) (roots : List NativeRootMessage.Digest) (result : Bound) : Prop :=
  ∃ digest, (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row helper) world).run.1 = some digest ∧
    (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row helper) world).run.2.Sublist (run program world).run.2 ∧
    ∀ entry ∈ result.machine.completed,
      ∀ first : ProgramFirstStreamRead.First program world entry.coefficients.phase.pending.input,
        ∀ root ∈ roots, NativeLookupCommonFirstCut.AtCut first (digest,root) helper

theorem cuts {A : Type} {program : Program A} {world : World} {helper : Parameters NativeGoldBlockCode.Stored}
    {roots : List NativeRootMessage.Digest} {result : Bound} (cached : Cached program world helper roots result) :
    Cuts program world helper roots result := by
  obtain ⟨digest,computed,observed,entries⟩ := cached
  exact ⟨digest,computed,observed,fun entry member first root present =>
    NativeLookupCommonFirstCut.at_cut first (digest,root) helper (entries entry member root present)⟩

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


theorem protocol {A : Type} (dummy : NativeRootMessage.Digest) (program : Program A)
    (ctx : NativeGoldHelperVerification.Context (Vector NativeGoldBatchOpening.Opening)) (world : World) (result : Bound)
    (computed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
      ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound result))
    (observed : (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
      ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.2.Sublist (run program world).run.2)
    (framed : Framed ctx.parent) (small : NativeLookupCheckedMessageBounds.Small ctx.requests)
    (count : ctx.registry.val.length ≤ 2^21) (budget : NativeLookupScalarCheckedFrames.repetitions ctx.requests ≤ 2^20) :
    Cached program world ctx.helper ctx.proof.roots.val result ∨ NativeLookupContextAtFirst.Bad program world := by
  by_cases bad : NativeLookupContextAtFirst.Bad program world
  · exact Or.inr bad
  obtain ⟨digest,helperAt,helperLog,index,ancestry⟩ := NativeLookupHelperDeclaration.realized_in program NativeGoldBlockCode.description.row
    ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world result computed observed framed small count
  let origin := Classical.choice (LookupExecutionOrigin.recover NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent
    ctx.requests ctx.proof ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world result computed)
  have logged := (LookupScalarTrace.logged_of_success origin computed).trans observed
  have headers := NativeLookupScalarCheckedFrames.scalar_headers origin budget
  have domains := NativeLookupScalarCheckedFrames.domains origin budget
  have same := actual_machine origin computed
  left
  refine ⟨digest,helperAt,helperLog,?_⟩
  intro entry member root rootMember
  have nativeMember : entry ∈ (NativeScalarBatchVerifier.execute origin.ready.statement ctx.proof.algebra ctx.scalarFuel
      (NativeScalarBatchVerifier.initial origin.ready.equality.transcript origin.ready.statement ctx.proof.algebra) world).1.completed := by
    rw [← same]
    exact member
  obtain ⟨position,offset,atPosition⟩ := LookupScalarTrace.completed_in origin (run program world).run.2 logged entry nativeMember
  have positive : InputIndexedOracle.bytes world entry.coefficients.phase.pending.input offset 8 ≠ [] :=
    List.ne_nil_of_length_pos (by rw [InputIndexedOracle.bytes_length]; decide +kernel)
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world entry.coefficients.phase.pending.input offset _ positive
    (List.mem_of_getElem? atPosition)
  have quoted := (headers.2 entry nativeMember).quote
  have rootAt := LookupScalarSeedQuote.completed_root origin domains.1 domains.2.1 domains.2.2 entry nativeMember root rootMember
  have keyAt : (digest,root) ∈ NativeSeedAncestry.Keys entry.coefficients.phase.pending.input (.helper digest) := by
    exact List.mem_map.mpr ⟨root,rootAt,rfl⟩
  rcases ProgramSeedSourceReadCut.owner dummy program world entry.coefficients.phase.pending.input first ancestry quoted (digest,root) keyAt with selected | impossible
  · have atFirst : NativeLookupScalarFirstRead.AtFirst program world entry.coefficients.phase.pending.input (digest,root) := ⟨first,selected⟩
    rcases SelectedSourceContext.cached program world entry.coefficients.phase.pending.input (digest,root) atFirst ctx.helper helperAt helperLog with available | impossible
    · exact available
    · exact (bad (Or.inr impossible)).elim
  · exact (bad (Or.inl impossible)).elim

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
    Cached program world ctx.helper ctx.proof.roots.val prepared.body ∨ NativeLookupContextAtFirst.Bad program world := by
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
  exact protocol dummy program ctx world prepared.body body
    (nativeLog.trans ((NativeGoldLookupVerification.program_helpers ctx single batch memory world).trans observed)) framed small count budget


theorem radix {A Memory : Type} (dummy : NativeRootMessage.Digest) (program : Program A)
    (ctx : NativeGoldRadixProgram.Context) (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after)
    (observed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : Framed ctx.parent) (bits : ctx.input.config.bits.val ≤ 20) (budget : ctx.input.config.repetitions.val ≤ 2^14)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21) :
    Cuts program world ctx.input.helper ctx.proof.comparisons.roots.val after.prepared.body ∨
      NativeLookupContextAtFirst.Bad program world := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  have bound := NativeGoldRadixBinding.binding_origin ctx.parent ctx.input world reached.bound original.1
  have geometry := NativeGoldRadixBinding.geometry_spec ctx.input reached.bound.geometry bound.1
  have digits := (NativeGoldPbsDigits.count_spec _ _ _ _ geometry.1).choose_spec.2.2
  have assembled := NativeGoldRadixConstruction.assemble_spec ctx.input reached.bound ctx.proof.borrowRoots reached.assembly original.2.1
  have count : reached.assembly.registry.val.length ≤ 2^21 := by
    rw [assembled.2.2.2.1,List.length_append,geometry.2.1,assembled.2.1]
    simp only [NativeGoldPbsParameters.publicSources,List.length_map]
    omega
  have small := NativeGoldRadixFullExtension.requests_small_bounded ctx.input.config reached.requests original.2.2.2.2.1 bits
  have requests := NativeGoldRadixChildFrames.requests_repetitions ctx.input.config reached.requests original.2.2.2.2.1
  have requestBudget : NativeLookupScalarCheckedFrames.repetitions reached.requests ≤ 2^20 := by omega
  have parent := NativeTranscriptFraming.of_extension framed
    (NativeGoldRadixPrefixExtension.linear ctx single batch memory world reached result computed source)
  have phase := (congrArg NativeGoldLookupVerification.Outcome.phase original.2.2.2.2.2).trans
    (NativeGoldRadixProgram.completion_spec result after finished)
  rcases completed dummy program (NativeGoldRadixProgram.lookupContext ctx reached) single batch reached.linear.memory world
    after.prepared after.sources after.batches phase ((NativeGoldRadixFirstRead.lookup_log ctx single batch memory world reached result computed).trans observed)
    parent small count requestBudget with available | bad
  · exact Or.inl (cuts available)
  · exact Or.inr bad


end
end FormalProof4FHE.HasteBoots.NativeLookupHelperAtFirst
