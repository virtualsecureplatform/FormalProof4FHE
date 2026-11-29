module
public import FormalProof4FHE.HasteBoots.NativeLookupScalarCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldLookupParentExtension
import all Init.Data.String.Defs
@[expose] public section

/-! Original successful lookup bodies frame their scalar readers, terminal
payload and returned finished child. Repetition, registry and width bounds
refer to original runtime objects; no future child framing is assumed. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupChildCheckedFraming
open NativePrefixCodec (Vector)
open NativeBrakedownContext (RowDescription Parameters)
open NativeSharedLookupParent (Oracle models)
open NativeLookupRequestWire (Request)
open NativeTranscript (Transcript utf8)
open InputIndexedOracle (World)
open NativeSharedLookupBody (Bound)
open LookupExecutionOrigin (Origin)
open NativeTranscriptFraming (Framed)
open NativeLookupScalarCheckedFrames (repetitions)
open OracleProgram (run)
noncomputable section

variable {C S B : Type} {row : RowDescription C} {registry : Vector (Oracle C)} {helper : Parameters C}
  {parent : Transcript} {requests : Vector Request} {proof : NativeSharedLookupProofData.Proof S B}
  {lookupFuel equalityFuel scalarFuel : ℕ} {world : World} {result : Bound}

theorem terminal_size (origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result)
    (budget : repetitions requests ≤ 2^20) (count : registry.val.length ≤ 2^21)
    (width : origin.geometry.geometry.2.val ≤ 4) :
    (NativeSharedLookupProofData.terminal proof).length ≤ 18+45*2^21+28*2^20 := by
  have shape := NativeSharedLookupProofShape.check_spec _ _ _ _ _ origin.shape
  have sourceCount := shape.sources
  change (proof.sources.val.map Subtype.val).length = (registry.val.map Oracle.geometry).length at sourceCount
  simp only [List.length_map] at sourceCount
  have widths : ∀ row ∈ proof.sources.val, row.val.length ≤ 4 := by
    intro row member
    exact (shape.width row.val (List.mem_map_of_mem member)).le.trans width
  have sources := NativeLookupCheckedMessageBounds.table_length proof.sources 4 widths
  have contract := NativeSharedLookupPrelude.protocol_contract requests.property.le (models requests) origin.geometry.geometry.1
    proof.values.multiplicities proof.values.roots proof.roots.property 7 lookupFuel equalityFuel
    (LookupExecutionOrigin.childStart row registry helper parent requests proof world) world origin.ready origin.prepared
  have helperCount : proof.helpers.val.length ≤ 2^20 := by
    have same : proof.helpers.val.length = origin.geometry.repetitions.val := shape.helpers
    rw [same,← shape.roots]
    change proof.values.roots.length ≤ 2^20
    rw [contract.rootCount,NativeLookupScalarCheckedFrames.job_count origin]
    exact budget
  have helpers := CheckedPcsMetadataSize.flatMap_length_le NativeFieldWire.goldExtension proof.helpers.val 28
    (fun value _ => CheckedScalarStatementSize.gold_length value)
  have header := NativeUsizeMessage.encode_length (⟨proof.helpers.val.length,proof.helpers.property⟩ : NativeUsizeMessage.Usize)
  rw [NativeSharedLookupProofData.terminal_encode]
  simp only [List.length_append]
  rw [sourceCount] at sources
  omega

private theorem finished_child (state : NativeSharedLookupChild.State) (proof : NativeSharedLookupProofData.Proof S B)
    (machine : NativeScalarBatchVerifier.Machine) (world : World) (result : Bound)
    (finished : (run (NativeSharedLookupBody.finish state proof machine) world).run.1 = ⟨.ok (),some result.parent,result.child⟩)
    (framed : Framed machine.state.transcript)
    (fits : (NativeSharedLookupProofData.terminal proof).length < TranscriptFrame.lengthLimit) :
    ∃ child, result.child.bytes = some child ∧ Framed child ∧ result.child.binding = none := by
  let terminal := NativeSharedLookupChild.bindTerminal machine.state.transcript proof
  have terminalFramed : Framed terminal := NativeTranscriptFraming.of_extension framed
    (NativeTranscriptExtension.absorb _ 1 NativeSharedLookupChild.terminalLabel _
      ⟨by change NativeSharedLookupChild.terminalLabel.length < _; decide +kernel,fits⟩)
  change (run (TypedTranscriptChild.finish (some state.parent) ⟨some terminal,some state.binding⟩) world).run.1 = _ at finished
  rw [TypedTranscriptChild.run_finish] at finished
  have accepted := (TypedTranscriptChild.finish_accepts_iff world state.parent terminal state.binding).mp
    (congrArg TypedTranscriptChild.FinishResult.outcome finished)
  rw [TypedTranscriptChild.finish_success world state.parent terminal state.binding accepted.1 accepted.2.1 accepted.2.2] at finished
  have bytes := congrArg (fun value : TypedTranscriptChild.FinishResult => value.child.bytes) finished
  have binding := congrArg (fun value : TypedTranscriptChild.FinishResult => value.child.binding) finished
  refine ⟨(NativeTranscript.finishLinkedChild world state.parent terminal state.binding.label).run.1.2,bytes.symm,?_,binding.symm⟩
  exact NativeTranscriptFraming.of_extension terminalFramed
    (NativeTranscriptFraming.challenge_bytes terminal (utf8 "classical child finish") 64 world (by decide +kernel) (by decide +kernel))

def FramedBody (result : Bound) : Prop :=
  Framed result.machine.state.transcript ∧
    (∀ entry ∈ result.machine.completed, Framed entry.coefficients.phase.pending) ∧
    ∃ child, result.child.bytes = some child ∧ Framed child ∧ result.child.binding = none

theorem protocol (row : RowDescription C) (registry : Vector (Oracle C)) (helper : Parameters C)
    (parent : Transcript) (requests : Vector Request) (proof : NativeSharedLookupProofData.Proof S B)
    (lookupFuel equalityFuel scalarFuel : ℕ) (world : World) (result : Bound)
    (computed : (run (NativeSharedLookupExecution.protocol row registry helper parent requests proof lookupFuel equalityFuel scalarFuel) world).run.1 = some (.bound result))
    (budget : repetitions requests ≤ 2^20) (count : registry.val.length ≤ 2^21)
    (widths : ∀ source ∈ registry.val, source.parameters.width.val ≤ 4) : FramedBody result := by
  obtain ⟨geometry,launched,_,preflight,executed,body⟩ := NativeSharedLookupExecution.bound_origin row registry helper parent requests proof
    lookupFuel equalityFuel scalarFuel world result computed
  have launch := NativeSharedLookupChild.launch_spec requests.property.le (models requests) .retain (registry.val.map Oracle.geometry)
    geometry proof lookupFuel equalityFuel (run (NativeSharedLookupParent.prepare row registry helper parent requests) world).run.1.1
    world launched.1 launched.2 executed
  have actual := NativeSharedLookupBody.body_bound (models requests) (registry.val.map Oracle.geometry) geometry.geometry.2.val
    launched.1 launched.2 proof scalarFuel world result body
  let origin : Origin row registry helper parent requests proof lookupFuel equalityFuel scalarFuel world result :=
    ⟨geometry,preflight,launched.2,launch.2.2.2,LookupExecutionOrigin.shape_complete _ _ _ _ _ launch.2.1,
      by rw [← actual.1]; exact actual.2.scalar,actual.2.guarded,actual.2.source⟩
  have scalar := NativeLookupScalarCheckedFrames.scalar_framed origin budget
  have scalarFramed : Framed result.machine.state.transcript := by rw [actual.1]; exact scalar.1
  have readers : ∀ entry ∈ result.machine.completed, Framed entry.coefficients.phase.pending := by
    rw [actual.1]
    exact scalar.2
  have width : origin.geometry.geometry.2.val ≤ 4 := by
    obtain ⟨first,head,_,same,_⟩ := NativeSharedLookupPreflight.registry_geometry _ _ _ _ preflight
    have member : first ∈ registry.val.map Oracle.geometry := by
      cases values : registry.val.map Oracle.geometry with
      | nil => rw [values] at head; cases head
      | cons value rest => rw [values] at head; cases Option.some.inj head; exact List.mem_cons_self
    obtain ⟨source,present,sourceGeometry⟩ := List.mem_map.mp member
    change geometry.geometry.2.val ≤ 4
    rw [same,← sourceGeometry]
    exact widths source present
  have terminalFits := lt_of_le_of_lt (terminal_size origin budget count width)
    (by decide +kernel : 18+45*2^21+28*2^20 < TranscriptFrame.lengthLimit)
  exact ⟨scalarFramed,readers,finished_child launched.1 proof result.machine world result actual.2.finished scalarFramed terminalFits⟩

theorem prepared {Memory : Type}
    (ctx : NativeGoldHelperVerification.Context (Vector NativeGoldBatchOpening.Opening))
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (result : NativeGoldLookupVerification.Prepared Memory)
    (computed : NativeGoldLookupVerification.prepare (run (NativeRegisteredLookup.helpers ctx choose memory) world).run.1 = some result)
    (budget : repetitions ctx.requests ≤ 2^20) (count : ctx.registry.val.length ≤ 2^21)
    (widths : ∀ source ∈ ctx.registry.val, source.parameters.width.val ≤ 4) : FramedBody result.body := by
  have same := (NativeGoldLookupVerification.prepare_spec _ result computed).1
  have erased := congrArg Prod.fst (NativeRegisteredLookup.helpers_erasure ctx choose memory world)
  have native : (run (NativeGoldHelperVerification.program ctx choose memory) world).run.1 =
      .helpers result.body result.plan (.done result.helpers) := by rw [← erased,same]
  have original := NativeGoldHelperVerification.helpers_origin ctx choose memory world result.body result.plan (.done result.helpers) native
  have body := congrArg Prod.fst original.native
  change (run (NativeSharedLookupHelpers.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1.1 = some (.bound result.body) at body
  rw [NativeSharedLookupHelpers.run_protocol] at body
  exact protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
    ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world result.body body budget count widths

theorem completed {Memory : Type}
    (ctx : NativeGoldHelperVerification.Context (Vector NativeGoldBatchOpening.Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (result : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches result sources (.verification (.done after)))
    (budget : repetitions ctx.requests ≤ 2^20) (count : ctx.registry.val.length ≤ 2^21)
    (widths : ∀ source ∈ ctx.registry.val, source.parameters.width.val ≤ 4) : FramedBody result.body := by
  have actual := NativeGoldLookupVerification.program_batches_origin ctx single batch memory world result sources
    (.verification (.done after)) computed
  exact prepared ctx single memory world result actual.1 budget count widths

end
end FormalProof4FHE.HasteBoots.NativeLookupChildCheckedFraming
