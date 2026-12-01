module
public import FormalProof4FHE.HasteBoots.CanonicalNativeHealingCoverage
public import FormalProof4FHE.HasteBoots.LookupBatchCollectorTrace
public import FormalProof4FHE.HasteBoots.LookupOffsetKernel
public import FormalProof4FHE.HasteBoots.LookupPreludeTrace
@[expose] public section

/-! Recover the actual original lookup challenge candidates directly from a
complete canonical native job and original caller domains. No serialized
proof or heap-input realization is required at this typed boundary. -/
namespace FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open NativeExtensionFields (Goldilocks3 goldilocksBasis)
open InputIndexedOracle (World)
open OracleProgram (Program run)
noncomputable section
variable {Memory A : Type} {ctx : Context (Vector Opening)} {allocation : AllocatedFamilyFunctions.Allocation ctx}
    {program : Program A} {world : World}

theorem observed (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) :
    (run (AllocatedLookupExecution.program allocation.entries allocation.helperHandle allocation.references allocation.template
      data.chooseHelper data.chooseBatch data.memory) world).run.2.Sublist (run program world).run.2 := by
  rw [CanonicalNativeHealingCoverage.allocated_packet data]
  exact data.observed

theorem native (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) :
    (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
      ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.1 = some (.bound data.lookup.body) ∧
    (run (NativeSharedLookupExecution.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
      ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel) world).run.2.Sublist (run program world).run.2 := by
  have native := AllocatedRegistrySeed.native_execution allocation.entries allocation.helperHandle allocation.references allocation.template
    data.chooseHelper data.chooseBatch data.memory world ctx _ (congrArg Prod.fst (CanonicalNativeHealingCoverage.allocated_packet data))
    data.lookup data.progress data.after data.executed
  exact ⟨native.1,native.2.trans (observed data)⟩

theorem producer_trace (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) :
    LookupCollectorTrace.Traced data.job.view.producer.selection world (run program world).run.2 := by
  let transcript := LookupExecutionOrigin.childStart NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof world
  let actions := NativeLookupBatch.schedule ctx.requests.property.le (fun i => (NativeSharedLookupParent.models ctx.requests i).sampling)
  have traced := (LookupBatchCollectorTrace.initialized ctx.lookupFuel actions transcript world).2 _ data.job.producerMember
  have batchInPrelude : (NativeLookupBatch.execute goldilocksBasis 7 ctx.lookupFuel
      (NativeLookupBatch.initial actions transcript) world).2.Sublist
      (run (NativeSharedLookupPrelude.protocol ctx.requests.property.le (NativeSharedLookupParent.models ctx.requests)
        data.origin.geometry.geometry.1 ctx.proof.values.multiplicities ctx.proof.roots.val ctx.proof.roots.property
        7 ctx.lookupFuel ctx.equalityFuel transcript) world).run.2 := by
    rw [NativeSharedLookupPrelude.run_protocol]
    exact List.sublist_append_left _ _
  have native := native data
  have logged := (LookupPreludeTrace.logged_of_success data.origin native.1).trans native.2
  exact LookupCollectorTrace.traced_mono _ world _ _ traced (batchInPrelude.trans logged)

theorem endpoints (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) :
    ∃ first last : NativeLookupChallenge.Draw Goldilocks3,
      data.job.view.producer.selection.draws.head? = some first ∧
      data.job.view.producer.selection.draws.getLast? = some last ∧
      (∃ budget, GoldScalarChallengeLaw.values budget (LookupScalarKernel.phase first.coefficients.phase.pending.input) world =
        some (NativeFieldWire.goldExtensionValue (data.origin.ready.jobs.get data.index).output.y)) ∧
      (∃ budget, GoldScalarChallengeLaw.values budget (LookupScalarKernel.phase last.coefficients.phase.pending.input) world =
        some (NativeFieldWire.goldExtensionValue (data.origin.ready.jobs.get data.index).output.r)) ∧
      Nonempty (ProgramFirstStreamRead.First program world first.coefficients.phase.pending.input) ∧
      Nonempty (ProgramFirstStreamRead.First program world last.coefficients.phase.pending.input) := by
  obtain ⟨first,last,firstAt,lastAt,yDecode,rDecode⟩ := LookupProducedEndpoints.draws _ _ _ _ data.job.view.produced
  have traced := producer_trace data
  have firstSource := traced.2 first (List.mem_of_mem_head? (by rw [firstAt]; rfl))
  have lastSource := traced.2 last (List.mem_of_mem_getLast? (by rw [lastAt]; rfl))
  exact ⟨first,last,firstAt,lastAt,
    LookupScalarKernel.source_word first.coefficients world _ firstSource.1 firstSource.2 _ yDecode,
    LookupScalarKernel.source_word last.coefficients world _ lastSource.1 lastSource.2 _ rDecode,
    LookupCollectorTrace.source_first first.coefficients world program firstSource.1 firstSource.2,
    LookupCollectorTrace.source_first last.coefficients world program lastSource.1 lastSource.2⟩

theorem receipts (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world) :
    LookupReceiptLogs.Reads world data.job.view.producer.selection.draws (run program world).run.2 := by
  let transcript := LookupExecutionOrigin.childStart NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof world
  let actions := NativeLookupBatch.schedule ctx.requests.property.le (fun i => (NativeSharedLookupParent.models ctx.requests i).sampling)
  have reads := (LookupBatchReceiptLogs.initialized goldilocksBasis 7 ctx.lookupFuel actions transcript world).2 _ data.job.producerMember
  have batchInPrelude : (NativeLookupBatch.execute goldilocksBasis 7 ctx.lookupFuel
      (NativeLookupBatch.initial actions transcript) world).2.Sublist
      (run (NativeSharedLookupPrelude.protocol ctx.requests.property.le (NativeSharedLookupParent.models ctx.requests)
        data.origin.geometry.geometry.1 ctx.proof.values.multiplicities ctx.proof.roots.val ctx.proof.roots.property
        7 ctx.lookupFuel ctx.equalityFuel transcript) world).run.2 := by
    rw [NativeSharedLookupPrelude.run_protocol]
    exact List.sublist_append_left _ _
  have native := native data
  have logged := (LookupPreludeTrace.logged_of_success data.origin native.1).trans native.2
  exact LookupReceiptLogs.mono world _ _ _ reads (batchInPrelude.trans logged)
structure Recovery (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupChallenge.Draw Goldilocks3)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input) where
  parent : OriginalParentFamily.Family program first.position world
  registry : parent.registry = ctx.registry
  helper : parent.helper = ctx.helper
  requests : parent.requests = ctx.requests
  input : parent.input = LookupScalarSeedQuote.forkInput ctx world
  ancestry : AllocatedLookupReadStability.Ancestry data.origin data.index data.job (run program world).run.2

def candidate (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupChallenge.Draw Goldilocks3) (member : draw ∈ data.job.view.producer.selection.draws)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input)
    (recovered : Recovery data draw first) : LookupSourceCandidate.Candidate program first.position world :=
  ⟨ctx,data.lookup.body,allocation,data.origin,data.index,data.job,data.geometry,recovered.parent,recovered.registry,recovered.helper,
    recovered.requests,recovered.input,draw,member,first,rfl,recovered.ancestry⟩

theorem recover (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupChallenge.Draw Goldilocks3) (member : draw ∈ data.job.view.producer.selection.draws)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input)
    (framing : AllocatedLookupReadStability.Framing ctx world)
    (parentDomain : NativeLookupParentFraming.Domain ctx.registry.val ctx.requests)
    (before : List TranscriptFrame.Frame) (bytes : ctx.parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ frame ∈ before, TranscriptFrame.Valid frame)
    (safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world) : Nonempty (Recovery data draw first) := by
  have ancestry := AllocatedLookupReadStability.allocated_ancestry allocation.entries allocation.helperHandle allocation.references allocation.template
    data.chooseHelper data.chooseBatch data.memory _ (congrArg Prod.fst (CanonicalNativeHealingCoverage.allocated_packet data))
    data.lookup data.progress data.after data.executed data.origin data.index data.job framing (run program world).run.2
    (observed data)
  obtain ⟨parentPosition,realized⟩ := ancestry.helper
  obtain ⟨fuel,completed⟩ := OracleProgramMachine.complete program world
  have logs := congrArg Prod.snd completed
  have actual : NativeSeedAncestry.Realized world (run (OracleMachine.take OracleProgramMachine.step fuel program) world).run.2
      (LookupScalarSeedQuote.forkInput ctx world) parentPosition (.helper (InputIndexedOracle.sha512 world (GoldContextInput.bytes ctx.helper))) := by
    rw [logs]
    exact realized
  have positive : InputIndexedOracle.bytes world draw.coefficients.phase.pending.input first.offset first.count ≠ [] := by
    simpa only [ne_eq,← List.length_eq_zero_iff,InputIndexedOracle.bytes_length] using Nat.ne_of_gt first.positive
  have quoted : NativeChildSeedView.candidate (.output draw.coefficients.phase.pending.input first.offset
      (InputIndexedOracle.bytes world draw.coefficients.phase.pending.input first.offset first.count)) =
      some (InputIndexedOracle.block world (LookupScalarSeedQuote.forkInput ctx world) 0 64) := by
    simp only [NativeChildSeedView.candidate,positive,ite_false]
    exact LookupDrawSeedQuote.quote data.origin data.job draw member
  have known := actual.before_quote OracleProgramMachine.step fuel program world safe first.position _
    (by rw [logs]; exact first.outputAt) quoted
  rw [logs,← first.history] at known
  obtain ⟨parent,registry,helper,requests,input⟩ := AllocatedParentFamily.recover allocation.entries allocation.helperHandle allocation.references allocation.template
    data.chooseHelper data.chooseBatch data.memory _ (congrArg Prod.fst (CanonicalNativeHealingCoverage.allocated_packet data))
    data.lookup data.progress data.after data.executed before bytes valid parentDomain program first.position
    (observed data) known framing
  exact ⟨⟨parent,registry,helper,requests,input,ancestry⟩⟩

/-- The earliest read is itself a consequence of the original observed
collector, including possible adversarial prequeries before verification. -/
theorem recover_first (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupChallenge.Draw Goldilocks3) (member : draw ∈ data.job.view.producer.selection.draws)
    (framing : AllocatedLookupReadStability.Framing ctx world)
    (parentDomain : NativeLookupParentFraming.Domain ctx.registry.val ctx.requests)
    (before : List TranscriptFrame.Frame) (bytes : ctx.parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ frame ∈ before, TranscriptFrame.Valid frame)
    (safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world) :
    ∃ first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input, Nonempty (Recovery data draw first) := by
  have traced := (producer_trace data).2 draw member
  obtain ⟨first⟩ := LookupCollectorTrace.source_first draw.coefficients world program traced.1 traced.2
  exact ⟨first,recover data draw member first framing parentDomain before bytes valid safe⟩

theorem grouped (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupChallenge.Draw Goldilocks3)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input)
    (recovered : Recovery data draw first)
    (framing : AllocatedLookupReadStability.Framing ctx world) :
    recovered.parent.parent.grouped = NativeLookupMultiplicityWire.grouped ctx.proof.multiplicities := by
  obtain ⟨view,parsed,_,_,grouped,_⟩ := AllocatedParentData.recover allocation.entries allocation.helperHandle allocation.references allocation.template
    data.chooseHelper data.chooseBatch data.memory _ (congrArg Prod.fst (CanonicalNativeHealingCoverage.allocated_packet data))
    data.lookup data.progress data.after data.executed framing
  have parentParsed := recovered.parent.parsed
  rw [recovered.input,parsed] at parentParsed
  have same := Option.some.inj parentParsed
  exact (congrArg SharedParentInputView.View.grouped same).symm.trans grouped

def multiplicityCandidate (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupChallenge.Draw Goldilocks3) (member : draw ∈ data.job.view.producer.selection.draws)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input)
    (recovered : Recovery data draw first) (framing : AllocatedLookupReadStability.Framing ctx world) :
    LookupMultiplicityFixation.Candidate program first.position world :=
  ⟨candidate data draw member first recovered,grouped data draw first recovered framing⟩

def offsetCandidate (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupChallenge.Draw Goldilocks3) (member : draw ∈ data.job.view.producer.selection.draws)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input)
    (recovered : Recovery data draw first) (framing : AllocatedLookupReadStability.Framing ctx world)
    (lastAt : data.job.view.producer.selection.draws.getLast? = some draw) :
    LookupOffsetCompressionFixation.Candidate program first.position world :=
  ⟨multiplicityCandidate data draw member first recovered framing,lastAt,receipts data⟩

end
end FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery
