module
public import FormalProof4FHE.HasteBoots.CanonicalLookupArithmetic
public import FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery
public import FormalProof4FHE.HasteBoots.CallerEqualityResidual
public import FormalProof4FHE.HasteBoots.EqualityLifetime
@[expose] public section

/-! Actual canonical native equality misses recover the existing attained
adaptive event. Original coefficient reads, parent/root provenance, factor
receipts, complete source/helper tables and coordinate order are derived
from that same execution, without an independent heap realization. -/
namespace FormalProof4FHE.HasteBoots.CanonicalLookupEquality
open scoped BigOperators
open NativeGoldHelperVerification (Context)
open NativePrefixCodec (Vector)
open NativeGoldBatchOpening (Opening)
open InputIndexedOracle (World)
open OracleProgram (Program run)
open NativeExtensionFields (Goldilocks3)
noncomputable section
variable {Memory A : Type} {ctx : Context (Vector Opening)} {allocation : AllocatedFamilyFunctions.Allocation ctx}
    {program : Program A} {world : World}

structure Recovery (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupEquality.Draw data.origin.geometry.geometry.1.val NativeExtensionFields.Goldilocks3)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input) where
  family : OriginalScalarFamily.Family program first.position world
  registry : family.parent.registry = ctx.registry
  helper : family.parent.helper = ctx.helper
  requests : family.parent.requests = ctx.requests
  input : family.input = draw.coefficients.phase.pending.input
  roots : family.roots = ctx.proof.roots
  ancestry : AllocatedLookupReadStability.Ancestry data.origin data.index data.job (run program world).run.2

def candidate (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (rootsFit : (NativeRootMessage.encode ctx.proof.roots.val ctx.proof.roots.property).length < TranscriptFrame.lengthLimit)
    (draw : NativeLookupEquality.Draw data.origin.geometry.geometry.1.val NativeExtensionFields.Goldilocks3)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input)
    (drawAt : data.origin.ready.machine.draws[data.index.val]? = some draw) (recovered : Recovery data draw first) :
    EqualityFamilyCandidate.Candidate program first.position world :=
  ⟨⟨ctx,data.lookup.body,allocation,data.origin,data.index,data.job,data.geometry,recovered.family,
      recovered.registry,recovered.helper,recovered.requests,recovered.roots⟩,
    draw,drawAt,recovered.input,
    ⟨first.position,first.offset,first.count,first.next,by rw [recovered.input]; exact first.active,
      first.history,by rw [recovered.input]; exact first.fresh,first.positive,by rw [recovered.input]; exact first.outputAt⟩,
    rfl,recovered.ancestry,rootsFit⟩

theorem recover (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (rootsFit : (NativeRootMessage.encode ctx.proof.roots.val ctx.proof.roots.property).length < TranscriptFrame.lengthLimit)
    (draw : NativeLookupEquality.Draw data.origin.geometry.geometry.1.val NativeExtensionFields.Goldilocks3)
    (member : draw ∈ data.origin.ready.machine.draws)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input)
    (framing : AllocatedLookupReadStability.Framing ctx world)
    (safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (before : List TranscriptFrame.Frame) (bytes : ctx.parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ frame ∈ before, TranscriptFrame.Valid frame)
    (parentDomain : NativeLookupParentFraming.Domain ctx.registry.val ctx.requests) : Nonempty (Recovery data draw first) := by
  obtain ⟨family,registry,helper,requests,input,roots⟩ := AllocatedEqualityParentFamily.with_roots
    allocation.entries allocation.helperHandle allocation.references allocation.template data.chooseHelper data.chooseBatch data.memory
    _ (congrArg Prod.fst (CanonicalNativeHealingCoverage.allocated_packet data)) data.lookup data.progress data.after data.executed data.origin
    rootsFit draw member program (CanonicalLookupSourceRecovery.observed data) framing first safe before bytes valid parentDomain
  have ancestry := AllocatedLookupReadStability.allocated_ancestry allocation.entries allocation.helperHandle allocation.references allocation.template
    data.chooseHelper data.chooseBatch data.memory _ (congrArg Prod.fst (CanonicalNativeHealingCoverage.allocated_packet data)) data.lookup data.progress data.after data.executed
    data.origin data.index data.job framing (run program world).run.2 (CanonicalLookupSourceRecovery.observed data)
  exact ⟨⟨family,registry,helper,requests,input,roots,ancestry⟩⟩

theorem first (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (draw : NativeLookupEquality.Draw data.origin.geometry.geometry.1.val NativeExtensionFields.Goldilocks3)
    (member : draw ∈ data.origin.ready.machine.draws) (positive : 0 < data.origin.geometry.geometry.1.val) :
    Nonempty (ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input) := by
  have contract := NativeSharedLookupPrelude.protocol_contract ctx.requests.property.le (NativeSharedLookupParent.models ctx.requests)
    data.origin.geometry.geometry.1 ctx.proof.values.multiplicities ctx.proof.roots.val ctx.proof.roots.property
    7 ctx.lookupFuel ctx.equalityFuel _ world data.origin.ready data.origin.prepared
  obtain ⟨transcript,_,machine,observations⟩ := contract.lookup
  have traced := EqualityCollectorLogs.request data.origin.geometry.geometry.1.val ctx.equalityFuel transcript
    ctx.proof.roots.val ctx.proof.roots.property world
  rw [← machine] at traced
  have source := traced.2 draw member
  have inPrelude : (run (NativeLookupEquality.request NativeExtensionFields.goldilocksBasis 7 data.origin.geometry.geometry.1.val
      ctx.equalityFuel transcript ctx.proof.roots.val ctx.proof.roots.property) world).run.2.Sublist
      (run (NativeSharedLookupPrelude.protocol ctx.requests.property.le (NativeSharedLookupParent.models ctx.requests)
        data.origin.geometry.geometry.1 ctx.proof.values.multiplicities ctx.proof.roots.val ctx.proof.roots.property
        7 ctx.lookupFuel ctx.equalityFuel (LookupExecutionOrigin.childStart NativeGoldBlockCode.description.row
          ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof world)) world).run.2 := by
    rw [NativeSharedLookupPrelude.run_protocol]
    dsimp only
    rw [observations]
    exact List.sublist_append_right _ _
  have native := CanonicalLookupSourceRecovery.native data
  have logged := (LookupPreludeTrace.logged_of_success data.origin native.1).trans native.2
  exact EqualityCollectorLogs.source_first draw.coefficients world program
    (EqualityCollectorLogs.mono source.1 (inPrelude.trans logged)) source.2 positive

theorem test (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (rootsFit : (NativeRootMessage.encode ctx.proof.roots.val ctx.proof.roots.property).length < TranscriptFrame.lengthLimit)
    (draw : NativeLookupEquality.Draw data.origin.geometry.geometry.1.val Goldilocks3)
    (first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input)
    (drawAt : data.origin.ready.machine.draws[data.index.val]? = some draw)
    (recovered : Recovery data draw first)
    (attached : EqualityFactorCandidate.Candidate program first.position world)
    (named : attached.family = candidate data rootsFit draw first drawAt recovered)
    (evidence : NativeGoldLookupEquality.DrawEvidence draw (List.ofFn data.job.view.eqPoint))
    (dummy : NativeRootMessage.Digest) (safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (missed : CanonicalLookupArithmetic.EqualityMiss data dummy) :
    EqualityCandidateResidual.test attached dummy attached.family.draw.point := by
  obtain ⟨family,compression,offset,y,r⟩ := attached
  dsimp only at named
  cases named
  have full : EqualityCandidateResidual.scalar
      ⟨candidate data rootsFit draw first drawAt recovered,compression,offset,y,r⟩ dummy =
      CanonicalLookupArithmetic.residual data dummy := by
    rw [EqualityCandidateResidual.scalar_full _ dummy safe]
    rfl
  have scalarMiss : (∃ cell, EqualityCandidateResidual.scalar
      ⟨candidate data rootsFit draw first drawAt recovered,compression,offset,y,r⟩ dummy cell ≠ 0) ∧
      (∑ cell, PackedEqualityCube.weight (fun index => NativeFieldWire.goldExtensionValue (data.job.view.eqPoint index)) cell *
        EqualityCandidateResidual.scalar ⟨candidate data rootsFit draw first drawAt recovered,compression,offset,y,r⟩ dummy cell) = 0 := by
    rw [full]
    exact missed
  exact (CallerEqualityResidual.test_cast data.job.view.dimension _ draw.point _
    (CallerEqualityResidual.point_heq data.job.view.dimension draw.point data.job.view.eqPoint evidence.value)).mpr scalarMiss

theorem covered (data : CanonicalAllocatedJob.Job (Memory := Memory) ctx allocation program world)
    (rootsFit : (NativeRootMessage.encode ctx.proof.roots.val ctx.proof.roots.property).length < TranscriptFrame.lengthLimit)
    (framing : AllocatedLookupReadStability.Framing ctx world)
    (parentDomain : NativeLookupParentFraming.Domain ctx.registry.val ctx.requests)
    (before : List TranscriptFrame.Frame) (bytes : ctx.parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ frame ∈ before, TranscriptFrame.Valid frame) (dummy : NativeRootMessage.Digest)
    (safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world)
    (missed : CanonicalLookupArithmetic.EqualityMiss data dummy) : EqualityLifetime.Event program dummy world := by
  obtain ⟨draw,drawAt,evidence⟩ := data.job.equality
  have positive : 0 < data.origin.geometry.geometry.1.val := by
    rw [data.job.view.dimension]
    exact CallerEqualityResidual.positive (CanonicalLookupArithmetic.residual data dummy) _ missed
  obtain ⟨first⟩ := first data draw (List.mem_of_getElem? drawAt) positive
  obtain ⟨recovered⟩ := recover data rootsFit draw (List.mem_of_getElem? drawAt) first framing safe before bytes valid parentDomain
  let family := candidate data rootsFit draw first drawAt recovered
  have native := CanonicalLookupSourceRecovery.native data
  obtain ⟨candidate,named⟩ := EqualityFactorCandidate.attach family native.1 native.2
  have tested := test data rootsFit draw first drawAt recovered candidate named evidence dummy safe missed
  have event := EqualityCandidateKernel.of_test candidate dummy tested
  exact ⟨first.position,candidate.family.selection.family.input,candidate.family.selection.index.val,
    ⟨⟨candidate,rfl,rfl⟩,event⟩⟩

end
end FormalProof4FHE.HasteBoots.CanonicalLookupEquality
