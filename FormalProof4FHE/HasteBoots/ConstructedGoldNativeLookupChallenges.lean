module
public import FormalProof4FHE.HasteBoots.CanonicalLookupSourceRecovery
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeIdentityWork
public import FormalProof4FHE.HasteBoots.FirstCompressionLifetime
@[expose] public section

/-! Actual constructed Gold compression and reciprocal misses enter the
existing adaptive lifetime events. Original native draws, raw grouped counts,
read positions, request ordinals and complete public source tables are kept.
The trusted request constructor supplies public size/characteristic guards;
no heap realization or independent y/r/first-read certificate is supplied. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeIdentityWork (Caller)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open InputIndexedOracle (World)
open OracleProgram (Program run)
open NativeFieldWire (goldExtensionValue)
noncomputable section

variable {Memory A : Type} {bundle : Bundle} {stage : Stage} {roots : Vector Digest}
    {template : NativeGoldHelperVerification.Context (Vector Opening)} {program : Program A} {world : World}

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template

def framing (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) : AllocatedLookupReadStability.Framing Ctx world :=
  Classical.choice (ConstructedGoldNativeLookupHealing.read_framing bundle stage roots template caller.chooseHelper caller.chooseBatch
    caller.memory world caller.lookup caller.progress caller.after caller.executed caller.original program caller.observed
    caller.framed caller.parentDomain caller.registryFits caller.proofDomain index (caller.job index))

def CompressionMiss (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) : Prop :=
  LookupTupleTest.compression (caller.origin.ready.jobs.get index).tag.request
    (NativeScalarQueryShape.checked_power _ _ _ (caller.job index).view.shape) (caller.job index).view.enough
    (CanonicalAllocatedJob.sources (caller.data index) dummy)
    (goldExtensionValue (caller.origin.ready.jobs.get index).output.y)

def ReciprocalMiss (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) : Prop :=
  LookupReciprocalStatement.statement (caller.origin.ready.jobs.get index).tag.request
    (NativeScalarQueryShape.checked_power _ _ _ (caller.job index).view.shape) (caller.job index).view.enough
    (CanonicalAllocatedJob.sources (caller.data index) dummy)
    ((Ctx).proof.values.multiplicities[(caller.origin.ready.jobs.get index).tag.ordinal.val]?.getD [])
    (goldExtensionValue (caller.origin.ready.jobs.get index).output.y)
    (goldExtensionValue (caller.origin.ready.jobs.get index).output.r)

/-- The original collector and caller domains recover both the earliest
positive read and complete original parent/source provenance. -/
theorem source_recovered (caller : Caller Memory bundle stage roots template program world)
    (index : Fin caller.origin.ready.jobs.length)
    (draw : NativeLookupChallenge.Draw NativeExtensionFields.Goldilocks3)
    (member : draw ∈ (caller.job index).view.producer.selection.draws)
    (safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world) :
    ∃ first : ProgramFirstStreamRead.First program world draw.coefficients.phase.pending.input,
      Nonempty (CanonicalLookupSourceRecovery.Recovery (caller.data index) draw first) := by
  obtain ⟨before,bytes,valid⟩ := caller.framed
  exact CanonicalLookupSourceRecovery.recover_first (caller.data index) draw member (framing caller index)
    caller.parentDomain before bytes valid safe

/-- Completion's own first compression draw supplies its attained event.
The request constructor and original parent bytes derive the degree budget. -/
theorem compression_covered (caller : Caller Memory bundle stage roots template program world)
    (policy : NativeSharedLookupValues.Policy) (requests : Vector NativeLookupRequestWire.Request)
    (rebuilt : LookupRequestRebuild.rebuild policy requests = some (Ctx).requests)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) (miss : CompressionMiss caller index dummy) :
    SeedQuoteOrder.Bad OracleProgramMachine.step program world ∨ FirstCompressionLifetime.Event program dummy world := by
  classical
  by_cases safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world
  · right
    obtain ⟨draw,_,head,_,decoded,_⟩ := LookupProducedEndpoints.draws _ _ _ _ (caller.job index).view.produced
    have member := List.mem_of_mem_head? (by rw [head]; rfl)
    obtain ⟨first,⟨recovered⟩⟩ := source_recovered caller index draw member safe
    let base := CanonicalLookupSourceRecovery.candidate (caller.data index) draw member first recovered
    have bounded := FirstCompressionCandidate.budget_of_payload base (LookupRequestRebuild.valid rebuilt) caller.parentDomain.1
    let candidate : FirstCompressionCandidate.Candidate program first.position world := ⟨base,head,bounded⟩
    have value : base.draw.value = goldExtensionValue (caller.origin.ready.jobs.get index).output.y :=
      (LookupCompressionKernel.draw_value base).trans (LookupScalarKernel.decoded_value draw.coefficients _ decoded).symm
    have tested : LookupTupleTest.test base dummy base.draw.value := by
      rw [LookupTupleTest.test_full base dummy safe,value]
      exact miss
    exact ⟨first.position,candidate,LookupCompressionKernel.of_test base dummy tested⟩
  · exact Or.inl (not_not.mp safe)

/-- The literal accepted offset and original grouped count row supply the
attained reciprocal event. Request rebuilding derives the characteristic
guard; actual receipts attach the earlier compression value on the same job. -/
theorem reciprocal_covered (caller : Caller Memory bundle stage roots template program world)
    (policy : NativeSharedLookupValues.Policy) (requests : Vector NativeLookupRequestWire.Request)
    (rebuilt : LookupRequestRebuild.rebuild policy requests = some (Ctx).requests)
    (index : Fin caller.origin.ready.jobs.length) (dummy : Digest) (miss : ReciprocalMiss caller index dummy) :
    SeedQuoteOrder.Bad OracleProgramMachine.step program world ∨ OffsetLifetimeWork.Event program dummy world := by
  classical
  by_cases safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world
  · right
    obtain ⟨_,draw,_,lastAt,_,⟨budget,collected⟩,_,_⟩ := CanonicalLookupSourceRecovery.endpoints (caller.data index)
    have member := List.mem_of_mem_getLast? (by rw [lastAt]; rfl)
    obtain ⟨first,⟨recovered⟩⟩ := source_recovered caller index draw member safe
    let candidate := CanonicalLookupSourceRecovery.offsetCandidate (caller.data index) draw member first recovered
      (framing caller index) lastAt
    have event : LookupOffsetKernel.Event candidate dummy world := by
      refine ⟨budget,?_⟩
      erw [collected]
      rw [LookupReciprocalStatement.test_full candidate.toCandidate dummy _ safe]
      exact miss
    have original := (caller.job index).original
    rw [NativeSharedLookupParent.models_list] at original
    have spec := (LookupRequestRebuild.valid rebuilt) _ original
    exact OffsetClassKernel.of_candidate candidate dummy (NativeTupleLookupConfig.logical_lt_characteristic _ _ _ spec.1) event
  · exact Or.inl (not_not.mp safe)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupChallenges
