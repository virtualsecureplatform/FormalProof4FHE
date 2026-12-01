module
public import FormalProof4FHE.HasteBoots.NativeRegistryContextLog
@[expose] public section

/-! Original registry slots retain their selected owner and parameter
preimage in the old first-read cache, outside the two existing ordering events. -/
namespace FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored)
open NativeCanonicalLookupWire (Source)
open NativeTranscript (Transcript)
open InputIndexedOracle (Input World)
open OracleProgram (Program run runPrefix)
noncomputable section

def Bad {A : Type} (program : Program A) (world : World) : Prop :=
  SeedQuoteOrder.Bad OracleProgramMachine.step program world ∨ ProgramContextTarget.Bad program world

def CachedAtFirst {A : Type} (program : Program A) (world : World) (input : Input) (key : Source)
    (parameters : NativeBrakedownContext.Parameters Stored) : Prop :=
  ∃ first : ProgramFirstStreamRead.First program world input,
    (key,SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2) ∈
      ProgramSourceReadCut.entries program first.position world ∧
    SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
      SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2 ∧
    (JointHashCache.project (runPrefix first.position program world).run.2).cache (GoldContextInput.bytes parameters) = some key.1

def RegistryCached {A : Type} (program : Program A) (world : World) (registry : Vector (Oracle Stored))
    (result : NativeSharedLookupBody.Bound) : Prop :=
  ∃ sources : Vector Source,
    (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row registry.val) world).run.1 = some sources.val ∧
    ∀ slot : Fin registry.val.length, ∃ key, sources.val[slot.val]? = some key ∧ key.2 = (registry.val.get slot).root ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (registry.val.get slot).parameters) world).run.1 = some key.1 ∧
      ∀ entry ∈ result.machine.completed, CachedAtFirst program world entry.coefficients.phase.pending.input key (registry.val.get slot).parameters

theorem upgrade {A : Type} (program : Program A) (world : World) (registry : Vector (Oracle Stored))
    (result : NativeSharedLookupBody.Bound)
    (selected : NativeLookupScalarFirstRead.RegistryAtFirst program world NativeGoldBlockCode.description.row registry result)
    (observed : (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row registry.val) world).run.2.Sublist (run program world).run.2) :
    RegistryCached program world registry result ∨ ProgramContextTarget.Bad program world := by
  by_cases bad : ProgramContextTarget.Bad program world
  · exact Or.inr bad
  obtain ⟨sources,computed,_,cuts⟩ := selected
  left
  refine ⟨sources,computed,?_⟩
  intro slot
  obtain ⟨key,keyAt,context,root⟩ := NativeRegistryAncestry.contexts_slot NativeGoldBlockCode.description.row registry.val world sources.val computed slot
  refine ⟨key,keyAt,root,context,?_⟩
  intro entry member
  have source := List.mem_of_getElem? keyAt
  have full := (SelectedSourceContext.contexts_log NativeGoldBlockCode.description.row registry.val world sources.val computed
    (registry.val.get slot) (List.get_mem _ _)).trans observed
  rcases SelectedSourceContext.cached program world entry.coefficients.phase.pending.input key (cuts entry member key source)
      (registry.val.get slot).parameters context full with available | impossible
  · exact available
  · exact (bad impossible).elim

theorem completed {A Memory : Type} (dummy : NativeRootMessage.Digest) (program : Program A)
    (ctx : NativeGoldHelperVerification.Context (Vector NativeGoldBatchOpening.Opening))
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : NativeGoldLookupVerification.Prepared Memory)
    (sources : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.1.phase =
      .batches prepared sources (.verification (.done after)))
    (observed : (run (NativeGoldLookupVerification.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (small : NativeLookupCheckedMessageBounds.Small ctx.requests)
    (count : ctx.registry.val.length ≤ 2^21) (budget : NativeLookupScalarCheckedFrames.repetitions ctx.requests ≤ 2^20) :
    RegistryCached program world ctx.registry prepared.body ∨ Bad program world := by
  rcases NativeLookupScalarFirstRead.completed dummy program ctx single batch memory world prepared sources after computed observed framed small count budget with selected | bad
  · have actual := NativeGoldLookupVerification.program_batches_origin ctx single batch memory world prepared sources (.verification (.done after)) computed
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
    have contexts := (NativeRegistryContextLog.protocol NativeGoldBlockCode.description.row ctx.registry ctx.helper ctx.parent ctx.requests ctx.proof
      ctx.lookupFuel ctx.equalityFuel ctx.scalarFuel world prepared.body body).trans
      (nativeLog.trans ((NativeGoldLookupVerification.program_helpers ctx single batch memory world).trans observed))
    rcases upgrade program world ctx.registry prepared.body selected contexts with available | bad
    · exact Or.inl available
    · exact Or.inr (Or.inr bad)
  · exact Or.inr (Or.inl bad)

end
end FormalProof4FHE.HasteBoots.NativeLookupContextAtFirst
