module
public import FormalProof4FHE.HasteBoots.NativeDeferredBatchCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldHelperCheckedExtension
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext
public import FormalProof4FHE.HasteBoots.ClassicalGoldParameterBounds
@[expose] public section

/-! The constructed lookup caller derives helper, source-claim and deferred
batch extensions from its actual execution and original role borrows. The
incoming scalar-body transcript still needs its own framing proof. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupCheckedFrames
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeLookupContext (context registry registry_parameters helperStage)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem registry_bounds (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (slot : Fin (registry bundle stage roots).val.length) :
    ((registry bundle stage roots).val.get slot).parameters.width.val ≤ 4 ∧
      ((registry bundle stage roots).val.get slot).parameters.numVariables.val ≤ 21 := by
  rw [registry_parameters]
  exact ⟨ClassicalGoldParameterBounds.stage_width bundle stage,ClassicalGoldParameterBounds.stage_arity bundle stage⟩

theorem initialized {Memory : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    (chooseHelper : NativeGoldPcsProgram.Scheduler Memory) (chooseBatch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (lookup : NativeGoldLookupVerification.Prepared Memory)
    (progress : NativeSharedSourceClaims.Progress) (after : NativeDeferredBatchVerification.Progress Memory)
    (computed : (run (NativeGoldLookupVerification.program (context bundle stage roots template) chooseHelper chooseBatch memory) world).run.1.phase =
      .batches lookup progress (.verification (.done after))) :
    Extends lookup.body.parent after.parent ∧
      (NativeTranscriptFraming.Framed lookup.body.parent →
        NativeDeferredBatchFraming.ValidProgress template.tables template.fieldFuel after) := by
  let ctx := context bundle stage roots template
  have actual := NativeGoldLookupVerification.program_batches_origin ctx chooseHelper chooseBatch memory world lookup progress
    (.verification (.done after)) computed
  have small := registry_bounds bundle stage roots
  have sourceSmall : AllocatedSourceClaimFraming.RegistrySmall ctx.registry := by
    intro slot
    exact ⟨(small slot).1,lt_of_le_of_lt (small slot).2 (by decide)⟩
  have helper := NativeGoldHelperCheckedExtension.prepared_extension ctx chooseHelper memory world lookup actual.1
    (ClassicalGoldParameterBounds.stage_width bundle (helperStage stage))
    (ClassicalGoldParameterBounds.stage_arity bundle (helperStage stage))
  have sources := AllocatedSourceClaimFraming.program NativeGoldBlockCode.description.row ctx.registry sourceSmall ctx.requests lookup.query
    ctx.proof.sources (NativeGoldLookupVerification.initial lookup) world
  change Extends lookup.helpers.lastAccepted (run (NativeGoldLookupVerification.sourceProgram ctx lookup) world).run.1.progress.state.parent at sources
  rw [actual.2.1] at sources
  have batches := NativeDeferredBatchCheckedFrames.program (NativeGoldLookupVerification.batchContext ctx progress)
    chooseBatch lookup.helpers.memory world (.done after) actual.2.2.1 small
    (fun group => (SourceClaimGroupCardinality.collected_group_le_one ctx chooseHelper chooseBatch memory world lookup progress after computed group).trans
      (by decide +kernel : 1 ≤ 2^21))
  exact ⟨helper.trans (sources.trans batches.1),fun framed => batches.2
    (NativeTranscriptFraming.of_extension (NativeTranscriptFraming.of_extension framed helper) sources)⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupCheckedFrames
