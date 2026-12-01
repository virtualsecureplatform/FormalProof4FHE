module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupScalarReceipts
public import FormalProof4FHE.HasteBoots.CanonicalAllocatedIdentity
@[expose] public section

/-! Build the existing complete canonical native job from actual caller
execution and the retained Gold objects. Allocation, original geometries,
source/helper framing and response bounds are derived at this boundary. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeScalarSource (Original)
open ConstructedGoldNativeLookupAllocation (allocation geometry)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open NativeTranscript (Observation)
noncomputable section

variable {Memory : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    (chooseHelper : NativeGoldPcsProgram.Scheduler Memory) (chooseBatch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : InputIndexedOracle.World)
    (lookup : NativeGoldLookupVerification.Prepared Memory) (progress : NativeSharedSourceClaims.Progress)
    (after : NativeDeferredBatchVerification.Progress Memory)
    (executed : (OracleProgram.run (NativeGoldLookupVerification.program
      (ConstructedGoldNativeLookupContext.context bundle stage roots template) chooseHelper chooseBatch memory) world).run.1.phase =
        .batches lookup progress (.verification (.done after)))

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template
local notation "O" => ConstructedGoldNativeLookupScalarReceipts.origin bundle stage roots template chooseHelper chooseBatch
  memory world lookup progress after executed
local notation "Alloc" => allocation bundle stage roots template

/-- The original proof-root ordinal and retained helper allocation fix this
raw public-history family. The helper's three lanes are not flattened. -/
def helpers (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index)
    (dummy : Digest) (history : List Observation) :=
  CanonicalAllocatedTables.helpers Alloc O index job (geometry bundle stage roots template O index job) dummy history

def data {A : Type} (original : Original stage) (program : OracleProgram.Program A)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program Ctx chooseHelper chooseBatch memory) world).run.2.Sublist
      (OracleProgram.run program world).run.2)
    (framed : NativeTranscriptFraming.Framed (Ctx).parent)
    (parentDomain : NativeLookupParentFraming.Domain (Ctx).registry.val (Ctx).requests)
    (registryFits : ∀ sources : Vector NativeCanonicalLookupWire.Source,
      (OracleProgram.run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row (Ctx).registry.val) world).run.1 = some sources.val →
        (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit)
    (proofDomain : SharedProofSerializationDomain.Domain (Ctx).proof)
    (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index) :
    CanonicalAllocatedJob.Job (Memory := Memory) Ctx Alloc program world := by
  have helperWidth : (Ctx).helper.width.val ≤ 4 :=
    (le_of_eq (ConstructedGoldNativeLookupContext.helper_widths bundle stage).1).trans (by decide)
  have sourceSmall := ConstructedGoldNativeLookupContext.registry_small bundle stage original roots
  have sourceFraming := (CollectedBatchFramingRecovery.receipts_framed Ctx chooseHelper chooseBatch memory world
    lookup progress after executed helperWidth sourceSmall framed parentDomain registryFits proofDomain).2
  have helperFraming := (HelperReceiptFramingRecovery.receipts_framed Ctx chooseHelper chooseBatch memory world
    lookup progress after executed helperWidth framed parentDomain registryFits proofDomain).2
  exact ⟨chooseHelper,chooseBatch,memory,lookup,progress,after,executed,O,index,job,
    geometry bundle stage roots template O index job,observed,sourceFraming,
    OpeningReceiptProofSource.source_response_fits Ctx chooseHelper chooseBatch memory world lookup progress after executed proofDomain,
    helperFraming,
    OpeningReceiptProofSource.helper_response_fits Ctx chooseHelper chooseBatch memory world lookup progress after executed proofDomain⟩

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob
