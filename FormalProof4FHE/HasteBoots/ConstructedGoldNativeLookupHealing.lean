module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity
public import FormalProof4FHE.HasteBoots.CanonicalNativeHealingCoverage
public import FormalProof4FHE.HasteBoots.LookupFramingRecovery
@[expose] public section

/-! The constructed native Gold caller recovers its actual scalar healing
into the adaptive attained event. Original serialization domains discharge
read framing; seed-order and shared hash exceptions remain explicit. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeScalarSource (Original)
open ConstructedGoldNativeLookupAllocation (allocation helperTarget helperRole sourceRole)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
noncomputable section

variable {Memory A : Type} (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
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

variable (original : Original stage) (program : OracleProgram.Program A)
    (observed : (OracleProgram.run (NativeGoldLookupVerification.program
      (ConstructedGoldNativeLookupContext.context bundle stage roots template) chooseHelper chooseBatch memory) world).run.2.Sublist
        (OracleProgram.run program world).run.2)
    (framed : NativeTranscriptFraming.Framed (ConstructedGoldNativeLookupContext.context bundle stage roots template).parent)
    (parentDomain : NativeLookupParentFraming.Domain (ConstructedGoldNativeLookupContext.context bundle stage roots template).registry.val
      (ConstructedGoldNativeLookupContext.context bundle stage roots template).requests)
    (registryFits : ∀ sources : Vector NativeCanonicalLookupWire.Source,
      (OracleProgram.run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row
        (ConstructedGoldNativeLookupContext.context bundle stage roots template).registry.val) world).run.1 = some sources.val →
          (NativeCanonicalLookupWire.sourcesCodec.encode sources).length < TranscriptFrame.lengthLimit)
    (proofDomain : SharedProofSerializationDomain.Domain (ConstructedGoldNativeLookupContext.context bundle stage roots template).proof)

local notation "D" => (ConstructedGoldNativeLookupJob.data bundle stage roots template chooseHelper chooseBatch memory world
  lookup progress after executed original program observed framed parentDomain registryFits proofDomain)

include executed original observed framed parentDomain registryFits proofDomain

/-- Actual native preparation derives the old-log read framing from the
original parent and serialization domains. -/
theorem read_framing (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index) :
    Nonempty (AllocatedLookupReadStability.Framing Ctx world) := by
  have available := framed
  obtain ⟨before,bytes,valid⟩ := available
  exact LookupFramingRecovery.job_framing (D index job) before bytes valid parentDomain registryFits
    proofDomain.groupedFits proofDomain.flatFits

/-- Healing keeps the actual reader position, input and original ordinal.
No read-framing or seed-order safety certificate is supplied. -/
theorem recover (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index) (dummy : Digest)
    (healing : CanonicalAllocatedIdentity.Healing (D index job) dummy) :
    (∃ position input, CanonicalAttainableEvent.Event program position input index.val dummy world) ∨
      NativeRootFamilyLifetime.Bad dummy (OracleProgram.run program world).run.2 ∨
      SeedQuoteOrder.Bad OracleProgramMachine.step program world := by
  classical
  by_cases safe : ¬SeedQuoteOrder.Bad OracleProgramMachine.step program world
  · obtain ⟨framing⟩ := read_framing bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed
      original program observed framed parentDomain registryFits proofDomain index job
    have available := framed
    obtain ⟨before,bytes,valid⟩ := available
    rcases CanonicalNativeHealingCoverage.recover (D index job) dummy proofDomain.rootsFit
        (ConstructedGoldNativeLookupIdentity.statement_fits bundle stage roots template chooseHelper chooseBatch memory world
          lookup progress after executed proofDomain)
        (ConstructedGoldNativeLookupIdentity.round_domain bundle stage roots template chooseHelper chooseBatch memory world
          lookup progress after executed proofDomain)
        framing safe before bytes valid parentDomain healing with attained | bad
    · exact Or.inl attained
    · exact Or.inr (Or.inl bad)
  · exact Or.inr (Or.inr (not_not.mp safe))

/-- False native identity claims reach the priced scalar event or their
original seed-order/hash/helper/source alternatives, at the actual receipt. -/
theorem false_identity_covered (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index) (dummy : Digest)
    (initial : ScalarChainHealing.value (2*index.val+1) (O).ready.statement.claims.val ≠
      some (CanonicalAllocatedIdentity.truth (D index job) dummy)) :
    ∃ receipt : NativeGoldHelperVerification.Receipt Memory,
      lookup.helpers.receipts[job.view.checked.ordinal]? = some receipt ∧ receipt ∈ lookup.helpers.receipts ∧
      (CanonicalScalarLifetime.Event program dummy world ∨
       SeedQuoteOrder.Bad OracleProgramMachine.step program world ∨
       SingleOpeningLifetimeSoundness.SourceBad dummy (SingleOpeningLifetimeSoundness.clean program) id OracleProgramMachine.step world ∨
       OpeningLifetimeFamily.Failure Memory Memory dummy (helperTarget bundle stage roots template receipt.call)
         (RegistryPublicSource.context Ctx)
         (RegistryPublicSource.origin Ctx (Alloc).entries (Alloc).reachable (Alloc).references
           (AllocatedLookupContext.assemble_spec (Alloc).entries (Alloc).helperHandle (Alloc).references (Alloc).template Ctx (Alloc).assembled).1)
         (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
         (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) program OracleProgramMachine.step world) := by
  obtain ⟨receipt,atReceipt,member,alternatives⟩ := ConstructedGoldNativeLookupIdentity.false_identity bundle stage roots template
    chooseHelper chooseBatch memory world lookup progress after executed original program observed framed parentDomain registryFits
    proofDomain index job dummy initial
  refine ⟨receipt,atReceipt,member,?_⟩
  rcases alternatives with healing | bad | pcs
  · rcases recover bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed
        original program observed framed parentDomain registryFits proofDomain index job dummy healing with attained | bad | order
    · obtain ⟨position,input,event⟩ := attained
      exact Or.inl ⟨position,input,index.val,event⟩
    · exact Or.inr (Or.inr (Or.inl (ProgramOpeningLifetime.root_bad program world dummy bad)))
    · exact Or.inr (Or.inl order)
  · exact Or.inr (Or.inr (Or.inl bad))
  · exact Or.inr (Or.inr (Or.inr pcs))

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupHealing
