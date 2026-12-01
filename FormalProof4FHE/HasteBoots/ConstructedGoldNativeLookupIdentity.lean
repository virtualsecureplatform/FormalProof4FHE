module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob
public import FormalProof4FHE.HasteBoots.ScalarProofFraming
public import FormalProof4FHE.HasteBoots.LookupTerminalDecoding
public import FormalProof4FHE.HasteBoots.EqualityFramingRecovery
public import FormalProof4FHE.HasteBoots.CheckedScalarStatementSize
@[expose] public section

/-! Concrete native Gold helper terminals and false lookup identity claims
reduce to the actual scalar healing/opening lifetime events. Retained objects
and executed receipts derive every geometry, role and decoder admission. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity
open ClassicalGoldRoleBundle (Bundle Stage)
open ConstructedGoldNativeScalarSource (Original)
open ConstructedGoldNativeLookupAllocation (allocation geometry helperTarget helperRole sourceRole)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open NativeExtensionFields (goldilocksBasis)
open NativeFieldWire (goldExtensionValue)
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
local notation "H" => (fun index job dummy => ConstructedGoldNativeLookupJob.helpers bundle stage roots template chooseHelper chooseBatch memory world
  lookup progress after executed index job dummy (Prod.snd (WriterT.run (OracleProgram.run program world))))

def HelperFailure (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index) (dummy : Digest) : Prop :=
  ∃ receipt : NativeGoldHelperVerification.Receipt Memory,
    lookup.helpers.receipts[job.view.checked.ordinal]? = some receipt ∧ receipt ∈ lookup.helpers.receipts ∧
    SingleOpeningLifetimeSoundness.Failure Memory dummy (helperTarget bundle stage roots template receipt.call)
      (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
      (SingleOpeningLifetimeSoundness.clean program) id OracleProgramMachine.step world

include original observed framed parentDomain registryFits proofDomain

/-- A wrong public helper fold enters the native single-opening lifetime at
the retained helper's own calibrated radius and actual original receipt. -/
theorem helper_failure (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index) (dummy : Digest)
    (wrong : NativeHelperPacking.coefficients goldilocksBasis (3+AllocatedLookupTables.helperPadding (ctx := Ctx))
        (goldExtensionValue job.view.checked.helper) ≠
      (ExtensionQuery.coefficientsQuery goldilocksBasis (fun j => goldExtensionValue (job.view.point j))).query.fold
        (H index job dummy)) :
    HelperFailure bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed program index job dummy := by
  have helpers := OpeningReceiptProofSource.helper_execution Ctx chooseHelper chooseBatch memory world lookup progress after executed
  obtain ⟨receipt,atReceipt,member,_,_,_,_,_,_⟩ := LookupHelperClaimMeaning.checked_receipt Ctx chooseHelper memory world
    lookup.body lookup.plan lookup.helpers helpers job.view.checked (List.mem_of_getElem? job.view.checkedAt)
  refine ⟨receipt,atReceipt,member,?_⟩
  exact CanonicalAllocatedHelperCoverage.helper Ctx chooseHelper chooseBatch memory world lookup progress after executed O index job
    Alloc (geometry bundle stage roots template O index job) dummy program (helperTarget bundle stage roots template receipt.call)
    rfl rfl (helperRole stage) (ConstructedGoldNativeLookupAllocation.helper_admitted bundle stage roots template receipt.call)
    observed (D index job).helperFraming (D index job).helperResponseFits wrong

/-- The actual checked helper word is the MLE of the original decoded helper,
or its original accepted native helper receipt has a lifetime PCS failure. -/
theorem helper_truth_or_failure (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index) (dummy : Digest) :
    goldExtensionValue job.view.checked.helper =
      ExtensionQuery.evaluate _ (fun j => goldExtensionValue (job.view.point j))
        (fun cell => PaddedExtension.decode goldilocksBasis (H index job dummy cell)) ∨
    HelperFailure bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed program index job dummy := by
  classical
  by_cases correct : goldExtensionValue job.view.checked.helper =
      ExtensionQuery.evaluate _ (fun j => goldExtensionValue (job.view.point j))
        (fun cell => PaddedExtension.decode goldilocksBasis (H index job dummy cell))
  · exact Or.inl correct
  · right
    apply helper_failure bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed
      original program observed framed parentDomain registryFits proofDomain index job dummy
    exact ExtensionQuery.coefficients_false_claim goldilocksBasis _ _ _ _
      (LookupTerminalDecoding.helper_decodes (padding := AllocatedLookupTables.helperPadding (ctx := Ctx))
        (fun j => goldExtensionValue (job.view.point j)) job.view.checked.helper) correct

/-- Every original helper ordinal is recovered from execution and has this
same truth/failure alternative, without supplied receipt or job witnesses. -/
theorem all_helpers_truth_or_failure (dummy : Digest) :
    ∀ index : Fin (O).ready.jobs.length, ∃ job : LookupExecutionJob.Job O index,
      goldExtensionValue job.view.checked.helper =
        ExtensionQuery.evaluate _ (fun j => goldExtensionValue (job.view.point j))
          (fun cell => PaddedExtension.decode goldilocksBasis (H index job dummy cell)) ∨
      HelperFailure bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed program index job dummy := by
  intro index
  obtain ⟨job⟩ := LookupExecutionJob.recover O index
  exact ⟨job,helper_truth_or_failure bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed
    original program observed framed parentDomain registryFits proofDomain index job dummy⟩

omit original observed framed parentDomain registryFits
include executed

/-- Completion derives a nonempty native scalar proof, and its original byte
bound covers every actual collected round packet. -/
theorem round_domain : NativeScalarTranscriptExtension.RoundDomain (Ctx).proof.algebra := by
  have nonempty := ScalarProofFraming.nonempty_of_finished (O).ready.equality.transcript (O).ready.statement (Ctx).proof.algebra
    (Ctx).scalarFuel world lookup.body.claims (O).scalar
  intro round packet found
  exact lt_of_le_of_lt (ScalarProofFraming.packet_length_le round (Ctx).proof.algebra nonempty packet found) proofDomain.algebraFits

/-- Original root bytes and completed statement construction bound the actual
scalar statement, without a separate statement-size certificate. -/
theorem statement_fits :
    (NativeScalarBatchWire.statementCodec.encode (O).ready.statement).length < TranscriptFrame.lengthLimit := by
  have contract := NativeSharedLookupPrelude.protocol_contract (Ctx).requests.property.le (NativeSharedLookupParent.models (Ctx).requests)
    (O).geometry.geometry.1 (Ctx).proof.values.multiplicities (Ctx).proof.values.roots (Ctx).proof.roots.property
    7 (Ctx).lookupFuel (Ctx).equalityFuel _ world (O).ready (O).prepared
  have small : (O).geometry.geometry.1.val < 64 := by
    rw [←(O).helper_dimensions.1]
    exact CheckedScalarStatementSize.allocated_numVariables Alloc
  exact CheckedScalarStatementSize.fits_of_roots (O).ready.statement (O).ready.jobs (Ctx).proof.roots
    (CheckedScalarStatementSize.built_length _ _ _ _ _ contract.built small contract.dimensions.1)
    contract.rootCount proofDomain.rootsFit

/-- The native child initializer and executed equality prefix derive the
scalar-input frame decoder, including its original complete point history. -/
theorem scalar_decoded : ∃ frames, TranscriptFrame.decodeAll (O).ready.equality.transcript.input = some frames := by
  have readyFramed := EqualityFramingRecovery.prelude_framed (Ctx).requests.property.le (NativeSharedLookupParent.models (Ctx).requests)
    (O).geometry.geometry.1 (Ctx).proof.multiplicities (Ctx).proof.roots (Ctx).lookupFuel (Ctx).equalityFuel
    (OracleProgram.run (NativeSharedLookupParent.prepare NativeGoldBlockCode.description.row (Ctx).registry (Ctx).helper
      (Ctx).parent (Ctx).requests) world).run.1.1 world (O).ready (O).prepared proofDomain.rootsFit
  obtain ⟨frames,bytes,valid⟩ := readyFramed
  exact ⟨frames,by rw [bytes]; exact TranscriptFrame.decodeAll_encodeMany frames valid⟩

include original observed framed parentDomain registryFits

/-- A false original native identity either heals at an actual scalar round,
hits the shared source/hash event, or gives an original helper/source opening
failure. No allocation, geometry, calibration or opening falsity is assumed. -/
theorem false_identity (index : Fin (O).ready.jobs.length) (job : LookupExecutionJob.Job O index) (dummy : Digest)
    (initial : ScalarChainHealing.value (2*index.val+1) (O).ready.statement.claims.val ≠
      some (CanonicalAllocatedIdentity.truth (D index job) dummy)) :
    ∃ receipt : NativeGoldHelperVerification.Receipt Memory,
      lookup.helpers.receipts[job.view.checked.ordinal]? = some receipt ∧ receipt ∈ lookup.helpers.receipts ∧
      (CanonicalAllocatedIdentity.Healing (D index job) dummy ∨
       SingleOpeningLifetimeSoundness.SourceBad dummy (SingleOpeningLifetimeSoundness.clean program) id OracleProgramMachine.step world ∨
       OpeningLifetimeFamily.Failure Memory Memory dummy (helperTarget bundle stage roots template receipt.call)
         (RegistryPublicSource.context Ctx)
         (RegistryPublicSource.origin Ctx (Alloc).entries (Alloc).reachable (Alloc).references
           (AllocatedLookupContext.assemble_spec (Alloc).entries (Alloc).helperHandle (Alloc).references (Alloc).template Ctx (Alloc).assembled).1)
         (NativeBrakedownCalibration.radius .goldilocks (helperRole stage))
         (fun _ => NativeBrakedownCalibration.radius .goldilocks (sourceRole stage)) program OracleProgramMachine.step world) := by
  have helpers := OpeningReceiptProofSource.helper_execution Ctx chooseHelper chooseBatch memory world lookup progress after executed
  obtain ⟨receipt,atReceipt,member,_,_,_,_,_,_⟩ := LookupHelperClaimMeaning.checked_receipt Ctx chooseHelper memory world
    lookup.body lookup.plan lookup.helpers helpers job.view.checked (List.mem_of_getElem? job.view.checkedAt)
  refine ⟨receipt,atReceipt,member,?_⟩
  obtain ⟨frames,decoded⟩ := scalar_decoded bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed proofDomain
  exact CanonicalAllocatedIdentity.false_identity (D index job) dummy frames decoded
    (statement_fits bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed proofDomain)
    (round_domain bundle stage roots template chooseHelper chooseBatch memory world lookup progress after executed
      proofDomain)
    (helperTarget bundle stage roots template receipt.call) rfl rfl (helperRole stage)
    (ConstructedGoldNativeLookupAllocation.helper_admitted bundle stage roots template receipt.call)
    (fun _ => sourceRole stage) (ConstructedGoldNativeLookupAllocation.source_admitted bundle stage roots template) initial

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupIdentity
