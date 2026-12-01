module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupContext
public import FormalProof4FHE.HasteBoots.AllocatedFamilyFunctions
public import FormalProof4FHE.HasteBoots.CanonicalAllocatedHelperCoverage
@[expose] public section

/-! The concrete retained Gold objects derive the native lookup's allocation,
all source/helper geometries, and its independent single/batch calibrations.
Helper targets retain actual call data and the original parent profile. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation
open ClassicalGoldRoleBundle (Bundle Stage roleIndex entry parameters)
open ConstructedGoldNativeScalarSource (Original)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open ConstructedGoldNativeLookupContext (context helperStage references)
noncomputable section

def allocation (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening)) :
    AllocatedFamilyFunctions.Allocation (context bundle stage roots template) :=
  ⟨bundle.entries,ConstructedGoldRegistryTargets.configured_reachable bundle.entries (ClassicalGoldRoleBundle.configured bundle),
    (roleIndex (helperStage stage)).val,references stage roots,template,
    ConstructedGoldNativeLookupContext.assembled bundle stage roots template⟩

theorem parameter_geometry (bundle : Bundle) (stage : Stage) :
    GoldHistorySourceTable.Geometry (parameters bundle stage) :=
  ⟨(ConstructedGoldSourceDescriptor.physical_dimensions _ (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage))).symm,
    ConstructedGoldSourceDescriptor.message_length _ (ClassicalGoldRoleBundle.entry_good bundle (roleIndex stage))⟩

/-- Constructor geometry covers every original source slot and the helper,
including unused slots and aliases, without assuming any opening truthful. -/
theorem geometry (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    {world : InputIndexedOracle.World} {body : NativeSharedLookupBody.Bound}
    (origin : AllocatedLookupIdentity.NativeOrigin (context bundle stage roots template) world body)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index) :
    AllocatedLookupTables.Geometry origin index job := by
  constructor
  ·
    intro column
    change GoldHistorySourceTable.Geometry (((context bundle stage roots template).registry.val.get (job.slots.slot column)).parameters)
    erw [ConstructedGoldNativeLookupContext.registry_parameters]
    exact parameter_geometry bundle stage
  · exact parameter_geometry bundle (helperStage stage)

def sourceRole (stage : Stage) := ConstructedGoldArithmeticCalibration.role stage
def helperRole (stage : Stage) := ConstructedGoldArithmeticCalibration.role (helperStage stage)

/-- This target is the selected native helper call, anchored at the original
parent profile. Its actual root/query/claimed row/opening are retained. -/
def helperTarget (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) : NativeGoldPcsExecution.Context :=
  let ctx := context bundle stage roots template
  NativeGoldHelperVerification.context ctx.tables ctx.helper ctx.fieldFuel ctx.parent call

theorem helper_admitted (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    (call : NativeSharedLookupHelpers.Call NativeGoldPcsOpening.Opening) :
    SingleOpeningCalibration.Matches (helperTarget bundle stage roots template call) (helperRole stage) := by
  have compatible := (ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage stage))).compatible
  exact ⟨compatible.width,compatible.height,compatible.message,compatible.queries⟩

theorem source_admitted (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    (slot : Fin (context bundle stage roots template).registry.val.length) :
    NativeGoldBatchCalibration.Matches (RegistryPublicSource.context (context bundle stage roots template) slot) (sourceRole stage) := by
  have compatible := (ClassicalGoldRoleBundle.target bundle (roleIndex stage)).compatible
  have same := ConstructedGoldNativeLookupContext.registry_parameters bundle stage roots slot
  constructor
  · change ((context bundle stage roots template).registry.val.get slot).parameters.width.val = _
    erw [same]
    exact compatible.width
  · change NativeGoldBlockCode.logSize ((context bundle stage roots template).registry.val.get slot).parameters.code = _
    erw [same]
    exact compatible.height
  · change ((context bundle stage roots template).registry.val.get slot).parameters.code.messageBlocks.val = _
    erw [same]
    exact compatible.message
  · change 544 ≤ ((context bundle stage roots template).registry.val.get slot).parameters.queries.val
    erw [same]
    exact compatible.queries

private theorem radius_of_metadata (p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (role : NativeBrakedownCalibration.Role)
    (height : NativeGoldBlockCode.logSize p.code = NativeBrakedownCalibration.height .goldilocks role)
    (message : p.code.messageBlocks.val = NativeBrakedownCalibration.message .goldilocks role) :
    ParameterDecodingRadius.ofParameters p = NativeBrakedownCalibration.radius .goldilocks role := by
  rw [ParameterDecodingRadius.ofParameters,height,message]
  rfl

theorem helper_radius (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening)) :
    CanonicalAllocatedTables.helperRadius (context bundle stage roots template) =
      ConstructedGoldArithmeticCalibration.radius (helperStage stage) := by
  unfold CanonicalAllocatedTables.helperRadius
  change ParameterDecodingRadius.ofParameters (parameters bundle (helperStage stage)) = _
  have compatible := (ClassicalGoldRoleBundle.target bundle (roleIndex (helperStage stage))).compatible
  exact radius_of_metadata _ _ compatible.height compatible.message

theorem source_radius (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    (slot : Fin (context bundle stage roots template).registry.val.length) :
    CanonicalAllocatedTables.sourceRadius (context bundle stage roots template) slot =
      ConstructedGoldArithmeticCalibration.radius stage := by
  unfold CanonicalAllocatedTables.sourceRadius
  erw [ConstructedGoldNativeLookupContext.registry_parameters]
  have compatible := (ClassicalGoldRoleBundle.target bundle (roleIndex stage)).compatible
  exact radius_of_metadata _ _ compatible.height compatible.message

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupAllocation
