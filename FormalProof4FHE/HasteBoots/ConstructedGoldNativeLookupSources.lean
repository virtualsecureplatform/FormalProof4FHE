module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupJob
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
@[expose] public section

/-! The actual native lookup source family is the constructed rectangular
descriptor's immutable public decoder. Original parameter/root keys, source
slots, radii, row addresses and every coefficient lane are preserved. No
query, response or source-equality certificate chooses a replacement table. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldNativeLookupAllocation (allocation)
open NativePrefixCodec (Vector)
open NativeRootMessage (Digest)
open NativeGoldBatchOpening (Opening)
open NativeTranscript (Observation)
open InputIndexedOracle (World sha512)
open MatrixFold (Cube)
noncomputable section

private theorem cube_apply {F : Type} {first second left right : ℕ}
    (rows : first = second) (width : left = right)
    (f : Cube first → Fin left → F) (g : Cube second → Fin right → F) (same : HEq f g)
    (cell : Cube first) (lane : Fin left) :
    f cell lane = g (cast (congrArg Cube rows) cell) (Fin.cast width lane) := by
  cases rows
  cases width
  cases same
  rfl

private theorem cast_address {first second : ℕ} (same : first = second) (cell : Cube first) :
    (FlatMatrixFold.index second (cast (congrArg Cube same) cell)).val = (FlatMatrixFold.index first cell).val := by
  cases same
  rfl

/-- Executable public extraction and rectangular decoding coincide even on
non-codewords, using the same old source owner and deterministic fallback. -/
theorem cube_logical (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context)
    (same : runtime.parameters = parameters bundle stage)
    (dummy context root : Digest) (history : List Observation)
    (capacity : GoldCommonSourceTable.Capacity runtime.parameters) (geometry : GoldHistorySourceTable.Geometry runtime.parameters) :
    HEq (GoldHistoryPublicExtraction.cube runtime dummy context root history (ConstructedGoldArithmeticCalibration.radius stage) capacity geometry)
      (ConstructedGoldNativeSource.logical bundle stage dummy context root history (parameters bundle stage).numVariables.val) := by
  have extracted := GoldHistoryPublicExtraction.cube_congr runtime (ConstructedGoldNativeOpening.context bundle stage runtime) same
    dummy context root history (ConstructedGoldArithmeticCalibration.radius stage) capacity
    ((ConstructedGoldNativeOpening.origin bundle stage runtime).capacityAt _ rfl) geometry
    (ConstructedGoldNativeOpening.geometry bundle stage runtime)
  exact extracted.trans (heq_of_eq (ConstructedGoldNativeSource.publicCube_eq_logical bundle stage runtime dummy context root history))

variable (bundle : Bundle) (stage : Stage) (roots : Vector Digest)
    (template : NativeGoldHelperVerification.Context (Vector Opening))
    {world : World} {body : NativeSharedLookupBody.Bound}

local notation "Ctx" => ConstructedGoldNativeLookupContext.context bundle stage roots template
local notation "Alloc" => allocation bundle stage roots template

theorem source_width (origin : AllocatedLookupIdentity.NativeOrigin Ctx world body) (slot : Fin (Ctx).registry.val.length) :
    (parameters bundle stage).width.val = 3+origin.padding :=
  (congrArg (fun p => p.width.val) (ConstructedGoldNativeLookupContext.registry_parameters bundle stage roots slot)).symm.trans
    (origin.registry_dimensions slot).2

/-- This is the constructed descriptor itself at the original native row
address and registry root. The received opening is absent from this source. -/
def logicalAt (origin : AllocatedLookupIdentity.NativeOrigin Ctx world body) (dummy : Digest) (history : List Observation)
    (slot : Fin (Ctx).registry.val.length) : Cube body.sourceVariables → Fin (3+origin.padding) → NativeFields.Goldilocks :=
  fun cell lane => ConstructedGoldNativeSource.logical bundle stage dummy
    (sha512 world (GoldContextInput.bytes (parameters bundle stage))) ((Ctx).registry.val.get slot).root history body.sourceVariables cell
    (Fin.cast (source_width bundle stage roots template origin slot).symm lane)

/-- Native table construction and retained metadata derive the entire
source identity, including decoder fallback and all original packing lanes. -/
theorem sourceAt_eq_logical (origin : AllocatedLookupIdentity.NativeOrigin Ctx world body)
    (dummy : Digest) (history : List Observation) (slot : Fin (Ctx).registry.val.length)
    (geometry : GoldHistorySourceTable.Geometry (RegistryPublicSource.context Ctx slot).parameters) :
    CanonicalAllocatedTables.sourceAt Alloc origin dummy history slot geometry = logicalAt bundle stage roots template origin dummy history slot := by
  let runtime := RegistryPublicSource.context Ctx slot
  let capacity := (AllocatedScalarSource.origin (Alloc).entries (Alloc).reachable (Alloc).helperHandle (Alloc).references
    (Alloc).template Ctx (Alloc).assembled slot).capacityAt _ rfl
  have same : runtime.parameters = parameters bundle stage := ConstructedGoldNativeLookupContext.registry_parameters bundle stage roots slot
  have contextEq := congrArg (fun p => sha512 world (GoldContextInput.bytes p)) same
  let contextDigest := sha512 world (GoldContextInput.bytes (parameters bundle stage))
  let root := ((Ctx).registry.val.get slot).root
  have compared := cube_logical bundle stage runtime same dummy contextDigest root history capacity geometry
  funext cell lane
  change GoldHistoryPublicExtraction.cube runtime dummy (sha512 world (GoldContextInput.bytes runtime.parameters)) root history
    (CanonicalAllocatedTables.sourceRadius Ctx slot) capacity geometry
    (cast (congrArg Cube (origin.registry_dimensions slot).1.symm) cell)
    (Fin.cast (origin.registry_dimensions slot).2.symm lane) = _
  rw [contextEq,ConstructedGoldNativeLookupAllocation.source_radius bundle stage roots template slot]
  have value := cube_apply (congrArg (fun p => p.numVariables.val) same) (congrArg (fun p => p.width.val) same) _ _ compared
    (cast (congrArg Cube (origin.registry_dimensions slot).1.symm) cell) (Fin.cast (origin.registry_dimensions slot).2.symm lane)
  apply value.trans
  unfold logicalAt
  have address : (FlatMatrixFold.index (parameters bundle stage).numVariables.val
      (cast (congrArg Cube (congrArg (fun p => p.numVariables.val) same))
        (cast (congrArg Cube (origin.registry_dimensions slot).1.symm) cell))).val =
      (FlatMatrixFold.index body.sourceVariables cell).val := by
    exact (cast_address (congrArg (fun p => p.numVariables.val) same) _).trans
      (cast_address (origin.registry_dimensions slot).1.symm cell)
  have rowEq := ConstructedGoldNativeSource.same_address bundle stage dummy contextDigest root history _ _ address
  have laneEq : Fin.cast (congrArg (fun p => p.width.val) same) (Fin.cast (origin.registry_dimensions slot).2.symm lane) =
      Fin.cast (source_width bundle stage roots template origin slot).symm lane := by
    apply Fin.ext
    rfl
  exact (congrFun rowEq _).trans (congrArg _ laneEq)

def logicalSources (origin : AllocatedLookupIdentity.NativeOrigin Ctx world body)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index) (dummy : Digest) (history : List Observation) :=
  fun column => logicalAt bundle stage roots template origin dummy history (job.slots.slot column)

theorem sources_eq_logical (origin : AllocatedLookupIdentity.NativeOrigin Ctx world body)
    (index : Fin origin.ready.jobs.length) (job : LookupExecutionJob.Job origin index)
    (geometry : AllocatedLookupTables.Geometry origin index job) (dummy : Digest) (history : List Observation) :
    CanonicalAllocatedTables.sources Alloc origin index job geometry dummy history =
      logicalSources bundle stage roots template origin index job dummy history := by
  funext column
  exact sourceAt_eq_logical bundle stage roots template origin dummy history (job.slots.slot column) (geometry.source column)

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeLookupSources
