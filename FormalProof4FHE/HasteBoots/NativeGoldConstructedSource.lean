module
public import FormalProof4FHE.HasteBoots.NativeGoldRoleConstruction
public import FormalProof4FHE.HasteBoots.GoldHistoryPublicExtraction
public import FormalProof4FHE.HasteBoots.ConstructedGoldSourceDescriptor
public import FormalProof4FHE.HasteBoots.ConstructedGoldRectangularSource
@[expose] public section

/-! Original allocated source objects without a calibrated PCS admission.
Decoder validity is derived from constructor receipts and an intrinsic radius.
These are source identities, not a soundness or attacker-work bound. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldConstructedSource
open NativeGoldRoleConstruction (Bundle entry parameters)
open ClassicalGoldRoleBundle (Stage roleIndex)
open NativeGoldBatchPcsProgram (Context)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
noncomputable section

def context (bundle : Bundle) (stage : Stage) (runtime : Context) : Context :=
  { runtime with parameters := parameters bundle stage }

theorem runtime_preserved (bundle : Bundle) (stage : Stage) (runtime : Context) :
    (context bundle stage runtime).tables = runtime.tables ∧
    (context bundle stage runtime).parent = runtime.parent ∧
    (context bundle stage runtime).root = runtime.root ∧
    (context bundle stage runtime).queries = runtime.queries ∧
    (context bundle stage runtime).values = runtime.values ∧
    (context bundle stage runtime).opening = runtime.opening ∧
    (context bundle stage runtime).fieldFuel = runtime.fieldFuel :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def origin (bundle : Bundle) (stage : Stage) (runtime : Context) :
    CacheBackedCodeOrigin.Origin (context bundle stage runtime) := by
  let actual := entry bundle (roleIndex stage)
  have good := NativeGoldRoleConstruction.entry_good bundle (roleIndex stage)
  have completed := NativeGoldParameterInitialization.finish_origin
    actual.header actual.config actual.initialized good.2
  let result := Classical.choose completed
  have finished := (Classical.choose_spec completed).1
  have encoded := (Classical.choose_spec completed).2
  exact ⟨actual.request,actual.config,good.1,result,finished,
    (NativeGoldEncodedParameters.retained_code actual.header result.code actual.initialized encoded).symm⟩

theorem geometry (bundle : Bundle) (stage : Stage) (runtime : Context) :
    GoldHistorySourceTable.Geometry (context bundle stage runtime).parameters :=
  ⟨(ConstructedGoldSourceDescriptor.physical_dimensions _
      (NativeGoldRoleConstruction.entry_good bundle (roleIndex stage))).symm,
    ConstructedGoldSourceDescriptor.message_length _
      (NativeGoldRoleConstruction.entry_good bundle (roleIndex stage))⟩

/-- This decoder radius is computed from the actual retained code. It is not
a query quota, a verifier input, or a claim about decoding probability. -/
def radius (bundle : Bundle) (stage : Stage) : ℕ :=
  ((parameters bundle stage).code.blocks.val - (parameters bundle stage).code.messageBlocks.val)/3

theorem radius_small (bundle : Bundle) (stage : Stage) (runtime : Context) :
    3*radius bundle stage < (context bundle stage runtime).parameters.code.blocks.val -
      (context bundle stage runtime).parameters.code.messageBlocks.val+1 := by
  change 3*(((parameters bundle stage).code.blocks.val -
    (parameters bundle stage).code.messageBlocks.val)/3) <
    (parameters bundle stage).code.blocks.val - (parameters bundle stage).code.messageBlocks.val+1
  omega

def publicCube (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy contextDigest root : Digest) (history : List Observation) :=
  GoldHistoryPublicExtraction.cube (context bundle stage runtime) dummy contextDigest root history
    (radius bundle stage) ((origin bundle stage runtime).capacityAt _ rfl) (geometry bundle stage runtime)

theorem publicCube_eq_analysis (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy contextDigest root : Digest) (history : List Observation) :
    publicCube bundle stage runtime dummy contextDigest root history =
      GoldHistorySourceTable.table (parameters bundle stage)
        ((origin bundle stage runtime).primitiveAt _ rfl) ((origin bundle stage runtime).capacityAt _ rfl)
        dummy contextDigest root history (radius bundle stage) (geometry bundle stage runtime) :=
  GoldHistoryPublicExtraction.cube_eq_analysis _ (origin bundle stage runtime) dummy contextDigest root history
    (radius bundle stage) (radius_small bundle stage runtime) (geometry bundle stage runtime)

/-- Native preparation, parsing and recovery identify the original source
with the public decoder. No independent source equality or origin is supplied. -/
theorem batch_source_eq_public (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy : Digest) (world : InputIndexedOracle.World) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram
      (context bundle stage runtime)) world).run.1 = .prepared work)
    (framed : NativeGoldBatchSourceRisk.Framed (context bundle stage runtime))
    (responseFits : (NativeGoldBatchResponseBinding.payload runtime.opening).length < TranscriptFrame.lengthLimit)
    (decoded : NativeGoldBatchChallengeLink.View)
    (parsed : NativeGoldBatchChallengeLink.parse (NativeGoldBatchColumnRequestLaw.input
      (context bundle stage runtime) work world) = some decoded)
    (history : List Observation) (sourceLog : NativeRootFamilySourceSelection.Log)
    (recovered : NativeGoldBatchFirstFieldSource.recover dummy history decoded.field = some sourceLog) :
    BatchOpeningNativeObligation.source dummy (context bundle stage runtime)
        ((origin bundle stage runtime).primitiveAt _ rfl) ((origin bundle stage runtime).capacityAt _ rfl)
        world work prepared decoded (radius bundle stage) sourceLog =
      publicCube bundle stage runtime dummy
        (InputIndexedOracle.sha512 world (GoldContextInput.bytes (parameters bundle stage))) runtime.root history :=
  GoldHistoryPublicExtraction.batch_source_eq_public dummy _ (origin bundle stage runtime)
    world work prepared framed responseFits decoded parsed history sourceLog recovered
    (radius bundle stage) (radius_small bundle stage runtime)

theorem native128_quota (bundle : Bundle)
    (quota : ∀ index, (bundle.specification.roles index).queries.val = 128)
    (stage : Stage) (runtime : Context) :
    (context bundle stage runtime).parameters.queries.val = 128 :=
  NativeGoldRoleConstruction.queries_128 bundle quota stage

/-- Hash the original raw column words before interpreting them in the field. -/
def word (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (sourceLog : NativeRootFamilySourceSelection.Log) :=
  GoldCommonSourceTable.word (parameters bundle stage) dummy contextDigest root sourceLog

def decoded (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (sourceLog : NativeRootFamilySourceSelection.Log) :=
  let p := ConstructedGoldRectangularSource.descriptor bundle stage (radius bundle stage)
  RectangularMatrixOpeningKernel.extract p.domain p.capacity p.radius
    (word bundle stage dummy contextDigest root sourceLog)

private theorem extract_size {F Position Left : Type} [Field F] [Fintype Position]
    [DecidableEq F] [Fintype Left] {degree packing symbols firstSize secondSize : ℕ}
    (domain : Position ↪ F) (firstCapacity : firstSize ≤ degree*symbols)
    (secondCapacity : secondSize ≤ degree*symbols) (same : firstSize = secondSize)
    (r : ℕ) (raw : Position → (Left × Fin packing) → Fin symbols → F) :
    (fun left right lane => RectangularMatrixOpeningKernel.extract domain firstCapacity r raw
      left (Fin.cast same.symm right) lane) =
      RectangularMatrixOpeningKernel.extract domain secondCapacity r raw := by
  subst secondSize
  rfl

theorem decoded_eq_native (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy contextDigest root : Digest) (sourceLog : NativeRootFamilySourceSelection.Log) :
    decoded bundle stage dummy contextDigest root sourceLog =
      fun left right lane => GoldCommonSourceTable.rectangular (parameters bundle stage)
        ((origin bundle stage runtime).primitiveAt _ rfl) ((origin bundle stage runtime).capacityAt _ rfl)
        dummy contextDigest root sourceLog (radius bundle stage) left
        (Fin.cast (geometry bundle stage runtime).2.symm right) lane := by
  exact (extract_size _ _ _ (geometry bundle stage runtime).2
    (radius bundle stage) (word bundle stage dummy contextDigest root sourceLog)).symm

def logical (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (history : List Observation) (arity : ℕ) :=
  PaddedSourceAddress.logical arity (decoded bundle stage dummy contextDigest root
    (SourceHistoryOwnerLog.selected history contextDigest root))

private theorem source_reindex {F : Type} [Field F] {front suffix packing arity : ℕ}
    (dimensions : arity = front+suffix)
    (table : Fin (2^front) → Fin (2^suffix) → Fin packing → F) :
    QueryReindex.source dimensions (SubclaimSourceLayout.source table) =
      PaddedSourceAddress.logical arity table := by
  funext cell lane
  change SubclaimSourceLayout.lookup table
    (FlatMatrixFold.index (front+suffix) (dimensions ▸ cell)).val lane = _
  rw [PaddedSourceAddress.index_transport]
  rfl

private theorem source_trans {F : Type} [Field F] {packing first second third : ℕ}
    (left : first = second) (right : second = third)
    (table : MatrixFold.Cube third → Fin packing → F) :
    QueryReindex.source left (QueryReindex.source right table) =
      QueryReindex.source (left.trans right) table := by
  subst second third
  rfl

theorem publicCube_eq_logical (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy contextDigest root : Digest) (history : List Observation) :
    publicCube bundle stage runtime dummy contextDigest root history =
      logical bundle stage dummy contextDigest root history (parameters bundle stage).numVariables.val := by
  rw [publicCube_eq_analysis]
  unfold GoldHistorySourceTable.table GoldCommonSourceTable.table GoldCommonSourceTable.cube
    QueryRectangularNativeMeaning.source logical
  erw [← decoded_eq_native bundle stage runtime dummy contextDigest root]
  exact source_reindex (geometry bundle stage runtime).1 _

theorem padded_publicCube (bundle : Bundle) (stage : Stage) (runtime : Context)
    (dummy contextDigest root : Digest) (history : List Observation) (padding arity : ℕ)
    (dimensions : padding+arity = (parameters bundle stage).numVariables.val) :
    QueryHighZeroPadding.source padding (QueryReindex.source dimensions
      (publicCube bundle stage runtime dummy contextDigest root history)) =
      logical bundle stage dummy contextDigest root history arity := by
  rw [publicCube_eq_analysis]
  unfold GoldHistorySourceTable.table GoldCommonSourceTable.table GoldCommonSourceTable.cube
    QueryRectangularNativeMeaning.source logical
  erw [← decoded_eq_native bundle stage runtime dummy contextDigest root]
  erw [source_trans]
  exact PaddedSourceAddress.padded_source padding
    (dimensions.trans (geometry bundle stage runtime).1) _

theorem same_address (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (history : List Observation) {firstArity secondArity : ℕ}
    (first : MatrixFold.Cube firstArity) (second : MatrixFold.Cube secondArity)
    (address : (FlatMatrixFold.index firstArity first).val = (FlatMatrixFold.index secondArity second).val) :
    logical bundle stage dummy contextDigest root history firstArity first =
      logical bundle stage dummy contextDigest root history secondArity second :=
  PaddedSourceAddress.same_address _ first second address

theorem logical_eq_of_role (bundle : Bundle) (first second : Stage)
    (same : roleIndex first = roleIndex second)
    (dummy contextDigest root : Digest) (history : List Observation) (arity : ℕ) :
    HEq (logical bundle first dummy contextDigest root history arity)
      (logical bundle second dummy contextDigest root history arity) := by
  let atRole := fun index : Fin 4 =>
    let actual := entry bundle index
    let p := ConstructedGoldRectangularSource.source actual
      (NativeGoldRoleConstruction.entry_good bundle index)
      ((actual.initialized.parameters.code.blocks.val-actual.initialized.parameters.code.messageBlocks.val)/3)
    PaddedSourceAddress.logical arity (RectangularMatrixOpeningKernel.extract p.domain p.capacity p.radius
      (GoldCommonSourceTable.word actual.initialized.parameters dummy contextDigest root
        (SourceHistoryOwnerLog.selected history contextDigest root)))
  have indexed (left right : Fin 4) (equal : left = right) : HEq (atRole left) (atRole right) := by
    cases equal
    rfl
  exact indexed _ _ same

theorem logical_append (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (before after : List Observation) (arity : ℕ) (height : NativeMerkleShapeFamily.Height)
    (sourceLog : NativeRootFamilySourceSelection.Log)
    (present : ⟨(contextDigest,height),⟨root,sourceLog⟩⟩ ∈
      (NativeGoldBatchFamilyAvailability.reconstructed dummy before).checkpoints.checkpoints) :
    logical bundle stage dummy contextDigest root (before++after) arity =
      logical bundle stage dummy contextDigest root before arity := by
  unfold logical
  rw [SourceHistoryOwnerLog.selected_append dummy before after contextDigest root height sourceLog present]

end
end FormalProof4FHE.HasteBoots.NativeGoldConstructedSource
