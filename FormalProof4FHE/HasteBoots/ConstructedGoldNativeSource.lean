module
public import FormalProof4FHE.HasteBoots.ConstructedGoldNativeOpening
@[expose] public section

/-! The raw native public-history source has the same allocated decoder
descriptor and low-address layout as the packed arithmetic sources. Merkle
leaves remain raw serialized words; no canonical field encoding is substituted
for native hashing. Both helper widths remain independent throughout. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
open ClassicalGoldRoleBundle (Bundle Stage parameters)
open ConstructedGoldArithmeticCalibration (radius)
open NativeRootMessage (Digest)
open NativeTranscript (Observation)
open NativeFields (Goldilocks)
open NativeRootFamilySourceSelection (Log)
noncomputable section

/-- Authenticate raw serialized columns, then interpret each stored word in
the base field, at the exact native row and component addresses. -/
def word (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest) (sourceLog : Log) :=
  GoldCommonSourceTable.word (parameters bundle stage) dummy contextDigest root sourceLog

/-- The actual allocated rectangular descriptor decodes the raw native word.
No opening query, response or claimed value selects this matrix. -/
def decoded (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest) (sourceLog : Log) :=
  let p := ConstructedGoldRectangularSource.descriptor (NativeGoldRoleConstruction.ofCalibrated bundle) stage (radius stage)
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

/-- Recovering the original message length and the descriptor suffix are the
same decoder, including its deterministic fallback on non-codewords. -/
theorem decoded_eq_native (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context)
    (dummy contextDigest root : Digest) (sourceLog : Log) :
    decoded bundle stage dummy contextDigest root sourceLog =
      fun left right lane => GoldCommonSourceTable.rectangular (parameters bundle stage)
        ((ConstructedGoldNativeOpening.origin bundle stage runtime).primitiveAt _ rfl)
        ((ConstructedGoldNativeOpening.origin bundle stage runtime).capacityAt _ rfl)
        dummy contextDigest root sourceLog (radius stage) left
        (Fin.cast (ConstructedGoldNativeOpening.geometry bundle stage runtime).2.symm right) lane := by
  exact (extract_size _ _ _ (ConstructedGoldNativeOpening.geometry bundle stage runtime).2
    (radius stage) (word bundle stage dummy contextDigest root sourceLog)).symm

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

/-- One immutable source owner supplies every logical high-zero view. -/
def logical (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (history : List Observation) (arity : ℕ) :=
  PaddedSourceAddress.logical arity (decoded bundle stage dummy contextDigest root
    (SourceHistoryOwnerLog.selected history contextDigest root))

theorem publicCube_eq_logical (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context)
    (dummy contextDigest root : Digest) (history : List Observation) :
    ConstructedGoldNativeOpening.publicCube bundle stage runtime dummy contextDigest root history =
      logical bundle stage dummy contextDigest root history (parameters bundle stage).numVariables.val := by
  rw [ConstructedGoldNativeOpening.publicCube_eq_analysis]
  unfold GoldHistorySourceTable.table GoldCommonSourceTable.table GoldCommonSourceTable.cube
    QueryRectangularNativeMeaning.source logical
  erw [← decoded_eq_native bundle stage runtime dummy contextDigest root]
  exact source_reindex (ConstructedGoldNativeOpening.geometry bundle stage runtime).1 _

/-- Padding changes the logical arity, while preserving each low native
address of this same raw-decoded physical source. -/
theorem padded_publicCube (bundle : Bundle) (stage : Stage) (runtime : NativeGoldBatchPcsProgram.Context)
    (dummy contextDigest root : Digest) (history : List Observation) (padding arity : ℕ)
    (dimensions : padding+arity = (parameters bundle stage).numVariables.val) :
    QueryHighZeroPadding.source padding (QueryReindex.source dimensions
      (ConstructedGoldNativeOpening.publicCube bundle stage runtime dummy contextDigest root history)) =
      logical bundle stage dummy contextDigest root history arity := by
  rw [ConstructedGoldNativeOpening.publicCube_eq_analysis]
  unfold GoldHistorySourceTable.table GoldCommonSourceTable.table GoldCommonSourceTable.cube
    QueryRectangularNativeMeaning.source logical
  erw [← decoded_eq_native bundle stage runtime dummy contextDigest root]
  erw [source_trans]
  exact PaddedSourceAddress.padded_source padding
    (dimensions.trans (ConstructedGoldNativeOpening.geometry bundle stage runtime).1) _

theorem same_address (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (history : List Observation) {firstArity secondArity : ℕ}
    (first : MatrixFold.Cube firstArity) (second : MatrixFold.Cube secondArity)
    (address : (FlatMatrixFold.index firstArity first).val = (FlatMatrixFold.index secondArity second).val) :
    logical bundle stage dummy contextDigest root history firstArity first =
      logical bundle stage dummy contextDigest root history secondArity second :=
  PaddedSourceAddress.same_address _ first second address

/-- Borrowing the same allocated role keeps the entire raw-decoded source,
including its domain, radius, old log and fallback on non-codewords. -/
theorem logical_eq_of_role (bundle : Bundle) (first second : Stage)
    (same : ClassicalGoldRoleBundle.roleIndex first = ClassicalGoldRoleBundle.roleIndex second)
    (dummy contextDigest root : Digest) (history : List Observation) (arity : ℕ) :
    HEq (logical bundle first dummy contextDigest root history arity)
      (logical bundle second dummy contextDigest root history arity) := by
  let atRole := fun index : Fin 4 =>
    let actual := ClassicalGoldRoleBundle.entry bundle index
    let p := ConstructedGoldRectangularSource.source actual
      (ClassicalGoldRoleBundle.entry_good bundle index)
      (NativeBrakedownCalibration.radius .goldilocks (ClassicalGoldDescriptor.calibrationRole index))
    PaddedSourceAddress.logical arity (RectangularMatrixOpeningKernel.extract p.domain p.capacity p.radius
      (GoldCommonSourceTable.word actual.initialized.parameters dummy contextDigest root
        (SourceHistoryOwnerLog.selected history contextDigest root)))
  have indexed (left right : Fin 4) (equal : left = right) : HEq (atRole left) (atRole right) := by
    cases equal
    rfl
  exact indexed _ _ same

/-- Later observations cannot change an already selected physical source.
The required snapshot is an actual native history record, not a source-value
or decoder-equality certificate. -/
theorem logical_append (bundle : Bundle) (stage : Stage) (dummy contextDigest root : Digest)
    (before after : List Observation) (arity : ℕ) (height : NativeMerkleShapeFamily.Height)
    (sourceLog : Log)
    (present : ⟨(contextDigest,height),⟨root,sourceLog⟩⟩ ∈
      (NativeGoldBatchFamilyAvailability.reconstructed dummy before).checkpoints.checkpoints) :
    logical bundle stage dummy contextDigest root (before++after) arity =
      logical bundle stage dummy contextDigest root before arity := by
  unfold logical
  rw [SourceHistoryOwnerLog.selected_append dummy before after contextDigest root height sourceLog present]

private theorem rectangular_square {F Position Left : Type} [Field F] [Fintype Position]
    [DecidableEq F] [Fintype Left] {degree packing symbols width size : ℕ}
    (domain : Position ↪ F) (capacity : size ≤ degree*symbols) (squareCapacity : size ≤ degree*width)
    (packed : packing = width) (coded : symbols = width) (r : ℕ)
    (raw : Position → (Left × Fin packing) → Fin symbols → F) :
    (fun left right lane => RectangularMatrixOpeningKernel.extract domain capacity r raw
      left right (Fin.cast packed.symm lane)) =
      MatrixOpeningSecurity.extract domain squareCapacity r
        (fun position row component => raw position (row.1,Fin.cast packed.symm row.2)
          (Fin.cast coded.symm component)) := by
  subst packing symbols
  rfl

private theorem logical_lanes {F : Type} [Field F] {front suffix packing width : ℕ}
    (arity : ℕ) (cast : Fin width → Fin packing)
    (table : Fin (2^front) → Fin (2^suffix) → Fin packing → F) :
    (fun cell lane => PaddedSourceAddress.logical arity table cell (cast lane)) =
      PaddedSourceAddress.logical arity (fun left right lane => table left right (cast lane)) := by
  funext cell lane
  unfold PaddedSourceAddress.logical SubclaimSourceLayout.lookup
  split_ifs <;> rfl

/-- Original roles use their exact four-lane square descriptor. The raw
native word is transported only along constructor-derived public widths. -/
def squareDecoded (bundle : Bundle) (stage : Stage)
    (isSource : ClassicalGoldRoleBundle.roleIndex stage = 0 ∨ ClassicalGoldRoleBundle.roleIndex stage = 2)
    (dummy contextDigest root : Digest) (sourceLog : Log) :=
  let p := ConstructedGoldRoleSourceDescriptors.descriptor bundle stage isSource (radius stage)
  MatrixOpeningSecurity.extract p.domain p.capacity p.radius
    (fun position row component => word bundle stage dummy contextDigest root sourceLog position
      (row.1,Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage isSource).symm row.2)
      (Fin.cast (ConstructedGoldRoleSourceDescriptors.block_width bundle stage).symm component))

theorem squareDecoded_eq_decoded (bundle : Bundle) (stage : Stage)
    (isSource : ClassicalGoldRoleBundle.roleIndex stage = 0 ∨ ClassicalGoldRoleBundle.roleIndex stage = 2)
    (dummy contextDigest root : Digest) (sourceLog : Log) :
    squareDecoded bundle stage isSource dummy contextDigest root sourceLog =
      fun left right lane => decoded bundle stage dummy contextDigest root sourceLog left right
        (Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage isSource).symm lane) := by
  exact (rectangular_square _ _ _ (ConstructedGoldRoleSourceDescriptors.source_width bundle stage isSource)
    (ConstructedGoldRoleSourceDescriptors.block_width bundle stage) (radius stage)
    (word bundle stage dummy contextDigest root sourceLog)).symm

/-- The actual public native cube, at four lanes, is the low-address view of
the same square decoder descriptor allocated to the PBS arithmetic proof. -/
theorem publicCube_square (bundle : Bundle) (stage : Stage)
    (isSource : ClassicalGoldRoleBundle.roleIndex stage = 0 ∨ ClassicalGoldRoleBundle.roleIndex stage = 2)
    (runtime : NativeGoldBatchPcsProgram.Context) (dummy contextDigest root : Digest)
    (history : List Observation) :
    (fun cell lane => ConstructedGoldNativeOpening.publicCube bundle stage runtime dummy contextDigest root history
      cell (Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage isSource).symm lane)) =
      PaddedSourceAddress.logical (parameters bundle stage).numVariables.val
        (squareDecoded bundle stage isSource dummy contextDigest root
          (SourceHistoryOwnerLog.selected history contextDigest root)) := by
  rw [publicCube_eq_logical,squareDecoded_eq_decoded]
  exact logical_lanes _ _ _

/-- Every padded original-source occurrence keeps the native raw decoder and
the exact selected old log, including its fallback on arbitrary columns. -/
theorem padded_publicCube_square (bundle : Bundle) (stage : Stage)
    (isSource : ClassicalGoldRoleBundle.roleIndex stage = 0 ∨ ClassicalGoldRoleBundle.roleIndex stage = 2)
    (runtime : NativeGoldBatchPcsProgram.Context) (dummy contextDigest root : Digest)
    (history : List Observation) (padding arity : ℕ)
    (dimensions : padding+arity = (parameters bundle stage).numVariables.val) :
    (fun cell lane => QueryHighZeroPadding.source padding (QueryReindex.source dimensions
      (ConstructedGoldNativeOpening.publicCube bundle stage runtime dummy contextDigest root history))
        cell (Fin.cast (ConstructedGoldRoleSourceDescriptors.source_width bundle stage isSource).symm lane)) =
      PaddedSourceAddress.logical arity
        (squareDecoded bundle stage isSource dummy contextDigest root
          (SourceHistoryOwnerLog.selected history contextDigest root)) := by
  rw [padded_publicCube,squareDecoded_eq_decoded]
  exact logical_lanes _ _ _

end
end FormalProof4FHE.HasteBoots.ConstructedGoldNativeSource
