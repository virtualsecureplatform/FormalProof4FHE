module

public import FormalProof4FHE.HasteBoots.NativeBabyBearScalarMeaning
public import FormalProof4FHE.HasteBoots.NativeBabyBearBatchIndexKey
public import FormalProof4FHE.HasteBoots.NativeTerminalField
public import FormalProof4FHE.HasteBoots.SubclaimSourceLayout
public import FormalProof4FHE.HasteBoots.PaddedSourceAddress
public import FormalProof4FHE.HasteBoots.RecordedPaddedSource
public import FormalProof4FHE.HasteBoots.MatrixOpeningSecurity
public import FormalProof4FHE.HasteBoots.NativeBabyBearSingleOpening
public import FormalProof4FHE.HasteBoots.ByteScalarLogWork
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearLookupTerminal

open NativeExtensionFields (BabyBear6 babyBearBasis)
open NativeFieldRepresentation (babyValue)
open NativeFieldWire (BabyExtension babyExtensionValue)
open NativeBabyBearColumnAuthentication (Row)
open NativeBabyBearLookupProjection (ScalarProjection scalarProjection OpeningInputs openingInputs)
open NativeBabyBearScalarBatch (Statement Proof Terminal)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)
open OracleProgram (Program bind run)
open InputIndexedOracle (World)
open scoped Matrix

noncomputable section

structure Job where
  logicalLength : Usize
  sourceSlots : List Usize
  powers : List BabyBear6
  reciprocal : BabyBear6
  equalityPoint : List BabyBear6

/-- Apply the scalar-source post-map when present and reject nonzero
extension padding in the resulting base-field claim. -/
def sourceElement (padding : ℕ) (projection : ScalarProjection (6 + padding)) (row : Row) : Option BabyBear6 :=
  if sized : row.val.length = 6 + padding then
    let values := fun i : Fin (6 + padding) => babyValue (row.val[i.val]'(by rw [sized]; exact i.isLt))
    PaddedExtension.element babyBearBasis (projection.post.elim values (fun matrix => matrix *ᵥ values))
  else none

/-- A native row carrying the field evaluation is decoded after applying
exactly the post-map retained by the source projection. -/
theorem sourceElement_of_field (padding : ℕ) (projection : ScalarProjection (6 + padding))
    (row : Row) (values : Fin (6 + padding) → NativeFields.BabyBear)
    (encoded : row.val.map babyValue = List.ofFn values) :
    sourceElement padding projection row =
      PaddedExtension.element babyBearBasis (projection.post.elim values (fun matrix => matrix *ᵥ values)) := by
  have sized : row.val.length = 6 + padding := by
    simpa only [List.length_map, List.length_ofFn] using congrArg List.length encoded
  unfold sourceElement
  rw [dite_eq_left sized]
  have entries : (fun i : Fin (6 + padding) => babyValue (row.val[i.val]'(by rw [sized]; exact i.isLt))) = values := by
    funext i
    have same := congrArg (fun words : List NativeFields.BabyBear => words[i.val]?) encoded
    simpa only [List.getElem?_map, List.getElem?_eq_getElem (by rw [sized]; exact i.isLt),
      List.getElem?_ofFn, i.isLt, dite_eq_left, Option.map_some, Option.some.injEq] using same
  rw [entries]

/-- A truthful packed source row opens to the full scalar table evaluation
used by the honest sumcheck, including the zero-row-variable case. -/
theorem sourceElement_of_truthful_fold {padding c rows : ℕ}
    (shape : 6 + padding = 2 ^ c) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (c + rows) → BabyBear6) (projection : ScalarProjection (6 + padding))
    (accepted : NativeBabyBearLookupProjection.scalarProjection padding fits rows (List.ofFn point) = some projection)
    (row : Row) (table : MatrixFold.Cube rows → Fin (6 + padding) → NativeFields.BabyBear)
    (truthful : row.val.map babyValue = List.ofFn
      ((ExtensionLookupTerminal.sourceQuery babyBearBasis shape point).query.fold table)) :
    sourceElement padding projection row = some
      (ExtensionQuery.evaluate (c + rows) point (fun cell =>
        algebraMap NativeFields.BabyBear BabyBear6 (LookupSourceFlattening.flatten shape table cell))) := by
  rw [sourceElement_of_field _ _ _ _ truthful]
  have projectionPost := (NativeBabyBearLookupProjection.scalarProjection_sourceQuery shape fits point projection accepted).2
  rw [projectionPost]
  let query := ExtensionLookupTerminal.sourceQuery babyBearBasis shape point
  change PaddedExtension.element babyBearBasis
    (query.post.elim (query.query.fold table) (fun matrix => matrix *ᵥ query.query.fold table)) = _
  have post : query.post.elim (query.query.fold table) (fun matrix => matrix *ᵥ query.query.fold table) =
      query.evaluate table := by
    unfold ExtensionQuery.Broadcast.evaluate ExtensionQuery.Broadcast.finish
    cases query.post <;> rfl
  rw [post]
  change PaddedExtension.element babyBearBasis ((ExtensionLookupTerminal.sourceQuery babyBearBasis shape point).evaluate table) = _
  rw [LookupSourceFlattening.source_query_evaluate, PaddedExtension.element_encode]

open NativeFields (BabyBear)
open NativeBabyBearColumnChecks (finishEncodedResponse finishEncodedResponse_source extractSourceTable)

theorem sourceElement_of_coded_reference {padding c front suffix logSize coefficientBlocks block : ℕ}
    [NeZero coefficientBlocks] [NeZero block]
    (shape : 6 + padding = 2 ^ c) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (c + (front + suffix)) → BabyBear6) (projection : ScalarProjection (6 + padding))
    (projected : scalarProjection padding fits (front + suffix) (List.ofFn point) = some projection)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (capacity : 2 ^ suffix ≤ coefficientBlocks * block)
    (word : Fin (2 ^ logSize) → (Fin (2 ^ front) × Fin (6 + padding)) → Fin block → BabyBear)
    (coded : CommonSource.RowsIn (BlockCode.code domain coefficientBlocks block) word)
    (claim : Row) :
    let query := (ExtensionLookupTerminal.sourceQuery babyBearBasis shape point).query
    let table := SubclaimSourceLayout.source (extractSourceTable domain capacity word)
    claim.val.map babyValue = List.ofFn (finishEncodedResponse domain capacity (SubclaimSourceLayout.rightWeights query)
      (fun lane => StructuredOpening.combine (MatrixResponse.weights (SubclaimSourceLayout.leftWeights query) lane) word)) →
    sourceElement padding projection claim = some (ExtensionQuery.evaluate (c + (front + suffix)) point
      (fun cell => algebraMap BabyBear BabyBear6 (LookupSourceFlattening.flatten shape table cell))) := by
  dsimp only
  intro truthful
  rw [finishEncodedResponse_source domain enough capacity _ _ word coded, ← SubclaimSourceLayout.fold_source] at truthful
  exact sourceElement_of_truthful_fold shape fits point projection projected claim _ truthful

theorem helperClaim_of_coded_reference {padding front suffix logSize coefficientBlocks block : ℕ}
    [NeZero coefficientBlocks] [NeZero block]
    (positive : 0 < front + suffix)
    (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (front + suffix) → BabyBear6) (advertised : BabyBear6)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (capacity : 2 ^ suffix ≤ coefficientBlocks * block)
    (word : Fin (2 ^ logSize) → (Fin (2 ^ front) × Fin (6 + padding)) → Fin block → BabyBear)
    (coded : CommonSource.RowsIn (BlockCode.code domain coefficientBlocks block) word) :
    let query := ExtensionQuery.coefficients (padding := padding) babyBearBasis (front + suffix) point
    let table := SubclaimSourceLayout.source (extractSourceTable domain capacity word)
    (NativeBabyBearLookupProjection.helperClaim padding fits advertised).val.map babyValue =
      List.ofFn (finishEncodedResponse domain capacity (SubclaimSourceLayout.rightWeights query)
        (fun lane => StructuredOpening.combine (MatrixResponse.weights (SubclaimSourceLayout.leftWeights query) lane) word)) →
    advertised = ExtensionQuery.evaluate (front + suffix) point
      (fun cell => PaddedExtension.decode babyBearBasis (table cell)) := by
  dsimp only
  intro truthful
  let table := SubclaimSourceLayout.source (extractSourceTable domain capacity word)
  have fold := ExtensionQuery.coefficients_evaluate babyBearBasis point table
  change (ExtensionQuery.coefficientsQuery babyBearBasis point).evaluate table = _ at fold
  have noPost : (ExtensionQuery.coefficientsQuery (padding := padding) babyBearBasis point).post = none := by
    simp only [ExtensionQuery.coefficientsQuery, ite_eq_right (Nat.ne_of_gt positive)]
  unfold ExtensionQuery.Broadcast.evaluate ExtensionQuery.Broadcast.finish at fold
  rw [noPost] at fold
  change (ExtensionQuery.coefficients babyBearBasis (front + suffix) point).fold table = _ at fold
  rw [NativeBabyBearLookupProjection.helperClaim_values, finishEncodedResponse_source domain enough capacity _ _ word coded,
    ← SubclaimSourceLayout.fold_source, fold] at truthful
  have encoded := List.ofFn_injective truthful
  exact (PaddedExtension.decode_encode babyBearBasis advertised).symm.trans
    ((congrArg (PaddedExtension.decode babyBearBasis) encoded).trans (PaddedExtension.decode_encode _ _))

open NativeBabyBearColumnChecks (QueryPair queryPairValue structuredWeights)
open scoped BigOperators

/-- Reindex the native flat row axis into the low Boolean cell and source lane
used by the decoded table. No query enters this reindexing. -/
def splitCodedWord {width front rowCount logSize block : ℕ}
    (shape : 2 ^ front * width = rowCount)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear) :
    Fin (2 ^ logSize) → (Fin (2 ^ front) × Fin width) → Fin block → BabyBear :=
  fun position row => word position ((finCongr shape) (finProdFinEquiv row))

private theorem weights_cast_eq {width size : ℕ}
    (first second : List (MatrixFold.Pair (F := BabyBear) (Lane := Fin width)))
    (same : first = second) (firstSize : first.length = size) (secondSize : second.length = size)
    (cell : Fin (2 ^ size)) :
    FlatMatrixFold.weights first ((finCongr (congrArg (2 ^ ·) firstSize)).symm cell) =
      FlatMatrixFold.weights second ((finCongr (congrArg (2 ^ ·) secondSize)).symm cell) := by
  cases same
  rfl

/-- The flat weight entries checked by PCS implement the same structured
linear combination as the front weights of the honest lookup query. -/
theorem structured_reference_eq {width front suffix rowCount logSize block : ℕ}
    (shape : 2 ^ front * width = rowCount)
    (native : List (QueryPair width))
    (query : PackedSumcheckSubclaim.Query BabyBear width (front + suffix))
    (same : native.map queryPairValue = query.toList)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear)
    (lane : Fin width) :
    StructuredOpening.combine
      (fun row : Fin rowCount =>
        NativeBabyBearColumnChecks.view (structuredWeights (native.take front)) (lane.val * rowCount + row.val))
      word =
    StructuredOpening.combine (MatrixResponse.weights (SubclaimSourceLayout.leftWeights query) lane)
      (splitCodedWord shape word) := by
  let split : (Fin (2 ^ front) × Fin width) ≃ Fin rowCount := finProdFinEquiv.trans (finCongr shape)
  have taken : (native.take front).map queryPairValue = query.toList.take front := by
    rw [List.map_take, same]
  have count : ((native.take front).map queryPairValue).length = front :=
    (congrArg List.length taken).trans (SubclaimSourceLayout.front_length query)
  funext position coordinate
  unfold StructuredOpening.combine
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [← split.sum_comp]
  apply Finset.sum_congr rfl
  intro row _
  have address : (split row).val = row.1.val * width + row.2.val := by
    simp only [split, Equiv.trans_apply, finCongr_apply, Fin.val_cast, finProdFinEquiv_apply_val]
    rw [Nat.mul_comm width, Nat.add_comm]
  let cell : Fin (2 ^ ((native.take front).map queryPairValue).length) :=
    (finCongr (congrArg (2 ^ ·) count)).symm row.1
  have entry := NativeBabyBearColumnChecks.structuredWeights_at (native.take front) lane row.2 cell
  have weight : NativeBabyBearColumnChecks.view (structuredWeights (native.take front))
      (lane.val * rowCount + (split row).val) =
      MatrixResponse.weights (SubclaimSourceLayout.leftWeights query) lane row := by
    have atEntry : lane.val * rowCount + (split row).val =
        lane.val * (2 ^ ((native.take front).map queryPairValue).length * width) +
          cell.val * width + row.2.val := by
      have cellValue : cell.val = row.1.val := rfl
      rw [cellValue, address, count, shape, Nat.add_assoc]
    rw [atEntry, entry]
    unfold MatrixResponse.weights SubclaimSourceLayout.leftWeights
    exact congrFun (congrFun (weights_cast_eq _ _ taken count
      (SubclaimSourceLayout.front_length query) row.1) lane) row.2
  rw [weight]
  rfl

theorem splitCodedWord_rowsIn {width front rowCount logSize block : ℕ}
    (shape : 2 ^ front * width = rowCount)
    (code : Set (Fin (2 ^ logSize) → Fin block → BabyBear))
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear)
    (coded : CommonSource.RowsIn code word) :
    CommonSource.RowsIn code (splitCodedWord shape word) :=
  fun row => coded ((finCongr shape) (finProdFinEquiv row))

/-- The matrices used to finish the native response are the same suffix
weights after transporting the checked suffix length. -/
theorem suffix_reference_weights {width front suffix : ℕ}
    (native : List (QueryPair width))
    (query : PackedSumcheckSubclaim.Query BabyBear width (front + suffix))
    (same : native.map queryPairValue = query.toList) :
    ∃ size : ((native.drop front).map queryPairValue).length = suffix,
      ∀ right : Fin (2 ^ suffix),
        FlatMatrixFold.weights ((native.drop front).map queryPairValue)
          ((finCongr (congrArg (2 ^ ·) size)).symm right) =
        SubclaimSourceLayout.rightWeights query right := by
  have dropped : (native.drop front).map queryPairValue = query.toList.drop front := by
    rw [List.map_drop, same]
  refine ⟨(congrArg List.length dropped).trans (SubclaimSourceLayout.suffix_length query), ?_⟩
  intro right
  unfold SubclaimSourceLayout.rightWeights
  exact weights_cast_eq _ _ dropped ((congrArg List.length dropped).trans (SubclaimSourceLayout.suffix_length query))
    (SubclaimSourceLayout.suffix_length query) right

/-- The native reference response and the query-independent decoded table
use the same opening value, including the checked split of the row axis. -/
theorem encoded_reference_eq {width front suffix rowCount logSize coefficientBlocks block : ℕ}
    (shape : 2 ^ front * width = rowCount)
    (native : List (QueryPair width))
    (query : PackedSumcheckSubclaim.Query BabyBear width (front + suffix))
    (same : native.map queryPairValue = query.toList)
    (domain : Fin (2 ^ logSize) → BabyBear)
    (capacity : 2 ^ suffix ≤ coefficientBlocks * block)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear) :
    let tail := (native.drop front).map queryPairValue
    ∃ nativeCapacity : 2 ^ tail.length ≤ coefficientBlocks * block,
      finishEncodedResponse domain nativeCapacity (FlatMatrixFold.weights tail)
        (fun lane => StructuredOpening.combine
          (fun row : Fin rowCount => NativeBabyBearColumnChecks.view (structuredWeights (native.take front))
            (lane.val * rowCount + row.val)) word) =
      finishEncodedResponse domain capacity (SubclaimSourceLayout.rightWeights query)
        (fun lane => StructuredOpening.combine (MatrixResponse.weights (SubclaimSourceLayout.leftWeights query) lane)
          (splitCodedWord shape word)) := by
  dsimp only
  obtain ⟨size, rightWeights⟩ := suffix_reference_weights native query same
  refine ⟨by rwa [size], ?_⟩
  have leftReference := funext (structured_reference_eq shape native query same word)
  rw [leftReference]
  unfold finishEncodedResponse MatrixResponse.finishMessage
  let cells : Fin (2 ^ ((native.drop front).map queryPairValue).length) ≃ Fin (2 ^ suffix) :=
    finCongr (congrArg (2 ^ ·) size)
  rw [← cells.symm.sum_comp]
  apply Finset.sum_congr rfl
  intro cell _
  rw [rightWeights cell]
  rfl

/-- Query-independent Boolean table extracted from a decoded source commitment. -/
def decodedSourceTable {padding c front suffix rowCount logSize coefficientBlocks block : ℕ}
    (shape : 6 + padding = 2 ^ c) (geometry : 2 ^ front * (6 + padding) = rowCount)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (capacity : 2 ^ suffix ≤ coefficientBlocks * block)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear) :
    MatrixFold.Cube (c + (front + suffix)) → BabyBear :=
  LookupSourceFlattening.flatten shape
    (SubclaimSourceLayout.source (extractSourceTable domain capacity (splitCodedWord geometry word)))

/-- A decoded BabyBear source and the padded matrix view agree on the
same physical word, domain, capacity, and lane. -/
theorem decodedSourceTable_eq_logical {front suffix rowCount logSize coefficientBlocks : ℕ}
    (geometry : 2 ^ front * 8 = rowCount)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (capacity : 2 ^ suffix ≤ coefficientBlocks * 8)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin 8 → BabyBear)
    (cell : MatrixFold.Cube (front + suffix)) (lane : Fin 8) :
    decodedSourceTable (padding := 2) (c := 3) (by decide) geometry domain capacity word
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    PaddedSourceAddress.logical (front + suffix) (MatrixResponse.extractTable domain capacity
      (splitCodedWord geometry word)) cell lane := by
  unfold decodedSourceTable LookupSourceFlattening.flatten
  rw [Equiv.apply_symm_apply]
  change SubclaimSourceLayout.source (extractSourceTable domain capacity (splitCodedWord geometry word)) cell
      ((ExtensionQuery.nativeLanes (by decide : 6 + 2 = 2 ^ 3)).symm ((FlatMatrixFold.index 3).symm lane)) = _
  have laneEq : (ExtensionQuery.nativeLanes (by decide : 6 + 2 = 2 ^ 3)).symm
      ((FlatMatrixFold.index 3).symm lane) = lane := by
    change (FlatMatrixFold.index 3) ((FlatMatrixFold.index 3).symm lane) = lane
    exact Equiv.apply_symm_apply _ _
  rw [laneEq]
  rfl

/-- The flat lookup decoder and the reshaped matrix decoder agree before
any query is selected, when their code and available word are shared. -/
theorem decodedSourceTable_decode_eq_extract {front suffix rowCount logSize coefficientBlocks : ℕ}
    (geometry : 2 ^ front * 8 = rowCount)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (capacity : 2 ^ suffix ≤ coefficientBlocks * 8)
    (radius : ℕ) (margin : 2 * radius < Code.minDist
      (BlockCode.code domain coefficientBlocks 8 : Set (Fin (2 ^ logSize) → Fin 8 → BabyBear)))
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin 8 → BabyBear)
    (cell : MatrixFold.Cube (front + suffix)) (lane : Fin 8) :
    decodedSourceTable (padding := 2) (c := 3) (by decide) geometry domain capacity
      (CommonSource.decode (BlockCode.code domain coefficientBlocks 8) radius word)
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    PaddedSourceAddress.logical (front + suffix) (MatrixOpeningSecurity.extract domain capacity radius
      (splitCodedWord geometry word)) cell lane := by
  rw [decodedSourceTable_eq_logical]
  have aligned := CommonSource.decode_reindex (finProdFinEquiv.trans (finCongr geometry))
    (BlockCode.code domain coefficientBlocks 8 : Set (Fin (2 ^ logSize) → Fin 8 → BabyBear)) radius margin word
  change CommonSource.decode (BlockCode.code domain coefficientBlocks 8) radius (splitCodedWord geometry word) =
    splitCodedWord geometry (CommonSource.decode (BlockCode.code domain coefficientBlocks 8) radius word) at aligned
  rw [MatrixOpeningSecurity.extract, aligned]

/-- Query-independent extension table extracted from a decoded helper commitment. -/
def decodedHelperTable {padding front suffix rowCount logSize coefficientBlocks block : ℕ}
    (geometry : 2 ^ front * (6 + padding) = rowCount)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (capacity : 2 ^ suffix ≤ coefficientBlocks * block)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear) :
    MatrixFold.Cube (front + suffix) → BabyBear6 :=
  fun cell => PaddedExtension.decode babyBearBasis
    (SubclaimSourceLayout.source (extractSourceTable domain capacity (splitCodedWord geometry word)) cell)

/-- A source evaluation mismatch implies a false claim against the exact
reference response used by the native commitment check. -/
theorem source_mismatch_native_reference {padding c front suffix rowCount logSize coefficientBlocks block : ℕ}
    [NeZero coefficientBlocks] [NeZero block]
    (shape : 6 + padding = 2 ^ c) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (c + (front + suffix)) → BabyBear6) (projection : ScalarProjection (6 + padding))
    (projected : scalarProjection padding fits (front + suffix) (List.ofFn point) = some projection)
    (geometry : 2 ^ front * (6 + padding) = rowCount)
    (native : List (QueryPair (6 + padding)))
    (same : native.map queryPairValue = (ExtensionLookupTerminal.sourceQuery babyBearBasis shape point).query.toList)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (capacity : 2 ^ suffix ≤ coefficientBlocks * block)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear)
    (coded : CommonSource.RowsIn (BlockCode.code domain coefficientBlocks block) word)
    (claim : Row) :
    let tail := (native.drop front).map queryPairValue
    ∀ nativeCapacity : 2 ^ tail.length ≤ coefficientBlocks * block,
      sourceElement padding projection claim ≠ some (ExtensionQuery.evaluate (c + (front + suffix)) point
        (fun cell => algebraMap BabyBear BabyBear6 (decodedSourceTable shape geometry domain capacity word cell))) →
      List.ofFn (finishEncodedResponse domain nativeCapacity (FlatMatrixFold.weights tail)
        (fun lane => StructuredOpening.combine
          (fun row : Fin rowCount => NativeBabyBearColumnChecks.view (structuredWeights (native.take front))
            (lane.val * rowCount + row.val)) word)) ≠ claim.val.map babyValue := by
  dsimp only
  intro nativeCapacity wrong matched
  obtain ⟨capacity', reference⟩ := encoded_reference_eq geometry native _ same domain capacity word
  have decoded := sourceElement_of_coded_reference shape fits point projection projected domain enough capacity
    (splitCodedWord geometry word) (splitCodedWord_rowsIn geometry _ word coded) claim
  apply wrong
  apply decoded
  exact matched.symm.trans (congrArg List.ofFn reference)



/-- The matrices parsed for the actual helper query are the coefficient
query supplied to the coded-reference reduction. -/
theorem helperQuery_check_matrices {padding n : ℕ}
    (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin n → BabyBear6) (pointFits : (List.ofFn point).length < 2 ^ 64)
    (native : List (QueryPair (6 + padding)))
    (interpreted : (NativeBabyBearLookupProjection.helperQuery padding fits (List.ofFn point) pointFits).val.mapM
      (NativeBabyBearColumnChecks.interpretPair (6 + padding)) = some native) :
    native.map queryPairValue = (ExtensionQuery.coefficients (padding := padding) babyBearBasis n point).toList := by
  have pairs := NativeBabyBearLookupProjection.helperQuery_fieldPairs padding fits (List.ofFn point) pointFits
  unfold NativeBabyBearLookupProjection.fieldPairs at pairs
  rw [interpreted, Option.map_some, ← NativeBabyBearLookupProjection.coefficients_toList] at pairs
  exact Option.some.inj pairs

/-- A wrong advertised helper evaluation is a mismatch against the exact
native reference response of the query-independent decoded word. -/
theorem helper_mismatch_native_reference {padding front suffix rowCount logSize coefficientBlocks block : ℕ}
    [NeZero coefficientBlocks] [NeZero block]
    (positive : 0 < front + suffix)
    (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (front + suffix) → BabyBear6) (advertised : BabyBear6)
    (geometry : 2 ^ front * (6 + padding) = rowCount)
    (native : List (QueryPair (6 + padding)))
    (same : native.map queryPairValue =
      (ExtensionQuery.coefficients (padding := padding) babyBearBasis (front + suffix) point).toList)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (capacity : 2 ^ suffix ≤ coefficientBlocks * block)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear)
    (coded : CommonSource.RowsIn (BlockCode.code domain coefficientBlocks block) word) :
    let tail := (native.drop front).map queryPairValue
    ∀ nativeCapacity : 2 ^ tail.length ≤ coefficientBlocks * block,
      advertised ≠ ExtensionQuery.evaluate (front + suffix) point
        (decodedHelperTable geometry domain capacity word) →
      List.ofFn (finishEncodedResponse domain nativeCapacity (FlatMatrixFold.weights tail)
        (fun lane => StructuredOpening.combine
          (fun row : Fin rowCount => NativeBabyBearColumnChecks.view (structuredWeights (native.take front))
            (lane.val * rowCount + row.val)) word)) ≠
        (NativeBabyBearLookupProjection.helperClaim padding fits advertised).val.map babyValue := by
  dsimp only
  intro nativeCapacity wrong matched
  obtain ⟨_, reference⟩ := encoded_reference_eq geometry native _ same domain capacity word
  apply wrong
  exact helperClaim_of_coded_reference positive fits point advertised domain enough capacity
    (splitCodedWord geometry word) (splitCodedWord_rowsIn geometry _ word coded)
    (matched.symm.trans (congrArg List.ofFn reference))

/-- Common nearby reduction for an accepted single call. The claimed
evaluation fails against the actual native reference for the decoded word. -/
private theorem accepted_nearby_reference_bound {width front : ℕ}
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (coefficientBlocks : ℕ) [NeZero coefficientBlocks]
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (native : List (QueryPair width))
    (columnsEq : g.columns = 2 ^ ((native.drop front).map queryPairValue).length)
    (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (random : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count indexDomain : Usize) (dummy root : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column)
    (world : World) (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (accepted : (run (NativeBabyBearSingleOpening.verifyResponses g width coefficientBlocks front
      native claim raw random parent count indexDomain root columns) world).run.1 = true)
    (supported : g.height ≤ 26) (radius : ℕ) :
    let suffix := (native.drop front).map queryPairValue
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    (∀ (_ : coefficientBlocks ≤ 2 ^ g.height) (capacity : 2 ^ suffix.length ≤ coefficientBlocks * g.blockWidth),
      CommonSource.RowsIn code source →
      List.ofFn (finishEncodedResponse domain capacity (FlatMatrixFold.weights suffix)
        (fun lane => StructuredOpening.combine
          (fun row : Fin g.rows => NativeBabyBearColumnChecks.view (structuredWeights (native.take front))
            (lane.val * g.rows + row.val)) source)) ≠ claim.val.map babyValue) →
    ∃ responses draw,
      NativeBabyBearColumnChecks.prepareResponses g.height g.columns coefficientBlocks g.blockWidth width random raw.1.val
        [(structuredWeights (native.take front), raw.2.val)] = some responses ∧
      NativeIndexFirstReadLaw.values g.height (NativeBabyBearSingleOpening.bindResponses parent raw)
        NativeGoldPcsColumns.label indexDomain count world = some draw ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g width responses root draw columns) world).run.1 = true ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g width responses root draw columns) world).run.2.Sublist
        (run (NativeBabyBearSingleOpening.verifyResponses g width coefficientBlocks front
          native claim raw random parent count indexDomain root columns) world).run.2 ∧
      (NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log).card ≤
        radius + (coefficientBlocks - 1) := by
  intro suffix domain code word source near wrong
  obtain ⟨responses, draw, prepared, drawn, checked, logged, _⟩ :=
    NativeBabyBearSingleOpening.verifyResponses_accepted g width coefficientBlocks front
      native claim raw random parent count indexDomain root columns world accepted
  obtain ⟨finished, computed, matched⟩ := NativeBabyBearSingleOpening.verifyResponses_claim g width
    coefficientBlocks front native claim raw random parent count indexDomain root columns world accepted
  obtain ⟨_, enough, capacity, _, _, normalized⟩ := NativeBabyBearColumnChecks.prepareResponses_spec
    g.height g.columns coefficientBlocks g.blockWidth width _ _ _ responses prepared
  have nativeCapacity : 2 ^ suffix.length ≤ coefficientBlocks * g.blockWidth := columnsEq ▸ capacity
  have group : (structuredWeights (native.take front), NativeBabyBearColumnChecks.encodeResponses
      g.height (2 ^ suffix.length) coefficientBlocks g.blockWidth width raw.2.val) ∈ responses.groups := by
    rw [normalized, columnsEq]
    exact List.mem_cons_self
  have coded : CommonSource.RowsIn code source := (CommonSource.decode_nearby code radius word near).1
  exact ⟨responses, draw, prepared, drawn, checked, logged,
    NativeBabyBearColumnChecks.matchingPositions_card_le_of_nearby_false_claim g front coefficientBlocks
      supported (Nat.pos_of_ne_zero (NeZero.ne _)) enough stride responses dummy root log
      (structuredWeights (native.take front)) raw.2.val claim.val native finished computed matched nativeCapacity
      radius group near (wrong enough nativeCapacity coded)⟩

/-- A wrong packed linear claim against the decoded committed word also
differs from the native reference response for exactly the same matrices. -/
theorem packed_linear_mismatch_native_reference {width front suffix rowCount logSize coefficientBlocks block : ℕ}
    [NeZero coefficientBlocks] [NeZero block]
    (geometry : 2 ^ front * width = rowCount)
    (native : List (QueryPair width))
    (query : PackedSumcheckSubclaim.Query BabyBear width (front + suffix))
    (same : native.map queryPairValue = query.toList)
    (domain : Fin (2 ^ logSize) ↪ BabyBear) (enough : coefficientBlocks ≤ 2 ^ logSize)
    (capacity : 2 ^ suffix ≤ coefficientBlocks * block)
    (word : Fin (2 ^ logSize) → Fin rowCount → Fin block → BabyBear)
    (coded : CommonSource.RowsIn (BlockCode.code domain coefficientBlocks block) word)
    (claim : Row) :
    let tail := (native.drop front).map queryPairValue
    ∀ nativeCapacity : 2 ^ tail.length ≤ coefficientBlocks * block,
      List.ofFn (query.fold (SubclaimSourceLayout.source
        (extractSourceTable domain capacity (splitCodedWord geometry word)))) ≠ claim.val.map babyValue →
      List.ofFn (finishEncodedResponse domain nativeCapacity (FlatMatrixFold.weights tail)
        (fun lane => StructuredOpening.combine
          (fun row : Fin rowCount => NativeBabyBearColumnChecks.view (structuredWeights (native.take front))
            (lane.val * rowCount + row.val)) word)) ≠ claim.val.map babyValue := by
  dsimp only
  intro nativeCapacity wrong
  obtain ⟨_, reference⟩ := encoded_reference_eq geometry native query same domain capacity word
  rw [reference, finishEncodedResponse_source domain enough capacity _ _ _
    (splitCodedWord_rowsIn geometry _ word coded), ← SubclaimSourceLayout.fold_source]
  exact wrong

/-- One wrong packed claim with a checked structured response group
bounds the matching set of the entire batch on a nearby committed word. -/
theorem batch_nearby_packed_claim_bound {width front suffix : ℕ}
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (coefficientBlocks : ℕ) [NeZero coefficientBlocks]
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (geometry : 2 ^ front * width = g.rows) (columnsEq : g.columns = 2 ^ suffix)
    (native : List (QueryPair width))
    (query : PackedSumcheckSubclaim.Query BabyBear width (front + suffix))
    (same : native.map queryPairValue = query.toList)
    (claim response : Row) (finished : Fin width → BabyBear)
    (computed : NativeBabyBearColumnChecks.finishResponse front native response.val = some finished)
    (checked : List.ofFn finished = claim.val.map babyValue)
    (responses : NativeBabyBearColumnChecks.Responses)
    (group : (structuredWeights (native.take front),
      NativeBabyBearColumnChecks.encodeResponses g.height g.columns coefficientBlocks g.blockWidth
        width response.val) ∈ responses.groups)
    (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (supported : g.height ≤ 26) (enough : coefficientBlocks ≤ 2 ^ g.height)
    (capacity : 2 ^ suffix ≤ coefficientBlocks * g.blockWidth) (radius : ℕ) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    List.ofFn (query.fold (SubclaimSourceLayout.source
      (extractSourceTable domain capacity (splitCodedWord geometry source)))) ≠ claim.val.map babyValue →
    (NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log).card ≤
      radius + (coefficientBlocks - 1) := by
  intro domain code word source near wrong
  obtain ⟨length, _⟩ := suffix_reference_weights native query same
  have nativeCapacity : 2 ^ ((native.drop front).map queryPairValue).length ≤
      coefficientBlocks * g.blockWidth := by rwa [length]
  have coded : CommonSource.RowsIn code source := (CommonSource.decode_nearby code radius word near).1
  have mismatch := packed_linear_mismatch_native_reference geometry native query same domain enough capacity
    source coded claim nativeCapacity wrong
  refine NativeBabyBearColumnChecks.matchingPositions_card_le_of_nearby_false_claim g front coefficientBlocks
    supported (Nat.pos_of_ne_zero (NeZero.ne _)) enough stride responses dummy root log
    (structuredWeights (native.take front)) response.val claim.val native finished computed checked
    nativeCapacity radius ?_ near mismatch
  rwa [length, ← columnsEq]

/-- A single accepted wrong packed linear opening on a nearby decoded
source has a small matching set for the actual verifier's index draw. -/
theorem accepted_nearby_packed_linear_bound {width front suffix : ℕ}
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (coefficientBlocks : ℕ) [NeZero coefficientBlocks]
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (geometry : 2 ^ front * width = g.rows) (columnsEq : g.columns = 2 ^ suffix)
    (native : List (QueryPair width))
    (query : PackedSumcheckSubclaim.Query BabyBear width (front + suffix))
    (same : native.map queryPairValue = query.toList)
    (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (random : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count indexDomain : Usize) (dummy root : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column)
    (world : World) (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (accepted : (run (NativeBabyBearSingleOpening.verifyResponses g width coefficientBlocks front
      native claim raw random parent count indexDomain root columns) world).run.1 = true)
    (supported : g.height ≤ 26) (capacity : 2 ^ suffix ≤ coefficientBlocks * g.blockWidth)
    (radius : ℕ) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    List.ofFn (query.fold (SubclaimSourceLayout.source
      (extractSourceTable domain capacity (splitCodedWord geometry source)))) ≠ claim.val.map babyValue →
    ∃ responses draw,
      NativeBabyBearColumnChecks.prepareResponses g.height g.columns coefficientBlocks g.blockWidth width
        random raw.1.val [(structuredWeights (native.take front), raw.2.val)] = some responses ∧
      NativeIndexFirstReadLaw.values g.height (NativeBabyBearSingleOpening.bindResponses parent raw)
        NativeGoldPcsColumns.label indexDomain count world = some draw ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g width responses root draw columns) world).run.1 = true ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g width responses root draw columns) world).run.2.Sublist
        (run (NativeBabyBearSingleOpening.verifyResponses g width coefficientBlocks front
          native claim raw random parent count indexDomain root columns) world).run.2 ∧
      (NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log).card ≤
        radius + (coefficientBlocks - 1) := by
  intro domain code word source near wrong
  obtain ⟨length, _⟩ := suffix_reference_weights native query same
  have size : g.columns = 2 ^ ((native.drop front).map queryPairValue).length := by rw [length, columnsEq]
  exact accepted_nearby_reference_bound g coefficientBlocks stride native size claim raw random parent
    count indexDomain dummy root columns world log accepted supported radius near
    (fun enough nativeCapacity coded => packed_linear_mismatch_native_reference
      geometry native query same domain enough capacity source coded claim nativeCapacity wrong)

/-- An accepted wrong source opening on a nearby coded snapshot has a small
matching set for the actual structured response and sampled index draw. -/
theorem accepted_nearby_source_bound {padding c front suffix : ℕ}
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (coefficientBlocks : ℕ) [NeZero coefficientBlocks]
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (geometry : 2 ^ front * (6 + padding) = g.rows) (columnsEq : g.columns = 2 ^ suffix)
    (shape : 6 + padding = 2 ^ c) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (c + (front + suffix)) → BabyBear6) (projection : ScalarProjection (6 + padding))
    (projected : scalarProjection padding fits (front + suffix) (List.ofFn point) = some projection)
    (native : List (QueryPair (6 + padding)))
    (same : native.map queryPairValue = (ExtensionLookupTerminal.sourceQuery babyBearBasis shape point).query.toList)
    (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (random : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count indexDomain : Usize) (dummy root : NativeRootMessage.Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (world : World) (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (accepted : (run (NativeBabyBearSingleOpening.verifyResponses g (6 + padding) coefficientBlocks front
      native claim raw random parent count indexDomain root columns) world).run.1 = true)
    (supported : g.height ≤ 26) (capacity : 2 ^ suffix ≤ coefficientBlocks * g.blockWidth)
    (radius : ℕ) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let table := SubclaimSourceLayout.source (extractSourceTable domain capacity (splitCodedWord geometry source))
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    sourceElement padding projection claim ≠ some (ExtensionQuery.evaluate (c + (front + suffix)) point
      (fun cell => algebraMap BabyBear BabyBear6 (LookupSourceFlattening.flatten shape table cell))) →
    ∃ responses draw,
      NativeBabyBearColumnChecks.prepareResponses g.height g.columns coefficientBlocks g.blockWidth (6 + padding)
        random raw.1.val [(structuredWeights (native.take front), raw.2.val)] = some responses ∧
      NativeIndexFirstReadLaw.values g.height (NativeBabyBearSingleOpening.bindResponses parent raw)
        NativeGoldPcsColumns.label indexDomain count world = some draw ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g (6 + padding) responses root draw columns) world).run.1 = true ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g (6 + padding) responses root draw columns) world).run.2.Sublist
        (run (NativeBabyBearSingleOpening.verifyResponses g (6 + padding) coefficientBlocks front
          native claim raw random parent count indexDomain root columns) world).run.2 ∧
      (NativeBabyBearColumnChecks.matchingPositions g (6 + padding) responses dummy root log).card ≤
        radius + (coefficientBlocks - 1) := by
  intro domain code word source table near wrong
  obtain ⟨length, _⟩ := suffix_reference_weights native _ same
  have size : g.columns = 2 ^ ((native.drop front).map queryPairValue).length := by
    rw [length, columnsEq]
  exact accepted_nearby_reference_bound g coefficientBlocks stride native size claim raw random parent
    count indexDomain dummy root columns world log accepted supported radius near
    (fun enough nativeCapacity coded => source_mismatch_native_reference shape fits point projection projected
      geometry native same domain enough capacity source coded claim nativeCapacity wrong)

/-- A wrong helper value in the actual accepted structured opening yields
the same nearby cap as a wrong scalar source value. -/
theorem accepted_nearby_helper_bound {padding front suffix : ℕ}
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (coefficientBlocks : ℕ) [NeZero coefficientBlocks]
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (geometry : 2 ^ front * (6 + padding) = g.rows) (columnsEq : g.columns = 2 ^ suffix)
    (positive : 0 < front + suffix) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (front + suffix) → BabyBear6) (advertised : BabyBear6)
    (native : List (QueryPair (6 + padding)))
    (same : native.map queryPairValue = (ExtensionQuery.coefficients (padding := padding) babyBearBasis (front + suffix) point).toList)
    (raw : NativeBabyBearSingleOpening.Responses)
    (random : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (count indexDomain : Usize) (dummy root : NativeRootMessage.Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (world : World) (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (accepted : (run (NativeBabyBearSingleOpening.verifyResponses g (6 + padding) coefficientBlocks front
      native (NativeBabyBearLookupProjection.helperClaim padding fits advertised) raw random parent count indexDomain root columns) world).run.1 = true)
    (supported : g.height ≤ 26) (capacity : 2 ^ suffix ≤ coefficientBlocks * g.blockWidth)
    (radius : ℕ) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let table := SubclaimSourceLayout.source (extractSourceTable domain capacity (splitCodedWord geometry source))
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    advertised ≠ ExtensionQuery.evaluate (front + suffix) point
      (fun cell => PaddedExtension.decode babyBearBasis (table cell)) →
    ∃ responses draw,
      NativeBabyBearColumnChecks.prepareResponses g.height g.columns coefficientBlocks g.blockWidth (6 + padding)
        random raw.1.val [(structuredWeights (native.take front), raw.2.val)] = some responses ∧
      NativeIndexFirstReadLaw.values g.height (NativeBabyBearSingleOpening.bindResponses parent raw)
        NativeGoldPcsColumns.label indexDomain count world = some draw ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g (6 + padding) responses root draw columns) world).run.1 = true ∧
      (run (NativeBabyBearColumnChecks.verifyDraws g (6 + padding) responses root draw columns) world).run.2.Sublist
        (run (NativeBabyBearSingleOpening.verifyResponses g (6 + padding) coefficientBlocks front
          native (NativeBabyBearLookupProjection.helperClaim padding fits advertised) raw random parent count indexDomain root columns) world).run.2 ∧
      (NativeBabyBearColumnChecks.matchingPositions g (6 + padding) responses dummy root log).card ≤
        radius + (coefficientBlocks - 1) := by
  intro domain code word source table near wrong
  obtain ⟨length, _⟩ := suffix_reference_weights native _ same
  have size : g.columns = 2 ^ ((native.drop front).map queryPairValue).length := by
    rw [length, columnsEq]
  exact accepted_nearby_reference_bound g coefficientBlocks stride native size _ raw random parent
    count indexDomain dummy root columns world log accepted supported radius near
    (fun enough nativeCapacity coded => helper_mismatch_native_reference positive fits point advertised
      geometry native same domain enough capacity source coded nativeCapacity wrong)

open NativeBabyBearSingleIndexCut (ColumnQuote columnCheckpoint sparseColumnEventAt)
open NativeBabyBearSingleOpening (bindQuery bindResponses verifyFromParameters)
open NativeBrakedownCalibration (left message radius roleVariables)

section

local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq


end

/-- An incorrect decoded source value at any original batch claim ordinal
sparsifies the matching set for the whole accepted multi-query batch. -/
theorem batch_nearby_source_bound {padding c front suffix : ℕ}
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (coefficientBlocks : ℕ) [NeZero coefficientBlocks]
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (geometry : 2 ^ front * (6 + padding) = g.rows) (columnsEq : g.columns = 2 ^ suffix)
    (shape : 6 + padding = 2 ^ c) (fits : (6 + padding) * (6 + padding) < 2 ^ 64)
    (point : Fin (c + (front + suffix)) → BabyBear6) (projection : ScalarProjection (6 + padding))
    (projected : scalarProjection padding fits (front + suffix) (List.ofFn point) = some projection)
    (queries : List (List (QueryPair (6 + padding)))) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (random : List NativeFieldRepresentation.BabyWord) (raw : NativeBabyBearColumnChecks.RawBatchResponses)
    (assignments : List ℕ) (groups : List (List NativeFieldRepresentation.BabyWord × List NativeFieldRepresentation.BabyWord))
    (responses : NativeBabyBearColumnChecks.Responses)
    (prepared : NativeBabyBearColumnChecks.prepareGroups front queries (raw.2.val.map Subtype.val) =
      some (assignments, groups))
    (encoded : NativeBabyBearColumnChecks.prepareResponses g.height g.columns coefficientBlocks g.blockWidth
      (6 + padding) random raw.1.val groups = some responses)
    (accepted : NativeBabyBearColumnChecks.checkBatchClaims front queries claims raw = true)
    (ordinal : Fin queries.length) (claim : Row) (selected : claims.val[ordinal.val]? = some claim)
    (same : (queries.get ordinal).map queryPairValue =
      (ExtensionLookupTerminal.sourceQuery babyBearBasis shape point).query.toList)
    (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (supported : g.height ≤ 26) (capacity : 2 ^ suffix ≤ coefficientBlocks * g.blockWidth) (radius : ℕ) :
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
    let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius word
    let table := SubclaimSourceLayout.source (extractSourceTable domain capacity (splitCodedWord geometry source))
    (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius) →
    sourceElement padding projection claim ≠ some (ExtensionQuery.evaluate (c + (front + suffix)) point
      (fun cell => algebraMap BabyBear BabyBear6 (LookupSourceFlattening.flatten shape table cell))) →
    (NativeBabyBearColumnChecks.matchingPositions g (6 + padding) responses dummy root log).card ≤
      radius + (coefficientBlocks - 1) := by
  intro domain code word source table near wrong
  obtain ⟨actual, response, _, finished, named, _, _, computed, matched, group⟩ :=
    NativeBabyBearColumnChecks.checked_claim_encoded_group g coefficientBlocks front queries claims random raw
      assignments groups responses prepared encoded accepted ordinal
  cases Option.some.inj (named.symm.trans selected)
  obtain ⟨_, enough, _, _, _, _⟩ := NativeBabyBearColumnChecks.prepareResponses_spec
    g.height g.columns coefficientBlocks g.blockWidth (6 + padding) random raw.1.val groups responses encoded
  obtain ⟨length, _⟩ := suffix_reference_weights (queries.get ordinal) _ same
  have nativeCapacity : 2 ^ (((queries.get ordinal).drop front).map queryPairValue).length ≤
      coefficientBlocks * g.blockWidth := by rwa [length]
  have coded : CommonSource.RowsIn code source := (CommonSource.decode_nearby code radius word near).1
  have mismatch := source_mismatch_native_reference shape fits point projection projected geometry
    (queries.get ordinal) same domain enough capacity source coded claim nativeCapacity wrong
  refine NativeBabyBearColumnChecks.matchingPositions_card_le_of_nearby_false_claim g front coefficientBlocks
    supported (Nat.pos_of_ne_zero (NeZero.ne _)) enough stride responses dummy root log
    (structuredWeights ((queries.get ordinal).take front)) response.val claim.val (queries.get ordinal)
    finished computed matched nativeCapacity radius ?_ near mismatch
  rwa [length, ← columnsEq]

section

local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- A wrong source evaluation against the nearby table decoded at the actual
first index read enters the batch lifetime event at that read. -/
theorem accepted_source_batch_at_checkpoint {A : Type} (program : Program A) (world : World)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (role : NativeBrakedownCalibration.Role)
    (sourceRole : role = .source ∨ role = .finalSource) (fuel : ℕ)
    (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : Transcript)
    (root dummy : NativeRootMessage.Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 8)
    (varsEq : parameters.numVariables.val = roleVariables .babyBear role)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (NativeBabyBearBatchRoot.frame (InputIndexedOracle.sha512 world
      (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world).run.1 = true)
    (included : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world).run.2.Sublist (run program world).run.2)
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let blocks := message .babyBear role
    let boundRadius := radius .babyBear role
    let front := left .babyBear role
    let suffix := roleVariables .babyBear role - front
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
    ∃ (checked : List (List (QueryPair 8))) (state : NativeFieldVector.State) (next : Transcript)
      (first : ProgramFirstStreamRead.First program world (NativePrequeryIndexLaw.requestInput
        (NativeBabyBearColumnChecks.bindBatchResponses next raw) NativeGoldPcsColumns.label parameters.code.blocks
        parameters.queries)),
      NativeIndexRequest.check parameters.code.blocks parameters.queries = true ∧
      NativeBabyBearColumnChecks.interpretBatch 8 parameters.numVariables.val queries claims = some checked ∧
      (run (NativeBabyBearColumnChecks.batchRandom g fuel bound) world).run.1 = .finished state next ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (NativeBabyBearBatchRandomLaw.phase g bound).pending.input = true →
        ∃ quote : NativeBabyBearBatchIndexKey.Quote,
          quote.binding = (context, root, queries, claims) ∧
          NativeBabyBearBatchIndexKey.selectForRole OracleProgramMachine.step role
            (OracleProgram.runPrefix first.position program world).run = some quote ∧
          let log := quote.checkpoint dummy (OracleProgram.runPrefix first.position program world).run.2
          let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
            (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
          let code := BlockCode.code domain blocks g.blockWidth
          let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
          let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) boundRadius word
          let table := SubclaimSourceLayout.source (extractSourceTable domain
            (show 2 ^ suffix ≤ blocks * g.blockWidth by rcases sourceRole with rfl | rfl <;> decide +kernel)
            (splitCodedWord (show 2 ^ front * 8 = g.rows by rcases sourceRole with rfl | rfl <;> decide +kernel) source))
          ∀ (point : Fin (3 + (front + suffix)) → BabyBear6) (projection : ScalarProjection 8)
            (ordinal : Fin checked.length) (claim : Row),
            scalarProjection 2 (by decide +kernel) (front + suffix) (List.ofFn point) = some projection →
            claims.val[ordinal.val]? = some claim →
            (checked.get ordinal).map queryPairValue =
              (ExtensionLookupTerminal.sourceQuery (padding := 2) (c := 3) babyBearBasis (by decide) point).query.toList →
            (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ boundRadius) →
            sourceElement 2 projection claim ≠ some (ExtensionQuery.evaluate (3 + (front + suffix)) point
              (fun cell => algebraMap BabyBear BabyBear6 (LookupSourceFlattening.flatten (d := 6) (padding := 2) (c := 3) (by decide) table cell))) →
            NativeBabyBearBatchIndexKey.sparseEventAt program parent.profile dummy role first.position world) := by
  intro g blocks boundRadius front suffix context bound
  have roleWidth : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role := by
    rw [widthEq]
    rcases sourceRole with rfl | rfl <;> rfl
  obtain ⟨checked, assignment, groups, state, next, responses, draw, first, valid, interpreted, claimsChecked,
    grouped, normalized, finished, _, _, eventAt⟩ :=
    NativeBabyBearBatchIndexKey.accepted_calibrated_batch_event program world parameters role fuel queries claims raw
      parent root dummy columns built roleWidth varsEq leftEq blocksEq power quota before encoded validBefore
      batchFits responseFits accepted included safe
  generalize hw : parameters.width.val = width at checked interpreted claimsChecked grouped normalized eventAt
  rw [widthEq] at hw
  subst width
  have groupedAt : NativeBabyBearColumnChecks.prepareGroups front checked (raw.2.val.map Subtype.val) =
      some (assignment, groups) := by simpa only [front, leftEq] using grouped
  have normalizedAt : NativeBabyBearColumnChecks.prepareResponses g.height g.columns blocks g.blockWidth 8
      (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear))
      raw.1.val groups = some responses := by simpa only [blocks, blocksEq] using normalized
  have claimsAt : NativeBabyBearColumnChecks.checkBatchClaims front checked claims raw = true := by
    simpa only [front, leftEq] using claimsChecked
  refine ⟨checked, state, next, first, valid, interpreted, finished, fun seen => ?_⟩
  obtain ⟨quote, binding, _, selected, charged⟩ := eventAt seen
  refine ⟨quote, binding, selected, ?_⟩
  intro log domain code word source table point projection ordinal claim projected named queryEq near wrong
  let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role
  let _ : NeZero blocks := ⟨by rcases sourceRole with rfl | rfl <;> decide +kernel⟩
  have stride : g.stride = 2 ^ g.height * g.blockWidth := by rcases sourceRole with rfl | rfl <;> decide +kernel
  have rows : 2 ^ front * 8 = g.rows := by rcases sourceRole with rfl | rfl <;> decide +kernel
  have columnsEq : g.columns = 2 ^ suffix := by rcases sourceRole with rfl | rfl <;> decide +kernel
  have capacity : 2 ^ suffix ≤ blocks * g.blockWidth := by rcases sourceRole with rfl | rfl <;> decide +kernel
  have cap := batch_nearby_source_bound (padding := 2) (c := 3) g blocks stride rows columnsEq
    (by decide +kernel) (by decide +kernel) point projection projected checked claims _ raw assignment groups
    responses groupedAt normalizedAt claimsAt ordinal claim named queryEq dummy root log
    (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role) capacity boundRadius near wrong
  apply charged
  exact Or.inl (by simpa only [blocks, blocksEq] using cap)

/-- The source table at a registered root, using the query-independent
decoder selected for its comparison role. -/
noncomputable def sourceReferenceTable (role : NativeBrakedownCalibration.Role)
    (sourceRole : role = .source ∨ role = .finalSource) (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest) :
    MatrixFold.Cube (3 + (left .babyBear role + (roleVariables .babyBear role - left .babyBear role))) → BabyBear :=
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let blocks := message .babyBear role
  let front := left .babyBear role
  let suffix := roleVariables .babyBear role - front
  let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
  let code := BlockCode.code domain blocks g.blockWidth
  let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
  let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear))
    (radius .babyBear role) word
  decodedSourceTable (padding := 2) (c := 3) (by decide)
    (show 2 ^ front * 8 = g.rows by rcases sourceRole with rfl | rfl <;> decide +kernel)
    domain (show 2 ^ suffix ≤ blocks * g.blockWidth by rcases sourceRole with rfl | rfl <;> decide +kernel) source

theorem sourceReferenceTable_eq_of_snapshot (role : NativeBrakedownCalibration.Role)
    (sourceRole : role = .source ∨ role = .finalSource) (dummy root : NativeRootMessage.Digest)
    (first later : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (same : NativeBabyBearColumnChecks.snapshotWord (ClosedByteMachineBabyBearFieldWork.roleGeometry role) dummy root first =
      NativeBabyBearColumnChecks.snapshotWord (ClosedByteMachineBabyBearFieldWork.roleGeometry role) dummy root later) :
    sourceReferenceTable role sourceRole dummy root first = sourceReferenceTable role sourceRole dummy root later := by
  unfold sourceReferenceTable
  dsimp only
  rw [same]

/-- Evaluate the coded source reconstructed for a root at the terminal point. -/
noncomputable def sourceReferenceValue (role : NativeBrakedownCalibration.Role)
    (sourceRole : role = .source ∨ role = .finalSource) (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (point : Fin (3 + (left .babyBear role + (roleVariables .babyBear role - left .babyBear role))) → BabyBear6) :
    BabyBear6 :=
  ExtensionQuery.evaluate _ point (fun cell => algebraMap BabyBear BabyBear6
    (sourceReferenceTable role sourceRole dummy root log cell))

/-- The reference values use the original registry slots. Equal keys
therefore resolve to the same source reference independently of alias order. -/
noncomputable def registrySourceValue (role : NativeBrakedownCalibration.Role)
    (sourceRole : role = .source ∨ role = .finalSource) (dummy : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (point : Fin (3 + (left .babyBear role + (roleVariables .babyBear role - left .babyBear role))) → BabyBear6)
    (state : NativeDeferredOpeningBatch.State) (slot : Usize) : BabyBear6 :=
  (state.sources.val[slot.val]?.map (fun key => sourceReferenceValue role sourceRole dummy key.2 log point)).getD 0

theorem registrySourceValue_at (role : NativeBrakedownCalibration.Role)
    (sourceRole : role = .source ∨ role = .finalSource) (dummy : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (point : Fin (3 + (left .babyBear role + (roleVariables .babyBear role - left .babyBear role))) → BabyBear6)
    (state : NativeDeferredOpeningBatch.State) (slot : Usize) (key : NativeCanonicalLookupWire.Source)
    (present : state.sources.val[slot.val]? = some key) :
    registrySourceValue role sourceRole dummy log point state slot =
      sourceReferenceValue role sourceRole dummy key.2 log point := by
  simp only [registrySourceValue, present, Option.map_some, Option.getD_some]

/-- The outer failure event can use the final reconstructed word as its
source reference. A safe history fixes that same word at the selected cut. -/
theorem accepted_source_batch_against_final_word {A : Type} (program : Program A) (world : World)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (role : NativeBrakedownCalibration.Role)
    (sourceRole : role = .source ∨ role = .finalSource) (fuel : ℕ)
    (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : Transcript)
    (root dummy : NativeRootMessage.Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 8)
    (varsEq : parameters.numVariables.val = roleVariables .babyBear role)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (NativeBabyBearBatchRoot.frame (InputIndexedOracle.sha512 world
      (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world).run.1 = true)
    (included : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world).run.2.Sublist (run program world).run.2)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let blocks := message .babyBear role
    let boundRadius := radius .babyBear role
    let front := left .babyBear role
    let suffix := roleVariables .babyBear role - front
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
    ∃ (checked : List (List (QueryPair 8))) (state : NativeFieldVector.State) (next : Transcript)
      (first : ProgramFirstStreamRead.First program world (NativePrequeryIndexLaw.requestInput
        (NativeBabyBearColumnChecks.bindBatchResponses next raw) NativeGoldPcsColumns.label parameters.code.blocks
        parameters.queries)),
      NativeIndexRequest.check parameters.code.blocks parameters.queries = true ∧
      NativeBabyBearColumnChecks.interpretBatch 8 parameters.numVariables.val queries claims = some checked ∧
      (run (NativeBabyBearColumnChecks.batchRandom g fuel bound) world).run.1 = .finished state next ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (NativeBabyBearBatchRandomLaw.phase g bound).pending.input = true →
          let log := (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (run program world).run.2).2.hash.log
          let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
            (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
          let code := BlockCode.code domain blocks g.blockWidth
          let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
          ∀ (point : Fin (3 + (front + suffix)) → BabyBear6) (projection : ScalarProjection 8)
            (ordinal : Fin checked.length) (claim : Row),
            scalarProjection 2 (by decide +kernel) (front + suffix) (List.ofFn point) = some projection →
            claims.val[ordinal.val]? = some claim →
            (checked.get ordinal).map queryPairValue =
              (ExtensionLookupTerminal.sourceQuery (padding := 2) (c := 3) babyBearBasis (by decide) point).query.toList →
            (∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ boundRadius) →
            sourceElement 2 projection claim ≠ some (sourceReferenceValue role sourceRole dummy root log point) →
            NativeBabyBearBatchIndexKey.sparseEventAt program parent.profile dummy role first.position world) := by
  intro g blocks boundRadius front suffix context bound
  have available := CheckpointAvailability.no_disagreement_of_safe NativeBabyBearColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape _ safe
  obtain ⟨checked, state, next, first, valid, interpreted, finished, atCheckpoint⟩ :=
    accepted_source_batch_at_checkpoint program world parameters role sourceRole fuel queries claims raw parent
      root dummy columns built widthEq varsEq leftEq blocksEq power quota before encoded validBefore
      batchFits responseFits accepted included available
  refine ⟨checked, state, next, first, valid, interpreted, finished, ?_⟩
  intro seen log domain code word point projection ordinal claim projected named queryEq near wrong
  obtain ⟨quote, binding, selected, event⟩ := atCheckpoint seen
  obtain ⟨parsed, earlier⟩ := NativeBabyBearBatchIndexKey.selectForRole_exposure OracleProgramMachine.step role
    (OracleProgram.runPrefix first.position program world).run quote selected
  have heightFits : g.height < 64 :=
    (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role).trans_lt (by decide)
  let recovered := quote.checkpoint dummy (OracleProgram.runPrefix first.position program world).run.2
  have present := NativeBabyBearBatchIndexKey.checkpoint_at_selected program world first.position dummy quote parsed
    earlier world rfl ⟨g.height, heightFits⟩
  rw [binding] at present
  have equal := NativeBabyBearBatchIndexKey.snapshotWord_eq_current program world g heightFits dummy context root
    recovered safe present
  change NativeBabyBearColumnChecks.snapshotWord g dummy root recovered = word at equal
  apply event point projection ordinal claim projected named queryEq
  · change ∃ nearby, CommonSource.RowsIn code nearby ∧
      hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy root recovered) nearby ≤ boundRadius
    rw [equal]
    exact near
  · rw [equal]
    exact wrong


end

def sourceElements (padding : ℕ) (projection : ScalarProjection (6 + padding))
    (values : List Row) (slots : List Usize) : Option (List BabyBear6) :=
  slots.mapM fun slot => values[slot.val]?.bind (sourceElement padding projection)

def compress (sources powers : List BabyBear6) : BabyBear6 :=
  (sources.zip powers).foldl (fun acc (source, weight) => acc + weight * source) 0

def terminalValue (point : List BabyBear6) (job : Job) (sources : List BabyBear6)
    (helper : BabyBear6) : Option BabyBear6 :=
  if job.equalityPoint.length = point.length ∧ sources.length = job.powers.length then
    (NativeTerminalCore.prefixValue (NativeInterpolationField.arithmetic BabyBear6) point job.logicalLength).map
      (fun mask =>
        let equality := NativeTerminalCore.equality (NativeInterpolationField.arithmetic BabyBear6)
          job.equalityPoint point
        equality * (job.reciprocal * helper + mask * compress sources job.powers * helper - mask))
  else none

/-- The BabyBear terminal arithmetic computes the same masked identity
used by the field-level lookup soundness theorem. -/
theorem terminalValue_field {n : ℕ} (point equalityPoint : Fin n → BabyBear6)
    (logicalLength : Usize) (slots : List Usize) (sources powers : List BabyBear6)
    (reciprocal helper : BabyBear6) (sameCount : sources.length = powers.length)
    (shift : n < 64) (enough : logicalLength.val ≤ 2 ^ n) :
    terminalValue (List.ofFn point) ⟨logicalLength, slots, powers, reciprocal, List.ofFn equalityPoint⟩
      sources helper = some (ExtensionLookupIdentity.terminal equalityPoint point reciprocal
        (compress sources powers) helper logicalLength.val enough) := by
  unfold terminalValue
  simp only [List.length_ofFn, sameCount, and_self, ite_true]
  rw [NativeTerminalField.prefixValue_value point logicalLength shift enough, Option.map_some,
    NativeTerminalField.equality_value]
  rfl

def checkJob (padding : ℕ) (projection : ScalarProjection (6 + padding)) (point : List BabyBear6)
    (values : List Row) (job : Job) (helper sum identity : BabyBear6) : Bool := by
  classical
  exact decide (sum = helper) && match sourceElements padding projection values job.sourceSlots with
    | none => false
    | some sources => decide (terminalValue point job sources helper = some identity)

theorem checkJob_sound (padding : ℕ) (projection : ScalarProjection (6 + padding)) (point : List BabyBear6)
    (values : List Row) (job : Job) (helper sum identity : BabyBear6)
    (accepted : checkJob padding projection point values job helper sum identity = true) :
    sum = helper ∧ ∃ sources, sourceElements padding projection values job.sourceSlots = some sources ∧
      terminalValue point job sources helper = some identity := by
  classical
  simp only [checkJob, Bool.and_eq_true, decide_eq_true_eq] at accepted
  refine ⟨accepted.1, ?_⟩
  cases decoded : sourceElements padding projection values job.sourceSlots with
  | none => simp [decoded] at accepted
  | some sources =>
    refine ⟨sources, rfl, ?_⟩
    simpa only [decoded, decide_eq_true_eq] using accepted.2

/-- A mismatch after substituting the reference source evaluations into an
accepted terminal equation locates a concrete source slot and raw row. -/
theorem checkJob_source_mismatch (padding : ℕ) (projection : ScalarProjection (6 + padding))
    (point : List BabyBear6) (values : List Row) (job : Job) (helper sum identity : BabyBear6)
    (truth : Usize → BabyBear6)
    (accepted : checkJob padding projection point values job helper sum identity = true)
    (wrong : terminalValue point job (job.sourceSlots.map truth) helper ≠ some identity) :
    ∃ slot ∈ job.sourceSlots, ∃ row, values[slot.val]? = some row ∧
      sourceElement padding projection row ≠ some (truth slot) := by
  obtain ⟨_, sources, decoded, exactValue⟩ :=
    checkJob_sound padding projection point values job helper sum identity accepted
  have differs : sources ≠ job.sourceSlots.map truth := fun same => wrong (same ▸ exactValue)
  have locate (slots : List Usize) (decodedValues : List BabyBear6)
      (parsed : sourceElements padding projection values slots = some decodedValues)
      (different : decodedValues ≠ slots.map truth) :
      ∃ slot ∈ slots, ∃ row, values[slot.val]? = some row ∧
        sourceElement padding projection row ≠ some (truth slot) := by
    induction slots generalizing decodedValues with
    | nil =>
      cases Option.some.inj parsed
      exact False.elim (different rfl)
    | cons slot rest ih =>
      simp only [sourceElements, List.mapM_cons] at parsed
      obtain ⟨current, readCurrent, parsed⟩ := Option.bind_eq_some_iff.mp parsed
      obtain ⟨later, readLater, parsed⟩ := Option.bind_eq_some_iff.mp parsed
      cases Option.some.inj parsed
      obtain ⟨row, named, evaluated⟩ := Option.bind_eq_some_iff.mp readCurrent
      by_cases same : current = truth slot
      · have tailDiffers : later ≠ rest.map truth := by
          intro tail
          exact different (by simp only [List.map_cons, same, tail])
        obtain ⟨badSlot, member, badRow, atRow, mismatch⟩ := ih later readLater tailDiffers
        exact ⟨badSlot, List.mem_cons_of_mem _ member, badRow, atRow, mismatch⟩
      · exact ⟨slot, List.mem_cons_self, row, named, fun equal => same (Option.some.inj (evaluated.symm.trans equal))⟩
  exact locate job.sourceSlots sources decoded differs

open NativeBabyBearBatchTranscript (SourceOpening SourceProgress LookupClaimFramesFit SourceFramesFit
  SourceContextCoherent collectSourceClaims verifyLookupSources sourceRoot sourceQueries sourceClaims)
open NativeBabyBearColumnChecks (BatchParameters BatchQueries BatchClaims RawQuery interpretBatch contextInput)
open NativeDeferredOpeningBatch (usedGroups)

/-- Substitution of the reference evaluations locates the actual accepted
batch and checked claim for a mismatching source, including aliases. -/
theorem checkJob_source_mismatch_batch (padding : ℕ) (projection : ScalarProjection (6 + padding))
    (point : List BabyBear6) (job : Job) (helper sum identity : BabyBear6) (truth : Usize → BabyBear6)
    (state : NativeDeferredOpeningBatch.State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request) (query : RawQuery)
    (values : NativePrefixCodec.Vector Row) (openings : List SourceOpening)
    (request : NativeLookupRequestWire.Request) (registered : request ∈ requests.val)
    (slots : job.sourceSlots = request.sourceSlots.val)
    (framesFit : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : InputIndexedOracle.World) (next : Transcript) (after : SourceProgress)
    (coherent : SourceContextCoherent parameters world state)
    (collected : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after)
    (batchFits : SourceFramesFit after.state openings)
    (opened : (run (verifyLookupSources state parameters fuel requests query values openings) world).run.1 = some next)
    (accepted : checkJob padding projection point values.val job helper sum identity = true)
    (wrong : terminalValue point job (job.sourceSlots.map truth) helper ≠ some identity) :
    ∃ (slot : Usize) (key : NativeCanonicalLookupWire.Source) (claim : Row)
      (batchOrdinal : Fin (usedGroups after.state).length)
      (opening : SourceOpening) (queries : BatchQueries) (claims : BatchClaims) (before : Transcript),
      let group := (usedGroups after.state).get batchOrdinal
      let params := parameters (NativeSourceRegistry.representative after.state.sources group).val
      slot ∈ job.sourceSlots ∧ state.sources.val[slot.val]? = some key ∧
      values.val[slot.val]? = some claim ∧ sourceElement padding projection claim ≠ some (truth slot) ∧
      InputIndexedOracle.sha512 world (contextInput params) = key.1 ∧ sourceRoot after.state group = key.2 ∧
      openings[batchOrdinal.val]? = some opening ∧
      sourceQueries after.state group = some queries ∧ sourceClaims after.state group = some claims ∧
      NativeTranscriptFraming.Framed before ∧ before.profile = state.parent.profile ∧
      (run (NativeBabyBearColumnChecks.verifyFromParameters params fuel queries claims opening.responses before
        key.2 opening.columns) world).run.1 = true ∧
      (run (NativeBabyBearColumnChecks.verifyFromParameters params fuel queries claims opening.responses before
        key.2 opening.columns) world).run.2.Sublist
        (run (verifyLookupSources state parameters fuel requests query values openings) world).run.2 ∧
      ∃ (checked : List (List (QueryPair params.width.val))) (ordinal : Fin checked.length),
        interpretBatch params.width.val params.numVariables.val queries claims = some checked ∧
        queries.val[ordinal.val]? = some query ∧ claims.val[ordinal.val]? = some claim ∧
        query.val.mapM (NativeBabyBearColumnChecks.interpretPair params.width.val) = some (checked.get ordinal) := by
  obtain ⟨slot, member, row, rowAt, mismatch⟩ :=
    checkJob_source_mismatch padding projection point values.val job helper sum identity truth accepted wrong
  have length : values.val.length = state.sources.val.length := by
    unfold collectSourceClaims at collected
    split at collected
    · assumption
    · contradiction
  have inside : slot.val < state.sources.val.length :=
    length ▸ (List.getElem?_eq_some_iff.mp rowAt).1
  let original : Fin state.sources.val.length := ⟨slot.val, inside⟩
  have used : NativeSharedSourceClaims.used requests original = true :=
    (NativeSharedSourceClaims.used_iff requests original).mpr
      ⟨request, registered, slot, slots ▸ member, rfl⟩
  obtain ⟨key, claim, batchOrdinal, opening, queries, claims, before, keyAt, claimAt, context, root, packet, gotQueries, gotClaims,
    frames, profileEq, verified, logged, checked⟩ :=
    NativeBabyBearBatchTranscript.lookupSources_used_call state parameters fuel requests query values openings
      framesFit framed world next after coherent collected batchFits opened original used
  have same : claim = row := Option.some.inj (claimAt.symm.trans rowAt)
  subst row
  exact ⟨slot, key, claim, batchOrdinal, opening, queries, claims, before, member, keyAt, claimAt,
    mismatch, context, root, packet, gotQueries, gotClaims, frames, profileEq, verified, logged, checked⟩

/-- A reference terminal mismatch selects a checked batch row that
disagrees with the decoded value for its own commitment. -/
theorem checkJob_source_mismatch_final_word {A : Type} (program : Program A)
    (role : NativeBrakedownCalibration.Role) (sourceRole : role = .source ∨ role = .finalSource)
    (dummy : NativeRootMessage.Digest) (projection : ScalarProjection 8)
    (point : Fin (3 + (left .babyBear role + (roleVariables .babyBear role - left .babyBear role))) → BabyBear6)
    (job : Job) (helper sum identity : BabyBear6)
    (state : NativeDeferredOpeningBatch.State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request) (query : RawQuery)
    (values : NativePrefixCodec.Vector Row) (openings : List SourceOpening)
    (request : NativeLookupRequestWire.Request) (registered : request ∈ requests.val)
    (slots : job.sourceSlots = request.sourceSlots.val)
    (framesFit : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : InputIndexedOracle.World) (next : Transcript) (after : SourceProgress)
    (coherent : SourceContextCoherent parameters world state)
    (collected : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after)
    (batchFits : SourceFramesFit after.state openings)
    (opened : (run (verifyLookupSources state parameters fuel requests query values openings) world).run.1 = some next)
    (accepted : checkJob 2 projection (List.ofFn point) values.val job helper sum identity = true)
    (wrong : let log := (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.hash.log
      terminalValue (List.ofFn point) job (job.sourceSlots.map
        (registrySourceValue role sourceRole dummy log point state)) helper ≠ some identity) :
    let log := (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
      (run program world).run.2).2.hash.log
    ∃ (slot : Usize) (key : NativeCanonicalLookupWire.Source) (claim : Row)
      (batchOrdinal : Fin (usedGroups after.state).length)
      (opening : SourceOpening) (queries : BatchQueries) (claims : BatchClaims) (before : Transcript),
      let group := (usedGroups after.state).get batchOrdinal
      let params := parameters (NativeSourceRegistry.representative after.state.sources group).val
      slot ∈ job.sourceSlots ∧ state.sources.val[slot.val]? = some key ∧
      values.val[slot.val]? = some claim ∧ sourceElement 2 projection claim ≠ some (sourceReferenceValue role sourceRole dummy key.2 log point) ∧
      InputIndexedOracle.sha512 world (contextInput params) = key.1 ∧ sourceRoot after.state group = key.2 ∧
      openings[batchOrdinal.val]? = some opening ∧
      sourceQueries after.state group = some queries ∧ sourceClaims after.state group = some claims ∧
      NativeTranscriptFraming.Framed before ∧ before.profile = state.parent.profile ∧
      (run (NativeBabyBearColumnChecks.verifyFromParameters params fuel queries claims opening.responses before
        key.2 opening.columns) world).run.1 = true ∧
      (run (NativeBabyBearColumnChecks.verifyFromParameters params fuel queries claims opening.responses before
        key.2 opening.columns) world).run.2.Sublist
        (run (verifyLookupSources state parameters fuel requests query values openings) world).run.2 ∧
      ∃ (checked : List (List (QueryPair params.width.val))) (ordinal : Fin checked.length),
        interpretBatch params.width.val params.numVariables.val queries claims = some checked ∧
        queries.val[ordinal.val]? = some query ∧ claims.val[ordinal.val]? = some claim ∧
        query.val.mapM (NativeBabyBearColumnChecks.interpretPair params.width.val) = some (checked.get ordinal) := by
  intro log
  obtain ⟨slot, key, claim, batchOrdinal, opening, queries, claims, before, member, atKey, atClaim,
    mismatch, context, root, atOpening, gotQueries, gotClaims, frames, profileEq, verified, logged, checked⟩ :=
    checkJob_source_mismatch_batch 2 projection (List.ofFn point) job helper sum identity
      (registrySourceValue role sourceRole dummy log point state) state parameters fuel requests query
      values openings request registered slots framesFit framed world next after coherent collected batchFits
      opened accepted wrong
  rw [registrySourceValue_at role sourceRole dummy log point state slot key atKey] at mismatch
  exact ⟨slot, key, claim, batchOrdinal, opening, queries, claims, before, member, atKey, atClaim,
    mismatch, context, root, atOpening, gotQueries, gotClaims, frames, profileEq, verified, logged, checked⟩

section

local instance : DecidableEq NativeRootMessage.Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- A native snapshot and its matrix view read identical coordinates from
the same recovered payload. An unavailable column is zero in both views. -/
theorem snapshotWord_split_eq_expanded {front width : ℕ} (g : NativeBrakedownParameters.Geometry)
    (shape : 2 ^ front * width = g.rows) (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest) :
    splitCodedWord shape (NativeBabyBearColumnChecks.snapshotWord g dummy root log) =
      NativeColumnLayout.expandedWord (leftCount := 2 ^ front) (width := width)
        (block := g.blockWidth) (fun position =>
          NativeColumnLayout.unpackPayload _ ((MerkleAvailability.payloadAt
            NativeBabyBearColumnAuthentication.encoding dummy log root
            (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position)).elim []
              (fun payload => payload.val.map babyValue))) := by
  funext position row coordinate
  unfold splitCodedWord NativeColumnLayout.expandedWord NativeColumnLayout.unpackPayload
    NativeBabyBearColumnChecks.snapshotWord
  dsimp only
  rw [NativeColumnLayout.payload_address]
  cases column : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
      (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position) with
  | none => rfl
  | some payload =>
    change NativeBabyBearColumnChecks.view payload.val
      ((finProdFinEquiv row).val * g.blockWidth + coordinate.val) =
        ((payload.val.map babyValue)[(finProdFinEquiv row).val * g.blockWidth + coordinate.val]?).getD 0
    rw [NativeBabyBearColumnChecks.view, List.getElem?_map]

/-- The calibrated final-source reference table is obtained by matrix
extraction from the columns recovered from this native history. -/
theorem finalSourceReferenceTable_eq_extract (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (cell : MatrixFold.Cube (left .babyBear .finalSource +
      (roleVariables .babyBear .finalSource - left .babyBear .finalSource))) (lane : Fin 8) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported .finalSource))
    let capacity : 2 ^ (roleVariables .babyBear .finalSource - left .babyBear .finalSource) ≤
      message .babyBear .finalSource * 8 := by decide +kernel
    let word := NativeColumnLayout.expandedWord (leftCount := 2 ^ left .babyBear .finalSource) (width := 8)
      (block := 8) (fun position =>
        NativeColumnLayout.unpackPayload _ ((MerkleAvailability.payloadAt
          NativeBabyBearColumnAuthentication.encoding dummy log root
          (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height position)).elim []
            (fun payload => payload.val.map babyValue)))
    sourceReferenceTable .finalSource (Or.inr rfl) dummy root log
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    PaddedSourceAddress.logical _ (MatrixOpeningSecurity.extract domain capacity (radius .babyBear .finalSource)
      word) cell lane := by
  intro g domain capacity word
  have geometry : 2 ^ left .babyBear .finalSource * 8 = g.rows := by decide +kernel
  have margin : 2 * radius .babyBear .finalSource < Code.minDist
      (BlockCode.code domain (message .babyBear .finalSource) 8 : Set (Fin (2 ^ g.height) → Fin 8 → BabyBear)) := by
    rw [BlockCode.minDist domain _ _ (by decide +kernel), Fintype.card_fin]
    decide +kernel
  have agrees := decodedSourceTable_decode_eq_extract geometry domain capacity (radius .babyBear .finalSource)
    margin (NativeBabyBearColumnChecks.snapshotWord g dummy root log) cell lane
  have same : splitCodedWord (width := 8) geometry (NativeBabyBearColumnChecks.snapshotWord g dummy root log) =
      word := snapshotWord_split_eq_expanded (width := 8) g geometry dummy root log
  exact agrees.trans (congrArg (fun input => PaddedSourceAddress.logical _
    (MatrixOpeningSecurity.extract domain capacity (radius .babyBear .finalSource) input) cell lane) same)

/-- The shared padded decoder descriptor for a BabyBear final-source owner. -/
def finalSourceDescriptor {Cfg : Type} (tag : Cfg) :
    RecordedPaddedSource.Parameters BabyBear Cfg
      (fun _ => (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height) 8 :=
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource
  ⟨left .babyBear .finalSource, roleVariables .babyBear .finalSource - left .babyBear .finalSource,
    message .babyBear .finalSource, tag,
    NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported .finalSource)),
    by decide +kernel, radius .babyBear .finalSource⟩

/-- A recorded owner whose payloads are the field-value interpretation of
the native history supplies the same calibrated final-source table. -/
theorem finalSourceReferenceTable_eq_recorded {Cfg : Type} (tag : Cfg)
    (enc : MerkleOracle.Encoding InputIndexedOracle.Input NativeRootMessage.Digest (List BabyBear))
    (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (owner : RecordedPaddedSource.Owner (Input := InputIndexedOracle.Input)
      (Digest := NativeRootMessage.Digest) (finalSourceDescriptor tag))
    (payloadAgreement : ∀ position : Fin (2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height),
      MerkleAvailability.word enc dummy [] _ owner.cumulativeLog owner.root position =
        (MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
          (BinaryTree.SkeletonLeafIndex.perfectEquiv _ position)).elim []
            (fun payload => payload.val.map babyValue))
    (cell : MatrixFold.Cube (left .babyBear .finalSource +
      (roleVariables .babyBear .finalSource - left .babyBear .finalSource))) (lane : Fin 8) :
    sourceReferenceTable .finalSource (Or.inr rfl) dummy root log
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    RecordedPaddedSource.logical (finalSourceDescriptor tag) enc dummy _ owner cell lane := by
  refine (finalSourceReferenceTable_eq_extract dummy root log cell lane).trans ?_
  unfold RecordedPaddedSource.logical RecordedPaddedSource.decoded
  apply congrArg (fun word => PaddedSourceAddress.logical _
    (MatrixOpeningSecurity.extract (finalSourceDescriptor tag).domain (finalSourceDescriptor tag).capacity
      (finalSourceDescriptor tag).radius word) cell lane)
  funext position row coordinate
  unfold AmbientMatrixSource.word InteractiveAuthenticatedOpening.word AuthenticatedColumnChecks.frozenWord
    AmbientMatrixSource.localSnapshot
  change NativeColumnLayout.unpackPayload _ _ _ = NativeColumnLayout.unpackPayload _ _ _
  rw [payloadAgreement]
  rfl

/-- On the same retained root and prefix, matching node and leaf encodings
suffice to identify the padded owner table with the native BabyBear table. -/
theorem finalSourceReferenceTable_eq_recorded_of_encoding {Cfg : Type} (tag : Cfg)
    (enc : MerkleOracle.Encoding InputIndexedOracle.Input NativeRootMessage.Digest (List BabyBear))
    (dummy : NativeRootMessage.Digest)
    (owner : RecordedPaddedSource.Owner (Input := InputIndexedOracle.Input)
      (Digest := NativeRootMessage.Digest) (finalSourceDescriptor tag))
    (sameNode : enc.node = NativeBabyBearColumnAuthentication.encoding.node)
    (aligned : ∀ entry ∈ owner.cumulativeLog, ∀ value,
      enc.leaf () value = entry.1 ↔
        ∃ payload, NativeBabyBearColumnAuthentication.encoding.leaf () payload = entry.1 ∧
          payload.val.map babyValue = value)
    (cell : MatrixFold.Cube (left .babyBear .finalSource +
      (roleVariables .babyBear .finalSource - left .babyBear .finalSource))) (lane : Fin 8) :
    sourceReferenceTable .finalSource (Or.inr rfl) dummy owner.root owner.cumulativeLog
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    RecordedPaddedSource.logical (finalSourceDescriptor tag) enc dummy _ owner cell lane := by
  apply finalSourceReferenceTable_eq_recorded tag enc dummy owner.root owner.cumulativeLog owner _ cell lane
  intro position
  have word := MerkleAvailability.word_map_of_node NativeBabyBearColumnAuthentication.encoding enc sameNode
    (fun payload => payload.val.map babyValue) dummy owner.root (⟨[], by decide⟩ : Row)
    _ owner.cumulativeLog position (fun entry member =>
      MerklePayload.decode_map_of_leaf_iff NativeBabyBearColumnAuthentication.encoding enc
        (fun payload => payload.val.map babyValue) entry.1 (aligned entry member))
  refine word.trans ?_
  unfold MerkleAvailability.word
  cases MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy owner.cumulativeLog owner.root
    (BinaryTree.SkeletonLeafIndex.perfectEquiv _ position) <;> rfl

/-- A retained native prefix of bounded hash inputs gives the same
final-source table under the concrete field-element encoding. -/
theorem finalSourceReferenceTable_eq_fieldOwner_of_inputCap {Cfg : Type} (tag : Cfg)
    (dummy : NativeRootMessage.Digest)
    (owner : RecordedPaddedSource.Owner (Input := InputIndexedOracle.Input)
      (Digest := NativeRootMessage.Digest) (finalSourceDescriptor tag))
    (bounded : ∀ entry ∈ owner.cumulativeLog, entry.1.length ≤ 2 ^ 256)
    (cell : MatrixFold.Cube (left .babyBear .finalSource +
      (roleVariables .babyBear .finalSource - left .babyBear .finalSource))) (lane : Fin 8) :
    sourceReferenceTable .finalSource (Or.inr rfl) dummy owner.root owner.cumulativeLog
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    RecordedPaddedSource.logical (finalSourceDescriptor tag)
      NativeBabyBearColumnAuthentication.fieldEncoding dummy _ owner cell lane :=
  finalSourceReferenceTable_eq_recorded_of_encoding tag NativeBabyBearColumnAuthentication.fieldEncoding dummy owner
    rfl (fun entry member => NativeBabyBearColumnAuthentication.fieldEncoding_leaf_iff_of_inputCap entry.1 (bounded entry member))
    cell lane

/-- A retained native prefix of bounded hash inputs gives the same
final-source table under the concrete field-element encoding. -/
theorem finalSourceReferenceTable_eq_fieldOwner {Cfg : Type} (tag : Cfg)
    (dummy : NativeRootMessage.Digest)
    (owner : RecordedPaddedSource.Owner (Input := InputIndexedOracle.Input)
      (Digest := NativeRootMessage.Digest) (finalSourceDescriptor tag))
    (bounded : ∀ entry ∈ owner.cumulativeLog, entry.1.length < 2 ^ 64)
    (cell : MatrixFold.Cube (left .babyBear .finalSource +
      (roleVariables .babyBear .finalSource - left .babyBear .finalSource))) (lane : Fin 8) :
    sourceReferenceTable .finalSource (Or.inr rfl) dummy owner.root owner.cumulativeLog
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    RecordedPaddedSource.logical (finalSourceDescriptor tag)
      NativeBabyBearColumnAuthentication.fieldEncoding dummy _ owner cell lane :=
  finalSourceReferenceTable_eq_fieldOwner_of_inputCap tag dummy owner
    (fun entry member => (bounded entry member).le.trans (by decide)) cell lane

def sourceReferenceLog {A : Type} (program : Program A) (world : InputIndexedOracle.World)
    (dummy : NativeRootMessage.Digest) :=
  (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2.hash.log

/-- A registered final-source checkpoint decodes to the classifier's
ambient table outside the native history collision event. -/
theorem finalSourceReferenceTable_eq_registeredOwner_of_inputCap {A : Type} (program : Program A)
    (world : InputIndexedOracle.World) (dummy context root : NativeRootMessage.Digest)
    (frozenLog : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (bounded : ∀ entry ∈ frozenLog, entry.1.length ≤ 2 ^ 256)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (recorded : ⟨(context, ⟨(ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height, by decide +kernel⟩),
        ⟨root, frozenLog⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.checkpoints.checkpoints)
    (cell : MatrixFold.Cube (left .babyBear .finalSource +
      (roleVariables .babyBear .finalSource - left .babyBear .finalSource))) (lane : Fin 8) :
    sourceReferenceTable .finalSource (Or.inr rfl) dummy root (sourceReferenceLog program world dummy)
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    RecordedPaddedSource.logical (finalSourceDescriptor context) NativeBabyBearColumnAuthentication.fieldEncoding
      dummy _ ⟨root, frozenLog⟩ cell lane := by
  have snapshot := NativeBabyBearBatchIndexKey.snapshotWord_eq_current program world
    (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource) (by decide +kernel) dummy context root frozenLog
    safe recorded
  have tables := sourceReferenceTable_eq_of_snapshot .finalSource (Or.inr rfl) dummy root frozenLog
    (sourceReferenceLog program world dummy) snapshot
  exact (congrFun tables.symm _).trans
    (finalSourceReferenceTable_eq_fieldOwner_of_inputCap context dummy ⟨root, frozenLog⟩ bounded cell lane)

/-- A registered final-source checkpoint decodes to the classifier's
ambient table outside the native history collision event. -/
theorem finalSourceReferenceTable_eq_registeredOwner {A : Type} (program : Program A)
    (world : InputIndexedOracle.World) (dummy context root : NativeRootMessage.Digest)
    (frozenLog : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (bounded : ∀ entry ∈ frozenLog, entry.1.length < 2 ^ 64)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (recorded : ⟨(context, ⟨(ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height, by decide +kernel⟩),
        ⟨root, frozenLog⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.checkpoints.checkpoints)
    (cell : MatrixFold.Cube (left .babyBear .finalSource +
      (roleVariables .babyBear .finalSource - left .babyBear .finalSource))) (lane : Fin 8) :
    sourceReferenceTable .finalSource (Or.inr rfl) dummy root (sourceReferenceLog program world dummy)
      (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
    RecordedPaddedSource.logical (finalSourceDescriptor context) NativeBabyBearColumnAuthentication.fieldEncoding
      dummy _ ⟨root, frozenLog⟩ cell lane :=
  finalSourceReferenceTable_eq_registeredOwner_of_inputCap program world dummy context root frozenLog
    (fun entry member => (bounded entry member).le.trans (by decide)) safe recorded cell lane

/-- A positive verifier read that directly quotes a final-source key
provides a registered owner for the final ambient table. -/
theorem finalSourceReferenceTable_eq_readOwner {A : Type} (program : Program A)
    (world : InputIndexedOracle.World) (dummy : NativeRootMessage.Digest)
    (key : NativeCanonicalLookupWire.Source) (input bytes : InputIndexedOracle.Input) (offset : ℕ)
    (positive : bytes ≠ []) (observed : NativeTranscript.Observation.output input offset bytes ∈ (run program world).run.2)
    (mentioned : key ∈ NativeParentLedger.direct input)
    (bounded : ∀ entry ∈ sourceReferenceLog program world dummy, entry.1.length < 2 ^ 64)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    ∃ frozenLog : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest,
      ⟨(key.1, ⟨(ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height, by decide +kernel⟩),
        ⟨key.2, frozenLog⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program world).run.2).2.checkpoints.checkpoints ∧
      ∀ (cell : MatrixFold.Cube (left .babyBear .finalSource +
           (roleVariables .babyBear .finalSource - left .babyBear .finalSource))) (lane : Fin 8),
        sourceReferenceTable .finalSource (Or.inr rfl) dummy key.2 (sourceReferenceLog program world dummy)
          (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)) =
        RecordedPaddedSource.logical (finalSourceDescriptor key.1) NativeBabyBearColumnAuthentication.fieldEncoding
          dummy _ ⟨key.2, frozenLog⟩ cell lane := by
  obtain ⟨frozenLog, registered⟩ := NativeRootFamilyHistory.direct_snapshot
    NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2 input offset bytes positive
    observed key mentioned
  let height : NativeMerkleShapeFamily.Height :=
    ⟨(ClosedByteMachineBabyBearFieldWork.roleGeometry .finalSource).height, by decide +kernel⟩
  have member := registered height
  have included := NativeRootFamilyHistory.checkpoint_log_included NativeBabyBearColumnAuthentication.encoding dummy
    (run program world).run.2 (key.1, height) ⟨key.2, frozenLog⟩ member
  exact ⟨frozenLog, member, finalSourceReferenceTable_eq_registeredOwner program world dummy key.1 key.2 frozenLog
    (fun entry contained => bounded entry (included entry contained)) safe member⟩

def sourceWordNear (role : NativeBrakedownCalibration.Role) (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest) : Prop :=
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
  let code := BlockCode.code domain (message .babyBear role) g.blockWidth
  let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
  ∃ nearby, CommonSource.RowsIn (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) nearby ∧
    hammingDist word nearby ≤ radius .babyBear role

structure SourceBatchCalibration (role : NativeBrakedownCalibration.Role) (params : BatchParameters) : Prop where
  built : NativeBrakedownParameters.build NativeGoldBlockCode.description params =
    some (ClosedByteMachineBabyBearFieldWork.roleGeometry role)
  width : params.width.val = 8
  dimensions : params.numVariables.val = roleVariables .babyBear role
  leftVars : params.leftVariables.val = left .babyBear role
  blocks : params.code.messageBlocks.val = message .babyBear role
  domain : params.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height
  quota : 544 ≤ params.queries.val

private theorem far_lane_cap_from_reference (g : NativeBrakedownParameters.Geometry)
    (width blocks expectedBlocks radius : ℕ) [NeZero g.blockWidth]
    (blocksEq : blocks = expectedBlocks) (supported : g.height ≤ 26) (enough : blocks ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (responses : NativeBabyBearColumnChecks.Responses) (raw : List NativeFieldRepresentation.BabyWord)
    (encoded : responses.test = NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks
      g.blockWidth width raw)
    (dummy root : NativeRootMessage.Digest) (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (lane : Fin width) (word : Fin (2 ^ g.height) → Fin g.rows → Fin g.blockWidth → BabyBear)
    (same : NativeBabyBearColumnChecks.snapshotWord g dummy root log = word)
    (far : (radius : ℕ∞) < Code.distFromCode
      (StructuredOpening.combine (fun row : Fin g.rows =>
        NativeBabyBearColumnChecks.view responses.random (lane.val * g.rows + row.val)) word)
      (BlockCode.code (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
        (NativeNTTRoots.babyBearRoot_primitive g.height supported)) expectedBlocks g.blockWidth :
          Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear))) :
    (NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log).card ≤
      2 ^ g.height - (radius + 1) := by
  apply NativeBabyBearColumnChecks.matchingPositions_card_le_of_far_random_lane g width g.columns blocks radius
    supported enough stride responses raw encoded dummy root log lane
  rw [same, blocksEq]
  exact far

/-- A far random lane on the final reconstructed word supplies the
matching cap at the checkpoint selected by the actual first index read. -/
theorem selected_far_lane_cap {A : Type} (program : Program A) (world : World)
    (position : ℕ) (role : NativeBrakedownCalibration.Role)
    (quote : NativeBabyBearBatchIndexKey.Quote) (dummy : NativeRootMessage.Digest)
    (selected : NativeBabyBearBatchIndexKey.selectForRole OracleProgramMachine.step role
      (OracleProgram.runPrefix position program world).run = some quote)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (width blocks : ℕ) (blocksEq : blocks = message .babyBear role)
    (responses : NativeBabyBearColumnChecks.Responses) (lane : Fin width) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let root := quote.binding.2.1
    let boundRadius := radius .babyBear role
    let raw := quote.raw.1.val
    responses.test = NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width raw →
    (let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
        (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
     let word := NativeBabyBearColumnChecks.snapshotWord g dummy root (sourceReferenceLog program world dummy)
     (boundRadius : ℕ∞) < Code.distFromCode
       (StructuredOpening.combine (fun row : Fin g.rows =>
         NativeBabyBearColumnChecks.view responses.random (lane.val * g.rows + row.val)) word)
       (BlockCode.code domain (message .babyBear role) g.blockWidth :
         Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear))) →
    let log := quote.checkpoint dummy (OracleProgram.runPrefix position program world).run.2
    (NativeBabyBearColumnChecks.matchingPositions g width responses dummy root log).card ≤
      2 ^ g.height - (boundRadius + 1) := by
  intro g root boundRadius raw encoded far log
  obtain ⟨parsed, earlier⟩ := NativeBabyBearBatchIndexKey.selectForRole_exposure OracleProgramMachine.step role
    (OracleProgram.runPrefix position program world).run quote selected
  have supported := ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role
  have heightFits : g.height < 64 := supported.trans_lt (by decide)
  have present := NativeBabyBearBatchIndexKey.checkpoint_at_selected program world position dummy quote parsed
    earlier world rfl ⟨g.height, heightFits⟩
  have same := NativeBabyBearBatchIndexKey.snapshotWord_eq_current program world g heightFits dummy
    quote.binding.1 root log safe present
  let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role
  have stride : g.stride = 2 ^ g.height * g.blockWidth := by cases role <;> decide +kernel
  have enough : blocks ≤ 2 ^ g.height := by rw [blocksEq]; cases role <;> decide +kernel
  exact far_lane_cap_from_reference g width blocks (message .babyBear role) boundRadius blocksEq supported enough stride
    responses raw encoded dummy root log lane _ same far


open ClosedByteMachineBabyBearFieldWork (Request roleGeometry decodeOpeningFieldRequest
  verifierCandidateUsing fromRequest event)

/-- A completed batch whose final source word is far and whose sampled
lanes are all close enters the existing field-proximity lifetime event. -/
theorem batch_field_event_of_final_word {A : Type} (program : Program A) (world : InputIndexedOracle.World)
    (role : NativeBrakedownCalibration.Role) (dummy context root : NativeRootMessage.Digest)
    (queries : BatchQueries) (claims : BatchClaims) (parent : Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (valid : ∀ entry ∈ before ++ NativeBabyBearBatchRoot.frame context root queries claims ::
      NativeBabyBearBatchRoot.randomFrames (roleGeometry role), TranscriptFrame.Valid entry)
    (fuel : ℕ) (state : NativeFieldVector.State) (next : Transcript)
    (indexKey : InputIndexedOracle.Input) (index : ProgramFirstStreamRead.First program world indexKey)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    let g := roleGeometry role
    let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
    let log := sourceReferenceLog program world dummy
    let reference : ClosedByteMachineBabyBearFieldWork.View :=
      ⟨g, role, ClosedByteMachineBabyBearFieldWork.roleGeometry_height role,
        ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role,
        ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role,
        bound, root, log, NativeTranscript.utf8 "mw batch random linear test"⟩
    (run (NativeBabyBearColumnChecks.batchRandom g fuel bound) world).run.1 = .finished state next →
    CausalStreamExposure.seen (OracleProgram.runPrefix index.position program world).run.2
      reference.fieldPhase.pending.input = true →
    reference.far dummy →
    reference.matrixClose dummy (fun lane row =>
      NativeBabyBearColumnChecks.view (state.values.map fun (value : ℕ) =>
        NativeFieldRepresentation.babyOfValue (value : BabyBear)) (lane.val * g.rows + row.val)) →
    ∃ field : ProgramFirstStreamRead.First program world reference.fieldPhase.pending.input,
      field.position < index.position ∧ event dummy OracleProgramMachine.step
        (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest parent.profile)))
        (OracleProgram.runPrefix field.position program world).run world := by
  intro g bound log reference finished seen far close
  let width := NativeBrakedownCalibration.testWidth .babyBear role
  let request : Request :=
    ⟨g, role, ClosedByteMachineBabyBearFieldWork.roleGeometry_height role,
      ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role,
      ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role,
      bound, context, root, NativeTranscript.utf8 "mw batch random linear test"⟩
  have mentioned : (context, root) ∈ NativeParentLedger.direct request.key := by
    change (context, root) ∈ NativeParentLedger.direct (NativeBabyBearBatchRandomLaw.phase g bound).pending.input
    rw [NativeBabyBearBatchRoot.random_input g context root queries claims parent before encoded]
    exact NativeBabyBearBatchRoot.mentions context root queries claims before (NativeBabyBearBatchRoot.randomFrames g) valid
  obtain ⟨field, earlier, _, stable⟩ := NativeBabyBearBatchRoot.earlier_field_checkpoint_of_mentioned
    program world dummy context root request.key indexKey mentioned index seen
  let packet := (OracleProgram.runPrefix field.position program world).run
  let view := request.view dummy packet.2 mentioned
  have supported := ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role
  have heightFits : g.height < 64 := supported.trans_lt (by decide)
  have present := stable world rfl ⟨g.height, heightFits⟩
  have word := NativeBabyBearBatchIndexKey.snapshotWord_eq_current program world g heightFits dummy context root
    view.log safe present
  have decoded := ClosedByteMachineBabyBearFieldWork.decodeOpeningFieldRequest_batch role context root queries claims
    parent before encoded valid
  have candidate : verifierCandidateUsing (decodeOpeningFieldRequest parent.profile) packet = some request := by
    unfold verifierCandidateUsing
    rw [field.selected, Option.bind_some]
    exact decoded
  change NativeBabyBearColumnChecks.snapshotWord g dummy root view.log =
    NativeBabyBearColumnChecks.snapshotWord g dummy root log at word
  refine ⟨field, earlier, ?_⟩
  apply ClosedByteMachineBabyBearFieldWork.event_of_finished dummy OracleProgramMachine.step
    (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest parent.profile))) packet world view
    field.selected _ _ fuel state next rfl _ finished
  · unfold ClosedByteMachineBabyBearFieldWork.View.matrixClose
    change ∀ lane : Fin width, Code.distFromCode (StructuredOpening.combine
      (fun row : Fin g.rows => NativeBabyBearColumnChecks.view
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear))
        (lane.val * g.rows + row.val))
      (NativeBabyBearColumnChecks.snapshotWord g dummy root view.log)) _ ≤ _
    rw [word]
    exact close
  · unfold ClosedByteMachineBabyBearFieldWork.fromRequest
    simp only [candidate, Option.bind_eq_bind, Option.bind_some]
    exact dite_eq_left (show (request.context, request.root) ∈ NativeParentLedger.direct request.key from mentioned)
  · unfold ClosedByteMachineBabyBearFieldWork.View.far
    change ¬ ∃ source, CommonSource.RowsIn
      (view.code : Set (Fin (2 ^ view.geometry.height) → Fin view.geometry.blockWidth → BabyBear)) source ∧
      hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy root view.log) source ≤ view.radius
    rw [word]
    exact far
  · change g.randomCount.val = width * g.rows
    cases role <;> decide +kernel


/-- In a safe root history, the single-opening index checkpoint sees
the same commitment word as the final reconstruction. -/
theorem single_checkpoint_word_eq_final {A : Type} (program : Program A) (world : InputIndexedOracle.World)
    (position : ℕ) (profile dummy : NativeRootMessage.Digest) (quote : ColumnQuote)
    (g : NativeBrakedownParameters.Geometry) (heightFits : g.height < 64)
    (selected : NativeBabyBearSingleIndexCut.selectColumnQuote OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2
      (quote.field.phase profile).pending.input = true)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
      (columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2) =
    NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root (sourceReferenceLog program world dummy) := by
  obtain ⟨_, _, _, _, fixed⟩ := NativeBabyBearSingleIndexCut.selectedColumnQuote_checkpoint
    program world position profile dummy quote selected seen
  exact NativeBabyBearBatchIndexKey.snapshotWord_eq_current program world g heightFits dummy
    quote.field.data.context quote.field.data.root _ safe (fixed world rfl ⟨g.height, heightFits⟩)

/-- Columns with an authenticated payload in the final-helper quote's
retained checkpoint, independent of the opening's response values. -/
def finalHelperAvailable (profile dummy : NativeRootMessage.Digest) (quote : ColumnQuote)
    (history : List NativeTranscript.Observation) : Finset (Fin 32) :=
  Finset.univ.filter fun p => (MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding
    dummy (columnCheckpoint profile dummy quote history) quote.field.data.root
    (BinaryTree.SkeletonLeafIndex.perfectEquiv 5 p)).isSome

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- If the retained checkpoint supplies at most seventeen payloads, an
accepted native column check confines every actual index to that prefix-fixed set. -/
theorem final_helper_available_seventeen_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    let g := roleGeometry .finalHelper
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        2345 ≤ key.length ∧ (finalHelperAvailable profile dummy quote packet.2).card ≤ 17 ∧
        ∃ width responses columns,
          let checked := run (verifyDraws g width responses quote.field.data.root (nativeDraw key world) columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g
  let matching := fun (packet : (Program A ⊕ A) × List NativeTranscript.Observation) (_ : Input) =>
    (selectColumnQuote OracleProgramMachine.step packet).elim ∅ (fun quote => finalHelperAvailable profile dummy quote packet.2)
  apply (measure_mono ?_).trans (NativeBabyBearBatchRandomLaw.final_helper_fixed_seventeen_le_logged_bytes program matching)
  rintro world ⟨safe, pos, key, quote, read, selected, seen, long, cap, width, responses, columns, accepted, visible⟩
  obtain ⟨_, _, _, _, fixed⟩ := NativeBabyBearSingleIndexCut.selectedColumnQuote_checkpoint program world pos profile dummy quote selected seen
  have height : g.height < 64 := (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)
  have hits := NativeBabyBearColumnChecks.accepted_draws_mem_recorded_matchingPositions g width responses dummy
    quote.field.data.context quote.field.data.root height _ (nativeDraw key world) columns world _
    ((OracleProgram.run_replay program).truthful world) visible accepted (fixed world rfl _) safe
  refine ⟨pos, key, read, long, ?_, ?_⟩
  · simpa only [matching, selected, Option.elim_some] using cap
  · intro j
    simp only [matching, selected, Option.elim_some, finalHelperAvailable, Finset.mem_filter, Finset.mem_univ, true_and]
    have hit := (Finset.mem_filter.mp (hits j)).2
    change (MerkleAvailability.payloadAt _ _ _ _ _).elim false _ = true at hit
    have present {T : Type} (row : Option T) (check : T → Bool) (ok : row.elim false check = true) :
        row.isSome = true := by
      cases row with
      | none => contradiction
      | some _ => rfl
    exact present _ _ hit

/-- The single-opening transcript fixes the structured group before the index read. -/
def finalHelperQuotedGroup (quote : ColumnQuote) :
    Option (List NativeFieldRepresentation.BabyWord × List NativeFieldRepresentation.BabyWord) :=
  let g := roleGeometry .finalHelper
  (quote.checkedOpening 6).map fun (query, _) =>
    (structuredWeights (query.take (left .babyBear .finalHelper)),
      NativeBabyBearColumnChecks.encodeResponses g.height g.columns 8 g.blockWidth 6 quote.raw.2.val)

open NativeBabyBearColumnChecks (dot view) in
def finalHelperGroupMatches (group : List NativeFieldRepresentation.BabyWord × List NativeFieldRepresentation.BabyWord)
    (p : Fin 32) (row : Row) : Bool :=
  let g := roleGeometry .finalHelper
  decide (∀ lane : Fin 6, ∀ coord : Fin g.blockWidth,
    dot g.rows g.blockWidth group.1 row.val lane.val coord.val =
      view group.2 (lane.val * g.stride + p.val * g.blockWidth + coord.val))

open NativeBabyBearColumnChecks (dot view) in
private theorem finalHelperGroupMatches_eq (group) (p : Fin 32) (row : Row)
    (matchEq : finalHelperGroupMatches group p row = true) :
    let g := roleGeometry .finalHelper
    ∀ lane : Fin 6, ∀ coord : Fin g.blockWidth,
      dot g.rows g.blockWidth group.1 row.val lane.val coord.val =
        view group.2 (lane.val * g.stride + p.val * g.blockWidth + coord.val) := by
  unfold finalHelperGroupMatches at matchEq
  exact of_decide_eq_true matchEq

def finalHelperStructuredPositions (profile dummy : NativeRootMessage.Digest) (quote : ColumnQuote)
    (history : List NativeTranscript.Observation) : Finset (Fin 32) :=
  (finalHelperQuotedGroup quote).elim ∅ fun group => Finset.univ.filter fun p =>
    (MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy
      (columnCheckpoint profile dummy quote history) quote.field.data.root
      (BinaryTree.SkeletonLeafIndex.perfectEquiv 5 p)).elim false (finalHelperGroupMatches group p)

private theorem structured_match_count {T : Type} [DecidableEq T] (x y : Fin 32 → T)
    (test exceptions : Finset (Fin 32)) (distance : 25 ≤ hammingDist x y)
    (clean : ∀ p ∈ test, p ∉ exceptions → x p = y p) :
    test.card ≤ (exceptions ∩ test).card + 7 := by
  let agrees := Finset.univ.filter fun p => x p = y p
  have covered : test ⊆ (exceptions ∩ test) ∪ agrees := by
    intro p hp
    by_cases bad : p ∈ exceptions
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨bad, hp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, clean p hp bad⟩)
  have partition := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
    (p := fun p => x p = y p)
  change agrees.card + hammingDist x y = _ at partition
  simp only [Finset.card_univ, Fintype.card_fin] at partition
  exact (Finset.card_le_card covered).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (by omega : agrees.card ≤ 7) _))

private theorem payload_of_group_match {T : Type} (row : Option T) (check : T → Bool)
    (ok : row.elim false check = true) : ∃ r, row = some r ∧ check r = true := by
  cases row with
  | none => contradiction
  | some r => exact ⟨r, rfl, ok⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 900000 in
open NativeBabyBearColumnChecks (dot view encodeResponses) in
/-- A disagreeing coded lane allows at most seven clean matches. Only
exceptional columns that also pass the structured response consume slack. -/
theorem final_helper_structured_card_of_different_lane (profile dummy : NativeRootMessage.Digest)
    (quote : ColumnQuote) (history : List NativeTranscript.Observation) (query : List (QueryPair 6)) (claim : Row)
    (opening : quote.checkedOpening 6 = some (query, claim)) (lane : Fin 6) (exceptions : Finset (Fin 32)) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let weights := structuredWeights (query.take (left .babyBear .finalHelper))
    let encoded := encodeResponses g.height g.columns 8 g.blockWidth 6 quote.raw.2.val
    let expected := fun (p : Fin 32) (c : Fin g.blockWidth) =>
      view encoded (lane.val * (2 ^ g.height * g.blockWidth) + p.val * g.blockWidth + c.val)
    ∀ candidate ∈ BlockCode.code nodes 8 g.blockWidth, candidate ≠ expected →
      (∀ p ∉ exceptions, ∀ row : Row, MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding
        dummy (columnCheckpoint profile dummy quote history) quote.field.data.root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv 5 p) = some row →
        ∀ c : Fin g.blockWidth, dot g.rows g.blockWidth weights row.val lane.val c.val = candidate p c) →
      (finalHelperStructuredPositions profile dummy quote history).card ≤
        (exceptions ∩ finalHelperStructuredPositions profile dummy quote history).card + 7 := by
  intro g nodes weights encoded expected candidate coded different fits
  have _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock .finalHelper
  have codeExpected := NativeBabyBearColumnChecks.encodeResponses_lane_mem_code g.height g.columns 8 g.blockWidth 6
    (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _) (by decide +kernel) quote.raw.2.val lane
  have distance := Code.minDist_le_dist coded codeExpected different
  rw [BlockCode.minDist _ _ _ (by decide : 0 < 8), Fintype.card_fin] at distance
  apply structured_match_count candidate expected _ _ distance
  intro p hp good
  have decoded : finalHelperQuotedGroup quote = some (weights, encoded) := by
    simp only [finalHelperQuotedGroup, opening, Option.map_some, weights, encoded, g]
  simp only [finalHelperStructuredPositions, decoded, Option.elim_some, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨row, found, ok⟩ := payload_of_group_match _ (finalHelperGroupMatches (weights, encoded) p) hp
  funext c
  have comparison := finalHelperGroupMatches_eq (weights, encoded) p row ok lane c
  rw [show g.stride = 2 ^ g.height * g.blockWidth by decide +kernel] at comparison
  exact (fits p good row found c).symm.trans comparison

open NativeBabyBearColumnChecks (snapshotWord dot view) in
private theorem dot_snapshot_lane (g : NativeBrakedownParameters.Geometry)
    (dummy root : NativeRootMessage.Digest) (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (weights : List NativeFieldRepresentation.BabyWord) (lane : ℕ) (p : Fin (2^g.height)) (payload : Row)
    (found : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
      (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height p) = some payload) (c : Fin g.blockWidth) :
    dot g.rows g.blockWidth weights payload.val lane c.val =
      StructuredOpening.combine (fun row : Fin g.rows => view weights (lane * g.rows + row.val))
        (snapshotWord g dummy root log) p c := by
  change _ = (∑ row : Fin g.rows, view weights (lane * g.rows + row.val) • snapshotWord g dummy root log p row) c
  simp only [dot, ← List.sum_eq_foldl, List.sum_ofFn, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    snapshotWord, found, Option.elim_some]

private theorem eq_outside_disagreements {I T : Type} [Fintype I] [DecidableEq T]
    (x y : I → T) (p : I) (clean : p ∉ Finset.univ.filter (fun i => x i ≠ y i)) : x p = y p := by
  by_contra ne
  exact clean (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)

open NativeBabyBearColumnChecks (snapshotWord view finishResponse) in
/-- A checked claim differing from a coded source forces at most its
checkpoint distance plus seven structured matches. -/
theorem final_helper_structured_card_of_wrong_claim (profile dummy : NativeRootMessage.Digest)
    (quote : ColumnQuote) (history : List NativeTranscript.Observation) (query : List (QueryPair 6)) (claim : Row)
    (opening : quote.checkedOpening 6 = some (query, claim)) (finished : Fin 6 → NativeFields.BabyBear)
    (computed : finishResponse (left .babyBear .finalHelper) query quote.raw.2.val = some finished)
    (checked : List.ofFn finished = claim.val.map babyValue) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let front := left .babyBear .finalHelper
    let weights := structuredWeights (query.take front)
    let suffix := (query.drop front).map queryPairValue
    let word := snapshotWord g dummy quote.field.data.root (columnCheckpoint profile dummy quote history)
    g.columns = 2 ^ suffix.length →
    ∀ capacity : 2 ^ suffix.length ≤ 8 * g.blockWidth, ∀ source,
      CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth : Set _) source →
      let lanes := fun (lane : Fin 6) => StructuredOpening.combine
        (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
      List.ofFn (finishEncodedResponse nodes capacity (FlatMatrixFold.weights suffix) lanes) ≠ claim.val.map babyValue →
      (finalHelperStructuredPositions profile dummy quote history).card ≤ hammingDist word source + 7 := by
  classical
  intro g nodes front weights suffix word columns capacity source coded lanes wrong
  obtain ⟨lane, different⟩ := NativeBabyBearColumnChecks.false_claim_differing_lane front g.height 8 g.blockWidth
    (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _) (by decide +kernel) query quote.raw.2.val claim.val
    finished computed checked capacity lanes wrong
  let bad := Finset.univ.filter (fun p => word p ≠ source p)
  apply LE.le.trans _ (Nat.add_le_add_right (Finset.card_le_card (Finset.inter_subset_left :
    bad ∩ finalHelperStructuredPositions profile dummy quote history ⊆ bad)) 7)
  apply final_helper_structured_card_of_different_lane profile dummy quote history query claim opening lane bad
    (lanes lane) (StructuredOpening.combine_mem _ _ _ coded)
  · change lanes lane ≠ fun p c => view
        (NativeBabyBearColumnChecks.encodeResponses g.height g.columns 8 g.blockWidth 6 quote.raw.2.val)
        (lane.val * (2 ^ g.height * g.blockWidth) + p.val * g.blockWidth + c.val)
    rw [columns]
    exact different
  · intro p clean payload found c
    have equal := eq_outside_disagreements word source p clean
    have atWord := dot_snapshot_lane g dummy quote.field.data.root (columnCheckpoint profile dummy quote history)
      weights lane.val p payload found c
    change _ = (∑ row : Fin g.rows, view weights (lane.val*g.rows+row.val) • word p row) c at atWord
    rw [equal] at atWord
    exact atWord

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
private theorem structured_hits_of_checked {A : Type} (program : Program A) (world : World)
    (profile dummy : NativeRootMessage.Digest) (pos : ℕ) (key : Input) (quote : ColumnQuote)
    (group) (responses : NativeBabyBearColumnChecks.Responses) (columns)
    (safe : ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (selected : selectColumnQuote OracleProgramMachine.step (OracleProgram.runPrefix pos program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix pos program world).run.2 (quote.field.phase profile).pending.input = true)
    (decoded : finalHelperQuotedGroup quote = some group) (member : group ∈ responses.groups)
    (accepted : (run (verifyDraws (roleGeometry .finalHelper) 6 responses quote.field.data.root (nativeDraw key world) columns) world).run.1 = true)
    (visible : (run (verifyDraws (roleGeometry .finalHelper) 6 responses quote.field.data.root (nativeDraw key world) columns) world).run.2.Sublist (run program world).run.2) :
    ∀ j, nativeDraw key world j ∈ finalHelperStructuredPositions profile dummy quote (OracleProgram.runPrefix pos program world).run.2 := by
  let g := roleGeometry .finalHelper
  obtain ⟨_, _, _, _, fixed⟩ := NativeBabyBearSingleIndexCut.selectedColumnQuote_checkpoint program world pos profile dummy quote selected seen
  have height : g.height < 64 := (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)
  have hits := NativeBabyBearColumnChecks.accepted_draws_mem_recorded_matchingPositions g 6 responses dummy
    quote.field.data.context quote.field.data.root height _ (nativeDraw key world) columns world _
    ((OracleProgram.run_replay program).truthful world) visible accepted (fixed world rfl _) safe
  intro j
  simp only [finalHelperStructuredPositions, decoded, Option.elim_some,
    Finset.mem_filter, Finset.mem_univ, true_and]
  have hit := (Finset.mem_filter.mp (hits j)).2
  change (MerkleAvailability.payloadAt _ _ _ _ _).elim false _ = true at hit
  have transfer (row : Option Row) (p : Fin 32)
      (ok : row.elim false (fun r => NativeBabyBearColumnChecks.check g 6 p.val responses r.val) = true) :
      row.elim false (fun r => finalHelperGroupMatches group p r) = true := by
    cases row with
    | none => exact Bool.noConfusion ok
    | some r =>
      apply decide_eq_true
      intro lane coordinate
      exact ((NativeBabyBearColumnChecks.check_iff _ _ _ _ _).mp ok).2 lane.val lane.isLt
        coordinate.val coordinate.isLt |>.2 group member
  exact transfer _ _ hit

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- Only authenticated positions satisfying the quoted structured response
are counted, even if the checkpoint contains many other payloads. -/
theorem final_helper_structured_seventeen_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) (distance : ℕ := 10) (minimum : ℕ := 2345)
    (price : (distance + 7)^128 ≤ minimum * 16^128 := by decide) :
    let g := roleGeometry .finalHelper
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        minimum ≤ key.length ∧ (finalHelperStructuredPositions profile dummy quote packet.2).card ≤ distance + 7 ∧
        ∃ group responses columns,
          finalHelperQuotedGroup quote = some group ∧ group ∈ responses.groups ∧
          let checked := run (verifyDraws g 6 responses quote.field.data.root (nativeDraw key world) columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g
  let matching := fun (packet : (Program A ⊕ A) × List NativeTranscript.Observation) (_ : Input) =>
    (selectColumnQuote OracleProgramMachine.step packet).elim ∅ (fun quote => finalHelperStructuredPositions profile dummy quote packet.2)
  apply (measure_mono ?_).trans (NativeBabyBearBatchRandomLaw.final_helper_candidate_sets_le_logged_bytes program (fun packet key => {matching packet key}))
  rintro world ⟨safe, pos, key, quote, read, selected, seen, long, cap, group, responses, columns, decoded, member, accepted, visible⟩
  refine ⟨pos, key, read, ?_, _, Finset.mem_singleton_self _, ?_⟩
  · rw [Finset.sum_singleton]
    simp only [matching, selected, Option.elim_some]
    exact (Nat.pow_le_pow_left cap 128).trans (price.trans (Nat.mul_le_mul_right _ long))
  · simpa only [matching, selected, Option.elim_some] using structured_hits_of_checked program world
      profile dummy pos key quote group responses columns safe selected seen decoded member accepted visible

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- Exact confinement rate per logged observation for accepted structured checks. -/
theorem final_helper_structured_le_observations {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) (maximum : ℕ) :
    let g := roleGeometry .finalHelper
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        (finalHelperStructuredPositions profile dummy quote packet.2).card ≤ maximum ∧
        ∃ group responses columns,
          finalHelperQuotedGroup quote = some group ∧ group ∈ responses.groups ∧
          let checked := run (verifyDraws g 6 responses quote.field.data.root (nativeDraw key world) columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((maximum : ENNReal)/32)^128 ∂law := by
  intro g
  let matching := fun (packet : (Program A ⊕ A) × List NativeTranscript.Observation) =>
    (selectColumnQuote OracleProgramMachine.step packet).elim ∅ (fun quote => finalHelperStructuredPositions profile dummy quote packet.2)
  let test := fun packet (_ : Input) (draw : NativeFinalColumnOverlap.Draw) =>
    (matching packet).card ≤ maximum ∧ ∀ j, draw j ∈ matching packet
  apply (measure_mono ?_).trans (NativeFinalColumnOverlapLifetime.first_read_packet_test_lifetime program test _ ?_)
  · rintro world ⟨safe, pos, key, quote, read, selected, seen, cap, group, responses, columns, decoded, member, accepted, visible⟩
    refine ⟨pos, ?_⟩
    simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, read, Option.elim_some, test, matching, selected]
    exact ⟨cap, structured_hits_of_checked program world profile dummy pos key quote group responses columns
      safe selected seen decoded member accepted visible⟩
  · intro packet key
    by_cases cap : (matching packet).card ≤ maximum
    · simp only [test, cap, true_and, ColumnOpening.probability_all_draws_in, Fintype.card_fin]
      exact pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr cap) _) _
    · simp [test, cap]

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open MeasureTheory in
/-- For a machine handoff, attacker observations are paid by instruction
work. Only the subsequent verifier's own observation budget is added. -/
theorem final_helper_structured_le_machine_work {A : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (profile dummy : NativeRootMessage.Digest) (maximum budget : ℕ) :
    let attacker := take code publicData fuel (initialise code privateData)
    let program := OracleProgram.bind attacker verify
    (∀ world, (run (verify (run attacker world).run.1) world).run.2.length ≤ budget) →
    let g := roleGeometry .finalHelper
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        (finalHelperStructuredPositions profile dummy quote packet.2).card ≤ maximum ∧
        ∃ group responses columns,
          finalHelperQuotedGroup quote = some group ∧ group ∈ responses.groups ∧
          let checked := run (verifyDraws g 6 responses quote.field.data.root (nativeDraw key world) columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2} ≤
      ((maximum : ENNReal)/32)^128 * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  intro attacker program bounded g
  apply (final_helper_structured_le_observations program profile dummy maximum).trans
  let rate := ((maximum : ENNReal)/32)^128
  let work := ClosedByteMachineWork.lifetimeWork code publicData privateData
  have measurable : Measurable work := ClosedByteMachineWork.lifetimeWork_measurable _ _ _
  have pointwise (world : World) : ((run program world).run.2.length : ENNReal) * rate ≤
      rate * (work world + budget) := by
    rw [mul_comm]
    apply mul_le_mul' le_rfl
    simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, List.length_append, Nat.cast_add]
    apply add_le_add _ (Nat.cast_le.mpr (bounded world))
    exact (Nat.cast_le.mpr (ClosedByteMachineLogWork.log_le_work code publicData fuel (initialise code privateData) world)).trans
      (le_iSup (fun n => ClosedByteMachineWork.prefixWork code publicData privateData n world) fuel)
  apply (lintegral_mono pointwise).trans
  have measurableSum : Measurable (fun w => work w + (budget : ENNReal)) := measurable.add measurable_const
  rw [lintegral_const_mul rate measurableSum, lintegral_add_left measurable (fun _ => (budget : ENNReal)),
    lintegral_const]
  simp [rate, work, ClosedByteMachineWork.expectedWork]

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open MeasureTheory in
/-- Only distinct parseable verifier keys contribute to the added index budget. -/
theorem final_helper_structured_le_work_and_expected_keys {A : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (profile dummy : NativeRootMessage.Digest) (maximum : ℕ) (budget : State → ℕ) (bits : ℕ) (keys : World → Finset Input)
    (price : ((maximum : ENNReal)/32)^128 ≤ 1/(2 : ENNReal)^bits)
    :
    let attacker := take code publicData fuel (initialise code privateData)
    let program := OracleProgram.bind attacker verify
    (∀ world, (keys world).card ≤ budget (run attacker world).run.1) →
    (∀ world input quote offset bytes, NativeBabyBearSingleIndexCut.parseColumnQuote input = some quote →
      bytes ≠ [] → NativeTranscript.Observation.output input offset bytes ∈
        (run (verify (run attacker world).run.1) world).run.2 → input ∈ keys world) →
    let g := roleGeometry .finalHelper
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        (finalHelperStructuredPositions profile dummy quote packet.2).card ≤ maximum ∧
        ∃ group responses columns,
          finalHelperQuotedGroup quote = some group ∧ group ∈ responses.groups ∧
          let checked := run (verifyDraws g 6 responses quote.field.data.root (nativeDraw key world) columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2} ≤
      (1/(2 : ENNReal)^bits) * (ClosedByteMachineWork.expectedWork code publicData privateData +
        ∫⁻ world, (budget (run attacker world).run.1 : ENNReal) ∂law) := by
  intro attacker program card covered g
  let choose := selectColumnQuote (A := A) OracleProgramMachine.step
  let score := fun packet => (choose packet).elim 0 (fun _ => 1/(2 : ENNReal)^bits)
  let test := fun (packet : (Program A ⊕ A) × List NativeTranscript.Observation) (_ : Input) (draw : NativeFinalColumnOverlap.Draw) =>
    (choose packet).elim False fun quote =>
      let positions := finalHelperStructuredPositions profile dummy quote packet.2
      positions.card ≤ maximum ∧ ∀ j, draw j ∈ positions
  let event := fun pos => {world | NativeFinalColumnOverlapLifetime.firstReadPacketTest test
    (OracleProgram.runPrefix pos program world).run world}
  apply (measure_mono (t := ⋃ pos, event pos) ?_).trans ((measure_iUnion_le _).trans ?_)
  · rintro world ⟨safe, pos, key, quote, read, selected, seen, cap, group, responses, columns, decoded, member, accepted, visible⟩
    apply Set.mem_iUnion.mpr
    refine ⟨pos, ?_⟩
    simp only [event, Set.mem_ofPred_eq, NativeFinalColumnOverlapLifetime.firstReadPacketTest, read,
      Option.elim_some, test, choose, selected]
    exact ⟨cap, structured_hits_of_checked program world profile dummy pos key quote group responses columns
      safe selected seen decoded member accepted visible⟩
  have each (pos : ℕ) : law (event pos) ≤ ∫⁻ w, score (OracleProgram.runPrefix pos program w).run ∂law := by
    apply OracleHistoryComposition.event_le_packetCharge (OracleProgram.prefix_replay pos program) law
    intro world
    let packet := (OracleProgram.runPrefix pos program world).run
    rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay pos program) world
      (fun other => NativeFinalColumnOverlapLifetime.firstReadPacketTest test (OracleProgram.runPrefix pos program other).run other)
      (fun other => NativeFinalColumnOverlapLifetime.firstReadPacketTest test packet other)
      (by intro other same; rw [same])]
    cases read : CausalStreamExposure.firstRead OracleProgramMachine.step packet with
    | none =>
      simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, read, Option.elim_none, Set.ofPred_false, measure_empty, zero_le]
    | some key =>
      simp only [NativeFinalColumnOverlapLifetime.firstReadPacketTest, read, Option.elim_some]
      rw [NativeFinalColumnOverlapLifetime.raw_conditional program pos world key read (test packet key)]
      change _ ≤ score packet
      cases picked : choose packet with
      | none => simp [test, score, picked]
      | some quote =>
        simp only [test, score, picked, Option.elim_some]
        by_cases cap : (finalHelperStructuredPositions profile dummy quote packet.2).card ≤ maximum
        · simp only [cap, true_and, ColumnOpening.probability_all_draws_in, Fintype.card_fin]
          exact (pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr cap) _) 128).trans price
        · simp [cap]
  apply (tsum_le_tsum each).trans
  rw [← lintegral_tsum (fun pos =>
    (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay pos program) score).aemeasurable)]
  let cost := ClosedByteMachineWork.lifetimeWork code publicData privateData
  let count := fun world => (budget (run attacker world).run.1 : ENNReal)
  have cm : Measurable cost := ClosedByteMachineWork.lifetimeWork_measurable _ _ _
  have bm : Measurable count := OracleExecutionLaw.score_measurable (OracleProgram.run_replay attacker)
    (fun result => (budget result.1 : ENNReal))
  apply LE.le.trans (b := ∫⁻ world, (1/(2 : ENNReal)^bits) * (cost world + count world) ∂law) (lintegral_mono ?_)
  · have total : Measurable (fun world => cost world + count world) := cm.add bm
    rw [lintegral_const_mul _ total, lintegral_add_left cm count]
    exact le_rfl
  intro world
  apply (NativeBabyBearSingleIndexCut.selected_index_charge_le_attacker_log_and_keys attacker verify
    NativeBabyBearSingleIndexCut.parseColumnQuote choose (fun _ _ h => Option.bind_eq_some_iff.mp h)
    world (keys world) (covered world) bits).trans
  apply mul_le_mul' le_rfl (add_le_add _ (Nat.cast_le.mpr (card world)))
  exact (Nat.cast_le.mpr (ClosedByteMachineLogWork.log_le_work code publicData fuel (initialise code privateData) world)).trans
    (le_iSup (fun n => ClosedByteMachineWork.prefixWork code publicData privateData n world) fuel)

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open MeasureTheory in
/-- Only distinct parseable verifier keys contribute to the added index budget. -/
theorem final_helper_structured_le_work_and_index_keys {A : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (profile dummy : NativeRootMessage.Digest) (maximum budget bits : ℕ) (keys : World → Finset Input)
    (price : ((maximum : ENNReal)/32)^128 ≤ 1/(2 : ENNReal)^bits)
    (card : ∀ world, (keys world).card ≤ budget) :
    let attacker := take code publicData fuel (initialise code privateData)
    let program := OracleProgram.bind attacker verify
    (∀ world input quote offset bytes, NativeBabyBearSingleIndexCut.parseColumnQuote input = some quote →
      bytes ≠ [] → NativeTranscript.Observation.output input offset bytes ∈
        (run (verify (run attacker world).run.1) world).run.2 → input ∈ keys world) →
    let g := roleGeometry .finalHelper
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        (finalHelperStructuredPositions profile dummy quote packet.2).card ≤ maximum ∧
        ∃ group responses columns,
          finalHelperQuotedGroup quote = some group ∧ group ∈ responses.groups ∧
          let checked := run (verifyDraws g 6 responses quote.field.data.root (nativeDraw key world) columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2} ≤
      (1/(2 : ENNReal)^bits) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  intro attacker program covered
  have bound := final_helper_structured_le_work_and_expected_keys code publicData privateData fuel verify
    profile dummy maximum (fun _ => budget) bits keys price card covered
  simpa only [MeasureTheory.lintegral_const, measure_univ, mul_one] using bound

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open MeasureTheory in
/-- A logged accepted structured opening with at most fifteen possible columns. -/
def FinalHelperStructuredFifteen {A : Type} (program : Program A) (profile dummy : NativeRootMessage.Digest)
    (world : World) : Prop :=
    let g := roleGeometry .finalHelper
    ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        (finalHelperStructuredPositions profile dummy quote packet.2).card ≤ 15 ∧
        ∃ group responses columns,
          finalHelperQuotedGroup quote = some group ∧ group ∈ responses.groups ∧
          let checked := run (verifyDraws g 6 responses quote.field.data.root (nativeDraw key world) columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2

private theorem finalHelperFifteenPrice : ((15 : ENNReal)/32)^128 ≤ 1/2^139 := by
  have num : ((15 : NNReal)/32)^128 ≤ 1/2^139 := by rw [← NNReal.coe_le_coe]; norm_num
  simpa only [ENNReal.coe_pow, ENNReal.coe_div (by norm_num : (32 : NNReal) ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^139 ≠ 0), ENNReal.coe_one, ENNReal.coe_ofNat]
    using ENNReal.coe_le_coe.mpr num

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open ClosedByteMachine (Instruction State Tape take initialise) in
open MeasureTheory in
/-- A parameterized native single opening adds at most one index key,
including when its arguments are chosen by the attacker's final state. -/
theorem final_helper_structured_single_le_work (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (verifyFuel : ℕ)
    (query : State → RawQuery) (claim : State → Row) (raw : State → NativeBabyBearSingleOpening.Responses)
    (parent : State → Transcript) (root : State → NativeRootMessage.Digest)
    (openings : State → List NativeBabyBearColumnAuthentication.Column)
    (framed : ∀ s, NativeTranscriptFraming.Framed (parent s))
    (fits : ∀ s, (NativeBabyBearSingleOpening.queryBytes (root s) (query s) (claim s)).length < TranscriptFrame.lengthLimit)
    (profile dummy : NativeRootMessage.Digest) :
    let attacker := take code publicData fuel (initialise code privateData)
    let verify := fun s => verifyFromParameters parameters verifyFuel (query s) (claim s) (raw s) (parent s) (root s) (openings s)
    let program := OracleProgram.bind attacker verify
    law {world | FinalHelperStructuredFifteen program profile dummy world} ≤
      (1/(2 : ENNReal)^139) * (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  intro attacker verify program
  have cover (world : World) := NativeBabyBearSingleIndexCut.ColumnKeyBudget.single parameters verifyFuel
    (query (run attacker world).run.1) (claim (run attacker world).run.1) (raw (run attacker world).run.1)
    (parent (run attacker world).run.1) (root (run attacker world).run.1) (openings (run attacker world).run.1)
    (framed _) (fits _) world
  have bound := final_helper_structured_le_work_and_index_keys code publicData privateData fuel verify profile dummy
    15 1 139 (fun world => Classical.choose (cover world)) finalHelperFifteenPrice
    (fun world => (Classical.choose_spec (cover world)).1) (fun world => (Classical.choose_spec (cover world)).2)

  rw [Nat.cast_one] at bound
  exact bound

open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (law Input) in
/-- The source batch contributes no additional parseable helper keys after
the shared helper loop, even when the attacker supplies all opening data. -/
theorem final_helper_structured_shared_then_batch_le_work (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (helper source : BatchParameters) (helperFuel sourceFuel : ℕ) (repetitions : List ℕ)
    (query : State → RawQuery) (roots : State → List NativeRootMessage.Digest) (claims : State → List Row)
    (openings : State → List (NativeBabyBearSingleOpening.Responses × List NativeBabyBearColumnAuthentication.Column))
    (parent : State → Transcript) (framed : ∀ s, NativeTranscriptFraming.Framed (parent s))
    (fits : ∀ s items, NativeBabyBearSingleOpening.checkedHelperItems repetitions (roots s) (claims s) (openings s) = some items →
      ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root (query s) item.claim).length < TranscriptFrame.lengthLimit ∧
        (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (queries : State → BatchQueries) (values : State → BatchClaims) (raw : State → NativeBabyBearColumnChecks.RawBatchResponses)
    (root : State → NativeRootMessage.Digest) (columns : State → List NativeBabyBearColumnAuthentication.Column)
    (batchFits : ∀ s context, (NativeBabyBearBatchRoot.frame context (root s) (queries s) (values s)).message.length < TranscriptFrame.lengthLimit)
    (responseFits : ∀ s, (NativeBabyBearColumnChecks.batchResponsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit)
    (profile dummy : NativeRootMessage.Digest) :
    let attacker := take code publicData fuel (initialise code privateData)
    let verify := fun s => OracleProgram.bind
      (NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel (query s) repetitions (roots s) (claims s) (openings s) (parent s))
      (fun result => result.elim (.pure none) fun next => OracleProgram.bind
        (NativeBabyBearColumnChecks.verifyFromParameters source sourceFuel (queries s) (values s) (raw s) next (root s) (columns s))
        (fun accepted => .pure (if accepted then some () else none)))
    law {world | FinalHelperStructuredFifteen (OracleProgram.bind attacker verify) profile dummy world} ≤
      (1/(2 : ENNReal)^139) * (ClosedByteMachineWork.expectedWork code publicData privateData + repetitions.sum) := by
  intro attacker verify
  have cover (world : World) : NativeBabyBearSingleIndexCut.ColumnKeyBudget
      (verify (run attacker world).run.1) world repetitions.sum := by
    let s := (run attacker world).run.1
    exact NativeBabyBearSingleIndexCut.ColumnKeyBudget.sharedHelpersThenBatch helper source helperFuel sourceFuel
      (query s) repetitions (roots s) (claims s) (openings s) (fits s) (queries s) (values s) (raw s)
      (root s) (columns s) (batchFits s) (responseFits s) (parent s) (framed s) world
  exact final_helper_structured_le_work_and_index_keys code publicData privateData fuel verify profile dummy
    15 repetitions.sum 139 (fun world => Classical.choose (cover world)) finalHelperFifteenPrice
    (fun world => (Classical.choose_spec (cover world)).1) (fun world => (Classical.choose_spec (cover world)).2)

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- The native response verifier supplies the structured group and the
exact ordered draw for the 17-column checkpoint bound. -/
theorem final_helper_accepted_responses_seventeen_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) (distance : ℕ := 10) (minimum : ℕ := 2345)
    (price : (distance + 7)^128 ≤ minimum * 16^128 := by decide) :
    let g := roleGeometry .finalHelper
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        minimum ≤ key.length ∧ (finalHelperStructuredPositions profile dummy quote packet.2).card ≤ distance + 7 ∧
        ∃ query claim parent random columns,
          quote.checkedOpening 6 = some (query, claim) ∧
          key = NativePrequeryIndexLaw.requestInput (bindResponses parent quote.raw) NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count ∧
          let checked := run (NativeBabyBearSingleOpening.verifyResponses g 6 8 (left .babyBear .finalHelper)
            query claim quote.raw random parent NativeFinalColumnOverlap.count NativeFinalColumnOverlap.domain
            quote.field.data.root columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g
  apply (measure_mono ?_).trans (final_helper_structured_seventeen_le_logged_bytes program profile dummy distance minimum price)
  rintro world ⟨safe, pos, key, quote, read, selected, seen, long, cap, query, claim, parent, random,
    columns, opening, keyEq, accepted, visible⟩
  obtain ⟨responses, draw, prepared, drawn, checked, logged, _⟩ :=
    NativeBabyBearSingleOpening.verifyResponses_accepted g 6 8 (left .babyBear .finalHelper)
      query claim quote.raw random parent _ _ _ columns world accepted
  have value := NativeFinalColumnOverlapLifetime.nativeDraw_value (bindResponses parent quote.raw)
    NativeGoldPcsColumns.label world
  rw [← keyEq] at value
  have ordered : draw = nativeDraw key world := Option.some.inj (drawn.symm.trans value)
  subst draw
  obtain ⟨_, _, _, _, _, groups⟩ := NativeBabyBearColumnChecks.prepareResponses_spec
    g.height g.columns 8 g.blockWidth 6 _ _ _ responses prepared
  refine ⟨safe, pos, key, quote, read, selected, seen, long, cap,
    (structuredWeights (query.take (left .babyBear .finalHelper)),
      NativeBabyBearColumnChecks.encodeResponses g.height g.columns 8 g.blockWidth 6 quote.raw.2.val),
    responses, columns, ?_, ?_, checked, logged.trans visible⟩
  · simp only [finalHelperQuotedGroup, opening, Option.map_some, g]
  · rw [groups]
    exact List.mem_cons_self

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- Probability of a logged native final-helper acceptance contradicting
a coded reference source within ten columns of this opening's checkpoint. -/
theorem final_helper_accepted_nearby_wrong_claim_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) (distance : ℕ := 10) (minimum : ℕ := 2345)
    (price : (distance + 7)^128 ≤ minimum * 16^128 := by decide) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        minimum ≤ key.length ∧
        ∃ query claim parent random columns,
          quote.checkedOpening 6 = some (query, claim) ∧
          key = NativePrequeryIndexLaw.requestInput (bindResponses parent quote.raw) NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count ∧
          let checked := run (NativeBabyBearSingleOpening.verifyResponses g 6 8 (left .babyBear .finalHelper)
            query claim quote.raw random parent NativeFinalColumnOverlap.count NativeFinalColumnOverlap.domain
            quote.field.data.root columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2 ∧
          let front := left .babyBear .finalHelper
          let weights := structuredWeights (query.take front)
          let suffix := (query.drop front).map queryPairValue
          let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
            (columnCheckpoint profile dummy quote packet.2)
          g.columns = 2 ^ suffix.length ∧
          ∃ capacity : 2 ^ suffix.length ≤ 8 * g.blockWidth, ∃ source,
            CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth : Set _) source ∧
            hammingDist word source ≤ distance ∧
            let lanes := fun (lane : Fin 6) => StructuredOpening.combine
              (fun row : Fin g.rows => NativeBabyBearColumnChecks.view weights (lane.val * g.rows + row.val)) source
            List.ofFn (finishEncodedResponse nodes capacity (FlatMatrixFold.weights suffix) lanes) ≠ claim.val.map babyValue} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g nodes
  apply (measure_mono ?_).trans (final_helper_accepted_responses_seventeen_le_logged_bytes program profile dummy distance minimum price)
  rintro world ⟨safe, pos, key, quote, read, selected, seen, long, query, claim, parent, random,
    columns, opening, keyEq, accepted, visible, size, capacity, source, coded, near, wrong⟩
  obtain ⟨finished, computed, checked⟩ := NativeBabyBearSingleOpening.verifyResponses_claim g 6 8
    (left .babyBear .finalHelper) query claim quote.raw random parent _ _ _ columns world accepted
  have cap := final_helper_structured_card_of_wrong_claim profile dummy quote
    (OracleProgram.runPrefix pos program world).run.2 query claim opening finished computed checked
    size capacity source coded wrong
  exact ⟨safe, pos, key, quote, read, selected, seen, long, cap.trans (Nat.add_le_add_right near 7),
    query, claim, parent, random, columns, opening, keyEq, accepted, visible⟩

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- An accepted helper evaluation at an extension-field point contradicting
any coded source within ten checkpoint columns. -/
theorem final_helper_accepted_nearby_wrong_evaluation_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) (distance : ℕ := 10) (minimum : ℕ := 2345)
    (price : (distance + 7)^128 ≤ minimum * 16^128 := by decide) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let front := left .babyBear .finalHelper
    let tail := roleVariables .babyBear .finalHelper - front
    let geometry : 2 ^ front * (6 + 0) = g.rows := by decide +kernel
    let capacity : 2 ^ tail ≤ 8 * g.blockWidth := by decide +kernel
    law {world | ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        minimum ≤ key.length ∧
        ∃ query claim parent random columns,
          quote.checkedOpening 6 = some (query, claim) ∧
          key = NativePrequeryIndexLaw.requestInput (bindResponses parent quote.raw) NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count ∧
          let checked := run (NativeBabyBearSingleOpening.verifyResponses g 6 8 (left .babyBear .finalHelper)
            query claim quote.raw random parent NativeFinalColumnOverlap.count NativeFinalColumnOverlap.domain
            quote.field.data.root columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2 ∧
          let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
            (columnCheckpoint profile dummy quote packet.2)
          ∃ (point : Fin (front + tail) → BabyBear6) (advertised : BabyBear6), ∃ source,
            query.map queryPairValue = (ExtensionQuery.coefficients (padding := 0) babyBearBasis (front + tail) point).toList ∧
            claim = NativeBabyBearLookupProjection.helperClaim 0 (by decide +kernel) advertised ∧
            CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth : Set _) source ∧ hammingDist word source ≤ distance ∧
            advertised ≠ ExtensionQuery.evaluate (front + tail) point
              (decodedHelperTable (padding := 0) geometry nodes capacity source)} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g nodes front tail geometry capacity
  apply (measure_mono ?_).trans (final_helper_accepted_nearby_wrong_claim_le_logged_bytes program profile dummy distance minimum price)
  rintro world ⟨safe, pos, key, quote, read, selected, seen, long, query, claim, parent, random,
    columns, opening, keyEq, accepted, visible, point, advertised, source, matrices, claimEq, coded, near, wrong⟩
  obtain ⟨len, _⟩ := suffix_reference_weights (front := front) (suffix := tail) query _ matrices
  have nativeCapacity : 2 ^ ((query.drop front).map queryPairValue).length ≤ 8 * g.blockWidth := by
    rw [len]
    exact capacity
  have columnsEq : g.columns = 2 ^ ((query.drop front).map queryPairValue).length := by
    rw [len]
    decide +kernel
  let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock .finalHelper
  have mismatch := helper_mismatch_native_reference (padding := 0) (front := front) (suffix := tail)
    (by decide +kernel) (by decide +kernel) point advertised geometry query matrices nodes (by decide +kernel)
    capacity source coded nativeCapacity wrong
  rw [← claimEq] at mismatch
  exact ⟨safe, pos, key, quote, read, selected, seen, long, query, claim, parent, random, columns,
    opening, keyEq, accepted, visible, columnsEq, nativeCapacity, source, coded, near, mismatch⟩

/-- The final frame of the next helper's parent carries the preceding index
reply. The ordered vector retains repeated columns. -/
def previousFinalHelperDraw (frames : List TranscriptFrame.Frame) : Option NativeFinalColumnOverlap.Draw := do
  let frame ← frames.getLast?
  if frame.kind = 3 ∧ frame.label = NativeGoldPcsColumns.label ∧ frame.message.length = 1024 then
    some (NativeIndexRequest.typedDraws 5 128 (fun i => frame.message[i.val]?.getD 0))
  else none

private theorem last_frame_of_index (parent : Transcript) (world : World)
    (label : InputIndexedOracle.Input) (domain count : Usize) (sample : NativeIndexRequest.Result)
    (frames : List TranscriptFrame.Frame) (fits : label.length < TranscriptFrame.lengthLimit)
    (framed : NativeTranscriptFraming.Framed parent)
    (executed : (run (NativeIndexRequest.request parent label domain count) world).run.1 = some sample)
    (decoded : TranscriptFrame.decodeAll sample.transcript.input = some frames) :
    frames.getLast? = some ⟨3, label, InputIndexedOracle.bytes world
      (NativePrequeryIndexLaw.requestInput parent label domain count) 0 (count.val * 8)⟩ := by
  let key := NativePrequeryIndexLaw.requestInput parent label domain count
  let output := InputIndexedOracle.bytes world key 0 (count.val * 8)
  let receipt : TranscriptFrame.Frame := ⟨3, label, output⟩
  have check := NativeIndexRequest.accepted_check _ _ _ _ _ _ executed
  have pending := NativeTranscriptFraming.of_extension framed ((NativePrimeIndexExtension.index_prepare parent domain).trans
    (NativeTranscriptExtension.absorb _ 2 label (TranscriptFrame.littleEndian 8 (count.val * 8))
      ⟨fits, by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩))
  obtain ⟨before, encoded, valid⟩ := pending
  change key = TranscriptFrame.encodeMany before at encoded
  have returned : sample.transcript.input = key ++ TranscriptFrame.encode receipt := by
    rw [NativeIndexRequest.run_request _ _ _ _ _ check] at executed
    rw [← Option.some.inj executed]
    rfl
  have size : output.length = count.val * 8 := InputIndexedOracle.bytes_length _ _ _ _
  have receiptValid : TranscriptFrame.Valid receipt := ⟨fits, size.trans_lt ((NativeIndexRequest.check_iff _ _).mp check).2⟩
  have spelling : sample.transcript.input = TranscriptFrame.encodeMany (before ++ [receipt]) := by
    rw [returned, encoded, SingleOpeningExposure.encodeMany_append]
    simp only [TranscriptFrame.encodeMany, List.append_nil]
  rw [spelling, TranscriptFrame.decodeAll_encodeMany _ (by
    intro f hf
    rcases List.mem_append.mp hf with old | newFrame
    · exact valid _ old
    · simpa only [List.mem_singleton.mp newFrame] using receiptValid)] at decoded
  rw [← Option.some.inj decoded]
  simp [receipt, output, key]

theorem previousFinalHelperDraw_returned (parent : Transcript) (world : World)
    (sample : NativeIndexRequest.Result) (frames : List TranscriptFrame.Frame)
    (framed : NativeTranscriptFraming.Framed parent)
    (executed : (run (NativeIndexRequest.request parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) world).run.1 = some sample)
    (decoded : TranscriptFrame.decodeAll sample.transcript.input = some frames) :
    previousFinalHelperDraw frames = some (NativeFinalColumnOverlapLifetime.nativeDraw
      (NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label
        NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) world) := by
  let key := NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label
    NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count
  have last := last_frame_of_index parent world NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain
    NativeFinalColumnOverlap.count sample frames (by decide +kernel) framed executed decoded
  change frames.getLast? = some ⟨3, NativeGoldPcsColumns.label, InputIndexedOracle.bytes world key 0 1024⟩ at last
  have bytesEq : (fun i : Fin (128*8) => (InputIndexedOracle.bytes world key 0 (128*8))[i.val]?.getD 0) =
      InputIndexedOracle.block world key 0 (128*8) := by
    funext i
    simp only [InputIndexedOracle.bytes, List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]
  unfold previousFinalHelperDraw
  rw [last]
  dsimp only [Option.bind_eq_bind, Option.bind_some]
  rw [ite_eq_left (by exact ⟨rfl, rfl, InputIndexedOracle.bytes_length _ _ _ _⟩)]
  exact congrArg (fun block => some (NativeIndexRequest.typedDraws 5 128 block)) bytesEq

open NativeBabyBearColumnAuthentication (Column) in
open NativeBabyBearSingleOpening (Responses queryBytes responsesCodec) in
open NativeRootMessage (Digest) in
/-- If a helper starts at the preceding index receipt, its actual first index
read decodes that earlier draw. This holds on both sides of the field-read
order split, including an attacker prequery of the descendant index. -/
theorem accepted_helper_recovers_previous_draw {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (fuel : ℕ) (query : RawQuery) (claim : Row) (raw : Responses)
    (previousParent : Transcript) (sample : NativeIndexRequest.Result) (root : Digest) (columns : List Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry .finalHelper))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear .finalHelper)
    (leftEq : parameters.leftVariables.val = left .babyBear .finalHelper)
    (blocks : parameters.code.messageBlocks.val = message .babyBear .finalHelper)
    (quota : parameters.queries.val = 128)
    (framed : NativeTranscriptFraming.Framed previousParent)
    (executed : (run (NativeIndexRequest.request previousParent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) world).run.1 = some sample)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw sample.transcript root columns) world).run.1 = true)
    (included : (run (verifyFromParameters parameters fuel query claim raw sample.transcript root columns) world).run.2.Sublist
      (run program world).run.2) :
    let earlierKey := NativePrequeryIndexLaw.requestInput previousParent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count
    ∃ key quote, ∃ first : ProgramFirstStreamRead.First program world key,
      NativeBabyBearSingleIndexCut.selectColumnQuote OracleProgramMachine.step
        (OracleProgram.runPrefix first.position program world).run = some quote ∧
      quote.field.data.root = root ∧ previousFinalHelperDraw quote.field.before =
        some (NativeFinalColumnOverlapLifetime.nativeDraw earlierKey world) := by
  intro earlierKey
  obtain ⟨before, encoded, valid⟩ := NativeTranscriptFraming.of_extension framed
    (NativePrimeIndexExtension.index_accepted _ _ _ _ _ sample (by decide +kernel) executed)
  have restored := previousFinalHelperDraw_returned previousParent world sample before framed executed
    (by rw [encoded]; exact TranscriptFrame.decodeAll_encodeMany before valid)
  obtain ⟨_, _, _, first, _, _, _, _, early, later⟩ := NativeBabyBearSingleIndexCut.accepted_column_quote program world
    parameters .finalHelper fuel query claim raw sample.transcript root columns built width leftEq blocks
    (by omega) before encoded valid queryFits responseFits accepted included
  cases seen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      ((ClosedByteMachineBabyBearFieldWork.singleWireView .finalHelper
        (InputIndexedOracle.sha512 world (contextInput parameters)) root query claim before).phase sample.transcript.profile).pending.input with
  | false =>
    obtain ⟨q, parsed, field, _⟩ := early seen
    exact ⟨_, q, first, by rw [NativeBabyBearSingleIndexCut.selectColumnQuote, first.selected, Option.bind_some, parsed],
      by rw [field]; rfl, by rw [field]; exact restored⟩
  | true =>
    obtain ⟨q, field, _, _, _, _, _, selected⟩ := later seen
    exact ⟨_, q, first, selected, by rw [field]; rfl, by rw [field]; exact restored⟩

open NativeBabyBearBatchRandomLaw (distinctFinalHelperFits finalHelperForwardThreshold) in
open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- The terminal event uses the final reconstructed word at the selected
root. In a safe history the descendant prefix itself fixes this word and
decodes the previous draw, so neither is supplied by an external selector. -/
theorem final_helper_forward_final_word_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    law {world | CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ position key quote first,
        let packet := (OracleProgram.runPrefix position program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        previousFinalHelperDraw quote.field.before = some first ∧
        1024 ≤ key.length ∧ finalHelperForwardThreshold key.length ≤ (Finset.univ.image first).card ∧
        distinctFinalHelperFits nodes (NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
          (sourceReferenceLog program world dummy)) first (nativeDraw key world)} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g nodes
  let first := fun (packet : (Program A ⊕ A) × List NativeTranscript.Observation) (_ : Input) =>
    ((selectColumnQuote OracleProgramMachine.step packet).bind (fun quote =>
      previousFinalHelperDraw quote.field.before)).getD (fun _ => 0)
  let raw := fun (packet : (Program A ⊕ A) × List NativeTranscript.Observation) (_ : Input) =>
    (selectColumnQuote OracleProgramMachine.step packet).elim 0 (fun quote =>
      NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root (columnCheckpoint profile dummy quote packet.2))
  apply (measure_mono ?_).trans (NativeBabyBearBatchRandomLaw.final_helper_forward_pair_le_logged_bytes
    program nodes first raw)
  rintro world ⟨safe, position, key, quote, draw, read, selected, seen, previous, long, support, hit⟩
  refine ⟨position, key, read, long, ?_, ?_⟩
  · simpa only [first, selected, Option.bind_some, previous, Option.getD_some] using support
  · have same := single_checkpoint_word_eq_final program world position profile dummy quote g
      ((ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)) selected seen safe
    simpa only [first, raw, selected, Option.bind_some, previous, Option.getD_some, Option.elim_some, same] using hit

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- A native index read fitting a different table from the unique close table
is charged using the reconstructed word at its own quoted root. -/
theorem final_helper_nonclose_final_word_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    law {world | CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ position key quote,
        let packet := (OracleProgram.runPrefix position program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        4096 ≤ key.length ∧
        let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
          (sourceReferenceLog program world dummy)
        ∃ x y : Fin g.rows → Fin 8 → Fin g.blockWidth → NativeFields.BabyBear,
          NativeBabyBearBatchRandomLaw.finalHelperClose nodes word x ∧
          y ≠ x ∧
          ∀ j r, BlockEncoder.encode nodes (y r) (nativeDraw key world j) = word (nativeDraw key world j) r} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g nodes
  let raw := fun (packet : (Program A ⊕ A) × List NativeTranscript.Observation) (_ : Input) =>
    (selectColumnQuote OracleProgramMachine.step packet).elim 0 (fun quote =>
      NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root (columnCheckpoint profile dummy quote packet.2))
  apply (measure_mono ?_).trans (NativeBabyBearBatchRandomLaw.final_helper_nonclose_fit_le_logged_bytes
    program nodes raw)
  rintro world ⟨safe, position, key, quote, read, selected, seen, long, x, y, close, diff, fit⟩
  have same := single_checkpoint_word_eq_final program world position profile dummy quote g
    ((ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)) selected seen safe
  let packet := (OracleProgram.runPrefix position program world).run
  have wordEq : raw packet key = NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
      (sourceReferenceLog program world dummy) := by
    simpa only [raw, packet, selected, Option.elim_some] using same
  refine ⟨position, key, read, long, x, y, ?_, diff, ?_⟩
  · change NativeBabyBearBatchRandomLaw.finalHelperClose nodes (raw packet key) x
    rw [wordEq]
    exact close
  · intro j r
    change BlockEncoder.encode nodes (y r) (nativeDraw key world j) = raw packet key (nativeDraw key world j) r
    rw [wordEq]
    exact fit j r

/-- Exact size of a parsed helper index key in terms of its preceding field request and variable payloads. -/
theorem columnQuote_key_length {key : InputIndexedOracle.Input} {quote : ColumnQuote}
    (parsed : NativeBabyBearSingleIndexCut.parseColumnQuote key = some quote) (profile : NativeRootMessage.Digest) :
    key.length = (quote.field.phase profile).pending.input.length + quote.receipt.length +
      (NativeBabyBearSingleOpening.responsesCodec.encode quote.raw).length +
      (84 + NativeBabyBearSingleFieldInput.label.length + (NativeTranscript.utf8 "mw linear responses").length +
        (NativeTranscript.utf8 "index domain").length + NativeGoldPcsColumns.label.length) := by
  obtain ⟨spelling, _, label, _, before⟩ := NativeBabyBearSingleIndexCut.parseColumnQuote_sound parsed profile
  rw [← spelling, NativeBabyBearSingleFieldInput.phase_input]
  simp only [NativePrequeryIndexLaw.requestInput, NativeIndexRequest.prepare, NativeTranscript.appendBytes,
    NativeTranscript.absorb, NativeIndexInputView.View.request, before, SingleOpeningExposure.encodeMany_append,
    TranscriptFrame.encodeMany, List.length_append, TranscriptFrame.encode_length, TranscriptFrame.littleEndian_length,
    List.length_nil, label]
  omega

/-- Decide the seventeen-column branch using the field transcript and both quoted payloads. -/
theorem columnQuote_seventeen_threshold {key : InputIndexedOracle.Input} {quote : ColumnQuote}
    (parsed : NativeBabyBearSingleIndexCut.parseColumnQuote key = some quote) (profile : NativeRootMessage.Digest) :
    37564 ≤ key.length ↔ 37403 ≤ (quote.field.phase profile).pending.input.length + quote.receipt.length +
      (NativeBabyBearSingleOpening.responsesCodec.encode quote.raw).length := by
  rw [columnQuote_key_length parsed profile]
  have overhead : 84 + NativeBabyBearSingleFieldInput.label.length + (NativeTranscript.utf8 "mw linear responses").length +
      (NativeTranscript.utf8 "index domain").length + NativeGoldPcsColumns.label.length = 161 := by decide
  omega

/-- Count complete 128-column index outputs anywhere in the helper's preceding transcript. -/
def priorColumnReceipts (frames : List TranscriptFrame.Frame) : ℕ :=
  (frames.filter fun f => f.kind = 3 ∧ f.label = NativeGoldPcsColumns.label ∧ f.message.length = 1024).length

private theorem priorColumnReceipts_bytes (frames : List TranscriptFrame.Frame) :
    1066 * priorColumnReceipts frames ≤ (TranscriptFrame.encodeMany frames).length := by
  induction frames with
  | nil => simp [priorColumnReceipts, TranscriptFrame.encodeMany]
  | cons f rest ih =>
    by_cases receipt : f.kind = 3 ∧ f.label = NativeGoldPcsColumns.label ∧ f.message.length = 1024
    · have labelLength : NativeGoldPcsColumns.label.length = 25 := by decide
      simp [priorColumnReceipts, receipt, TranscriptFrame.encodeMany, TranscriptFrame.encode_length,
        labelLength, Nat.mul_add] at ih ⊢
      omega
    · simp only [priorColumnReceipts, List.filter_cons, decide_eq_false receipt, Bool.false_eq_true,
        ite_false, TranscriptFrame.encodeMany, List.length_append] at ih ⊢
      omega

/-- A successful 128-column request adds its domain, request header and entire output to the parent. -/
theorem accepted_column_request_growth (parent : Transcript) (world : World)
    (domain count : Usize) (quota : count.val = 128) (sample : NativeIndexRequest.Result)
    (executed : (run (NativeIndexRequest.request parent NativeGoldPcsColumns.label domain count) world).run.1 = some sample) :
    sample.transcript.input.length = parent.input.length + 1153 := by
  have valid := NativeIndexRequest.accepted_check _ _ _ _ _ _ executed
  rw [NativeIndexRequest.run_request _ _ _ _ _ valid] at executed
  rw [← Option.some.inj executed]
  change ((NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label domain count) ++
    TranscriptFrame.encode ⟨3, NativeGoldPcsColumns.label, InputIndexedOracle.bytes world
      (NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label domain count) 0 (count.val * 8)⟩).length = _
  have labelSize : NativeGoldPcsColumns.label.length = 25 := by decide
  have domainSize : (NativeTranscript.utf8 "index domain").length = 12 := by decide
  simp only [List.length_append, TranscriptFrame.encode_length, InputIndexedOracle.bytes_length,
    NativePrequeryIndexLaw.requestInput, NativeIndexRequest.prepare, NativeTranscript.appendBytes,
    NativeTranscript.absorb, TranscriptFrame.littleEndian_length, quota, labelSize, domainSize]

/-- Intervening transcript extensions retain the bytes of each completed column request. -/
theorem columnQuote_seventeen_of_accepted_requests {key : InputIndexedOracle.Input} {quote : ColumnQuote}
    (parsed : NativeBabyBearSingleIndexCut.parseColumnQuote key = some quote) (profile : NativeRootMessage.Digest)
    (world : World) (n : ℕ) (parents : ℕ → Transcript) (domain : ℕ → Usize)
    (count : Usize) (quota : count.val = 128) (samples : ℕ → NativeIndexRequest.Result)
    (accepted : ∀ i < n, (run (NativeIndexRequest.request (parents i) NativeGoldPcsColumns.label
      (domain i) count) world).run.1 = some (samples i))
    (later : ∀ i < n, NativeTranscriptExtension.Extends (samples i).transcript (parents (i+1)))
    (pending : NativeTranscriptExtension.Extends (parents n) (quote.field.phase profile).pending)
    (enough : 37403 ≤ (parents 0).input.length + 1153 * n) : 37564 ≤ key.length := by
  have monotone {a b : Transcript} (h : NativeTranscriptExtension.Extends a b) : a.input.length ≤ b.input.length := by
    obtain ⟨_, _, spelling, _⟩ := h
    rw [spelling, List.length_append]
    omega
  have accumulated (i : ℕ) (hi : i ≤ n) : (parents 0).input.length + 1153 * i ≤ (parents i).input.length := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i < n := by omega
      have last := monotone (later i lt)
      have growth := accepted_column_request_growth (parents i) world (domain i) count quota (samples i) (accepted i lt)
      have previous := ih (Nat.le_of_lt lt)
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact (Nat.add_le_add_right previous 1153).trans (growth.symm.le.trans last)
  apply (columnQuote_seventeen_threshold parsed profile).2
  have reached := (enough.trans (accumulated n le_rfl)).trans (monotone pending)
  omega

/-- Thirty-five preceding column outputs suffice for the seventeen-agreement bound, regardless
of the current response size or which roots produced those outputs. -/
theorem columnQuote_seventeen_of_prior_receipts {key : InputIndexedOracle.Input} {quote : ColumnQuote}
    (parsed : NativeBabyBearSingleIndexCut.parseColumnQuote key = some quote) (profile : NativeRootMessage.Digest)
    (prior : 35 ≤ priorColumnReceipts quote.field.before) : 37564 ≤ key.length := by
  apply (columnQuote_seventeen_threshold parsed profile).2
  have lower := priorColumnReceipts_bytes quote.field.before
  rw [NativeBabyBearSingleFieldInput.phase_input, NativeBabyBearSingleFieldInput.View.frames,
    SingleOpeningExposure.encodeMany_append, List.length_append]
  simp only [TranscriptFrame.encodeMany, List.length_append, TranscriptFrame.encode_length,
    NativeBabyBearSingleFieldInput.fieldFrame, TranscriptFrame.littleEndian_length, List.length_nil]
  omega

open scoped Classical in
open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
set_option maxRecDepth 8192 in
/-- Charge a fit on at most half of the reconstructed columns, even when the word has no nearby codeword. -/
private theorem final_helper_sparse_fit_final_word_at_rate {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) (threshold : ℕ) (rate : ENNReal)
    (smallPrice : 11 * (1 / (2 : ENNReal)^128) ≤ 44 * rate)
    (largePrice : 9391 * (1 / (2 : ENNReal)^128) ≤ threshold * rate) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    law {world | CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ position key quote,
        let packet := (OracleProgram.runPrefix position program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
          (sourceReferenceLog program world dummy)
        ∃ t : Fin g.rows → Fin 8 → Fin g.blockWidth → NativeFields.BabyBear,
          let agrees := NativeBabyBearBatchRandomLaw.finalHelperAgreements nodes word t
          agrees.card ≤ (if threshold ≤ key.length then 17 else 16) ∧ ∀ j, nativeDraw key world j ∈ agrees} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * rate ∂law := by
  intro g nodes
  let raw := fun (packet : (Program A ⊕ A) × List NativeTranscript.Observation) (_ : Input) =>
    (selectColumnQuote OracleProgramMachine.step packet).elim 0 (fun quote =>
      NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root (columnCheckpoint profile dummy quote packet.2))
  apply (measure_mono ?_).trans (NativeBabyBearBatchRandomLaw.final_helper_length_dependent_fit_le_logged_bytes
    program nodes raw 44 threshold rate smallPrice largePrice)
  rintro world ⟨safe, position, key, quote, read, selected, seen, t, cap, fit⟩
  have parsed : NativeBabyBearSingleIndexCut.parseColumnQuote key = some quote := by
    simpa only [selectColumnQuote, read, Option.bind_some] using selected
  have long : 44 ≤ key.length := by rw [columnQuote_key_length parsed profile]; omega
  have same := single_checkpoint_word_eq_final program world position profile dummy quote g
    ((ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)) selected seen safe
  let packet := (OracleProgram.runPrefix position program world).run
  have wordEq : raw packet key = NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
      (sourceReferenceLog program world dummy) := by
    simpa only [raw, packet, selected, Option.elim_some] using same
  refine ⟨position, key, read, long, t, ?_⟩
  let fitsWord := fun (w : Fin 32 → Fin g.rows → Fin g.blockWidth → NativeFields.BabyBear) =>
    let agrees := NativeBabyBearBatchRandomLaw.finalHelperAgreements nodes w t
    agrees.card ≤ (if threshold ≤ key.length then 17 else 16) ∧ ∀ j, nativeDraw key world j ∈ agrees
  exact (congrArg fitsWord wordEq).mpr ⟨cap, fit⟩


open scoped Classical in
open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
set_option maxRecDepth 8192 in
theorem final_helper_sparse_fit_final_word_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    law {world | CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ position key quote,
        let packet := (OracleProgram.runPrefix position program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
          (sourceReferenceLog program world dummy)
        ∃ t : Fin g.rows → Fin 8 → Fin g.blockWidth → NativeFields.BabyBear,
          let agrees := NativeBabyBearBatchRandomLaw.finalHelperAgreements nodes word t
          agrees.card ≤ (if 37564 ≤ key.length then 17 else 16) ∧ ∀ j, nativeDraw key world j ∈ agrees} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^130) ∂law :=
  final_helper_sparse_fit_final_word_at_rate program profile dummy 37564 (1 / (2 : ENNReal)^130) (by
      have h : 11 * (1 / (2 : NNReal)^128) ≤ 44 * (1 / (2 : NNReal)^130) := by norm_num
      simpa only [ENNReal.coe_mul, ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^130 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat, Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr h) (by
      have h : 9391 * (1 / (2 : NNReal)^128) ≤ 37564 * (1 / (2 : NNReal)^130) := by norm_num
      simpa only [ENNReal.coe_mul, ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0),
        ENNReal.coe_div (by positivity : (2 : NNReal)^130 ≠ 0), ENNReal.coe_one, ENNReal.coe_pow,
        ENNReal.coe_ofNat, Nat.cast_ofNat] using ENNReal.coe_le_coe.mpr h)

open scoped Classical in
open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
set_option maxRecDepth 8192 in
theorem final_helper_sparse_fit_final_word_128_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    law {world | CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ position key quote,
        let packet := (OracleProgram.runPrefix position program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
          (sourceReferenceLog program world dummy)
        ∃ t : Fin g.rows → Fin 8 → Fin g.blockWidth → NativeFields.BabyBear,
          let agrees := NativeBabyBearBatchRandomLaw.finalHelperAgreements nodes word t
          agrees.card ≤ (if 9391 ≤ key.length then 17 else 16) ∧ ∀ j, nativeDraw key world j ∈ agrees} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law :=
  final_helper_sparse_fit_final_word_at_rate program profile dummy 9391 (1 / (2 : ENNReal)^128)
    (mul_le_mul' (by norm_num) le_rfl) le_rfl


open ClosedByteMachine (Instruction State Tape take initialise) in
open InputIndexedOracle (Input law) in
open MeasureTheory in
/-- Split a logged-byte bound at the attacker handoff, charging attacker reads to lifetime work. -/
theorem logged_byte_bound_at_handoff {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program A)
    (event : Set World) (rate : ENNReal) (finite : rate ≠ ⊤) :
    let attacker := take code publicData fuel (initialise code privateData)
    let program := OracleProgram.bind attacker verify
    law event ≤ ∫⁻ w, (ScalarLogWork.bytes (run program w).run.2 : ENNReal) * rate ∂law →
    law event ≤ (ClosedByteMachineWork.expectedWork code publicData privateData +
      ∫⁻ w, (ScalarLogWork.bytes (run (verify (run attacker w).run.1) w).run.2 : ENNReal) ∂law) * rate := by
  intro attacker program bounded
  apply bounded.trans
  rw [ClosedByteMachineWork.expectedWork, lintegral_mul_const' rate _ finite, ← MeasureTheory.lintegral_add_left
    (ClosedByteMachineWork.lifetimeWork_measurable code publicData privateData)]
  apply mul_le_mul' (lintegral_mono ?_) le_rfl
  intro w
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, ScalarLogWork.bytes_append, Nat.cast_add]
  refine add_le_add ?_ le_rfl
  exact (Nat.cast_le.mpr (ByteScalarLogWork.prefix_bytes code publicData fuel (initialise code privateData) w)).trans
    (le_iSup (fun n => ClosedByteMachineWork.prefixWork code publicData privateData n w) fuel)

open scoped Classical in
open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- For a native final-helper read, eight distinct earlier columns suffice
when the first fitting table has 22 agreements with the reconstructed word. -/
theorem final_helper_close_final_word_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    law {world | CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ position key quote first,
        let packet := (OracleProgram.runPrefix position program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        previousFinalHelperDraw quote.field.before = some first ∧
        4096 ≤ key.length ∧ 8 ≤ (Finset.univ.image first).card ∧
        let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
          (sourceReferenceLog program world dummy)
        ∃ x y : Fin g.rows → Fin 8 → Fin g.blockWidth → NativeFields.BabyBear,
          NativeBabyBearBatchRandomLaw.finalHelperClose nodes word x ∧
          y ≠ x ∧ (∀ j r, BlockEncoder.encode nodes (x r) (first j) = word (first j) r) ∧
          ∀ j r, BlockEncoder.encode nodes (y r) (nativeDraw key world j) = word (nativeDraw key world j) r} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g nodes
  apply (measure_mono ?_).trans (final_helper_nonclose_final_word_le_logged_bytes program profile dummy)
  rintro world ⟨safe, pos, key, quote, _, read, selected, seen, _, size, _, x, y, near, diff, _, fit⟩
  exact ⟨safe, pos, key, quote, read, selected, seen, size, x, y, near, diff, fit⟩

open NativeBabyBearBatchRandomLaw (finalHelperForwardThreshold) in
open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open InputIndexedOracle (law) in
open MeasureTheory in
/-- The roots may differ when their reconstructed words agree on the
earlier sampled columns. Other columns may differ. -/
theorem final_helper_compatible_pair_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let packet := fun pos w => (OracleProgram.runPrefix pos program w).run
    let word := fun pos w (quote : ColumnQuote) => NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
      (columnCheckpoint profile dummy quote (packet pos w).2)
    law {world | CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ early late earlierKey laterKey earlier later,
        CausalStreamExposure.firstRead OracleProgramMachine.step (packet early world) = some earlierKey ∧
        selectColumnQuote OracleProgramMachine.step (packet early world) = some earlier ∧
        CausalStreamExposure.seen (packet early world).2 (earlier.field.phase profile).pending.input = true ∧
        CausalStreamExposure.firstRead OracleProgramMachine.step (packet late world) = some laterKey ∧
        selectColumnQuote OracleProgramMachine.step (packet late world) = some later ∧
        CausalStreamExposure.seen (packet late world).2 (later.field.phase profile).pending.input = true ∧
        (∀ j, NativeBabyBearColumnChecks.snapshotWord g dummy earlier.field.data.root (sourceReferenceLog program world dummy) (nativeDraw earlierKey world j) =
          NativeBabyBearColumnChecks.snapshotWord g dummy later.field.data.root (sourceReferenceLog program world dummy) (nativeDraw earlierKey world j)) ∧
        previousFinalHelperDraw later.field.before = some (nativeDraw earlierKey world) ∧
        1024 ≤ laterKey.length ∧ finalHelperForwardThreshold laterKey.length ≤ (Finset.univ.image (nativeDraw earlierKey world)).card ∧
        ∃ x y : Fin g.rows → Fin 8 → Fin g.blockWidth → NativeFields.BabyBear, y ≠ x ∧
          (∀ j r, BlockEncoder.encode nodes (x r) (nativeDraw earlierKey world j) = word early world earlier (nativeDraw earlierKey world j) r) ∧
          ∀ j r, BlockEncoder.encode nodes (y r) (nativeDraw laterKey world j) = word late world later (nativeDraw laterKey world j) r} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g nodes packet word
  apply (measure_mono ?_).trans (final_helper_forward_final_word_le_logged_bytes program profile dummy)
  rintro world ⟨safe, early, late, earlierKey, laterKey, earlier, later, _, selectedA, seenA,
    readB, selectedB, seenB, compatible, decoded, long, support, x, y, diff, fitsA, fitsB⟩
  have height : g.height < 64 := (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)
  have firstEq := single_checkpoint_word_eq_final program world early profile dummy earlier g height selectedA seenA safe
  have secondEq := single_checkpoint_word_eq_final program world late profile dummy later g height selectedB seenB safe
  refine ⟨safe, late, laterKey, later, nativeDraw earlierKey world, readB, selectedB, seenB, decoded, long,
    support, x, y, diff, ?_, ?_⟩
  · intro j r
    apply (fitsA j r).trans
    change NativeBabyBearColumnChecks.snapshotWord g dummy earlier.field.data.root _ _ _ = _
    rw [firstEq, compatible j]
  · intro j r
    apply (fitsB j r).trans
    change NativeBabyBearColumnChecks.snapshotWord g dummy later.field.data.root _ _ _ = _
    rw [secondEq]

open NativeBabyBearBatchRandomLaw (finalHelperForwardThreshold) in
open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open InputIndexedOracle (law) in
open MeasureTheory in
/-- Fits are checked against each opening's own selected checkpoint. If both
quotes name the same root in a safe history, the two words agree at every
column even when the two field requests have different contexts. -/
theorem final_helper_same_root_pair_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let packet := fun pos w => (OracleProgram.runPrefix pos program w).run
    let word := fun pos w (quote : ColumnQuote) => NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
      (columnCheckpoint profile dummy quote (packet pos w).2)
    law {world | CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ early late earlierKey laterKey earlier later,
        CausalStreamExposure.firstRead OracleProgramMachine.step (packet early world) = some earlierKey ∧
        selectColumnQuote OracleProgramMachine.step (packet early world) = some earlier ∧
        CausalStreamExposure.seen (packet early world).2 (earlier.field.phase profile).pending.input = true ∧
        CausalStreamExposure.firstRead OracleProgramMachine.step (packet late world) = some laterKey ∧
        selectColumnQuote OracleProgramMachine.step (packet late world) = some later ∧
        CausalStreamExposure.seen (packet late world).2 (later.field.phase profile).pending.input = true ∧
        earlier.field.data.root = later.field.data.root ∧
        previousFinalHelperDraw later.field.before = some (nativeDraw earlierKey world) ∧
        1024 ≤ laterKey.length ∧ finalHelperForwardThreshold laterKey.length ≤ (Finset.univ.image (nativeDraw earlierKey world)).card ∧
        ∃ x y : Fin g.rows → Fin 8 → Fin g.blockWidth → NativeFields.BabyBear, y ≠ x ∧
          (∀ j r, BlockEncoder.encode nodes (x r) (nativeDraw earlierKey world j) = word early world earlier (nativeDraw earlierKey world j) r) ∧
          ∀ j r, BlockEncoder.encode nodes (y r) (nativeDraw laterKey world j) = word late world later (nativeDraw laterKey world j) r} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  intro g nodes packet word
  apply (measure_mono ?_).trans (final_helper_compatible_pair_le_logged_bytes program profile dummy)
  rintro world ⟨safe, early, late, ka, kb, qa, qb, ra, sa, fa, rb, sb, fb, roots, rest⟩
  exact ⟨safe, early, late, ka, kb, qa, qb, ra, sa, fa, rb, sb, fb, fun _ => by rw [roots], rest⟩

/-- If the final single-opening word is far but every sampled lane is
close, the exact completed collector charges its earlier field read. -/
theorem single_field_event_of_final_word {A : Type} (program : Program A) (world : InputIndexedOracle.World)
    (role : NativeBrakedownCalibration.Role) (dummy profile : NativeRootMessage.Digest)
    (field : NativeBabyBearSingleFieldInput.View)
    (count : field.count = (roleGeometry role).randomCount)
    (positive : 0 < field.count.val)
    (valid : ∀ entry ∈ field.frames, TranscriptFrame.Valid entry)
    (fuel : ℕ) (state : NativeFieldVector.State) (next : Transcript)
    (indexKey : InputIndexedOracle.Input) (index : ProgramFirstStreamRead.First program world indexKey)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    let request := ClosedByteMachineBabyBearFieldWork.singleRequest profile field role
    let g := roleGeometry role
    let reference : ClosedByteMachineBabyBearFieldWork.View :=
      ⟨g, role, ClosedByteMachineBabyBearFieldWork.roleGeometry_height role,
        ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role,
        ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role, request.parent, request.root,
        sourceReferenceLog program world dummy, NativeBabyBearSingleFieldInput.label⟩
    (run (NativeBabyBearSingleOpening.random g fuel request.parent) world).run.1 = .finished state next →
    CausalStreamExposure.seen (OracleProgram.runPrefix index.position program world).run.2 request.key = true →
    reference.far dummy →
    reference.matrixClose dummy (fun lane row =>
      NativeBabyBearColumnChecks.view (state.values.map fun (value : ℕ) =>
        NativeFieldRepresentation.babyOfValue (value : BabyBear)) (lane.val * g.rows + row.val)) →
    ∃ first : ProgramFirstStreamRead.First program world request.key,
      first.position < index.position ∧ event dummy OracleProgramMachine.step
        (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)))
        (OracleProgram.runPrefix first.position program world).run world := by
  intro request g reference finished seen far close
  let width := NativeBrakedownCalibration.testWidth .babyBear role
  have fieldKey : request.key = (field.phase profile).pending.input := by
    change (NativePrimeRequest.phase _ _ .vector _ (roleGeometry role).randomCount).pending.input =
      (NativePrimeRequest.phase _ _ .vector _ field.count).pending.input
    rw [count]
    rfl
  have parsed := NativeBabyBearSingleFieldInput.parse_native field profile positive valid
  have mentioned : (request.context, request.root) ∈ NativeParentLedger.direct request.key := by
    rw [fieldKey]
    exact NativeBabyBearSingleFieldInput.parse_mentions _ field parsed profile
  obtain ⟨first, earlier, _, stable⟩ := NativeBabyBearBatchRoot.earlier_field_checkpoint_of_mentioned
    program world dummy request.context request.root request.key indexKey mentioned index seen
  let packet := (OracleProgram.runPrefix first.position program world).run
  let view := request.view dummy packet.2 mentioned
  have supported := ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role
  have heightFits : g.height < 64 := supported.trans_lt (by decide)
  have present := stable world rfl ⟨g.height, heightFits⟩
  have word := NativeBabyBearBatchIndexKey.snapshotWord_eq_current program world g heightFits dummy
    request.context request.root view.log safe present
  have decoded := ClosedByteMachineBabyBearFieldWork.decodeOpeningFieldRequest_single profile field role count positive valid
  have candidate : verifierCandidateUsing (decodeOpeningFieldRequest profile) packet = some request := by
    unfold verifierCandidateUsing
    rw [first.selected, Option.bind_some]
    exact decoded
  change NativeBabyBearColumnChecks.snapshotWord g dummy request.root view.log =
    NativeBabyBearColumnChecks.snapshotWord g dummy request.root (sourceReferenceLog program world dummy) at word
  have chosen : fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)) packet = some view := by
    unfold ClosedByteMachineBabyBearFieldWork.fromRequest
    simp only [candidate, Option.bind_eq_bind, Option.bind_some]
    exact dite_eq_left mentioned
  have selected : ClosedByteMachineBabyBearFieldWork.selected OracleProgramMachine.step
      (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile))) packet = some view := by
    have firstKey : CausalStreamExposure.firstRead OracleProgramMachine.step packet = some view.fieldPhase.pending.input :=
      first.selected
    simp [ClosedByteMachineBabyBearFieldWork.selected, firstKey, chosen]
  refine ⟨first, earlier, ?_⟩
  change event dummy OracleProgramMachine.step
    (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile))) packet world
  rw [event, selected]
  refine ⟨?_, fuel, ?_⟩
  · unfold ClosedByteMachineBabyBearFieldWork.View.far
    change ¬ ∃ source, CommonSource.RowsIn
      (view.code : Set (Fin (2 ^ view.geometry.height) → Fin view.geometry.blockWidth → BabyBear)) source ∧
      hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy request.root view.log) source ≤ view.radius
    rw [word]
    exact far
  · have matrixSize : g.randomCount.val = width * g.rows := by
      cases role <;> decide +kernel
    have sampled := NativeBabyBearBatchRandomLaw.finished_matrix_at_label g width fuel request.parent
      NativeBabyBearSingleFieldInput.label world matrixSize state next finished
    change (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel width g.rows
      (NativePrimeRequest.phase NativeFields.babyBearModulus request.parent .vector
        NativeBabyBearSingleFieldInput.label g.randomCount) world).elim False (view.matrixClose dummy)
    rw [sampled]
    change view.matrixClose dummy (fun lane row =>
      NativeBabyBearColumnChecks.view (state.values.map fun (value : ℕ) =>
        NativeFieldRepresentation.babyOfValue (value : BabyBear)) (lane.val * g.rows + row.val))
    unfold ClosedByteMachineBabyBearFieldWork.View.matrixClose
    change ∀ lane : Fin width, Code.distFromCode (StructuredOpening.combine
      (fun row : Fin g.rows => NativeBabyBearColumnChecks.view
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : BabyBear))
        (lane.val * g.rows + row.val))
      (NativeBabyBearColumnChecks.snapshotWord g dummy request.root view.log)) _ ≤ _
    rw [word]
    exact close

/-- Every classified helper failure enters an already charged event. -/
def HelperOpeningFailure {A : Type} (program : Program A) (world : InputIndexedOracle.World)
    (profile dummy : NativeRootMessage.Digest) : Prop :=
  (∃ input quote, ∃ first : ProgramFirstStreamRead.First program world input,
    NativeBabyBearSingleIndexCut.parseColumnQuote input = some quote ∧
    CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (quote.field.phase profile).pending.input = false ∧
    NativeBabyBearBatchRoot.receiptQuoteEvent (NativeBabyBearSingleIndexCut.selectReceiptQuote OracleProgramMachine.step profile)
      (OracleProgram.runPrefix first.position program world).run world) ∨
  (∃ position, event dummy OracleProgramMachine.step
    (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest profile)))
    (OracleProgram.runPrefix position program world).run world) ∨
  (∃ position, NativeBabyBearSingleIndexCut.columnEventAt program profile dummy position world) ∨
  (∃ position, sparseColumnEventAt program profile dummy position world)

/-- The extension table at a helper root, with the same reconstruction
and decoder used by the terminal opening mismatch event. -/
def helperReferenceTable (role : NativeBrakedownCalibration.Role)
    (helperRole : role = .helper ∨ role = .finalHelper) (dummy root : NativeRootMessage.Digest)
    (log : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest) :
    MatrixFold.Cube (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) → BabyBear6 :=
  let g := roleGeometry role
  let blocks := message .babyBear role
  let front := left .babyBear role
  let suffix := roleVariables .babyBear role - front
  let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
  let code := BlockCode.code domain blocks g.blockWidth
  let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
  let source := CommonSource.decode (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear))
    (radius .babyBear role) word
  decodedHelperTable (padding := 0)
    (show 2 ^ front * 6 = g.rows by rcases helperRole with rfl | rfl <;> decide +kernel)
    domain (show 2 ^ suffix ≤ blocks * g.blockWidth by rcases helperRole with rfl | rfl <;> decide +kernel) source

theorem helperReferenceTable_eq_of_snapshot (role : NativeBrakedownCalibration.Role)
    (helperRole : role = .helper ∨ role = .finalHelper) (dummy root : NativeRootMessage.Digest)
    (first later : MerkleTreeExtractor.QueryLog InputIndexedOracle.Input NativeRootMessage.Digest)
    (same : NativeBabyBearColumnChecks.snapshotWord (ClosedByteMachineBabyBearFieldWork.roleGeometry role) dummy root first =
      NativeBabyBearColumnChecks.snapshotWord (ClosedByteMachineBabyBearFieldWork.roleGeometry role) dummy root later) :
    helperReferenceTable role helperRole dummy root first = helperReferenceTable role helperRole dummy root later := by
  unfold helperReferenceTable
  dsimp only
  rw [same]

def HelperReferenceMismatch {A : Type} (program : Program A) (world : InputIndexedOracle.World)
    (role : NativeBrakedownCalibration.Role) (helperRole : role = .helper ∨ role = .finalHelper)
    (dummy root : NativeRootMessage.Digest)
    (point : Fin (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) → BabyBear6)
    (advertised : BabyBear6) : Prop :=
  advertised ≠ ExtensionQuery.evaluate _ point
    (helperReferenceTable role helperRole dummy root (sourceReferenceLog program world dummy))

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- A logged wire opening disagrees with the terminal reference at a nearby final-helper root. -/
def FinalHelperNearbyMismatch {A : Type} (program : Program A) (profile dummy : NativeRootMessage.Digest)
    (world : World) : Prop :=
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let front := left .babyBear .finalHelper
    let tail := roleVariables .babyBear .finalHelper - front
    CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      ∃ pos key quote,
        let packet := (OracleProgram.runPrefix pos program world).run
        CausalStreamExposure.firstRead OracleProgramMachine.step packet = some key ∧
        selectColumnQuote OracleProgramMachine.step packet = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true ∧
        ∃ query claim parent random columns,
          quote.checkedOpening 6 = some (query, claim) ∧
          key = NativePrequeryIndexLaw.requestInput (bindResponses parent quote.raw) NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count ∧
          let checked := run (NativeBabyBearSingleOpening.verifyResponses g 6 8 (left .babyBear .finalHelper)
            query claim quote.raw random parent NativeFinalColumnOverlap.count NativeFinalColumnOverlap.domain
            quote.field.data.root columns) world
          checked.run.1 = true ∧ checked.run.2.Sublist (run program world).run.2 ∧
          let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
            (sourceReferenceLog program world dummy)
          ∃ (point : Fin (front + tail) → BabyBear6) (advertised : BabyBear6) (fits : (List.ofFn point).length < 2^64),
            (NativeBabyBearLookupProjection.helperQuery 0 (by decide +kernel) (List.ofFn point) fits).val.mapM
              (NativeBabyBearColumnChecks.interpretPair 6) = some query ∧
            claim = NativeBabyBearLookupProjection.helperClaim 0 (by decide +kernel) advertised ∧
            (∃ source, CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth : Set _) source ∧ hammingDist word source ≤ 8) ∧
            HelperReferenceMismatch program world .finalHelper (Or.inr rfl) dummy quote.field.data.root point advertised

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
/-- A logged native response for the wire helper query disagrees with the
lookup terminal's final reference on the radius-eight branch. -/
theorem final_helper_accepted_reference_mismatch_le_logged_bytes {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    law {world | FinalHelperNearbyMismatch program profile dummy world} ≤
      ∫⁻ world, (ScalarLogWork.bytes (run program world).run.2 : ENNReal) * (1 / (2 : ENNReal)^128) ∂law := by
  apply (measure_mono ?_).trans (final_helper_accepted_nearby_wrong_evaluation_le_logged_bytes program profile dummy 8 1 (by decide))
  rintro world ⟨safe, pos, key, quote, read, selected, seen, query, claim, parent, random, columns,
    opening, keyEq, accepted, visible, point, advertised, fits, interpreted, claimEq, near, wrong⟩
  let g := roleGeometry .finalHelper
  let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
  let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root (sourceReferenceLog program world dummy)
  let code := BlockCode.code nodes 8 g.blockWidth
  let source := CommonSource.decode (code : Set _) 8 word
  have decoded : CommonSource.RowsIn code source ∧ hammingDist word source ≤ 8 :=
    CommonSource.decode_nearby code 8 word near
  have same := single_checkpoint_word_eq_final program world pos profile dummy quote g
    ((ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)) selected seen safe
  have matrices := helperQuery_check_matrices (padding := 0) (by decide +kernel) point fits query interpreted
  have consistent := CheckpointAvailability.no_disagreement_of_safe NativeBabyBearColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape _ safe
  have long : 1 ≤ key.length := by
    rw [keyEq]
    unfold NativePrequeryIndexLaw.requestInput NativeTranscript.absorb
    simp only [List.length_append, TranscriptFrame.encode_length]
    omega
  refine ⟨consistent, pos, key, quote, read, selected, seen, long, query, claim, parent, random, columns,
    opening, keyEq, accepted, visible, point, advertised, source, matrices, claimEq, decoded.1, ?_, wrong⟩
  rw [same]
  exact decoded.2

open NativeBabyBearSingleIndexCut (selectColumnQuote) in
open NativeFinalColumnOverlapLifetime (nativeDraw) in
open NativeBabyBearColumnChecks (verifyDraws) in
open InputIndexedOracle (law Input) in
open MeasureTheory in
theorem final_helper_nearby_mismatch_subset_structured {A : Type} (program : Program A)
    (profile dummy : NativeRootMessage.Digest) :
    {w | FinalHelperNearbyMismatch program profile dummy w} ⊆
      {w | FinalHelperStructuredFifteen program profile dummy w} := by
  rintro world ⟨safe, pos, key, quote, read, selected, seen, query, claim, parent, random, columns,
    opening, keyEq, accepted, visible, point, advertised, fits, interpreted, claimEq, near, wrong⟩
  let g := roleGeometry .finalHelper
  let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
  let word := NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root (sourceReferenceLog program world dummy)
  let code := BlockCode.code nodes 8 g.blockWidth
  let source := CommonSource.decode (code : Set _) 8 word
  have decoded : CommonSource.RowsIn code source ∧ hammingDist word source ≤ 8 :=
    CommonSource.decode_nearby code 8 word near
  have same := single_checkpoint_word_eq_final program world pos profile dummy quote g
    ((ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)) selected seen safe
  have matrices := helperQuery_check_matrices (padding := 0) (by decide +kernel) point fits query interpreted
  have consistent := CheckpointAvailability.no_disagreement_of_safe NativeBabyBearColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape _ safe
  let front := left .babyBear .finalHelper
  let tail := roleVariables .babyBear .finalHelper - front
  have geometry : 2 ^ front * (6 + 0) = g.rows := by decide +kernel
  have capacity : 2 ^ tail ≤ 8 * g.blockWidth := by decide +kernel
  obtain ⟨len, _⟩ := suffix_reference_weights (front := front) (suffix := tail) query _ matrices
  have nativeCapacity : 2 ^ ((query.drop front).map queryPairValue).length ≤ 8 * g.blockWidth := by
    rw [len]
    exact capacity
  have columnsEq : g.columns = 2 ^ ((query.drop front).map queryPairValue).length := by
    rw [len]
    decide +kernel
  let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock .finalHelper
  have mismatch := helper_mismatch_native_reference (padding := 0) (front := front) (suffix := tail)
    (by decide +kernel) (by decide +kernel) point advertised geometry query matrices nodes (by decide +kernel)
    capacity source decoded.1 nativeCapacity wrong
  rw [← claimEq] at mismatch
  obtain ⟨finished, computed, checkedClaim⟩ := NativeBabyBearSingleOpening.verifyResponses_claim g 6 8
    front query claim quote.raw random parent _ _ _ columns world accepted
  have cap := final_helper_structured_card_of_wrong_claim profile dummy quote
    (OracleProgram.runPrefix pos program world).run.2 query claim opening finished computed checkedClaim
    columnsEq nativeCapacity source decoded.1 mismatch
  rw [same] at cap
  obtain ⟨responses, draw, prepared, drawn, checked, logged, _⟩ :=
    NativeBabyBearSingleOpening.verifyResponses_accepted g 6 8 (left .babyBear .finalHelper)
      query claim quote.raw random parent _ _ _ columns world accepted
  have value := NativeFinalColumnOverlapLifetime.nativeDraw_value (bindResponses parent quote.raw)
    NativeGoldPcsColumns.label world
  rw [← keyEq] at value
  have ordered : draw = nativeDraw key world := Option.some.inj (drawn.symm.trans value)
  subst draw
  obtain ⟨_, _, _, _, _, groups⟩ := NativeBabyBearColumnChecks.prepareResponses_spec
    g.height g.columns 8 g.blockWidth 6 _ _ _ responses prepared
  refine ⟨consistent, pos, key, quote, read, selected, seen, cap.trans (Nat.add_le_add_right decoded.2 7),
    (structuredWeights (query.take (left .babyBear .finalHelper)),
      NativeBabyBearColumnChecks.encodeResponses g.height g.columns 8 g.blockWidth 6 quote.raw.2.val),
    responses, columns, ?_, ?_, checked, logged.trans visible⟩
  · simp only [finalHelperQuotedGroup, opening, Option.map_some, g]
  · rw [groups]
    exact List.mem_cons_self

/-- Absorb the terminal's repetition term into 128-bit expected work using
the four units already paid by machine initialization. -/
theorem helper_repetition_charge_le_128 (code : List ClosedByteMachine.Instruction)
    (publicData : InputIndexedOracle.Input) (privateData : ClosedByteMachine.Tape → InputIndexedOracle.Input)
    (repetitions : List ℕ) (bounded : repetitions.sum ≤ 8188) :
    let W := ClosedByteMachineWork.expectedWork code publicData privateData
    (1/(2 : ENNReal)^139) * (W + repetitions.sum) ≤ (1/(2 : ENNReal)^128) * W := by
  intro W
  have init : (4 : ENNReal) ≤ W := ClosedByteMachineWork.four_le_expectedWork _ _ _
  have cover : (repetitions.sum : ENNReal) ≤ 2047 * W := calc
    _ ≤ (8188 : ENNReal) := by exact_mod_cast bounded
    _ = 2047 * (4 : ENNReal) := by norm_num
    _ ≤ _ := mul_le_mul' le_rfl init
  have total : W + repetitions.sum ≤ 2048 * W := calc
    _ ≤ 1 * W + 2047 * W := by simpa only [one_mul] using add_le_add (le_refl W) cover
    _ = _ := by rw [← add_mul]; norm_num
  have rate : (1/(2 : ENNReal)^139) * 2048 = 1/(2 : ENNReal)^128 := by
    have h : (1/(2 : NNReal)^139) * 2048 = 1/(2 : NNReal)^128 := by norm_num
    simpa only [ENNReal.coe_mul, ENNReal.coe_div (by positivity : (2 : NNReal)^139 ≠ 0),
      ENNReal.coe_div (by positivity : (2 : NNReal)^128 ≠ 0), ENNReal.coe_pow, ENNReal.coe_one,
      ENNReal.coe_ofNat] using congrArg (fun n : NNReal => (n : ENNReal)) h
  exact (mul_le_mul' le_rfl total).trans_eq (by rw [← mul_assoc, rate])

open NativeBabyBearLookupProjection (verifyTerminalOpenings) in
open NativeBabyBearBatchTranscript (SourceOpening LookupClaimFramesFit SourceFramesFit) in
open NativePrefixCodec (Vector) in
open ClosedByteMachine (State) in
open NativeRootMessage (Digest) in
open NativeBabyBearColumnAuthentication (Column) in
open InputIndexedOracle (law Input) in
/-- For the projected lookup terminal, source claim collection and deferred
source batches add no helper index keys to the nearby mismatch bound. -/
theorem adaptive_projected_terminal_nearby_mismatch_le_expected_repetitions (code : List ClosedByteMachine.Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ)
    (helperPadding sourcePadding : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (sourceVars : ℕ) (point : ClosedByteMachine.State → List BabyBear6) (pointFits : ∀ s, (point s).length < 2 ^ 64)
    (helperValues : ClosedByteMachine.State → List BabyBear6) (helper : BatchParameters) (helperFuel : ℕ)
    (repetitions : ClosedByteMachine.State → List ℕ) (roots : ClosedByteMachine.State → List Digest) (helpers : ClosedByteMachine.State → List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : ClosedByteMachine.State → NativeDeferredOpeningBatch.State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ) (requests : ClosedByteMachine.State → Vector NativeLookupRequestWire.Request)
    (sourceValues : ClosedByteMachine.State → Vector Row) (sourceOpenings : ClosedByteMachine.State → List SourceOpening)
    (framed : ∀ s, NativeTranscriptFraming.Framed (state s).parent)
    (frameFits : ∀ s world inputs,
      openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits (point s) (pointFits s) (helperValues s) = some inputs →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (repetitions s) (roots s) inputs.helperClaims (helpers s) = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      LookupClaimFramesFit inputs.source.query (sourceValues s) ∧
      (∀ parent after, (run (NativeBabyBearBatchTranscript.collectSourceClaims { (state s) with parent := parent }
        parameters (requests s) inputs.source.query (sourceValues s)) world).run.1 = some after →
        SourceFramesFit after.state (sourceOpenings s)))
    (profile dummy : Digest) :
    let attacker := ClosedByteMachine.take code publicData fuel (ClosedByteMachine.initialise code privateData)
    let verify := fun s => verifyTerminalOpenings helperPadding sourcePadding helperFits sourceFits sourceVars (point s) (pointFits s)
      (helperValues s) helper helperFuel (repetitions s) (roots s) (helpers s) (state s) parameters sourceFuel (requests s) (sourceValues s) (sourceOpenings s)
    let charge := fun s => if (helpers s).length = (repetitions s).sum then (helpers s).length else 0
    let program := OracleProgram.bind attacker verify
    law {world | FinalHelperNearbyMismatch program profile dummy world} ≤
      (1/(2 : ENNReal)^139) * (ClosedByteMachineWork.expectedWork code publicData privateData +
        ∫⁻ world, (charge (run attacker world).run.1 : ENNReal) ∂law) := by
  intro attacker verify charge program
  have cover (world : World) : NativeBabyBearSingleIndexCut.ColumnKeyBudget (verify (run attacker world).run.1) world
      (charge (run attacker world).run.1) := by
    let s := (run attacker world).run.1
    exact NativeBabyBearLookupProjection.verifyTerminalOpenings_suppliedColumnKeyBudget
      helperPadding sourcePadding helperFits sourceFits sourceVars (point s) (pointFits s) (helperValues s) helper helperFuel
      (repetitions s) (roots s) (helpers s) (state s) parameters sourceFuel (requests s) (sourceValues s) (sourceOpenings s)
      (framed s) world (frameFits s world)
  apply (MeasureTheory.measure_mono (final_helper_nearby_mismatch_subset_structured program profile dummy)).trans
  exact final_helper_structured_le_work_and_expected_keys code publicData privateData fuel verify profile dummy
    15 charge 139 (fun world => Classical.choose (cover world)) finalHelperFifteenPrice
    (fun world => (Classical.choose_spec (cover world)).1) (fun world => (Classical.choose_spec (cover world)).2)

open NativeBabyBearLookupProjection (verifyTerminalOpenings) in
open NativeBabyBearBatchTranscript (SourceOpening LookupClaimFramesFit SourceFramesFit) in
open NativePrefixCodec (Vector) in
open ClosedByteMachine (State) in
open NativeRootMessage (Digest) in
open NativeBabyBearColumnAuthentication (Column) in
open InputIndexedOracle (law Input) in
/-- For the projected lookup terminal, source claim collection and deferred
source batches add no helper index keys to the nearby mismatch bound. -/
theorem adaptive_projected_terminal_nearby_mismatch_le_work (code : List ClosedByteMachine.Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ)
    (helperPadding sourcePadding : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (sourceVars : ℕ) (point : ClosedByteMachine.State → List BabyBear6) (pointFits : ∀ s, (point s).length < 2 ^ 64)
    (helperValues : ClosedByteMachine.State → List BabyBear6) (helper : BatchParameters) (helperFuel : ℕ)
    (repetitions : ClosedByteMachine.State → List ℕ) (roots : ClosedByteMachine.State → List Digest) (helpers : ClosedByteMachine.State → List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : ClosedByteMachine.State → NativeDeferredOpeningBatch.State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ) (requests : ClosedByteMachine.State → Vector NativeLookupRequestWire.Request)
    (sourceValues : ClosedByteMachine.State → Vector Row) (sourceOpenings : ClosedByteMachine.State → List SourceOpening)
    (framed : ∀ s, NativeTranscriptFraming.Framed (state s).parent)
    (budget : ℕ) (repBound : ∀ s, (repetitions s).sum ≤ budget)
    (frameFits : ∀ s world inputs,
      openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits (point s) (pointFits s) (helperValues s) = some inputs →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems (repetitions s) (roots s) inputs.helperClaims (helpers s) = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      LookupClaimFramesFit inputs.source.query (sourceValues s) ∧
      (∀ parent after, (run (NativeBabyBearBatchTranscript.collectSourceClaims { (state s) with parent := parent }
        parameters (requests s) inputs.source.query (sourceValues s)) world).run.1 = some after →
        SourceFramesFit after.state (sourceOpenings s)))
    (profile dummy : Digest) :
    let attacker := ClosedByteMachine.take code publicData fuel (ClosedByteMachine.initialise code privateData)
    let verify := fun s => verifyTerminalOpenings helperPadding sourcePadding helperFits sourceFits sourceVars (point s) (pointFits s)
      (helperValues s) helper helperFuel (repetitions s) (roots s) (helpers s) (state s) parameters sourceFuel (requests s) (sourceValues s) (sourceOpenings s)
    let program := OracleProgram.bind attacker verify
    law {world | FinalHelperNearbyMismatch program profile dummy world} ≤
      (1/(2 : ENNReal)^139) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  intro attacker verify program
  have cover (world : World) : NativeBabyBearSingleIndexCut.ColumnKeyBudget (verify (run attacker world).run.1) world
      (repetitions (run attacker world).run.1).sum := by
    let s := (run attacker world).run.1
    exact NativeBabyBearLookupProjection.verifyTerminalOpenings_columnKeyBudget
      helperPadding sourcePadding helperFits sourceFits sourceVars (point s) (pointFits s) (helperValues s) helper helperFuel
      (repetitions s) (roots s) (helpers s) (state s) parameters sourceFuel (requests s) (sourceValues s) (sourceOpenings s)
      (framed s) world (frameFits s world)
  apply (MeasureTheory.measure_mono (final_helper_nearby_mismatch_subset_structured program profile dummy)).trans
  exact final_helper_structured_le_work_and_index_keys code publicData privateData fuel verify profile dummy
    15 budget 139 (fun world => Classical.choose (cover world)) finalHelperFifteenPrice
    (fun world => (Classical.choose_spec (cover world)).1.trans (repBound _)) (fun world => (Classical.choose_spec (cover world)).2)

open NativeBabyBearLookupProjection (verifyTerminalOpenings) in
open NativeBabyBearBatchTranscript (SourceOpening LookupClaimFramesFit SourceFramesFit) in
open NativePrefixCodec (Vector) in
open NativeLookupRequestWire (Request) in
open NativeRootMessage (Digest) in
open NativeBabyBearColumnAuthentication (Column) in
open InputIndexedOracle (law Input) in
/-- For the projected lookup terminal, source claim collection and deferred
source batches add no helper index keys to the nearby mismatch bound. -/
theorem projected_terminal_nearby_mismatch_le_work (code : List ClosedByteMachine.Instruction)
    (publicData : Input) (privateData : ClosedByteMachine.Tape → Input) (fuel : ℕ)
    (helperPadding sourcePadding : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (sourceVars : ℕ) (point : List BabyBear6) (pointFits : point.length < 2 ^ 64)
    (helperValues : List BabyBear6) (helper : BatchParameters) (helperFuel : ℕ)
    (repetitions : List ℕ) (roots : List Digest) (helpers : List (NativeBabyBearSingleOpening.Responses × List Column))
    (state : NativeDeferredOpeningBatch.State) (parameters : ℕ → BatchParameters) (sourceFuel : ℕ) (requests : Vector NativeLookupRequestWire.Request)
    (sourceValues : Vector Row) (sourceOpenings : List SourceOpening)
    (framed : NativeTranscriptFraming.Framed state.parent)
    (frameFits : ∀ world inputs,
      openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits point pointFits helperValues = some inputs →
      (∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots inputs.helperClaims helpers = some items →
        ∀ item ∈ items, (NativeBabyBearSingleOpening.queryBytes item.root inputs.helperQuery item.claim).length <
          TranscriptFrame.lengthLimit ∧
          (NativeBabyBearSingleOpening.responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) ∧
      LookupClaimFramesFit inputs.source.query sourceValues ∧
      (∀ parent after, (run (NativeBabyBearBatchTranscript.collectSourceClaims { state with parent := parent }
        parameters requests inputs.source.query sourceValues) world).run.1 = some after →
        SourceFramesFit after.state sourceOpenings))
    (profile dummy : Digest) :
    let attacker := ClosedByteMachine.take code publicData fuel (ClosedByteMachine.initialise code privateData)
    let verify := verifyTerminalOpenings helperPadding sourcePadding helperFits sourceFits sourceVars point pointFits
      helperValues helper helperFuel repetitions roots helpers state parameters sourceFuel requests sourceValues sourceOpenings
    let program := OracleProgram.bind attacker (fun _ => verify)
    law {world | FinalHelperNearbyMismatch program profile dummy world} ≤
      (1/(2 : ENNReal)^139) * (ClosedByteMachineWork.expectedWork code publicData privateData + repetitions.sum) := by
  exact adaptive_projected_terminal_nearby_mismatch_le_work code publicData privateData fuel helperPadding sourcePadding
    helperFits sourceFits sourceVars (fun _ => point) (fun _ => pointFits) (fun _ => helperValues) helper helperFuel
    (fun _ => repetitions) (fun _ => roots) (fun _ => helpers) (fun _ => state) parameters sourceFuel (fun _ => requests)
    (fun _ => sourceValues) (fun _ => sourceOpenings) (fun _ => framed) repetitions.sum (fun _ => le_rfl)
    (fun _ => frameFits) profile dummy

set_option maxHeartbeats 1200000 in
open NativeBabyBearSingleIndexCut in
/-- At 128 draws, a wrong nearby final-helper extension evaluation enters one
of the three native opening events, using the lookup terminal's own reference. -/
theorem nearby_final_helper_failure_128 {A : Type} (program : Program A) (world : World)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ) (fits : 6 * 6 < 2 ^ 64)
    (point : Fin (left .babyBear .finalHelper +
      (roleVariables .babyBear .finalHelper - left .babyBear .finalHelper)) → BabyBear6)
    (pointFits : (List.ofFn point).length < 2 ^ 64) (advertised : BabyBear6)
    (raw : NativeBabyBearSingleOpening.Responses) (parent : Transcript) (dummy root : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry .finalHelper))
    (widthEq : parameters.width.val = 6) (leftEq : parameters.leftVariables.val = left .babyBear .finalHelper)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear .finalHelper)
    (power : parameters.code.blocks.val = 2 ^ (roleGeometry .finalHelper).height) (quota : parameters.queries.val = 128)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let final := NativeBabyBearColumnChecks.snapshotWord g dummy root (sourceReferenceLog program world dummy)
    let query := NativeBabyBearLookupProjection.helperQuery 0 fits (List.ofFn point) pointFits
    let claim := NativeBabyBearLookupProjection.helperClaim 0 fits advertised
    (NativeBabyBearSingleOpening.queryBytes root query claim).length < TranscriptFrame.lengthLimit →
    (NativeBabyBearSingleOpening.responsesCodec.encode raw).length < TranscriptFrame.lengthLimit →
    (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true →
    (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2.Sublist (run program world).run.2 →
    CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    (∃ nearby, CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth) nearby ∧ hammingDist final nearby ≤ 8) →
    HelperReferenceMismatch program world .finalHelper (Or.inr rfl) dummy root point advertised →
    (∃ input quote, ∃ first : ProgramFirstStreamRead.First program world input,
      parseColumnQuote input = some quote ∧
      CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (quote.field.phase parent.profile).pending.input = false ∧
      NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step parent.profile)
        (OracleProgram.runPrefix first.position program world).run world) ∨
    (∃ position, (selectFinalHelperField parent.profile dummy (OracleProgram.runPrefix position program world).run).elim
      False (fun test => test.passes world)) ∨
    (∃ position, (selectFinalAlternative parent.profile .finalHelper (prepareFinalHelperAlternative parent.profile dummy)
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)) := by
  intro g nodes final query claim queryFits responseFits accepted included safe near mismatch
  obtain ⟨native, position, interpreted, result⟩ := final_helper_parameterized_cases program world parameters fuel query
    claim raw parent dummy root columns built widthEq leftEq blocksEq power quota before encoded validBefore queryFits
    responseFits accepted included
  rcases result with ⟨input, quote, first, rfl, parsed, unseen, receipt⟩ | ⟨quote, selected, _, rootEq, cap, applyCases⟩
  · exact Or.inl ⟨input, quote, first, parsed, unseen, receipt⟩
  have exposure : NativeBabyBearSingleIndexCut.selectColumnQuote OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some quote ∧
      CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2
        (quote.field.phase parent.profile).pending.input = true := by
    obtain ⟨found, decoded, picked⟩ := Option.bind_eq_some_iff.mp selected
    dsimp only at picked
    split at picked
    next eligibility => exact (Option.some.inj picked) ▸ And.intro decoded eligibility.2.2.2
    next => cases picked
  obtain ⟨decoded, seen⟩ := exposure
  let log := columnCheckpoint parent.profile dummy quote (OracleProgram.runPrefix position program world).run.2
  let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
  have wordEq : word = final := by
    have h := single_checkpoint_word_eq_final program world position parent.profile dummy quote g
      ((ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _).trans_lt (by decide)) decoded seen safe
    rwa [rootEq] at h
  have localNear : ∃ nearby, CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth) nearby ∧ hammingDist word nearby ≤ 8 :=
    wordEq ▸ near
  let source := CommonSource.decode (BlockCode.code nodes 8 g.blockWidth : Set _) 8 word
  let front := left .babyBear .finalHelper
  let suffix := roleVariables .babyBear .finalHelper - front
  have geometry : 2 ^ front * (6 + 0) = g.rows := by decide +kernel
  have capacity : 2 ^ suffix ≤ 8 * g.blockWidth := by decide +kernel
  have wrong : advertised ≠ ExtensionQuery.evaluate (front + suffix) point
      (decodedHelperTable (padding := 0) geometry nodes capacity source) := by
    intro equal
    apply mismatch
    have same := helperReferenceTable_eq_of_snapshot .finalHelper (Or.inr rfl) dummy root log
      (sourceReferenceLog program world dummy) wordEq
    rw [← same]
    exact equal
  let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock .finalHelper
  have matrices := helperQuery_check_matrices (padding := 0) fits point pointFits native interpreted
  have wrongNative := helper_mismatch_native_reference (padding := 0) (front := front) (suffix := suffix)
    (by decide +kernel) fits point advertised geometry native matrices nodes (by decide +kernel) capacity source
    (CommonSource.decode_nearby _ _ word localNear).1 cap wrong
  have available := CheckpointAvailability.no_disagreement_of_safe NativeBabyBearColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape _ safe
  rcases applyCases localNear wrongNative available with indexEvent | ⟨earlier, _, fieldEvent⟩
  · exact Or.inr (Or.inr ⟨position, indexEvent⟩)
  · exact Or.inr (Or.inl ⟨earlier, fieldEvent⟩)

open ClosedByteMachine (Instruction State Tape take initialise) in
/-- Expected-work bound for an accepted wrong nearby final-helper evaluation. -/
theorem adaptive_nearby_final_helper_mismatch_probability (code : List Instruction) (publicData : InputIndexedOracle.Input)
    (privateData : Tape → InputIndexedOracle.Input) (attackerFuel : ℕ)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ) (fits : 6 * 6 < 2 ^ 64)
    (point : State → Fin (left .babyBear .finalHelper +
      (roleVariables .babyBear .finalHelper - left .babyBear .finalHelper)) → BabyBear6)
    (pointFits : ∀ s, (List.ofFn (point s)).length < 2 ^ 64) (advertised : State → BabyBear6)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : State → Transcript) (profile dummy : NativeRootMessage.Digest)
    (root : State → NativeRootMessage.Digest) (profiles : ∀ s, (parent s).profile = profile)
    (columns : State → List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry .finalHelper))
    (widthEq : parameters.width.val = 6) (leftEq : parameters.leftVariables.val = left .babyBear .finalHelper)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear .finalHelper)
    (power : parameters.code.blocks.val = 2 ^ (roleGeometry .finalHelper).height) (quota : parameters.queries.val = 128)
    (framed : ∀ s, NativeTranscriptFraming.Framed (parent s)) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let query := fun s => NativeBabyBearLookupProjection.helperQuery 0 fits (List.ofFn (point s)) (pointFits s)
    let claim := fun s => NativeBabyBearLookupProjection.helperClaim 0 fits (advertised s)
    let attacker := take code publicData attackerFuel (initialise code privateData)
    let verify := fun s => verifyFromParameters parameters fuel (query s) (claim s) (raw s) (parent s) (root s) (columns s)
    let program := OracleProgram.bind attacker verify
    (∀ s, (NativeBabyBearSingleOpening.queryBytes (root s) (query s) (claim s)).length < TranscriptFrame.lengthLimit) →
    (∀ s, (NativeBabyBearSingleOpening.responsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit) →
    InputIndexedOracle.law {world | let s := (run attacker world).run.1
      (run program world).run.1 = true ∧
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      (∃ nearby, CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth) nearby ∧
        hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy (root s) (sourceReferenceLog program world dummy)) nearby ≤ 8) ∧
      HelperReferenceMismatch program world .finalHelper (Or.inr rfl) dummy (root s) (point s) (advertised s)} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData +
      (1 / (2 : ENNReal)^153 + 1 / (2 : ENNReal)^139) * (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  intro g nodes query claim attacker verify program queryFits responseFits
  apply (MeasureTheory.measure_mono ?_).trans (NativeBabyBearSingleIndexCut.final_helper_adaptive_receipt_field_or_index_lifetime
    dummy code publicData privateData attackerFuel parameters fuel query claim raw parent profile root columns
    framed queryFits profiles built widthEq responseFits)
  rintro world ⟨accepted, safe, near, wrong⟩
  let state := (run attacker world).run.1
  have success : (run (verify state) world).run.1 = true := by
    simpa only [program, OracleProgram.run_bind, ObservationReplay.run_bind, state] using accepted
  have visible : (run (verify state) world).run.2.Sublist (run program world).run.2 := by
    rw [OracleProgram.run_bind, ObservationReplay.run_bind]
    exact List.sublist_append_right _ _
  obtain ⟨before, encoded, validBefore⟩ := framed state
  rcases nearby_final_helper_failure_128 program world parameters fuel fits (point state) (pointFits state) (advertised state) (raw state)
    (parent state) dummy (root state) (columns state) built widthEq leftEq blocksEq power quota before encoded validBefore (queryFits state)
    (responseFits state) success visible safe near wrong with receipt | events
  · rw [profiles state] at receipt
    exact Or.inl ⟨accepted, receipt⟩
  · rw [profiles state] at events
    exact Or.inr events

open ClosedByteMachine (Instruction State Tape take initialise) in
/-- The same nearby final-helper bound at an arbitrary finite halting time. -/
theorem halted_nearby_final_helper_mismatch_probability (code : List Instruction) (publicData : InputIndexedOracle.Input)
    (privateData : Tape → InputIndexedOracle.Input)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ) (fits : 6 * 6 < 2 ^ 64)
    (point : State → Fin (left .babyBear .finalHelper +
      (roleVariables .babyBear .finalHelper - left .babyBear .finalHelper)) → BabyBear6)
    (pointFits : ∀ s, (List.ofFn (point s)).length < 2 ^ 64) (advertised : State → BabyBear6)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : State → Transcript) (profile dummy : NativeRootMessage.Digest)
    (root : State → NativeRootMessage.Digest) (profiles : ∀ s, (parent s).profile = profile)
    (columns : State → List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry .finalHelper))
    (widthEq : parameters.width.val = 6) (leftEq : parameters.leftVariables.val = left .babyBear .finalHelper)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear .finalHelper)
    (power : parameters.code.blocks.val = 2 ^ (roleGeometry .finalHelper).height) (quota : parameters.queries.val = 128)
    (framed : ∀ s, NativeTranscriptFraming.Framed (parent s)) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let query := fun s => NativeBabyBearLookupProjection.helperQuery 0 fits (List.ofFn (point s)) (pointFits s)
    let claim := fun s => NativeBabyBearLookupProjection.helperClaim 0 fits (advertised s)
    let verify := fun s => verifyFromParameters parameters fuel (query s) (claim s) (raw s) (parent s) (root s) (columns s)
    (∀ s, (NativeBabyBearSingleOpening.queryBytes (root s) (query s) (claim s)).length < TranscriptFrame.lengthLimit) →
    (∀ s, (NativeBabyBearSingleOpening.responsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit) →
    InputIndexedOracle.law {world | ∃ attackerFuel,
      let attacker := take code publicData attackerFuel (initialise code privateData)
      let program := OracleProgram.bind attacker verify
      let s := (run attacker world).run.1
      s.stopped = some .halt ∧
      (run program world).run.1 = true ∧
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      (∃ nearby, CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth) nearby ∧
        hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy (root s) (sourceReferenceLog program world dummy)) nearby ≤ 8) ∧
      HelperReferenceMismatch program world .finalHelper (Or.inr rfl) dummy (root s) (point s) (advertised s)} ≤
      (1 / (2 : ENNReal)^138) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  intro g nodes query claim verify queryFits responseFits
  let test := fun world (packet : State × List NativeTranscript.Observation) =>
    let s := packet.1
    let result := (run (verify s) world).run
    let history := packet.2 ++ result.2
    let cache := (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy history).2
    result.1 = true ∧ CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape cache ∧
      (∃ nearby, CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth) nearby ∧
        hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy (root s) cache.hash.log) nearby ≤ 8) ∧
      advertised s ≠ ExtensionQuery.evaluate _ (point s) (helperReferenceTable .finalHelper (Or.inr rfl) dummy (root s) cache.hash.log)
  simp only [HelperReferenceMismatch, sourceReferenceLog, OracleProgram.run_bind, ObservationReplay.run_bind]
  let W := ClosedByteMachineWork.expectedWork code publicData privateData
  let bound := (1 / (2 : ENNReal)^142) * W + (1 / (2 : ENNReal)^153 + 1 / (2 : ENNReal)^139) * (W + 1)
  apply le_trans (b := bound)
  · apply ClosedByteMachineWork.eventual_halted_handoff_le code publicData privateData test
    intro steps
    simpa only [test, HelperReferenceMismatch, sourceReferenceLog, OracleProgram.run_bind, ObservationReplay.run_bind] using
      adaptive_nearby_final_helper_mismatch_probability code publicData privateData steps parameters fuel fits point
      pointFits advertised raw parent profile dummy root profiles columns built widthEq leftEq blocksEq power quota framed
      queryFits responseFits
  · have one : (1 : ENNReal) ≤ (1 / 4) * W := by
      have scalar : (1 : ENNReal) = (1 / 4) * 4 := by
        have h := congrArg (fun x : NNReal => (x : ENNReal))
          (by norm_num : (1 : NNReal) = (1 / 4) * 4)
        simpa only [ENNReal.coe_mul, ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0), ENNReal.coe_one,
          ENNReal.coe_ofNat] using h
      exact scalar.le.trans (mul_le_mul' le_rfl (ClosedByteMachineWork.four_le_expectedWork code publicData privateData))
    have factor : W + 1 ≤ (1 + 1 / 4) * W := by
      rw [add_mul, one_mul]
      exact add_le_add le_rfl one
    have numeric : 1 / (2 : NNReal)^142 + (1 / (2 : NNReal)^153 + 1 / (2 : NNReal)^139) * (1 + 1 / 4) ≤
        1 / (2 : NNReal)^138 := by rw [← NNReal.coe_le_coe]; norm_num
    have rate : 1 / (2 : ENNReal)^142 + (1 / (2 : ENNReal)^153 + 1 / (2 : ENNReal)^139) * (1 + 1 / 4) ≤
        1 / (2 : ENNReal)^138 := by
      have two : (2 : NNReal) ≠ 0 := by norm_num
      simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_div (pow_ne_zero 142 two),
        ENNReal.coe_div (pow_ne_zero 153 two), ENNReal.coe_div (pow_ne_zero 139 two),
        ENNReal.coe_div (pow_ne_zero 138 two), ENNReal.coe_div (by norm_num : (4 : NNReal) ≠ 0),
        ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat] using ENNReal.coe_le_coe.mpr numeric
    unfold bound
    apply (add_le_add le_rfl (mul_le_mul' le_rfl factor)).trans
    rw [← mul_assoc, ← add_mul]
    exact mul_le_mul' rate le_rfl


open ClosedByteMachine (Instruction State Tape take initialise) in
theorem nearby_final_helper_mismatch_probability (code : List Instruction) (publicData : InputIndexedOracle.Input)
    (privateData : Tape → InputIndexedOracle.Input) (attackerFuel : ℕ)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (fuel : ℕ) (fits : 6 * 6 < 2 ^ 64)
    (point : Fin (left .babyBear .finalHelper +
      (roleVariables .babyBear .finalHelper - left .babyBear .finalHelper)) → BabyBear6)
    (pointFits : (List.ofFn point).length < 2 ^ 64) (advertised : BabyBear6)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : Transcript) (dummy root : NativeRootMessage.Digest)
    (columns : State → List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some (roleGeometry .finalHelper))
    (widthEq : parameters.width.val = 6) (leftEq : parameters.leftVariables.val = left .babyBear .finalHelper)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear .finalHelper)
    (power : parameters.code.blocks.val = 2 ^ (roleGeometry .finalHelper).height) (quota : parameters.queries.val = 128)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry) :
    let g := roleGeometry .finalHelper
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _))
    let query := NativeBabyBearLookupProjection.helperQuery 0 fits (List.ofFn point) pointFits
    let claim := NativeBabyBearLookupProjection.helperClaim 0 fits advertised
    let attacker := take code publicData attackerFuel (initialise code privateData)
    let verify := fun s => verifyFromParameters parameters fuel query claim (raw s) parent root (columns s)
    let program := OracleProgram.bind attacker verify
    (NativeBabyBearSingleOpening.queryBytes root query claim).length < TranscriptFrame.lengthLimit →
    (∀ s, (NativeBabyBearSingleOpening.responsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit) →
    InputIndexedOracle.law {world | (run program world).run.1 = true ∧
      CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 ∧
      (∃ nearby, CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth) nearby ∧
        hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy root (sourceReferenceLog program world dummy)) nearby ≤ 8) ∧
      HelperReferenceMismatch program world .finalHelper (Or.inr rfl) dummy root point advertised} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData +
      (1 / (2 : ENNReal)^153 + 1 / (2 : ENNReal)^139) * (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  intro g nodes query claim attacker verify program queryFits responseFits
  exact adaptive_nearby_final_helper_mismatch_probability code publicData privateData attackerFuel parameters fuel fits
    (fun _ => point) (fun _ => pointFits) (fun _ => advertised) raw (fun _ => parent) parent.profile dummy
    (fun _ => root) (fun _ => rfl) columns built widthEq leftEq blocksEq power quota (fun _ => ⟨before, encoded, validBefore⟩)
    (fun _ => queryFits) responseFits

set_option maxHeartbeats 1200000 in
theorem accepted_helper_failure {A : Type} (program : Program A) (world : World)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (role : NativeBrakedownCalibration.Role)
    (helperRole : role = .helper ∨ role = .finalHelper) (fuel : ℕ)
    (fits : 6 * 6 < 2 ^ 64)
    (point : Fin (left .babyBear role +
      (roleVariables .babyBear role - left .babyBear role)) → BabyBear6)
    (pointFits : (List.ofFn point).length < 2 ^ 64) (advertised : BabyBear6)
    (raw : NativeBabyBearSingleOpening.Responses) (parent : Transcript) (dummy root : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 6)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry) :
    let query := NativeBabyBearLookupProjection.helperQuery 0 fits (List.ofFn point) pointFits
    let claim := NativeBabyBearLookupProjection.helperClaim 0 fits advertised
    (NativeBabyBearSingleOpening.queryBytes root query claim).length < TranscriptFrame.lengthLimit →
    (NativeBabyBearSingleOpening.responsesCodec.encode raw).length < TranscriptFrame.lengthLimit →
    (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true →
    (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2.Sublist
      (run program world).run.2 →
    (CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) →
    HelperReferenceMismatch program world role helperRole dummy root point advertised →
    HelperOpeningFailure program world parent.profile dummy := by
  intro query claim queryFits responseFits accepted included safe mismatch
  have available := CheckpointAvailability.no_disagreement_of_safe
    NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape _ safe
  let g := roleGeometry role
  let blocks := message .babyBear role
  let radius := NativeBrakedownCalibration.radius .babyBear role
  let front := left .babyBear role
  let suffix := roleVariables .babyBear role - front
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  let field := ClosedByteMachineBabyBearFieldWork.singleWireView role context root query claim before
  have roleWidth : NativeBrakedownCalibration.testWidth .babyBear role = 6 := by
    rcases helperRole with rfl | rfl <;> rfl
  obtain ⟨native, state, next, first, nativeQuery, finished, checked, logged, early, quoteOf⟩ :=
    NativeBabyBearSingleIndexCut.accepted_calibrated_quote program world parameters role fuel query claim raw parent
      root columns built (widthEq.trans roleWidth.symm) leftEq blocksEq power quota before encoded validBefore queryFits responseFits accepted included
  by_cases unseen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (field.phase parent.profile).pending.input = false
  · obtain ⟨quote, parsed, same, receipt⟩ := early unseen
    exact Or.inl ⟨_, quote, first, parsed, by rwa [same], receipt⟩
  have seen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (field.phase parent.profile).pending.input = true := by
    cases h : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (field.phase parent.profile).pending.input
    · exact (unseen h).elim
    · rfl
  obtain ⟨quote, fieldEq, rawEq, domainEq, countEq, boundEq, decoded, selected⟩ := quoteOf seen
  have dataRoot : quote.field.data.root = root := by rw [fieldEq]; rfl
  have finishedQuoted : (run (NativeBabyBearSingleOpening.random g fuel
      (NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, parent.profile⟩
        quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed)) world).run.1 =
      .finished state next := by
    rw [fieldEq]
    change (run (NativeBabyBearSingleOpening.random g fuel
      (NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany before, parent.profile⟩ context root
        (NativeBabyBearBatchRoot.wireQuery query) (NativeBabyBearBatchRoot.wireRow claim))) world).run.1 = _
    have parentEq : (⟨TranscriptFrame.encodeMany before, parent.profile⟩ : Transcript) = parent := by
      cases parent
      simp_all
    rw [parentEq]
    simpa only [NativeGoldPcsBinding.appendBound, ← ClosedByteMachineBabyBearFieldWork.single_queryBytes_wire,
      bindQuery] using finished
  obtain ⟨selectedQuote, count, _, _, seenQuote⟩ :=
    NativeBabyBearSingleIndexCut.selectCalibratedColumn_sound OracleProgramMachine.step parent.profile
      (OracleProgram.runPrefix first.position program world).run quote role selected
  let log := columnCheckpoint parent.profile dummy quote (OracleProgram.runPrefix first.position program world).run.2
  let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
  let code := BlockCode.code domain blocks g.blockWidth
  let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
  let final := NativeBabyBearColumnChecks.snapshotWord g dummy root (sourceReferenceLog program world dummy)
  have wordEq : word = final := by
    have heightFits : g.height < 64 := (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role).trans_lt (by decide)
    have same := single_checkpoint_word_eq_final program world first.position parent.profile dummy quote g heightFits
      selectedQuote seenQuote safe
    rwa [dataRoot] at same
  by_cases near : ∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius
  · have capacity : 2 ^ suffix ≤ blocks * g.blockWidth := by
      rcases helperRole with rfl | rfl <;> decide +kernel
    have rowCount : 2 ^ front * 6 = g.rows := by
      rcases helperRole with rfl | rfl <;> decide +kernel
    let evaluate := fun (committed : Fin (2 ^ g.height) → Fin g.rows → Fin g.blockWidth → BabyBear) =>
      ExtensionQuery.evaluate (front + suffix) point
        (fun cell => PaddedExtension.decode (padding := 0) babyBearBasis
          (SubclaimSourceLayout.source (extractSourceTable domain capacity
            (splitCodedWord rowCount (CommonSource.decode
              (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius committed))) cell))
    have wrong : advertised ≠ evaluate word := fun matched => mismatch (matched.trans (congrArg evaluate wordEq))
    generalize hw : NativeBrakedownCalibration.testWidth .babyBear role = w at native nativeQuery checked logged decoded
    rw [roleWidth] at hw
    subst w
    have matrices := helperQuery_check_matrices (padding := 0) fits point pointFits native nativeQuery
    let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role
    let _ : NeZero blocks := ⟨by rcases helperRole with rfl | rfl <;> decide +kernel⟩
    obtain ⟨responses, _, prepared, _, _, _, cap⟩ :=
      accepted_nearby_helper_bound (padding := 0) (front := front) (suffix := suffix) g blocks
        (by rcases helperRole with rfl | rfl <;> decide +kernel) (by rcases helperRole with rfl | rfl <;> decide +kernel) (by rcases helperRole with rfl | rfl <;> decide +kernel) (by rcases helperRole with rfl | rfl <;> decide +kernel) fits point advertised
        native matrices raw _ next parameters.queries parameters.code.blocks dummy root columns world log
        checked (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role) (by rcases helperRole with rfl | rfl <;> decide +kernel) radius near wrong
    apply Or.inr
    apply Or.inr
    apply Or.inr
    refine ⟨first.position, ?_⟩
    rcases helperRole with rfl | rfl <;>
      apply NativeBabyBearSingleIndexCut.sparseColumnEventAt_of_call program world parent.profile dummy first.position
        quote _ selected native claim decoded fuel state next columns finishedQuoted
        (by rw [rawEq]; exact boundEq.symm)
    all_goals first
      | exact available
      | rw [rawEq, countEq, domainEq, dataRoot]; exact checked
      | rw [rawEq, countEq, domainEq, dataRoot]; exact logged
      | rw [rawEq, dataRoot]; exact ⟨responses, prepared, cap⟩
  · let request := ClosedByteMachineBabyBearFieldWork.singleRequest parent.profile quote.field role
    have countSize : g.randomCount.val = NativeBrakedownCalibration.testWidth .babyBear role * g.rows := by
      cases role <;> decide +kernel
    have phaseEq : quote.field.phase parent.profile = NativePrimeRequest.phase NativeFields.babyBearModulus
        request.parent .vector NativeBabyBearSingleFieldInput.label g.randomCount := by
      change NativePrimeRequest.phase _ _ .vector _ quote.field.count = _
      rw [count]
      rfl
    have matrix := NativeBabyBearBatchRandomLaw.finished_matrix_at_label g _ fuel request.parent
      NativeBabyBearSingleFieldInput.label world countSize state next finishedQuoted
    let reference : ClosedByteMachineBabyBearFieldWork.View :=
      ⟨g, role, ClosedByteMachineBabyBearFieldWork.roleGeometry_height role,
        ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role,
        ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role, request.parent, request.root,
        sourceReferenceLog program world dummy, NativeBabyBearSingleFieldInput.label⟩
    let sampled : Fin reference.width → Fin g.rows → BabyBear := fun lane row =>
      NativeBabyBearColumnChecks.view (state.values.map fun value : ℕ =>
        NativeFieldRepresentation.babyOfValue (value : BabyBear)) (lane.val * g.rows + row.val)
    by_cases close : reference.matrixClose dummy sampled
    · have valid := ClosedByteMachineBabyBearFieldWork.singleWireView_frames_valid role context root query claim
        before validBefore queryFits
      have quoteValid : ∀ entry ∈ quote.field.frames, TranscriptFrame.Valid entry := by rwa [fieldEq]
      have positive : 0 < quote.field.count.val := by
        rw [count]
        cases role <;> decide +kernel
      have seenRequest : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
          request.key = true := by
        rw [phaseEq] at seenQuote
        exact seenQuote
      have far : reference.far dummy := by
        change ¬ ∃ source, CommonSource.RowsIn code source ∧
          hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
            (sourceReferenceLog program world dummy)) source ≤ radius
        rw [dataRoot]
        change ¬ ∃ source, CommonSource.RowsIn code source ∧ hammingDist final source ≤ radius
        rwa [← wordEq]
      obtain ⟨earlier, _, charged⟩ := single_field_event_of_final_word program world role dummy parent.profile
        quote.field count positive quoteValid fuel state next _ first safe finishedQuoted seenRequest far close
      exact Or.inr (Or.inl ⟨earlier.position, charged⟩)
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      refine ⟨first.position, ?_⟩
      apply NativeBabyBearSingleIndexCut.columnEventAt_of_call program world parent.profile dummy first.position
        quote role selected native claim fuel state next columns finishedQuoted
        (by rw [rawEq]; exact boundEq.symm)
      · rw [rawEq, countEq, domainEq, dataRoot]
        exact checked
      · rw [rawEq, countEq, domainEq, dataRoot]
        exact logged
      · exact available
      · rw [phaseEq, matrix]
        change ¬ ∀ lane, Code.distFromCode (StructuredOpening.combine (sampled lane)
          (NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root log))
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius
        rw [dataRoot]
        change ¬ ∀ lane, Code.distFromCode (StructuredOpening.combine (sampled lane) word)
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius
        rw [wordEq]
        intro lanes
        apply close
        unfold ClosedByteMachineBabyBearFieldWork.View.matrixClose
        change ∀ lane, Code.distFromCode (StructuredOpening.combine (sampled lane)
          (NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root (sourceReferenceLog program world dummy)))
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius
        rwa [dataRoot]

set_option maxHeartbeats 1200000 in
/-- An accepted false packed linear opening enters the existing single
opening events, covering nearby and far snapshots and early index reads. -/
theorem accepted_packed_linear_failure {A : Type} (program : Program A) (world : World)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (role : NativeBrakedownCalibration.Role)
    (sourceRole : role = .source ∨ role = .finalSource) (fuel : ℕ)
    (query : RawQuery) (claim : Row)
    (packed : PackedSumcheckSubclaim.Query BabyBear 8
      (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)))
    (matrices : ∀ native : List (QueryPair 8),
      query.val.mapM (NativeBabyBearColumnChecks.interpretPair 8) = some native →
      native.map queryPairValue = packed.toList)
    (raw : NativeBabyBearSingleOpening.Responses) (parent : Transcript) (dummy root : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = 8)
    (leftEq : parameters.leftVariables.val = left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry) :
    (NativeBabyBearSingleOpening.queryBytes root query claim).length < TranscriptFrame.lengthLimit →
    (NativeBabyBearSingleOpening.responsesCodec.encode raw).length < TranscriptFrame.lengthLimit →
    (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true →
    (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2.Sublist
      (run program world).run.2 →
    (CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) →
    List.ofFn (packed.fold (fun cell lane =>
      sourceReferenceTable role sourceRole dummy root (sourceReferenceLog program world dummy)
        (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell)))) ≠ claim.val.map babyValue →
    HelperOpeningFailure program world parent.profile dummy := by
  intro queryFits responseFits accepted included safe mismatch
  have available := CheckpointAvailability.no_disagreement_of_safe
    NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape _ safe
  let g := roleGeometry role
  let blocks := message .babyBear role
  let radius := NativeBrakedownCalibration.radius .babyBear role
  let front := left .babyBear role
  let suffix := roleVariables .babyBear role - front
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  let field := ClosedByteMachineBabyBearFieldWork.singleWireView role context root query claim before
  have roleWidth : NativeBrakedownCalibration.testWidth .babyBear role = 8 := by
    rcases sourceRole with rfl | rfl <;> rfl
  obtain ⟨native, state, next, first, nativeQuery, finished, checked, logged, early, quoteOf⟩ :=
    NativeBabyBearSingleIndexCut.accepted_calibrated_quote program world parameters role fuel query claim raw parent
      root columns built (widthEq.trans roleWidth.symm) leftEq blocksEq power quota before encoded validBefore queryFits responseFits accepted included
  by_cases unseen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (field.phase parent.profile).pending.input = false
  · obtain ⟨quote, parsed, same, receipt⟩ := early unseen
    exact Or.inl ⟨_, quote, first, parsed, by rwa [same], receipt⟩
  have seen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (field.phase parent.profile).pending.input = true := by
    cases h : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (field.phase parent.profile).pending.input
    · exact (unseen h).elim
    · rfl
  obtain ⟨quote, fieldEq, rawEq, domainEq, countEq, boundEq, decoded, selected⟩ := quoteOf seen
  have dataRoot : quote.field.data.root = root := by rw [fieldEq]; rfl
  have finishedQuoted : (run (NativeBabyBearSingleOpening.random g fuel
      (NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, parent.profile⟩
        quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed)) world).run.1 =
      .finished state next := by
    rw [fieldEq]
    change (run (NativeBabyBearSingleOpening.random g fuel
      (NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany before, parent.profile⟩ context root
        (NativeBabyBearBatchRoot.wireQuery query) (NativeBabyBearBatchRoot.wireRow claim))) world).run.1 = _
    have parentEq : (⟨TranscriptFrame.encodeMany before, parent.profile⟩ : Transcript) = parent := by
      cases parent
      simp_all
    rw [parentEq]
    simpa only [NativeGoldPcsBinding.appendBound, ← ClosedByteMachineBabyBearFieldWork.single_queryBytes_wire,
      bindQuery] using finished
  obtain ⟨selectedQuote, count, _, _, seenQuote⟩ :=
    NativeBabyBearSingleIndexCut.selectCalibratedColumn_sound OracleProgramMachine.step parent.profile
      (OracleProgram.runPrefix first.position program world).run quote role selected
  let log := columnCheckpoint parent.profile dummy quote (OracleProgram.runPrefix first.position program world).run.2
  let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role))
  let code := BlockCode.code domain blocks g.blockWidth
  let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
  let final := NativeBabyBearColumnChecks.snapshotWord g dummy root (sourceReferenceLog program world dummy)
  have wordEq : word = final := by
    have heightFits : g.height < 64 := (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role).trans_lt (by decide)
    have same := single_checkpoint_word_eq_final program world first.position parent.profile dummy quote g heightFits
      selectedQuote seenQuote safe
    rwa [dataRoot] at same
  by_cases near : ∃ nearby, CommonSource.RowsIn code nearby ∧ hammingDist word nearby ≤ radius
  · have capacity : 2 ^ suffix ≤ blocks * g.blockWidth := by
      rcases sourceRole with rfl | rfl <;> decide +kernel
    have rowCount : 2 ^ front * 8 = g.rows := by
      rcases sourceRole with rfl | rfl <;> decide +kernel
    let evaluate := fun committed =>
      List.ofFn (packed.fold (SubclaimSourceLayout.source
        (extractSourceTable domain capacity (splitCodedWord rowCount (CommonSource.decode
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius committed)))))
    have matchedTable :
        (fun cell lane => sourceReferenceTable role sourceRole dummy root (sourceReferenceLog program world dummy)
          (LookupSourceFlattening.split.symm ((FlatMatrixFold.index 3).symm lane, cell))) =
        SubclaimSourceLayout.source (extractSourceTable domain capacity
          (splitCodedWord rowCount (CommonSource.decode
            (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) radius final))) := by
      funext cell lane
      unfold sourceReferenceTable decodedSourceTable LookupSourceFlattening.flatten
      rw [Equiv.apply_symm_apply]
      have laneEq : (ExtensionQuery.nativeLanes (show 6 + 2 = 2 ^ 3 by decide)).symm
          ((FlatMatrixFold.index 3).symm lane) = lane := by simp [ExtensionQuery.nativeLanes]
      rw [laneEq]
    have wrong : evaluate word ≠ claim.val.map babyValue := by
      rw [wordEq]
      intro equal
      exact mismatch ((congrArg (fun table => List.ofFn (packed.fold table)) matchedTable).trans equal)
    generalize hw : NativeBrakedownCalibration.testWidth .babyBear role = w at native nativeQuery checked logged decoded
    rw [roleWidth] at hw
    subst w
    let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role
    let _ : NeZero blocks := ⟨by rcases sourceRole with rfl | rfl <;> decide +kernel⟩
    obtain ⟨responses, _, prepared, _, _, _, cap⟩ :=
      accepted_nearby_packed_linear_bound (front := front) (suffix := suffix) g blocks
        (by rcases sourceRole with rfl | rfl <;> decide +kernel) rowCount
        (by rcases sourceRole with rfl | rfl <;> decide +kernel) native packed (matrices native nativeQuery)
        claim raw _ next parameters.queries parameters.code.blocks dummy root columns world log
        checked (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role) capacity radius near wrong
    apply Or.inr
    apply Or.inr
    apply Or.inr
    refine ⟨first.position, ?_⟩
    rcases sourceRole with rfl | rfl <;>
      apply NativeBabyBearSingleIndexCut.sparseColumnEventAt_of_call program world parent.profile dummy first.position
        quote _ selected native claim decoded fuel state next columns finishedQuoted
        (by rw [rawEq]; exact boundEq.symm)
    all_goals first
      | exact available
      | rw [rawEq, countEq, domainEq, dataRoot]; exact checked
      | rw [rawEq, countEq, domainEq, dataRoot]; exact logged
      | rw [rawEq, dataRoot]; exact ⟨responses, prepared, cap⟩
  · let request := ClosedByteMachineBabyBearFieldWork.singleRequest parent.profile quote.field role
    have countSize : g.randomCount.val = NativeBrakedownCalibration.testWidth .babyBear role * g.rows := by
      cases role <;> decide +kernel
    have phaseEq : quote.field.phase parent.profile = NativePrimeRequest.phase NativeFields.babyBearModulus
        request.parent .vector NativeBabyBearSingleFieldInput.label g.randomCount := by
      change NativePrimeRequest.phase _ _ .vector _ quote.field.count = _
      rw [count]
      rfl
    have matrix := NativeBabyBearBatchRandomLaw.finished_matrix_at_label g _ fuel request.parent
      NativeBabyBearSingleFieldInput.label world countSize state next finishedQuoted
    let reference : ClosedByteMachineBabyBearFieldWork.View :=
      ⟨g, role, ClosedByteMachineBabyBearFieldWork.roleGeometry_height role,
        ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role,
        ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role, request.parent, request.root,
        sourceReferenceLog program world dummy, NativeBabyBearSingleFieldInput.label⟩
    let sampled : Fin reference.width → Fin g.rows → BabyBear := fun lane row =>
      NativeBabyBearColumnChecks.view (state.values.map fun value : ℕ =>
        NativeFieldRepresentation.babyOfValue (value : BabyBear)) (lane.val * g.rows + row.val)
    by_cases close : reference.matrixClose dummy sampled
    · have valid := ClosedByteMachineBabyBearFieldWork.singleWireView_frames_valid role context root query claim
        before validBefore queryFits
      have quoteValid : ∀ entry ∈ quote.field.frames, TranscriptFrame.Valid entry := by rwa [fieldEq]
      have positive : 0 < quote.field.count.val := by
        rw [count]
        cases role <;> decide +kernel
      have seenRequest : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
          request.key = true := by
        rw [phaseEq] at seenQuote
        exact seenQuote
      have far : reference.far dummy := by
        change ¬ ∃ source, CommonSource.RowsIn code source ∧
          hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root
            (sourceReferenceLog program world dummy)) source ≤ radius
        rw [dataRoot]
        change ¬ ∃ source, CommonSource.RowsIn code source ∧ hammingDist final source ≤ radius
        rwa [← wordEq]
      obtain ⟨earlier, _, charged⟩ := single_field_event_of_final_word program world role dummy parent.profile
        quote.field count positive quoteValid fuel state next _ first safe finishedQuoted seenRequest far close
      exact Or.inr (Or.inl ⟨earlier.position, charged⟩)
    · apply Or.inr
      apply Or.inr
      apply Or.inl
      refine ⟨first.position, ?_⟩
      apply NativeBabyBearSingleIndexCut.columnEventAt_of_call program world parent.profile dummy first.position
        quote role selected native claim fuel state next columns finishedQuoted
        (by rw [rawEq]; exact boundEq.symm)
      · rw [rawEq, countEq, domainEq, dataRoot]
        exact checked
      · rw [rawEq, countEq, domainEq, dataRoot]
        exact logged
      · exact available
      · rw [phaseEq, matrix]
        change ¬ ∀ lane, Code.distFromCode (StructuredOpening.combine (sampled lane)
          (NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root log))
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius
        rw [dataRoot]
        change ¬ ∀ lane, Code.distFromCode (StructuredOpening.combine (sampled lane) word)
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius
        rw [wordEq]
        intro lanes
        apply close
        unfold ClosedByteMachineBabyBearFieldWork.View.matrixClose
        change ∀ lane, Code.distFromCode (StructuredOpening.combine (sampled lane)
          (NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root (sourceReferenceLog program world dummy)))
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) ≤ radius
        rwa [dataRoot]

set_option maxHeartbeats 550000 in
/-- On the earlier-field branch, every accepted far-source batch yields
either a field-proximity charge or a sparse column charge. -/
theorem accepted_far_source_events {A : Type} (program : Program A) (world : InputIndexedOracle.World)
    (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role) (fuel : ℕ)
    (queries : BatchQueries) (claims : BatchClaims) (raw : NativeBabyBearColumnChecks.RawBatchResponses)
    (parent : Transcript) (root dummy : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column)
    (calibrated : SourceBatchCalibration role parameters)
    (roleWidth : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : (NativeBabyBearBatchRoot.frame (InputIndexedOracle.sha512 world (contextInput parameters))
      root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world).run.1 = true)
    (included : (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns)
      world).run.2.Sublist (run program world).run.2)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2)
    (far : ¬sourceWordNear role dummy root (sourceReferenceLog program world dummy))
    (state : NativeFieldVector.State) (returned : Transcript)
    (index : ProgramFirstStreamRead.First program world (NativePrequeryIndexLaw.requestInput
      (NativeBabyBearColumnChecks.bindBatchResponses returned raw) NativeGoldPcsColumns.label
      parameters.code.blocks parameters.queries)) :
    let g := roleGeometry role
    let context := InputIndexedOracle.sha512 world (contextInput parameters)
    let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
    (run (NativeBabyBearColumnChecks.batchRandom g fuel bound) world).run.1 = .finished state returned →
    CausalStreamExposure.seen (OracleProgram.runPrefix index.position program world).run.2
      (NativeBabyBearBatchRandomLaw.phase g bound).pending.input = true →
    (∃ fieldPosition < index.position, event dummy OracleProgramMachine.step
      (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest parent.profile)))
      (OracleProgram.runPrefix fieldPosition program world).run world) ∨
      NativeBabyBearBatchIndexKey.sparseEventAt program parent.profile dummy role index.position world := by
  intro g context bound finished seen
  have available := CheckpointAvailability.no_disagreement_of_safe NativeBabyBearColumnAuthentication.encoding
    dummy NativeMerkleShapeFamily.shape _ safe
  obtain ⟨_, _, groups, actualState, actualNext, responses, _, first, _, _, _, _, normalized, sampled,
    _, _, witness⟩ :=
    NativeBabyBearBatchIndexKey.accepted_calibrated_batch_event program world parameters role fuel queries claims raw
      parent root dummy columns calibrated.built roleWidth calibrated.dimensions calibrated.leftVars calibrated.blocks
      calibrated.domain calibrated.quota before encoded validBefore batchFits responseFits accepted included available
  obtain ⟨sameState, sameNext⟩ := NativeFieldVector.Status.finished.inj (sampled.symm.trans finished)
  subst actualState
  subst actualNext
  have samePosition := first.position_unique index
  have beforeField := seen
  rw [← samePosition] at beforeField
  obtain ⟨quote, binding, rawEq, selected, charge⟩ := witness beforeField
  let reference : ClosedByteMachineBabyBearFieldWork.View :=
    ⟨g, role, ClosedByteMachineBabyBearFieldWork.roleGeometry_height role,
      ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role,
      ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role, bound, root,
      sourceReferenceLog program world dummy, NativeTranscript.utf8 "mw batch random linear test"⟩
  let matrix : Fin reference.width → Fin g.rows → BabyBear := fun lane row =>
    NativeBabyBearColumnChecks.view responses.random (lane.val * g.rows + row.val)
  have normalizedEq := (NativeBabyBearColumnChecks.prepareResponses_spec _ _ _ _ _ _ _ _ _ normalized).2.2.2.2.2
  by_cases close : reference.matrixClose dummy matrix
  · left
    have valid := NativeBabyBearBatchRoot.receiptIndexFrames_valid g context root queries claims before validBefore
      batchFits raw responseFits parameters.code.blocks parameters.queries world state.phase.consumed
    have weights : responses.random = state.values.map (fun (value : ℕ) =>
        NativeFieldRepresentation.babyOfValue (value : BabyBear)) :=
      congrArg NativeBabyBearColumnChecks.Responses.random normalizedEq
    have closeExact := close
    unfold matrix at closeExact
    rw [weights] at closeExact
    obtain ⟨field, earlier, priced⟩ := batch_field_event_of_final_word program world role dummy context root
      queries claims parent before encoded (fun entry member => valid entry (List.mem_append_left _ member))
      fuel state returned _ index safe finished seen far closeExact
    exact ⟨field.position, earlier, priced⟩
  · right
    rw [← samePosition]
    apply charge
    apply Or.inr
    have rootEq : quote.binding.2.1 = root := by rw [binding]
    have farLane : ∃ lane : Fin reference.width, (reference.radius : ℕ∞) <
        Code.distFromCode (StructuredOpening.combine (matrix lane)
          (NativeBabyBearColumnChecks.snapshotWord g dummy root reference.log))
          (reference.code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → BabyBear)) := by
      unfold ClosedByteMachineBabyBearFieldWork.View.matrixClose at close
      push Not at close
      exact close
    obtain ⟨lane, distant⟩ := farLane
    let laneAt : Fin parameters.width.val := ⟨lane.val, by rw [roleWidth]; exact lane.isLt⟩
    let encodedTest (packet : NativeBabyBearColumnChecks.RawBatchResponses) :=
      NativeBabyBearColumnChecks.encodeResponses g.height g.columns parameters.code.messageBlocks.val
        g.blockWidth parameters.width.val packet.1.val
    have testRaw := congrArg NativeBabyBearColumnChecks.Responses.test normalizedEq
    dsimp only at testRaw
    have test : responses.test = encodedTest quote.raw := testRaw.trans (congrArg encodedTest rawEq.symm)
    have cap := selected_far_lane_cap program world first.position role quote dummy selected safe
      parameters.width.val parameters.code.messageBlocks.val calibrated.blocks responses laneAt test
    have distantAt := cap (by rw [rootEq]; exact distant)
    rw [rootEq] at distantAt
    exact distantAt


/-- An accepted terminal mismatch yields the early receipt, field proximity,
or sparse batch event from the actual implicated call. -/
theorem checkJob_source_failure_cases {A : Type} (program : Program A)
    (role : NativeBrakedownCalibration.Role) (sourceRole : role = .source ∨ role = .finalSource)
    (dummy : NativeRootMessage.Digest) (projection : ScalarProjection 8)
    (point : Fin (3 + (left .babyBear role + (roleVariables .babyBear role - left .babyBear role))) → BabyBear6)
    (projected : scalarProjection 2 (by decide +kernel)
      (left .babyBear role + (roleVariables .babyBear role - left .babyBear role)) (List.ofFn point) = some projection)
    (job : Job) (helper sum identity : BabyBear6)
    (state : NativeDeferredOpeningBatch.State) (parameters : ℕ → BatchParameters) (fuel : ℕ)
    (requests : NativePrefixCodec.Vector NativeLookupRequestWire.Request) (query : RawQuery)
    (queryEq : projection.query = query)
    (values : NativePrefixCodec.Vector Row) (openings : List SourceOpening)
    (request : NativeLookupRequestWire.Request) (registered : request ∈ requests.val)
    (slots : job.sourceSlots = request.sourceSlots.val)
    (framesFit : LookupClaimFramesFit query values) (framed : NativeTranscriptFraming.Framed state.parent)
    (world : InputIndexedOracle.World) (next : Transcript) (after : SourceProgress)
    (coherent : SourceContextCoherent parameters world state)
    (collected : (run (collectSourceClaims state parameters requests query values) world).run.1 = some after)
    (batchFits : SourceFramesFit after.state openings)
    (opened : (run (verifyLookupSources state parameters fuel requests query values openings) world).run.1 = some next)
    (accepted : checkJob 2 projection (List.ofFn point) values.val job helper sum identity = true)
    (wrong : let log := (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program world).run.2).2.hash.log
      terminalValue (List.ofFn point) job (job.sourceSlots.map
        (registrySourceValue role sourceRole dummy log point state)) helper ≠ some identity)
    (calibrated : ∀ slot < state.sources.val.length, SourceBatchCalibration role (parameters slot))
    (included : (run (verifyLookupSources state parameters fuel requests query values openings) world).run.2.Sublist
      (run program world).run.2)
    (safe : CheckpointCollision.Safe NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2) :
    ∃ (params : BatchParameters) (raw : NativeBabyBearColumnChecks.RawBatchResponses)
      (returned : Transcript)
      (first : ProgramFirstStreamRead.First program world (NativePrequeryIndexLaw.requestInput
        (NativeBabyBearColumnChecks.bindBatchResponses returned raw) NativeGoldPcsColumns.label
        params.code.blocks params.queries)),
      (∃ quote : NativeBabyBearBatchIndexKey.Quote,
        NativeBabyBearBatchIndexKey.parse (NativePrequeryIndexLaw.requestInput
          (NativeBabyBearColumnChecks.bindBatchResponses returned raw) NativeGoldPcsColumns.label
          params.code.blocks params.queries) = some quote ∧
        CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2 quote.fieldKey = false ∧
        NativeBabyBearBatchRoot.receiptQuoteEvent
          (NativeBabyBearBatchRoot.selectAnyReceiptQuote OracleProgramMachine.step state.parent.profile)
          (OracleProgram.runPrefix first.position program world).run world) ∨
      (∃ fieldPosition < first.position, event dummy OracleProgramMachine.step
        (fromRequest dummy (verifierCandidateUsing (decodeOpeningFieldRequest state.parent.profile)))
        (OracleProgram.runPrefix fieldPosition program world).run world) ∨
      NativeBabyBearBatchIndexKey.sparseEventAt program state.parent.profile dummy role first.position world := by
  obtain ⟨slot, key, claim, batchOrdinal, opening, queries, claims, before, _, _, _, mismatch, contextEq,
    root, atOpening, gotQueries, gotClaims, beforeFramed, profileEq, verified, logged, checked, ordinal, interpreted, atQuery, atClaim, matrixQuery⟩ :=
    checkJob_source_mismatch_final_word program role sourceRole dummy projection point job helper sum identity
      state parameters fuel requests query values openings request registered slots framesFit framed world next after
      coherent collected batchFits opened accepted wrong
  let group := (usedGroups after.state).get batchOrdinal
  let representative := NativeSourceRegistry.representative after.state.sources group
  let params := parameters representative.val
  have sameSources := NativeBabyBearBatchTranscript.collectSourceClaims_sources state parameters
    requests query values after world collected
  have calibration : SourceBatchCalibration role params :=
    calibrated representative.val (by simpa only [sameSources] using representative.isLt)
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let context := InputIndexedOracle.sha512 world (contextInput params)
  let bound := NativeBabyBearColumnChecks.bindBatchQueries before context key.2 queries claims
  have built := calibration.built
  have widthEq := calibration.width
  have varsEq := calibration.dimensions
  have leftEq := calibration.leftVars
  have blocksEq := calibration.blocks
  have power := calibration.domain
  have quota := calibration.quota
  obtain ⟨beforeFrames, encoded, validBefore⟩ := beforeFramed
  obtain ⟨queryFits, responseFits⟩ := batchFits group queries claims opening
    (List.mem_of_getElem? atOpening) gotQueries gotClaims
  have boundClaimFits := queryFits context
  rw [root] at boundClaimFits
  obtain ⟨native, fieldState, returned, first, valid, actual, finished, charge⟩ :=
    accepted_source_batch_against_final_word program world params role sourceRole fuel queries claims opening.responses
      before key.2 dummy opening.columns built widthEq varsEq leftEq blocksEq power quota beforeFrames encoded validBefore
      boundClaimFits responseFits verified (logged.trans included) safe
  refine ⟨params, opening.responses, returned, first, ?_⟩
  rw [← profileEq]
  have roleWidth : params.width.val = NativeBrakedownCalibration.testWidth .babyBear role := by
    rw [widthEq]
    rcases sourceRole with rfl | rfl <;> rfl
  by_cases seen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (NativeBabyBearBatchRandomLaw.phase g bound).pending.input = true
  · by_cases close : sourceWordNear role dummy key.2 (sourceReferenceLog program world dummy)
    · refine Or.inr (Or.inr ?_)
      generalize hw : params.width.val = width at checked ordinal interpreted atQuery atClaim matrixQuery
      rw [widthEq] at hw
      subst width
      have same : native = checked := Option.some.inj (actual.symm.trans interpreted)
      subst native
      have matrices := (NativeBabyBearLookupProjection.scalarProjection_sourceQuery
        (padding := 2) (c := 3) (by decide) (by decide +kernel) point projection projected).1
      rw [queryEq, NativeBabyBearLookupProjection.fieldPairs, matrixQuery, Option.map_some] at matrices
      exact charge seen point projection ordinal claim projected atClaim (Option.some.inj matrices) close mismatch
    · exact Or.inr (accepted_far_source_events program world params role fuel queries claims opening.responses
        before key.2 dummy opening.columns calibration roleWidth beforeFrames encoded validBefore
        boundClaimFits responseFits verified (logged.trans included) safe close fieldState returned first finished seen)
  · have unseen := Bool.eq_false_iff.mpr seen
    obtain ⟨quote, parsed, fieldEq⟩ := NativeBabyBearBatchIndexKey.parse_of_finished_batch
      fuel context key.2 queries claims before beforeFrames encoded opening.responses params.code.blocks
      params.queries world fieldState returned finished valid validBefore boundClaimFits responseFits
    refine Or.inl ⟨quote, parsed, ?_, ?_⟩
    · rw [fieldEq]
      exact unseen
    · exact NativeBabyBearBatchRoot.decodedReceiptEvent_of_finished_random OracleProgramMachine.step _ g
        (NativeBabyBearBatchRandomLaw.role_receipt_samples NativeGoldBlockCode.description params g built role roleWidth)
        fuel context key.2 queries claims before beforeFrames encoded opening.responses params.code.blocks params.queries
        world fieldState returned finished first.selected unseen
        (NativeBabyBearBatchRoot.receiptIndexFrames_valid g context key.2 queries claims beforeFrames validBefore
          boundClaimFits opening.responses responseFits params.code.blocks params.queries world fieldState.phase.consumed)


end

/-- Consume exactly one sum/reciprocal pair and one helper per job. -/
def checkJobs (padding : ℕ) (projection : ScalarProjection (6 + padding)) (point : List BabyBear6)
    (values : List Row) : List Job → List BabyBear6 → List BabyBear6 → Bool
  | [], [], [] => true
  | job :: jobs, helper :: helpers, sum :: identity :: expected =>
    checkJob padding projection point values job helper sum identity &&
      checkJobs padding projection point values jobs helpers expected
  | _, _, _ => false

theorem checkJobs_count (padding : ℕ) (projection : ScalarProjection (6 + padding)) (point : List BabyBear6)
    (values : List Row) (jobs : List Job) (helpers expected : List BabyBear6)
    (accepted : checkJobs padding projection point values jobs helpers expected = true) :
    jobs.length = helpers.length ∧ expected.length = 2 * jobs.length := by
  induction jobs generalizing helpers expected with
  | nil => cases helpers <;> cases expected <;> simp [checkJobs] at accepted ⊢
  | cons job jobs ih =>
    cases helpers with
    | nil => contradiction
    | cons helper helpers =>
      cases expected with
      | nil => contradiction
      | cons sum rest =>
        cases rest with
        | nil => contradiction
        | cons identity expected =>
          have tail := ih helpers expected (Bool.and_eq_true_iff.mp accepted).2
          simp only [List.length_cons]
          omega

theorem checkJobs_at (padding : ℕ) (projection : ScalarProjection (6 + padding)) (point : List BabyBear6)
    (values : List Row) (jobs : List Job) (helpers expected : List BabyBear6)
    (accepted : checkJobs padding projection point values jobs helpers expected = true)
    (index : ℕ) (job : Job) (helper sum identity : BabyBear6)
    (atJob : jobs[index]? = some job) (atHelper : helpers[index]? = some helper)
    (atSum : expected[2 * index]? = some sum) (atIdentity : expected[2 * index + 1]? = some identity) :
    checkJob padding projection point values job helper sum identity = true := by
  induction index generalizing jobs helpers expected with
  | zero =>
    cases jobs with
    | nil => contradiction
    | cons first jobs =>
      cases helpers with
      | nil => contradiction
      | cons value helpers =>
        cases expected with
        | nil => contradiction
        | cons claim rest =>
          cases rest with
          | nil => contradiction
          | cons other expected =>
            cases Option.some.inj atJob
            cases Option.some.inj atHelper
            cases Option.some.inj atSum
            cases Option.some.inj atIdentity
            exact (Bool.and_eq_true_iff.mp accepted).1
  | succ index ih =>
    cases jobs with
    | nil => contradiction
    | cons first jobs =>
      cases helpers with
      | nil => contradiction
      | cons value helpers =>
        cases expected with
        | nil => contradiction
        | cons claim rest =>
          cases rest with
          | nil => contradiction
          | cons other expected =>
            refine ih jobs helpers expected (Bool.and_eq_true_iff.mp accepted).2 atJob atHelper ?_ ?_
            · rw [show 2 * (index + 1) = (2 * index + 1) + 1 by omega] at atSum
              exact atSum
            · rw [show 2 * (index + 1) + 1 = (2 * index + 1 + 1) + 1 by omega] at atIdentity
              exact atIdentity

inductive CheckedClaims (padding : ℕ) (projection : ScalarProjection (6 + padding))
    (point : List BabyBear6) (values : List Row) : List Job → List BabyBear6 → List BabyBear6 → Prop
  | nil : CheckedClaims padding projection point values [] [] []
  | cons {job jobs helper helpers sum identity expected sources}
      (matched : sum = helper)
      (decoded : sourceElements padding projection values job.sourceSlots = some sources)
      (verified : terminalValue point job sources helper = some identity)
      (rest : CheckedClaims padding projection point values jobs helpers expected) :
      CheckedClaims padding projection point values (job :: jobs) (helper :: helpers) (sum :: identity :: expected)

theorem checkJobs_all (padding : ℕ) (projection : ScalarProjection (6 + padding)) (point : List BabyBear6)
    (values : List Row) (jobs : List Job) (helpers expected : List BabyBear6)
    (accepted : checkJobs padding projection point values jobs helpers expected = true) :
    CheckedClaims padding projection point values jobs helpers expected := by
  induction jobs generalizing helpers expected with
  | nil =>
    cases helpers with
    | nil => cases expected with
      | nil => exact .nil
      | cons => contradiction
    | cons => contradiction
  | cons job jobs ih =>
    cases helpers with
    | nil => contradiction
    | cons helper helpers =>
      cases expected with
      | nil => contradiction
      | cons sum rest =>
        cases rest with
        | nil => contradiction
        | cons identity expected =>
          have checks := Bool.and_eq_true_iff.mp accepted
          obtain ⟨matched, sources, decoded, terminal⟩ :=
            checkJob_sound padding projection point values job helper sum identity checks.1
          exact .cons matched decoded terminal (ih helpers expected checks.2)

/-- The checked opening projection uses the actual scalar point and
accepts only after checking every paired sum and reciprocal claim. -/
def guardOpeningInputs (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List BabyExtension) (values : List Row) (terminal : Terminal) :
    Option (OpeningInputs (6 + sourcePadding)) := do
  if fits : terminal.point.length < 2 ^ 64 then
    let helpers := advertised.map babyExtensionValue
    let inputs ← openingInputs helperPadding sourcePadding sourceVars helperFits sourceFits
      terminal.point fits helpers
    if checkJobs sourcePadding inputs.source terminal.point values jobs helpers terminal.expected then
      some inputs
    else none
  else none

def prepareOpeningInputs (statement : Statement) (proof : Proof) (fieldFuel : ℕ) (parent : Transcript)
    (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List BabyExtension) (values : List Row) :
    Program (Option (Terminal × OpeningInputs (6 + sourcePadding))) :=
  bind (NativeBabyBearScalarBatch.verify statement proof fieldFuel parent) fun result => .pure (do
    let terminal ← result
    let inputs ← guardOpeningInputs helperPadding sourcePadding sourceVars helperFits sourceFits
      jobs advertised values terminal
    some (terminal, inputs))

theorem prepareOpeningInputs_noIndex (statement : Statement) (proof : Proof) (fuel : ℕ) (parent : Transcript)
    (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List BabyExtension) (values : List Row)
    (world : InputIndexedOracle.World) (framed : NativeTranscriptFraming.Framed parent)
    (statementFits : (NativeBabyBearScalarBatch.statementBytes statement).length < TranscriptFrame.lengthLimit)
    (fits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (input : InputIndexedOracle.Input) (offset : ℕ) (bytes : InputIndexedOracle.Input)
    (isIndex : (NativeIndexInputView.parse input).isSome = true) :
    NativeTranscript.Observation.output input offset bytes ∉
      (run (prepareOpeningInputs statement proof fuel parent helperPadding sourcePadding sourceVars
        helperFits sourceFits jobs advertised values) world).run.2 := by
  simpa only [prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind,
    show ∀ value : Option (Terminal × OpeningInputs (6 + sourcePadding)),
      (run (.pure value : Program _) world).run.2 = [] by intro value; rfl, List.append_nil] using
    NativeBabyBearScalarMeaning.verify_noIndex statement proof fuel parent world framed statementFits
      fits input offset bytes isIndex

open ClosedByteMachineBabyBearFieldWork (OpeningKeyBudget decodeOpeningFieldRequest
  decodeOpeningFieldRequest_other_field decodeOpeningFieldRequest_receipt) in
theorem prepareOpeningInputs_openingKeyBudget (profile : NativeRootMessage.Digest) (statement : Statement) (proof : Proof) (fuel : ℕ) (parent : Transcript)
    (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List BabyExtension) (values : List Row)
    (world : InputIndexedOracle.World) (framed : NativeTranscriptFraming.Framed parent)
    (statementFits : (NativeBabyBearScalarBatch.statementBytes statement).length < TranscriptFrame.lengthLimit)
    (fits : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index proof = some messages →
      (NativeBabyBearScalarBatch.roundBytes index messages).length < TranscriptFrame.lengthLimit) :
    OpeningKeyBudget profile
      (prepareOpeningInputs statement proof fuel parent helperPadding sourcePadding sourceVars
        helperFits sourceFits jobs advertised values) world 0 := by
  have excluded : NativeBabyBearScalarMeaning.ScalarOutputExclusion
      (fun input => (decodeOpeningFieldRequest profile input).isSome = true) := by
    constructor
    · intro transcript transcriptFramed
      dsimp only
      rw [decodeOpeningFieldRequest_other_field profile transcript transcriptFramed
        NativeScalarBatchWire.challengeLabel (by decide +kernel) (by decide +kernel) (by decide +kernel)]
      decide
    · intro consumed
      change ¬ (decodeOpeningFieldRequest profile (NativeReceiptPrefixView.key consumed)).isSome = true
      rw [decodeOpeningFieldRequest_receipt]
      decide
  refine ⟨∅, by simp, ?_⟩
  intro request offset bytes parsed _ observed
  have isSome : (decodeOpeningFieldRequest profile request.key).isSome = true := by rw [parsed]; rfl
  have absent := NativeBabyBearScalarMeaning.verify_excludesOutput statement proof fuel parent world framed
    statementFits fits _ excluded request.key offset bytes isSome
  apply False.elim
  apply absent
  simpa only [prepareOpeningInputs, OracleProgram.run_bind, ObservationReplay.run_bind,
    show ∀ value : Option (Terminal × OpeningInputs (6 + sourcePadding)),
      (run (.pure value : Program _) world).run.2 = [] by intro value; rfl, List.append_nil] using observed

theorem guardOpeningInputs_sourceProjection (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List BabyExtension) (values : List Row) (terminal : Terminal)
    (inputs : OpeningInputs (6 + sourcePadding))
    (accepted : guardOpeningInputs helperPadding sourcePadding sourceVars helperFits sourceFits
      jobs advertised values terminal = some inputs) :
    scalarProjection sourcePadding sourceFits sourceVars terminal.point = some inputs.source := by
  unfold guardOpeningInputs at accepted
  split at accepted
  · dsimp only at accepted
    obtain ⟨candidate, built, checked⟩ := Option.bind_eq_some_iff.mp accepted
    split at checked
    · cases Option.some.inj checked
      obtain ⟨source, projected, same⟩ := Option.map_eq_some_iff.mp built
      cases same
      exact projected
    · contradiction
  · contradiction

theorem guardOpeningInputs_helperProjection (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List BabyExtension) (values : List Row) (terminal : Terminal)
    (inputs : OpeningInputs (6 + sourcePadding))
    (accepted : guardOpeningInputs helperPadding sourcePadding sourceVars helperFits sourceFits
      jobs advertised values terminal = some inputs) :
    ∃ pointFits : terminal.point.length < 2 ^ 64,
      inputs.helperQuery = NativeBabyBearLookupProjection.helperQuery helperPadding helperFits terminal.point pointFits ∧
      inputs.helperClaims = (advertised.map babyExtensionValue).map
        (NativeBabyBearLookupProjection.helperClaim helperPadding helperFits) := by
  unfold guardOpeningInputs at accepted
  split at accepted
  · rename_i pointFits
    dsimp only at accepted
    obtain ⟨candidate, built, checked⟩ := Option.bind_eq_some_iff.mp accepted
    split at checked
    · cases Option.some.inj checked
      obtain ⟨source, projected, same⟩ := Option.map_eq_some_iff.mp built
      cases same
      exact ⟨pointFits, rfl, rfl⟩
    · contradiction
  · contradiction

theorem guardOpeningInputs_checked (helperPadding sourcePadding sourceVars : ℕ)
    (helperFits : (6 + helperPadding) * (6 + helperPadding) < 2 ^ 64)
    (sourceFits : (6 + sourcePadding) * (6 + sourcePadding) < 2 ^ 64)
    (jobs : List Job) (advertised : List BabyExtension) (values : List Row) (terminal : Terminal)
    (inputs : OpeningInputs (6 + sourcePadding))
    (accepted : guardOpeningInputs helperPadding sourcePadding sourceVars helperFits sourceFits
      jobs advertised values terminal = some inputs) :
    checkJobs sourcePadding inputs.source terminal.point values jobs
      (advertised.map babyExtensionValue) terminal.expected = true ∧ terminal.expected.length = 2 * jobs.length := by
  unfold guardOpeningInputs at accepted
  split at accepted
  · dsimp only at accepted
    obtain ⟨candidate, _, checked⟩ := Option.bind_eq_some_iff.mp accepted
    split at checked
    · rename_i valid
      cases Option.some.inj checked
      exact ⟨valid, (checkJobs_count _ _ _ _ _ _ _ valid).2⟩
    · contradiction
  · contradiction

end

end FormalProof4FHE.HasteBoots.NativeBabyBearLookupTerminal
