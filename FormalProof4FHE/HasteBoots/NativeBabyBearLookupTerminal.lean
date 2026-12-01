module

public import FormalProof4FHE.HasteBoots.NativeBabyBearScalarMeaning
public import FormalProof4FHE.HasteBoots.NativeBabyBearBatchIndexKey
public import FormalProof4FHE.HasteBoots.NativeTerminalField
public import FormalProof4FHE.HasteBoots.SubclaimSourceLayout
public import FormalProof4FHE.HasteBoots.PaddedSourceAddress
public import FormalProof4FHE.HasteBoots.RecordedPaddedSource
public import FormalProof4FHE.HasteBoots.MatrixOpeningSecurity
public import FormalProof4FHE.HasteBoots.NativeBabyBearSingleOpening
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
