namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Instantiate the extracted finish tail with the prepared-claim callback. -/
theorem extracted_batch_finish_tail_eq {E : Type} {count : Nat}
    (workers : core.result.Result Unit E) (compare : Fin count → Result Bool)
    (mismatch : E) (nativeCount : Std.Usize) :
    statement.batch_finish_tail (batchNativeClaimCallback compare mismatch) workers () nativeCount =
      batchNativeFinish workers compare mismatch nativeCount := by
  rw [batch_finish_tail_exact]
  cases workers <;> rfl

open FormalProof4FHE.HasteBoots in
/-- The prepared comparison supplies the exact Rust return, including the
original Rayon error or the pinned original-claim mismatch label. -/
theorem prepared_batch_extracted_finish_return
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : core.result.Result Unit String)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (nativeCount : Std.Usize) (countAt : nativeCount.val = work.binding.queries.val.length) :
    statement.batch_finish_tail
      (batchNativeClaimCallback (preparedBatchComparison target ctx work c width cols)
        "incorrect batch opening value") workers () nativeCount =
      ok (match workers with
      | .Err error => .Err error
      | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
          then .Ok () else .Err "incorrect batch opening value") := by
  rw [extracted_batch_finish_tail_eq, batch_native_finish_return_exact workers
    (preparedBatchComparison target ctx work c width cols) "incorrect batch opening value"
    nativeCount countAt _ (prepared_batch_claim_loop_exact target ctx world work prepared c width cols w right)]
  cases workers <;> simp

/-- Compare the two callbacks only at the indices reachable by the extracted loop. -/
private theorem batch_claim_calls_congr {E : Type}
    (left right : core.ops.function.FnMut Unit Std.Usize (core.result.Result Unit E))
    (count : Std.Usize)
    (agree : ∀ index : Std.Usize, index.val < count.val →
      left.call_mut () index = right.call_mut () index) :
    statement.classical_child_calls left () count = statement.classical_child_calls right () count := by
  have loop : ∀ remaining index, index.val + remaining ≤ count.val →
      runClassicalChildCalls left remaining index () = runClassicalChildCalls right remaining index () := by
    intro remaining
    induction remaining with
    | zero => intros; rfl
    | succ remaining ih =>
      intro index fits
      have inside : index.val < count.val := by omega
      have canIncrement : index.val + (1#usize : Std.Usize).val ≤ Usize.max := by
        have capacity : count.val ≤ Usize.max := by scalar_tac
        change index.val + 1 ≤ Usize.max
        omega
      obtain ⟨next, advanced, valueAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) canIncrement)
      have nextFits : next.val + remaining ≤ count.val := by
        change next.val = index.val + 1 at valueAt
        omega
      simp only [runClassicalChildCalls, agree index inside]
      cases called : right.call_mut () index with
      | fail error => rfl
      | div => rfl
      | ok pair =>
        obtain ⟨returned, state⟩ := pair
        cases state
        cases returned with
        | Err error => rfl
        | Ok value =>
          cases value
          simp only [bind_tc_ok, advanced, ih next nextFits]
  rw [classical_child_calls_exact, classical_child_calls_exact]
  exact loop _ _ (by simp)

open FormalProof4FHE.HasteBoots in
/-- Exact results at the reachable callback positions certify the extracted
finish tail, including the original Rayon error on worker failure. -/
theorem prepared_batch_live_claim_finish_return
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : core.result.Result Unit String)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (nativeCount : Std.Usize) (countAt : nativeCount.val = work.binding.queries.val.length)
    (claim : core.ops.function.FnMut Unit Std.Usize (core.result.Result Unit String))
    (claimed : workers = .Ok () → ∀ (index : Std.Usize) (bound : index.val < work.binding.queries.val.length),
      claim.call_mut () index = ok ((if NativeGoldBatchPcsProgram.claim ctx.parameters work.binding
        ctx.opening ⟨index.val, bound⟩ = .ok () then .Ok () else .Err "incorrect batch opening value"), ())) :
    statement.batch_finish_tail claim workers () nativeCount =
      ok (match workers with
      | .Err error => .Err error
      | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
          then .Ok () else .Err "incorrect batch opening value") := by
  cases workers with
  | Err error => rw [batch_finish_tail_exact]
  | Ok value =>
    cases value
    have modeled := prepared_batch_extracted_finish_return target ctx world work prepared (.Ok ())
      c width cols w right nativeCount countAt
    rw [batch_finish_tail_exact] at modeled ⊢
    rw [← modeled]
    apply batch_claim_calls_congr
    intro index bound
    rw [countAt] at bound
    rw [claimed rfl index bound]
    simp only [batchNativeClaimCallback, dite_eq_left bound, prepared_batch_comparison_exact target ctx world
      work prepared c width cols w right, bind_tc_ok]
    by_cases accepted : NativeGoldBatchPcsProgram.claim ctx.parameters work.binding ctx.opening
        ⟨index.val, bound⟩ = .ok () <;> simp [accepted]

/-- Keep the borrowed batch inputs in the callback closure for each claim. -/
def selectedBatchClaimCallback {Q R V : Type}
    (queries : Slice Q) (responses : Slice R) (values : Slice V) (groups : Slice Std.Usize)
    (responseWords : R → Slice Std.U64) (valueWords : V → Slice Std.U64)
    (coefficients : Q → List (List Std.U64 × List Std.U64))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize) :
    core.ops.function.FnMut Unit Std.Usize (core.result.Result Unit String) :=
  let check := selectedBatchClaim queries responses values groups responseWords valueWords coefficients c width cols
  { FnOnceInst := ⟨fun _ => check⟩
    call_mut := fun state index => do
      let returned ← check index
      ok (returned, state) }

open FormalProof4FHE.HasteBoots in
/-- The batch tail reads every reached claim from the live arrays and returns
the worker error, original claim mismatch, or acceptance. -/
theorem prepared_batch_selected_claim_finish_return {Q R V : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (queries : Slice Q) (responses : Slice R) (values : Slice V) (groups : Slice Std.Usize)
    (queryModel : Q → NativeGoldPcsWire.Query) (responseModel : R → NativeLookupRequestWire.Row)
    (valueModel : V → NativeLookupRequestWire.Row)
    (queriesAt : queries.val.map queryModel = work.binding.queries.val)
    (responsesAt : responses.val.map responseModel = ctx.opening.evaluations.val)
    (valuesAt : values.val.map valueModel = work.binding.values.val)
    (groupsAt : groups.val.map UScalar.val = (BatchGrouping.compute
      (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2)
    (responseWords : R → Slice Std.U64) (valueWords : V → Slice Std.U64)
    (coefficients : Q → List (List Std.U64 × List Std.U64))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (responseExact : ∀ response, (responseModel response).val = (responseWords response).val.map wireWord)
    (valueExact : ∀ value, (valueModel value).val = (valueWords value).val.map wireWord)
    (coefficientsExact : ∀ query ∈ queries.val, (coefficients query).map (packedRawPair width) =
      (queryModel query).models.drop ctx.parameters.leftVariables.val)
    (workers : core.result.Result Unit String) :
    statement.batch_finish_tail
      (selectedBatchClaimCallback queries responses values groups responseWords valueWords coefficients c width cols)
      workers () (Slice.len queries) =
      ok (match workers with
      | .Err error => .Err error
      | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
          then .Ok () else .Err "incorrect batch opening value") := by
  cases workers with
  | Err error => rw [batch_finish_tail_exact]
  | Ok value =>
    cases value
    have countAt : (Slice.len queries).val = work.binding.queries.val.length := by
      rw [Slice.len_val, ← queriesAt, List.length_map]
    apply prepared_batch_live_claim_finish_return target ctx world work prepared (.Ok ()) c width cols w right
      (Slice.len queries) countAt
    intro _ index bound
    have checked := prepared_batch_selected_claim_verdict ctx world work prepared queries responses values groups
      queryModel responseModel valueModel queriesAt responsesAt valuesAt groupsAt responseWords valueWords
      coefficients c width cols w right responseExact valueExact coefficientsExact index ⟨index.val, bound⟩ rfl
    simp only [selectedBatchClaimCallback, checked, bind_tc_ok]


private theorem batch_native_word_bound (target : System.Platform.numBits = 64)
    (n : Nat) (bounded : n ≤ Usize.max) : n < 2 ^ 64 := by
  have limit := Usize.max_succ_eq_pow
  rw [target] at limit
  omega

open FormalProof4FHE.HasteBoots in
def batchLiveRowModel (target : System.Platform.numBits = 64) (row : alloc.vec.Vec Std.U64) :
    NativeLookupRequestWire.Row :=
  ⟨row.val.map wireWord, by
    rw [List.length_map]
    exact batch_native_word_bound target _ row.property⟩

open FormalProof4FHE.HasteBoots in
private def batchLiveMatrixModel (target : System.Platform.numBits = 64)
    (matrix : statement.GroupMatrix Std.U64) : NativeGoldPcsWire.Matrix :=
  ⟨⟨matrix.width.val, batch_native_word_bound target _ (by scalar_tac)⟩,
    batchLiveRowModel target matrix.values⟩

open FormalProof4FHE.HasteBoots in
private def batchLivePairModel (target : System.Platform.numBits = 64)
    (pair : statement.GroupPair Std.U64) : NativeGoldPcsWire.Pair :=
  (batchLiveMatrixModel target pair.zero, batchLiveMatrixModel target pair.one)

open FormalProof4FHE.HasteBoots in
def batchLiveQueryModel (target : System.Platform.numBits = 64)
    (query : alloc.vec.Vec (statement.GroupPair Std.U64)) : NativeGoldPcsWire.Query :=
  ⟨query.val.map (batchLivePairModel target), by
    rw [List.length_map]
    exact batch_native_word_bound target _ query.property⟩

private theorem ntt_diagonal_words_map (width : Std.Usize) (scalar : Std.U64)
    (rows : List Std.Usize) (words : List Std.U64) :
    (rows.foldl (fun data (row : Std.Usize) => data.set (row.val * width.val + row.val) scalar) words).map wireWord =
      rows.foldl (fun data (row : Std.Usize) => data.set (row.val * width.val + row.val) (wireWord scalar))
        (words.map wireWord) := by
  induction rows generalizing words with
  | nil => rfl
  | cons row rest ih => simp only [List.foldl_cons, ih, List.map_set]

open FormalProof4FHE.HasteBoots in
/-- The extracted diagonal stores construct the matrix from raw Goldilocks
words, including the stored representative used on the diagonal. -/
theorem ntt_raw_identity_exact (target : System.Platform.numBits = 64)
    (width : Std.Usize) (scalar : Std.U64) (rows : List Std.Usize) (zero : Slice Std.U64)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (initial : zero.val = List.replicate (width.val * width.val) 0#u64)
    (inside : ∀ row ∈ rows, row.val < width.val)
    (complete : rows.map (fun i => i.val) = List.range width.val) :
    ∃ output : Slice Std.U64, writeNttDiagonal width scalar rows zero = ok output ∧
      NativeGoldNttRelationData.identity width.val (wireWord scalar) =
        some ((batchLiveMatrixModel target ⟨width, ⟨output.val, output.property⟩⟩).model) := by
  have length : zero.val.length = width.val * width.val := by rw [initial, List.length_replicate]
  obtain ⟨output, ran, contents⟩ := ntt_matrix_writes_exact width scalar rows zero length inside
  let modelZero : Slice NativeFieldRepresentation.GoldWord :=
    ⟨zero.val.map wireWord, by simpa only [List.length_map] using zero.property⟩
  have modelInitial : modelZero.val = List.replicate (width.val * width.val) 0 := by
    change zero.val.map wireWord = _
    rw [initial, List.map_replicate]
    rfl
  obtain ⟨modelOut, modelRun, _, model⟩ :=
    ntt_native_identity_exact width (wireWord scalar) rows modelZero positive fits modelInitial inside complete
  obtain ⟨other, otherRun, otherWords⟩ :=
    ntt_matrix_writes_exact width (wireWord scalar) rows modelZero
      (by rw [modelInitial, List.length_replicate]) inside
  have same := Result.ok.inj (modelRun.symm.trans otherRun)
  have decoded : output.val.map wireWord = modelOut.val := by
    rw [contents, ntt_diagonal_words_map, same, otherWords]
  refine ⟨output, ran, ?_⟩
  change NativeGoldNttRelationData.identity width.val (wireWord scalar) =
    some ⟨width.val, output.val.map wireWord⟩
  rw [decoded]
  exact model

open FormalProof4FHE.HasteBoots in
private def nttSourceComplement (point : Std.U64) : Std.U64 :=
  ⟨BitVec.ofFin (compiledSubWord 1 (wireWord point))⟩

/-- Build both native matrix buffers in the same order as the source query. -/
def nttRawSourcePair (width : Std.Usize) (rows : List Std.Usize) (zero : Slice Std.U64)
    (point : Std.U64) : Result (statement.GroupPair Std.U64) := do
  let left ← writeNttDiagonal width (nttSourceComplement point) rows zero
  let right ← writeNttDiagonal width point rows zero
  ok ⟨⟨width, ⟨left.val, left.property⟩⟩, ⟨width, ⟨right.val, right.property⟩⟩⟩

open FormalProof4FHE.HasteBoots in
theorem ntt_raw_source_pair_exact (target : System.Platform.numBits = 64) (width : Std.Usize)
    (rows : List Std.Usize) (zero : Slice Std.U64) (point : Std.U64)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (initial : zero.val = List.replicate (width.val * width.val) 0#u64)
    (inside : ∀ row ∈ rows, row.val < width.val)
    (complete : rows.map (fun i => i.val) = List.range width.val) :
    ∃ output, nttRawSourcePair width rows zero point = ok output ∧
      NativeGoldNttRelationData.rowPair width.val (wireWord point) =
        some (NativeGoldPcsWire.pairModel (batchLivePairModel target output)) := by
  obtain ⟨left, leftRun, leftAt⟩ :=
    ntt_raw_identity_exact target width (nttSourceComplement point) rows zero positive fits initial inside complete
  obtain ⟨right, rightRun, rightAt⟩ :=
    ntt_raw_identity_exact target width point rows zero positive fits initial inside complete
  have complement : wireWord (nttSourceComplement point) = NativeGoldArithmetic.sub 1 (wireWord point) := by
    change compiledSubWord 1 (wireWord point) = _
    exact compiled_sub_word_exact _ _
  rw [complement] at leftAt
  refine ⟨⟨⟨width, ⟨left.val, left.property⟩⟩, ⟨width, ⟨right.val, right.property⟩⟩⟩, ?_, ?_⟩
  · simp only [nttRawSourcePair, leftRun, rightRun, bind_tc_ok]
  · simp only [NativeGoldNttRelationData.rowPair, leftAt, rightAt, Option.bind_some, Option.map_some,
      NativeGoldPcsWire.pairModel, batchLivePairModel]

/-- Build the row-coordinate suffix in the same order as the sampled point. -/
def nttRawSourceTail (width : Std.Usize) (rows : List Std.Usize) (zero : Slice Std.U64) :
    List Std.U64 → Result (List (statement.GroupPair Std.U64))
  | [] => ok []
  | point :: rest => do
    let pair ← nttRawSourcePair width rows zero point
    let tail ← nttRawSourceTail width rows zero rest
    ok (pair :: tail)

open FormalProof4FHE.HasteBoots in
theorem ntt_raw_source_tail_exact (target : System.Platform.numBits = 64) (width : Std.Usize)
    (rows : List Std.Usize) (zero : Slice Std.U64) (point : List Std.U64)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (initial : zero.val = List.replicate (width.val * width.val) 0#u64)
    (inside : ∀ row ∈ rows, row.val < width.val)
    (complete : rows.map (fun i => i.val) = List.range width.val) :
    ∃ output, nttRawSourceTail width rows zero point = ok output ∧
      (point.map wireWord).mapM (NativeGoldNttRelationData.rowPair width.val) =
        some (output.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair))) := by
  induction point with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons coord rest ih =>
    obtain ⟨pair, built, model⟩ :=
      ntt_raw_source_pair_exact target width rows zero coord positive fits initial inside complete
    obtain ⟨tail, ran, tailAt⟩ := ih
    refine ⟨pair :: tail, by simp only [nttRawSourceTail, built, ran, bind_tc_ok], ?_⟩
    simp only [List.map_cons, List.mapM_cons, model, tailAt, pure]
    rfl

open FormalProof4FHE.HasteBoots in
private theorem ntt_query_models_injective : Function.Injective NativeGoldPcsWire.Query.models := by
  have matrix : Function.Injective NativeGoldPcsWire.Matrix.model := by
    rintro ⟨leftWidth, leftWords⟩ ⟨rightWidth, rightWords⟩ equal
    have widths : leftWidth = rightWidth := Fin.ext (congrArg NativeGoldMatrix.Matrix.width equal)
    have words : leftWords = rightWords := Subtype.ext (congrArg NativeGoldMatrix.Matrix.values equal)
    cases widths
    cases words
    rfl
  have pair : Function.Injective NativeGoldPcsWire.pairModel := by
    intro left right equal
    exact Prod.ext (matrix (congrArg NativeGoldCoefficientsQuery.Pair.zero equal))
      (matrix (congrArg NativeGoldCoefficientsQuery.Pair.one equal))
  intro left right equal
  exact Subtype.ext (List.map_injective_iff.mpr pair equal)

/-- Copy the compression prefix and append the raw diagonal pair buffers. -/
def nttRawSourceQueryCallback (width : Std.Usize) (rows : List Std.Usize) (zero : Slice Std.U64)
    (compression : Slice (statement.GroupPair Std.U64)) :
    core.ops.function.FnMut Unit (alloc.vec.Vec Std.U64)
      (core.result.Result (alloc.vec.Vec (statement.GroupPair Std.U64)) String) :=
  let build := fun point : alloc.vec.Vec Std.U64 => do
    let suffix ← nttRawSourceTail width rows zero point.val
    let query := compression.val ++ suffix
    if fits : query.length ≤ Usize.max then
      ok (.Ok ⟨query, fits⟩)
    else
      fail .integerOverflow
  { FnOnceInst := ⟨fun _ => build⟩
    call_mut := fun state point => do
      let result ← build point
      ok (result, state) }

open FormalProof4FHE.HasteBoots in
theorem ntt_raw_source_query_callback_exact
    (target : System.Platform.numBits = 64) (shape : NativeGoldNttRelationWire.Shape)
    (width : Std.Usize) (widthAt : width.val = shape.width.val)
    (rows : List Std.Usize) (zero : Slice Std.U64)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (initial : zero.val = List.replicate (width.val * width.val) 0#u64)
    (inside : ∀ row ∈ rows, row.val < width.val)
    (complete : rows.map (fun i => i.val) = List.range width.val)
    (compression : Slice (statement.GroupPair Std.U64)) (pairs : List NativeGoldCoefficientsQuery.Pair)
    (compressionAt : compression.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
      pairs)
    (point : alloc.vec.Vec Std.U64) (query : NativeGoldPcsWire.Query)
    (computed : calibratedNttSourceQuery target shape pairs (point.val.map wireWord) = some query) :
    ∃ actual, (nttRawSourceQueryCallback width rows zero compression).call_mut () point = ok (.Ok actual, ()) ∧
      batchLiveQueryModel target actual = query := by
  obtain ⟨suffix, ran, suffixAt⟩ :=
    ntt_raw_source_tail_exact target width rows zero point.val positive fits initial inside complete
  rw [calibrated_ntt_source_query_exact] at computed
  unfold NativeGoldNttRelationData.sourceQuery at computed
  rw [← widthAt, suffixAt, Option.bind_some] at computed
  have queryAt := NativeGoldPcsWire.fromPairs_spec _ _ computed
  let raw := compression.val ++ suffix
  have models : raw.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
      query.models := by
    change (compression.val ++ suffix).map _ = query.models
    rw [queryAt, ← compressionAt, List.map_append]
  have count := congrArg List.length models
  simp only [NativeGoldPcsWire.Query.models, List.length_map] at count
  have maxAt : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
  have bounded : raw.length ≤ Usize.max := by
    have := query.property
    omega
  let actual : alloc.vec.Vec (statement.GroupPair Std.U64) := ⟨raw, bounded⟩
  refine ⟨actual, ?_, ntt_query_models_injective ?_⟩
  · have appended : (compression.val ++ suffix).length ≤ Usize.max := bounded
    simp only [nttRawSourceQueryCallback, ran, bind_tc_ok, dite_eq_left appended, actual]
    rfl
  · simpa only [NativeGoldPcsWire.Query.models, batchLiveQueryModel, List.map_map,
      Function.comp_def, actual] using models

private def nttSourceRows (width : Std.Usize) : List Std.Usize :=
  List.ofFn (fun i : Fin width.val => Usize.ofNatCore i.val
    (Nat.lt_trans i.isLt width.hmax))

private theorem ntt_source_rows_exact (width : Std.Usize) :
    (nttSourceRows width).map (fun i => i.val) = List.range width.val := by
  rw [nttSourceRows, List.map_ofFn]
  apply List.ext_getElem (by simp)
  intro i _ _
  simp only [List.getElem_ofFn, List.getElem_range]
  exact Usize.ofNatCore_val_eq _

/-- Initialize a raw matrix with the extracted Rust size and zero allocation. -/
theorem ntt_source_zero_matrix_exact (target : System.Platform.numBits = 64) (width : Std.Usize)
    (fits : width.val * width.val < 2 ^ 64) :
    ∃ output, statement.ntt_source_zero_matrix width = ok output ∧
      output.val = List.replicate (width.val * width.val) 0#u64 := by
  have maxAt : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
  obtain ⟨size, multiply, sizeAt⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := width) (y := width) (by omega))
  obtain ⟨output, allocated, words, _⟩ := WP.spec_imp_exists
    (alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 size rfl)
  exact ⟨output, by simp only [statement.ntt_source_zero_matrix, statement.ntt_matrix_size,
    multiply, bind_tc_ok, allocated], by rw [words, sizeAt]⟩

/-- Construct the diagonal indices and zero-filled matrix from the native width. -/
def nttSourceQueryCallback (width : Std.Usize) (compression : Slice (statement.GroupPair Std.U64)) :
    core.ops.function.FnMut Unit (alloc.vec.Vec Std.U64)
      (core.result.Result (alloc.vec.Vec (statement.GroupPair Std.U64)) String) :=
  let call := fun state point => do
    let zeros ← statement.ntt_source_zero_matrix width
    (nttRawSourceQueryCallback width (nttSourceRows width) (alloc.vec.Vec.deref zeros) compression).call_mut
      state point
  { FnOnceInst := ⟨fun state point => do
      let (result, _) ← call state point
      ok result⟩
    call_mut := call }

open FormalProof4FHE.HasteBoots in
theorem ntt_source_query_constructor_exact
    (target : System.Platform.numBits = 64) (shape : NativeGoldNttRelationWire.Shape)
    (width : Std.Usize) (widthAt : width.val = shape.width.val)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (compression : Slice (statement.GroupPair Std.U64)) (pairs : List NativeGoldCoefficientsQuery.Pair)
    (compressionAt : compression.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
      pairs)
    (point : alloc.vec.Vec Std.U64) (query : NativeGoldPcsWire.Query)
    (computed : calibratedNttSourceQuery target shape pairs (point.val.map wireWord) = some query) :
    ∃ actual, (nttSourceQueryCallback width compression).call_mut () point = ok (.Ok actual, ()) ∧
      batchLiveQueryModel target actual = query := by
  obtain ⟨zeros, allocated, words⟩ := ntt_source_zero_matrix_exact target width fits
  have complete := ntt_source_rows_exact width
  have inside : ∀ row ∈ nttSourceRows width, row.val < width.val := by
    intro row member
    apply List.mem_range.mp
    rw [← complete]
    exact List.mem_map.mpr ⟨row, member, rfl⟩
  obtain ⟨actual, ran, queryAt⟩ := ntt_raw_source_query_callback_exact target shape width widthAt
    (nttSourceRows width) (alloc.vec.Vec.deref zeros) positive fits words inside complete
    compression pairs compressionAt point query computed
  exact ⟨actual, by simp only [nttSourceQueryCallback, allocated, bind_tc_ok, ran], queryAt⟩

/-- Copy each complete native row into the owned vector passed to the query builder. -/
def readNttPointVectors (chunk : Std.Usize) : Nat → Slice Std.U64 →
    Result (Option (List (alloc.vec.Vec Std.U64)))
  | 0, _ => ok (some [])
  | count + 1, remaining => do
    match ← statement.ntt_row_chunk remaining chunk with
    | none => ok none
    | some (row, tail) =>
      let point ← alloc.slice.Slice.to_vec core.clone.CloneU64 row
      let rest ← readNttPointVectors chunk count tail
      ok (rest.map (List.cons point))

theorem ntt_raw_point_vectors_exact (chunk : Std.Usize) (count : Nat) (values : Slice Std.U64)
    (length : values.val.length = count * chunk.val) :
    ∃ points, readNttPointVectors chunk count values = ok (some points) ∧
      points.map (fun point => point.val) =
        (List.range count).map (fun i => (values.val.drop (i * chunk.val)).take chunk.val) := by
  induction count generalizing values with
  | zero => exact ⟨[], rfl, rfl⟩
  | succ count ih =>
    have fits : chunk.val ≤ values.val.length := by rw [length, Nat.succ_mul]; omega
    obtain ⟨⟨row, tail⟩, split, _, _, first, last⟩ :=
      WP.spec_imp_exists (core.slice.Slice.split_at.spec values chunk fits)
    have step : statement.ntt_row_chunk values chunk = ok (some (row, tail)) := by
      simp [statement.ntt_row_chunk, fits, split]
    obtain ⟨point, copied, retained⟩ := WP.spec_imp_exists
      (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 row (by intro x _; rfl))
    have tailLength : tail.val.length = count * chunk.val := by
      rw [last, List.length_drop, length, Nat.succ_mul]
      omega
    obtain ⟨rest, ran, restAt⟩ := ih tail tailLength
    refine ⟨point :: rest, by simp only [readNttPointVectors, step, copied, ran, bind_tc_ok, Option.map_some], ?_⟩
    simp only [List.map_cons, restAt, List.range_succ_eq_map, List.map_map, Nat.zero_mul, List.drop_zero]
    simp only [List.cons.injEq]
    refine ⟨?_, ?_⟩
    · rw [← retained, first]
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp_def, last, List.drop_drop, Nat.succ_mul, Nat.add_comm]

/-- Materialize the native atomic row draw for the three NTT input collectors. -/
def nttRawPointBuffer (width chunk : Std.Usize) (values : Slice Std.U64) :
    Result (Option (Slice (alloc.vec.Vec Std.U64))) := do
  if chunk = 0#usize then
    ok (some ⟨List.replicate width.val (alloc.vec.Vec.new Std.U64), by
      rw [List.length_replicate]
      scalar_tac⟩)
  else
    match ← readNttPointVectors chunk width.val values with
    | none => ok none
    | some points =>
      if fits : points.length ≤ Usize.max then ok (some ⟨points, fits⟩) else fail .integerOverflow

open FormalProof4FHE.HasteBoots in
theorem ntt_raw_point_buffer_exact (shape : NativeGoldNttRelationWire.Shape)
    (width chunk : Std.Usize) (widthAt : width.val = shape.width.val)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables shape)
    (values : Slice Std.U64) (points : List (List NativeFieldRepresentation.GoldWord))
    (computed : NativeGoldNttRelationData.rowPoints shape (values.val.map wireWord) = some points) :
    ∃ output, nttRawPointBuffer width chunk values = ok (some output) ∧
      output.val.map (fun point => point.val.map wireWord) = points := by
  unfold NativeGoldNttRelationData.rowPoints at computed
  split at computed
  next length =>
    rw [List.length_map, ← widthAt, ← chunkAt] at length
    have pointsAt := Option.some.inj computed
    rw [← widthAt, ← chunkAt] at pointsAt
    by_cases zero : chunk = 0#usize
    · refine ⟨⟨List.replicate width.val (alloc.vec.Vec.new Std.U64), by
          rw [List.length_replicate]
          scalar_tac⟩, ?_, ?_⟩
      · simp only [nttRawPointBuffer, zero, ite_true]
      · let decode := fun point : alloc.vec.Vec Std.U64 => point.val.map wireWord
        change (List.replicate width.val (alloc.vec.Vec.new Std.U64)).map decode = points
        have empty : decode (alloc.vec.Vec.new Std.U64) = [] := rfl
        rw [List.map_replicate, empty, ← pointsAt]
        simp [zero]
    · obtain ⟨raw, ran, words⟩ := ntt_raw_point_vectors_exact chunk width.val values length
      have rawLength := congrArg List.length words
      simp only [List.length_map, List.length_range] at rawLength
      have bound : raw.length ≤ Usize.max := by rw [rawLength]; scalar_tac
      refine ⟨⟨raw, bound⟩, by simp only [nttRawPointBuffer, zero, ite_false, ran, bind_tc_ok,
        dite_eq_left bound], ?_⟩
      change raw.map (fun point => point.val.map wireWord) = points
      have mapped := congrArg (List.map (List.map wireWord)) words
      simp only [List.map_map, Function.comp_def] at mapped
      apply mapped.trans
      rw [← pointsAt]
      apply List.map_congr_left
      intro i _
      simp only [List.map_take, List.map_drop]
  next => contradiction

/-- Both extracted reads use the same Lagrange vector and retain its raw words. -/
theorem ntt_compression_lane_exact (copy : core.marker.Copy Std.U64)
    (weights : Slice Std.U64) (lane : Std.Usize) (inside : 2 * lane.val + 1 < weights.val.length) :
    ∃ even odd, statement.ntt_compression_lane copy weights lane = ok (even, odd) ∧
      even = weights.val[2 * lane.val]'(by omega) ∧
      odd = weights.val[2 * lane.val + 1] := by
  have cap := weights.length_ineq
  obtain ⟨i, mul, iAt⟩ := WP.spec_imp_exists (Usize.mul_spec (x := 2#usize) (y := lane)
    (by change 2 * lane.val ≤ Usize.max; omega))
  change i.val = 2 * lane.val at iAt
  obtain ⟨j, add, jAt⟩ := WP.spec_imp_exists (Usize.add_spec (x := i) (y := 1#usize)
    (by change i.val + 1 ≤ Usize.max; omega))
  change j.val = i.val + 1 at jAt
  obtain ⟨even, evenRun, evenAt⟩ := WP.spec_imp_exists
    (Slice.index_usize_spec weights i (by change i.val < weights.val.length; omega))
  obtain ⟨odd, oddRun, oddAt⟩ := WP.spec_imp_exists
    (Slice.index_usize_spec weights j (by change j.val < weights.val.length; omega))
  refine ⟨even, odd, by simp only [statement.ntt_compression_lane, mul, add, evenRun, oddRun, bind_tc_ok], ?_, ?_⟩
  · simpa only [iAt] using evenAt
  · simpa only [jAt, iAt] using oddAt

private def nttCompressionLaneIndex (width : Std.Usize) (lane : Fin width.val) : Std.Usize :=
  Usize.ofNatCore lane.val (Nat.lt_trans lane.isLt width.hmax)

def nttRawCompressionRow (copy : core.marker.Copy Std.U64) (width : Std.Usize) (weights : Slice Std.U64) :
    Result (List (Std.U64 × Std.U64)) :=
  (List.ofFn (fun lane : Fin width.val => nttCompressionLaneIndex width lane)).mapM
    (statement.ntt_compression_lane copy weights)

open FormalProof4FHE.HasteBoots in
/-- The two raw push streams decode to the modeled compression row. -/
theorem ntt_raw_compression_row_exact (copy : core.marker.Copy Std.U64)
    (width : Std.Usize) (weights : Slice Std.U64) (point : NativeFieldRepresentation.GoldWord)
    (fits : 2 * width.val ≤ NativeFields.goldilocksModulus)
    (computed : NativeGoldLagrangeWeights.weights (2 * width.val) point = some (weights.val.map wireWord)) :
    ∃ output, nttRawCompressionRow copy width weights = ok output ∧
      NativeGoldPackedChallengePair.rows width.val point =
        some (output.map (fun pair => wireWord pair.1), output.map (fun pair => wireWord pair.2)) := by
  obtain ⟨size, model⟩ := challenge_pair_raw_row width.val point (weights.val.map wireWord) fits computed
  rw [List.length_map] at size
  let pair (lane : Fin width.val) : Std.U64 × Std.U64 :=
    (weights.val[2 * lane.val]'(by have := lane.isLt; omega),
      weights.val[2 * lane.val + 1]'(by have := lane.isLt; omega))
  have load (lane : Fin width.val) :
      statement.ntt_compression_lane copy weights (nttCompressionLaneIndex width lane) = ok (pair lane) := by
    have native : (nttCompressionLaneIndex width lane).val = lane.val := Usize.ofNatCore_val_eq _
    obtain ⟨even, odd, ran, evenAt, oddAt⟩ := ntt_compression_lane_exact copy weights
      (nttCompressionLaneIndex width lane) (by rw [native, size]; have := lane.isLt; omega)
    simp only [native] at evenAt oddAt
    simpa only [pair, evenAt, oddAt] using ran
  have traverse (lanes : List (Fin width.val)) :
      (lanes.map (nttCompressionLaneIndex width)).mapM (statement.ntt_compression_lane copy weights) =
        ok (lanes.map pair) := by
    induction lanes with
    | nil => rfl
    | cons lane rest ih =>
      simp only [List.map_cons, List.mapM_cons, load, ih, bind_tc_ok]
      rfl
  refine ⟨List.ofFn pair, ?_, ?_⟩
  · simpa only [nttRawCompressionRow, List.map_ofFn, Function.comp_def] using
      traverse (List.ofFn (fun i : Fin width.val => i))
  · simpa only [List.map_ofFn, Function.comp_def, List.getElem_map, pair] using model

/-- Assemble the two packed matrices in row order from the native weight buffers. -/
def nttRawCompressionPair (copy : core.marker.Copy Std.U64) (width : Std.Usize)
    (weightRows : List (Slice Std.U64)) : Result (statement.GroupPair Std.U64) := do
  let blocks ← weightRows.mapM (nttRawCompressionRow copy width)
  let left := blocks.flatMap (List.map Prod.fst)
  let right := blocks.flatMap (List.map Prod.snd)
  if fits : left.length ≤ Usize.max ∧ right.length ≤ Usize.max then
    ok ⟨⟨width, ⟨left, fits.1⟩⟩, ⟨width, ⟨right, fits.2⟩⟩⟩
  else fail .integerOverflow

open FormalProof4FHE.HasteBoots in
theorem ntt_raw_compression_pair_exact (target : System.Platform.numBits = 64)
    (copy : core.marker.Copy Std.U64) (width : Std.Usize)
    (weightRows : List (Slice Std.U64)) (challenges : List NativeFieldRepresentation.GoldWord)
    (widthAt : width.val = challenges.length) (small : 2 * width.val ≤ NativeFields.goldilocksModulus)
    (related : List.Forall₂ (fun weights point =>
      NativeGoldLagrangeWeights.weights (2 * width.val) point = some (weights.val.map wireWord))
      weightRows challenges)
    (pair : NativeGoldCoefficientsQuery.Pair)
    (computed : NativeGoldPackedChallengePair.challengePair challenges = some pair) :
    ∃ native, nttRawCompressionPair copy width weightRows = ok native ∧
      NativeGoldPcsWire.pairModel (batchLivePairModel target native) = pair := by
  let decode := fun row : List (Std.U64 × Std.U64) =>
    (row.map (fun p => wireWord p.1), row.map (fun p => wireWord p.2))
  have rows : ∃ output, weightRows.mapM (nttRawCompressionRow copy width) = ok output ∧
      challenges.mapM (NativeGoldPackedChallengePair.rows width.val) = some (output.map decode) := by
    clear widthAt computed
    induction related with
    | nil => exact ⟨[], rfl, rfl⟩
    | @cons weights point tail rest head _ ih =>
      obtain ⟨out, ran, atRow⟩ := ntt_raw_compression_row_exact copy width weights point small head
      obtain ⟨later, laterRun, laterAt⟩ := ih
      refine ⟨out :: later, ?_, ?_⟩
      · simp only [List.mapM_cons, ran, laterRun, bind_tc_ok]
        rfl
      · simp only [List.mapM_cons, atRow, laterAt, List.map_cons]
        rfl
  obtain ⟨blocks, ran, rowsAt⟩ := rows
  unfold NativeGoldPackedChallengePair.challengePair at computed
  dsimp only at computed
  split at computed
  · contradiction
  · rw [← widthAt, rowsAt, Option.bind_some] at computed
    unfold NativeGoldPackedChallengePair.build at computed
    obtain ⟨left, leftAt, rightRun⟩ := Option.bind_eq_some_iff.mp computed
    obtain ⟨right, rightAt, pairAt⟩ := Option.map_eq_some_iff.mp rightRun
    obtain ⟨_, leftFits, leftLength, leftShape⟩ := (NativeGoldMatrix.checked_iff _ _ _).mp leftAt
    obtain ⟨_, rightFits, rightLength, rightShape⟩ := (NativeGoldMatrix.checked_iff _ _ _).mp rightAt
    let leftRaw := blocks.flatMap (List.map Prod.fst)
    let rightRaw := blocks.flatMap (List.map Prod.snd)
    have leftWords : leftRaw.map wireWord = (blocks.map decode).flatMap Prod.fst := by
      simp only [leftRaw, decode, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    have rightWords : rightRaw.map wireWord = (blocks.map decode).flatMap Prod.snd := by
      simp only [rightRaw, decode, List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def]
    have leftSize : leftRaw.length = width.val * width.val := by
      simpa only [List.length_map] using (congrArg List.length leftWords).trans leftLength
    have rightSize : rightRaw.length = width.val * width.val := by
      simpa only [List.length_map] using (congrArg List.length rightWords).trans rightLength
    have maxAt : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
    have fits : (blocks.flatMap (List.map Prod.fst)).length ≤ Usize.max ∧
        (blocks.flatMap (List.map Prod.snd)).length ≤ Usize.max := by
      change leftRaw.length ≤ Usize.max ∧ rightRaw.length ≤ Usize.max
      omega
    refine ⟨⟨⟨width, ⟨leftRaw, fits.1⟩⟩, ⟨width, ⟨rightRaw, fits.2⟩⟩⟩, ?_, ?_⟩
    · simp only [nttRawCompressionPair, ran, bind_tc_ok, dite_eq_left fits]
      rfl
    · change NativeGoldCoefficientsQuery.Pair.mk ⟨width.val, leftRaw.map wireWord⟩
        ⟨width.val, rightRaw.map wireWord⟩ = pair
      rw [leftWords, rightWords, ← leftShape, ← rightShape]
      exact pairAt

/-- Compute the native Lagrange weight buffer for each challenge coordinate. -/
def nttCompressionWeightRows (count : Std.Usize) :
    List Std.U64 → Result (Option (List (Slice Std.U64)))
  | [] => ok (some [])
  | point :: rest => do
    match ← nttLagrangeWeights count point with
    | none => ok none
    | some weights =>
      if fits : weights.length ≤ Usize.max then
        let tail ← nttCompressionWeightRows count rest
        ok (tail.map (List.cons ⟨weights, fits⟩))
      else fail .integerOverflow

open FormalProof4FHE.HasteBoots in
theorem ntt_compression_weight_rows_exact (count : Std.Usize)
    (small : count.val ≤ NativeFields.goldilocksModulus) (challenges : List Std.U64) :
    ∃ weightRows, nttCompressionWeightRows count challenges = ok (some weightRows) ∧
      List.Forall₂ (fun (weights : Slice Std.U64) point =>
        NativeGoldLagrangeWeights.weights count.val point = some (weights.val.map wireWord))
        weightRows (challenges.map wireWord) := by
  induction challenges with
  | nil => exact ⟨[], rfl, .nil⟩
  | cons point rest ih =>
    obtain ⟨model, modelAt, _⟩ :=
      NativeGoldLagrangeWeights.weights_complete count.val small (wireWord point)
    have length := NativeGoldLagrangeWeights.weights_length count.val small (wireWord point) model modelAt
    have fits : (model.map nttFieldWord).length ≤ Usize.max := by
      rw [List.length_map, length]
      scalar_tac
    obtain ⟨tail, tailRun, tailAt⟩ := ih
    let row : Slice Std.U64 := ⟨model.map nttFieldWord, fits⟩
    have rowAt : row.val.map wireWord = model := by
      change (model.map nttFieldWord).map wireWord = model
      rw [List.map_map]
      exact List.map_id _
    refine ⟨row :: tail, ?_, .cons (modelAt.trans (congrArg some rowAt.symm)) tailAt⟩
    simp only [nttCompressionWeightRows, ntt_lagrange_weights_exact, modelAt, Option.map_some, bind_tc_ok,
      dite_eq_left fits, tailRun, row]

/-- Construct a compression pair from the challenge words, using the checked
weight routine for each coordinate before assembling the matrices. -/
def nttCompressionFromChallenge (copy : core.marker.Copy Std.U64) (width : Std.Usize) :
    core.ops.function.FnMut Unit (alloc.vec.Vec Std.U64)
      (core.result.Result (statement.GroupPair Std.U64) String) :=
  let build := fun (challenge : alloc.vec.Vec Std.U64) => do
    let count ← 2#usize * width
    match ← nttCompressionWeightRows count challenge.val with
    | none => fail .panic
    | some rows =>
      let pair ← nttRawCompressionPair copy width rows
      ok (.Ok pair)
  { FnOnceInst := ⟨fun _ => build⟩
    call_mut := fun state challenge => do
      let result ← build challenge
      ok (result, state) }

open FormalProof4FHE.HasteBoots in
theorem ntt_compression_from_challenge_exact (target : System.Platform.numBits = 64)
    (copy : core.marker.Copy Std.U64) (width : Std.Usize) (small : 2 * width.val ≤ NativeFields.goldilocksModulus)
    (challenge : alloc.vec.Vec Std.U64) (widthAt : width.val = challenge.val.length)
    (pair : NativeGoldCoefficientsQuery.Pair)
    (computed : NativeGoldPackedChallengePair.challengePair (challenge.val.map wireWord) = some pair) :
    ∃ native, (nttCompressionFromChallenge copy width).call_mut () challenge = ok (.Ok native, ()) ∧
      NativeGoldPcsWire.pairModel (batchLivePairModel target native) = pair := by
  have maxAt : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
  have modulus : NativeFields.goldilocksModulus < 2 ^ 64 := by decide
  obtain ⟨count, counted, countAt⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := 2#usize) (y := width) (by change 2 * width.val ≤ Usize.max; omega))
  change count.val = 2 * width.val at countAt
  obtain ⟨rows, built, aligned⟩ := ntt_compression_weight_rows_exact count (by rwa [countAt]) challenge.val
  rw [countAt] at aligned
  obtain ⟨native, assembled, decoded⟩ := ntt_raw_compression_pair_exact target copy width
    rows (challenge.val.map wireWord) (by simpa only [List.length_map] using widthAt)
    small aligned pair computed
  exact ⟨native, by simp only [nttCompressionFromChallenge, counted, built, assembled, bind_tc_ok], decoded⟩

private def batchLiveRightCoefficients (count : Std.Usize)
    (query : alloc.vec.Vec (statement.GroupPair Std.U64)) : List (List Std.U64 × List Std.U64) :=
  (query.val.drop count.val).map (fun pair => (pair.zero.values.val, pair.one.values.val))

/-- Finish the batch using the group array computed from the original queries. -/
def batchGroupedClaimFinish
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64))
    (count : Std.Usize) (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (workers : core.result.Result Unit String) : Result (core.result.Result Unit String) :=
  let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
    statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
  do
    let (_, groups) ← statement.batch_group_queries eq queries count
    statement.batch_finish_tail
      (selectedBatchClaimCallback queries responses values (alloc.vec.Vec.deref groups)
        alloc.vec.Vec.deref alloc.vec.Vec.deref (batchLiveRightCoefficients count) c width cols)
      workers () (Slice.len queries)

open FormalProof4FHE.HasteBoots in
private theorem prepared_batch_query_slot
    (target : System.Platform.numBits = 64)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (modeled : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = modeled.val)
    (query : alloc.vec.Vec (statement.GroupPair Std.U64)) (member : query ∈ queries.val) :
    ∃ slot : Fin modeled.val.length, modeled.val.get slot = batchLiveQueryModel target query := by
  have projected : batchLiveQueryModel target query ∈ modeled.val := by
    rw [← queriesAt]
    exact List.mem_map.mpr ⟨query, member, rfl⟩
  exact List.mem_iff_get.mp projected

open FormalProof4FHE.HasteBoots in
/-- Extracted grouping returns both the representative count used by the
opening dimensions guard and the group array reused by the claim loop. -/
theorem batch_live_groups_of_query_bounds
    (target : System.Platform.numBits = 64)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (modeled : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (queriesAt : queries.val.map (batchLiveQueryModel target) = modeled.val)
    (count : Std.Usize)
    (bounds : ∀ query ∈ queries.val, count.val ≤ query.val.length) :
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ∃ representatives groups, statement.batch_group_queries eq queries count = ok (representatives, groups) ∧
      representatives.len.val = NativeGoldQueryGroups.groupCount count.val modeled ∧
      groups.val.map UScalar.val = (BatchGrouping.compute (NativeGoldQueryGroups.keys count.val modeled)).2 ∧
      representatives.val.map UScalar.val = batchRepresentativePositions count.val modeled := by
  intro eq
  have arraysAt : queries.val.map (fun pairs => pairs.val.map batchGroupPairKey) =
      modeled.val.map (fun pairs => pairs.val.map NativeGoldQueryGroups.pairKey) := by
    rw [← queriesAt, List.map_map]
    apply List.map_congr_left
    intro query _
    change query.val.map batchGroupPairKey =
      (query.val.map (batchLivePairModel target)).map NativeGoldQueryGroups.pairKey
    rw [List.map_map]
    apply List.map_congr_left
    intro pair _
    simp [batchGroupPairKey, batchGroupMatrixKey, batchLivePairModel, batchLiveMatrixModel, batchLiveRowModel,
      NativeGoldQueryGroups.pairKey, NativeGoldQueryGroups.matrixKey, List.map_map, Function.comp_def]
  obtain ⟨representatives, groups, grouped, groupsAt, first⟩ :=
    batch_live_group_queries_exact queries modeled arraysAt count bounds
  have numGroups := congrArg List.length (congrArg Prod.fst groupsAt)
  exact ⟨representatives, groups, grouped,
    by simpa only [alloc.vec.Vec.len_val, List.length_map] using numGroups, congrArg Prod.snd groupsAt, first⟩

open FormalProof4FHE.HasteBoots in
/-- Compute the shape guard's group count immediately after binding, before
any response shape check or transcript sampling. -/
theorem bound_batch_groups_exact
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World) (bound : NativeGoldBatchBinding.Bound)
    (binding : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = bound.queries.val)
    (count : Std.Usize) (leftAt : count.val = ctx.parameters.leftVariables.val)
    (leftFits : ctx.parameters.leftVariables.val ≤ ctx.parameters.numVariables.val) :
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ∃ representatives groups, statement.batch_group_queries eq queries count = ok (representatives, groups) ∧
      representatives.len.val = NativeGoldQueryGroups.groupCount ctx.parameters.leftVariables.val bound.queries ∧
      groups.val.map UScalar.val = (BatchGrouping.compute
        (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val bound.queries)).2 ∧
      representatives.val.map UScalar.val = batchRepresentativePositions ctx.parameters.leftVariables.val bound.queries := by
  obtain ⟨valid, _, _, same, _⟩ := NativeGoldBatchBinding.bound_origin NativeGoldBlockCode.description.row
    ctx.parameters ctx.parent ctx.root ctx.queries ctx.values world bound binding
  subst bound
  have checks := (NativeGoldBatchBinding.check_iff _ _ _).mp valid
  have bounds (query : alloc.vec.Vec (statement.GroupPair Std.U64)) (member : query ∈ queries.val) :
      count.val ≤ query.val.length := by
    obtain ⟨slot, atSlot⟩ := prepared_batch_query_slot target queries ctx.queries queriesAt query member
    have valueBound : slot.val < ctx.values.val.length := by rw [← checks.2.1]; exact slot.isLt
    have pair := checks.2.2.get slot.isLt valueBound
    have arity := ((NativeGoldPcsBinding.check_iff _ _ _).mp pair).1
    change (ctx.queries.val.get slot).val.length = ctx.parameters.numVariables.val at arity
    rw [atSlot] at arity
    simp only [batchLiveQueryModel, List.length_map] at arity
    rw [leftAt, arity]
    exact leftFits
  simpa only [leftAt] using batch_live_groups_of_query_bounds target queries ctx.queries queriesAt count bounds

open FormalProof4FHE.HasteBoots in
/-- The extracted grouping loop computes the group array for the original
prepared queries and the live left-variable count. -/
theorem prepared_batch_groups_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (count : Std.Usize) (leftAt : count.val = ctx.parameters.leftVariables.val) :
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    ∃ representatives groups, statement.batch_group_queries eq queries count = ok (representatives, groups) ∧
      groups.val.map UScalar.val = (BatchGrouping.compute
        (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2 := by
  intro eq
  have shape := NativeBrakedownParameters.build_spec NativeGoldBlockCode.description ctx.parameters
    work.geometry (NativeGoldBatchResponseMeaning.prepared_geometry ctx world work prepared)
  have bounds (query : alloc.vec.Vec (statement.GroupPair Std.U64)) (member : query ∈ queries.val) :
      count.val ≤ query.val.length := by
    obtain ⟨slot, atSlot⟩ := prepared_batch_query_slot target queries work.binding.queries queriesAt query member
    have arity := NativeGoldBatchFinishingMeaning.prepared_query_length ctx world work prepared slot
    rw [atSlot] at arity
    simp only [NativeGoldPcsWire.Query.models, batchLiveQueryModel, List.length_map] at arity
    rw [leftAt, arity]
    exact shape.basic.2.1
  obtain ⟨representatives, groups, grouped, _, groupsAt, _⟩ :=
    batch_live_groups_of_query_bounds target queries work.binding.queries queriesAt count bounds
  exact ⟨representatives, groups, grouped, by simpa only [leftAt] using groupsAt⟩

open FormalProof4FHE.HasteBoots in
/-- The prepared Rust query arrays supply the prefix keys and right suffix
used in the grouping loop and claim finish. The finished group array is
computed by the extracted loop over the same native query slice. -/
theorem prepared_batch_grouped_claim_finish_return
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (responsesAt : responses.val.map (batchLiveRowModel target) = ctx.opening.evaluations.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = work.binding.values.val)
    (count : Std.Usize) (leftAt : count.val = ctx.parameters.leftVariables.val)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (workers : core.result.Result Unit String) :
    batchGroupedClaimFinish queries responses values count c width cols workers =
      ok (match workers with
        | .Err error => .Err error
        | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
            then .Ok () else .Err "incorrect batch opening value") := by
  have coefficientsExact (query : alloc.vec.Vec (statement.GroupPair Std.U64)) (member : query ∈ queries.val) :
      (batchLiveRightCoefficients count query).map (packedRawPair width) =
        (batchLiveQueryModel target query).models.drop ctx.parameters.leftVariables.val := by
    obtain ⟨slot, atSlot⟩ := prepared_batch_query_slot target queries work.binding.queries queriesAt query member
    have valid := NativeGoldBatchPcsProgram.prepared_query_valid ctx world work prepared slot
    rw [atSlot] at valid
    simp only [NativeGoldPcsWire.Query.models, batchLiveQueryModel, List.map_map, Function.comp_def] at valid
    change ((query.val.drop count.val).map (fun pair => (pair.zero.values.val, pair.one.values.val))).map
      (packedRawPair width) =
      ((query.val.map (batchLivePairModel target)).map NativeGoldPcsWire.pairModel).drop
        ctx.parameters.leftVariables.val
    simp only [← leftAt, List.map_drop, List.map_map, Function.comp_def]
    apply congrArg (List.drop count.val)
    apply List.map_congr_left
    intro pair pairMember
    have validPair := valid _ (List.mem_map.mpr ⟨pair, pairMember, rfl⟩)
    have zero := (NativeGoldMatrix.validate_iff _ _).mp validPair.1 |>.2.1
    have one := (NativeGoldMatrix.validate_iff _ _).mp validPair.2 |>.2.1
    change pair.zero.width.val = ctx.parameters.width.val at zero
    change pair.one.width.val = ctx.parameters.width.val at one
    simp only [packedRawPair, batchLivePairModel, batchLiveMatrixModel, batchLiveRowModel,
      NativeGoldPcsWire.pairModel, NativeGoldPcsWire.Matrix.model, zero, one, w]
  obtain ⟨_, groups, grouped, groupsAt⟩ :=
    prepared_batch_groups_exact target ctx world work prepared queries queriesAt count leftAt
  simp only [batchGroupedClaimFinish, grouped, bind_tc_ok]
  exact prepared_batch_selected_claim_finish_return target ctx world work prepared queries responses values
    (alloc.vec.Vec.deref groups) (batchLiveQueryModel target) (batchLiveRowModel target) (batchLiveRowModel target)
    queriesAt responsesAt valuesAt groupsAt
    alloc.vec.Vec.deref alloc.vec.Vec.deref (batchLiveRightCoefficients count) c width cols w right
    (fun _ => rfl) (fun _ => rfl) coefficientsExact workers

open FormalProof4FHE.HasteBoots in
/-- The three ordered Rust collectors supply the query and claim arrays for
both live batch openings from the sampled NTT obligations. -/
theorem sampled_ntt_collect_arrays_exact {E Q C V : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (points coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (pointsAt : points.val.map (fun row => row.val.map wireWord) = work.points)
    (coefficientRowsAt : coefficientRows.val.map (batchLiveRowModel target) = ctx.proof.coefficients.val)
    (evaluationRowsAt : evaluationRows.val.map (batchLiveRowModel target) = ctx.proof.evaluations.val)
    (buildQuery : core.ops.function.FnMut Q (alloc.vec.Vec Std.U64)
      (core.result.Result (alloc.vec.Vec (statement.GroupPair Std.U64)) E))
    (buildCoefficient : core.ops.function.FnMut C (alloc.vec.Vec Std.U64)
      (core.result.Result (alloc.vec.Vec Std.U64) E))
    (buildEvaluation : core.ops.function.FnMut V (alloc.vec.Vec Std.U64)
      (core.result.Result (alloc.vec.Vec Std.U64) E))
    (queryState : Q) (coefficientState : C) (evaluationState : V)
    (queryExact : ∀ (point : alloc.vec.Vec Std.U64) query, calibratedNttSourceQuery target ctx.shape
      work.compression.pairs (point.val.map wireWord) = some query → ∀ state,
      ∃ actual updated, buildQuery.call_mut state point = ok (.Ok actual, updated) ∧
        batchLiveQueryModel target actual = query)
    (coefficientExact : ∀ row value, NativeGoldNttRelationData.compressedValue ctx.shape
      work.compression.pairs (batchLiveRowModel target row) = some value → ∀ state,
      ∃ actual updated, buildCoefficient.call_mut state row = ok (.Ok actual, updated) ∧
        batchLiveRowModel target actual = value)
    (evaluationExact : ∀ row value, NativeGoldNttRelationData.compressedValue ctx.shape
      work.compression.pairs (batchLiveRowModel target row) = some value → ∀ state,
      ∃ actual updated, buildEvaluation.call_mut state row = ok (.Ok actual, updated) ∧
        batchLiveRowModel target actual = value) :
    ∃ queries coefficients evaluations,
      statement.ntt_collect_opening_inputs buildQuery buildCoefficient buildEvaluation
        points coefficientRows evaluationRows queryState coefficientState evaluationState =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  have prepared := (NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled).2.2.2.2.2.2
  obtain ⟨queriesRelated, coefficientsRelated, evaluationsRelated⟩ :=
    NativeGoldNttRelationData.prepare_spec ctx.shape ctx.proof work.points work.compression.pairs work.obligations prepared
  obtain ⟨queries, queriesAt, queryContents⟩ := ntt_collect_rows_model_exact buildQuery points queryState
    (fun point => point.val.map wireWord) (batchLiveQueryModel target)
    (NativeGoldNttRelationData.sourceQuery ctx.shape work.compression.pairs)
    work.obligations.queries.val (by rw [pointsAt]; exact queriesRelated) (by
      intro point query computed
      apply queryExact point query
      rw [calibrated_ntt_source_query_exact]
      exact computed)
  obtain ⟨coefficients, coefficientsAt, coefficientContents⟩ :=
    ntt_collect_rows_model_exact buildCoefficient coefficientRows coefficientState
      (batchLiveRowModel target) (batchLiveRowModel target)
      (NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs)
      work.obligations.coefficients.val (by rw [coefficientRowsAt]; exact coefficientsRelated) coefficientExact
  obtain ⟨evaluations, evaluationsAt, evaluationContents⟩ :=
    ntt_collect_rows_model_exact buildEvaluation evaluationRows evaluationState
      (batchLiveRowModel target) (batchLiveRowModel target)
      (NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs)
      work.obligations.evaluations.val (by rw [evaluationRowsAt]; exact evaluationsRelated) evaluationExact
  exact ⟨queries, coefficients, evaluations,
    by simp only [statement.ntt_collect_opening_inputs, queriesAt, coefficientsAt, evaluationsAt,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok],
    queryContents, coefficientContents, evaluationContents⟩

open FormalProof4FHE.HasteBoots in
private theorem packed_evaluation_matrix_widths
    (table : NativeGoldPackedFold.Table) (pairs : List NativeGoldCoefficientsQuery.Pair)
    (words : List NativeFieldRepresentation.GoldWord)
    (evaluated : NativeGoldPackedFold.evaluate table pairs = some words) :
    ∀ pair ∈ pairs, pair.zero.width = table.width ∧ pair.one.width = table.width := by
  have loopWidths (current final : NativeGoldPackedFold.Table)
      (remaining : List NativeGoldCoefficientsQuery.Pair)
      (ran : NativeGoldPackedFold.loop current remaining = some final) :
      ∀ pair ∈ remaining, pair.zero.width = current.width ∧ pair.one.width = current.width := by
    induction remaining generalizing current with
    | nil => simp
    | cons head tail ih =>
      obtain ⟨next, step, continued⟩ := Option.bind_eq_some_iff.mp ran
      have width := (NativeGoldPackedFold.fold_spec current next head step).2.2
      intro pair member
      rcases List.mem_cons.mp member with rfl | other
      · unfold NativeGoldPackedFold.fold at step
        split at step
        next valid =>
          have checks := (Bool.and_eq_true_iff.mp valid).1
          have zero := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checks).1).2
          have one := (Bool.and_eq_true_iff.mp checks).2
          exact ⟨((NativeGoldMatrix.validate_iff _ _).mp zero).2.1,
            ((NativeGoldMatrix.validate_iff _ _).mp one).2.1⟩
        next => contradiction
      · simpa only [width] using ih next continued pair other
  unfold NativeGoldPackedFold.evaluate at evaluated
  split at evaluated
  · obtain ⟨final, ran, _⟩ := Option.map_eq_some_iff.mp evaluated
    exact loopWidths table final pairs ran
  · contradiction

/-- The checked 64-bit shift and multiplication in the Rust table constructor. -/
private def nttPackedTableSize (numVars width : Nat) : Option Nat :=
  if numVars < 64 then
    let size := 2 ^ numVars * width
    if size < 2 ^ 64 then some size else none
  else none

open FormalProof4FHE.HasteBoots in
theorem ntt_packed_evaluator_guards
    (shape : NativeGoldNttRelationWire.Shape) (width : Std.Usize)
    (widthAt : width.val = shape.width.val)
    (input : alloc.vec.Vec Std.U64) (compression : Slice (statement.GroupPair Std.U64))
    (pairs : List NativeGoldCoefficientsQuery.Pair) (arity : compression.val.length = pairs.length)
    (words : List NativeFieldRepresentation.GoldWord)
    (evaluated : NativeGoldPackedFold.evaluate
      ⟨NativeGoldNttRelationWire.coefficientVariables shape, shape.width.val, input.val.map wireWord⟩
      pairs = some words) :
    let numVars := NativeGoldNttRelationWire.coefficientVariables shape
    numVars < 2 ^ 32 ∧ width.val ≠ 0 ∧
      nttPackedTableSize numVars width.val = some input.val.length ∧
      compression.val.length = numVars := by
  unfold NativeGoldPackedFold.evaluate at evaluated
  split at evaluated
  next checked =>
    obtain ⟨valid, count⟩ := Bool.and_eq_true_iff.mp checked
    obtain ⟨shift, nonzero, product, size⟩ := (NativeGoldPackedFold.validate_iff _).mp valid
    change NativeGoldNttRelationWire.coefficientVariables shape < 64 at shift
    simp only [List.length_map] at size
    refine ⟨by omega, widthAt ▸ nonzero, ?_, arity.trans (of_decide_eq_true count)⟩
    simp only [nttPackedTableSize, widthAt, shift, product, ite_true, size]
  next => contradiction

/-- The extracted constructor and evaluator guards accept these
successful dimensions, using the same checked 64-bit shift and product. -/
theorem ntt_packed_extracted_guard_accepts
    (target : System.Platform.numBits = 64)
    (numVars width length query : Std.Usize) (nonzero : width.val ≠ 0)
    (size : nttPackedTableSize numVars.val width.val = some length.val)
    (arity : query.val = numVars.val) :
    statement.ntt_packed_guard numVars width length query = ok 0#u8 := by
  unfold nttPackedTableSize at size
  split at size
  next shift =>
    dsimp only at size
    split at size
    next fits =>
      have lengthAt := Option.some.inj size
      obtain ⟨shifted, shiftRun, shiftAt⟩ := ntt_constructor_shift_exact target numVars
      simp only [shift, ite_true] at shiftAt
      cases shifted with
      | none => contradiction
      | some power =>
        have powerAt : power.val = 2 ^ numVars.val := Option.some.inj shiftAt
        have product := Usize.checked_mul_bv_spec power width
        have maxAt : Usize.max + 1 = 2 ^ 64 := by
          rw [Usize.max_succ_eq_pow, target]
        cases mul : Usize.checked_mul power width with
        | none =>
          rw [mul] at product
          have overflow : Usize.max < power.val * width.val := product
          rw [powerAt] at overflow
          omega
        | some actual =>
          rw [mul] at product
          have actualAt : actual.val = power.val * width.val := product.2.1
          rw [powerAt, lengthAt] at actualAt
          have lengthEq : actual = length := UScalar.eq_of_val_eq actualAt
          have queryEq : query = numVars := UScalar.eq_of_val_eq arity
          have widthNe : width ≠ 0#usize := fun eq => nonzero (congrArg UScalar.val eq)
          have castOk : numVars.val ≤ U32.rMax := by
            change numVars.val ≤ 2 ^ 32 - 1
            omega
          simp [statement.ntt_packed_guard, lift, castOk, shiftRun, mul, widthNe, lengthEq, queryEq]
    next => contradiction
  next => contradiction

private theorem ntt_packed_fold_loop_unfold {T B E F : Type}
    (call : core.ops.function.FnMut F (B × T) (core.result.Result B E))
    (query : Slice T) (buffer : B) (state : F) (index : Std.Usize) :
    statement.ntt_packed_fold_loop_loop call query buffer state index =
      match statement.ntt_packed_fold_loop_loop.body call query buffer state index with
      | ok (.cont (next, updated, advanced)) =>
        statement.ntt_packed_fold_loop_loop call query next updated advanced
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.ntt_packed_fold_loop_loop
  rw [loop]
  dsimp only
  cases statement.ntt_packed_fold_loop_loop.body call query buffer state index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

private def nttPackedFoldStep (copy : core.marker.Copy Std.U64) (width : Std.Usize)
    (buffer : Slice Std.U64) (pair : statement.GroupPair Std.U64) : Result (Slice Std.U64) :=
  packedDispatchedFold copy ⟨BitVec.ofNat _ (buffer.length / width.val)⟩ width
    pair.zero.values.val pair.one.values.val buffer

/-- The extracted evaluator passes each updated buffer to the next fold. -/
def nttPackedFoldCallback (copy : core.marker.Copy Std.U64) (width : Std.Usize) :
    core.ops.function.FnMut Unit (Slice Std.U64 × statement.GroupPair Std.U64)
      (core.result.Result (Slice Std.U64) String) :=
  let run := fun args : Slice Std.U64 × statement.GroupPair Std.U64 => do
    let output ← nttPackedFoldStep copy width args.1 args.2
    ok (.Ok output)
  { FnOnceInst := ⟨fun _ => run⟩
    call_mut := fun state args => do
      let result ← run args
      ok (result, state) }

/-- The extracted indexed traversal returns the same buffer as the verified
packed suffix, using the native compression matrices in slice order. -/
theorem ntt_packed_fold_loop_exact (copy : core.marker.Copy Std.U64) (width : Std.Usize)
    (query : Slice (statement.GroupPair Std.U64)) (input output : Slice Std.U64)
    (evaluated : packedBufferSuffix copy width input
      (query.val.map (fun pair => (pair.zero.values.val, pair.one.values.val))) = ok output) :
    statement.ntt_packed_fold_loop (nttPackedFoldCallback copy width) query input () =
      ok (.Ok output) := by
  let raw := fun pair : statement.GroupPair Std.U64 => (pair.zero.values.val, pair.one.values.val)
  have traverse (remaining : List (statement.GroupPair Std.U64)) (index : Std.Usize)
      (buffer : Slice Std.U64) (suffix : query.val.drop index.val = remaining)
      (ran : packedBufferSuffix copy width buffer (remaining.map raw) = ok output) :
      statement.ntt_packed_fold_loop_loop (nttPackedFoldCallback copy width) query buffer () index =
        ok (.Ok output) := by
    induction remaining generalizing index buffer with
    | nil =>
      have atEnd : ¬ index < Slice.len query := by
        change ¬ index.val < (Slice.len query).val
        rw [Slice.len_val]
        exact Nat.not_lt.mpr (List.drop_eq_nil_iff.mp suffix)
      have same : buffer = output := Result.ok.inj ran
      rw [ntt_packed_fold_loop_unfold]
      simp [statement.ntt_packed_fold_loop_loop.body, atEnd, same]
    | cons pair tail ih =>
      have remainingSize := congrArg List.length suffix
      simp only [List.length_drop, List.length_cons] at remainingSize
      have inside : index.val < query.val.length := by omega
      have guard : index < Slice.len query := by
        change index.val < (Slice.len query).val
        rwa [Slice.len_val]
      obtain ⟨actualPair, read, readAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec query index inside)
      rw [List.drop_eq_getElem_cons inside] at suffix
      obtain ⟨pairAt, tailAt⟩ := List.cons.inj suffix
      have selected := readAt.trans pairAt
      change (do
        let next ← nttPackedFoldStep copy width buffer pair
        packedBufferSuffix copy width next (tail.map raw)) = ok output at ran
      cases folded : nttPackedFoldStep copy width buffer pair with
      | fail _ | div => simp [folded] at ran
      | ok next =>
        simp only [folded, bind_tc_ok] at ran
        have cap := query.length_ineq
        obtain ⟨advanced, advancedRun, advancedAt⟩ :=
          WP.spec_imp_exists (Usize.add_spec (x := index) (y := 1#usize)
            (by change index.val + 1 ≤ Usize.max; omega))
        change advanced.val = index.val + 1 at advancedAt
        have completed := ih advanced next (by simpa only [advancedAt] using tailAt) ran
        have called : (nttPackedFoldCallback copy width).call_mut () (buffer, pair) =
            ok (.Ok next, ()) := by
          simp only [nttPackedFoldCallback, folded, bind_tc_ok]
        rw [ntt_packed_fold_loop_unfold]
        simp [statement.ntt_packed_fold_loop_loop.body, guard, read, selected, called,
          core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, advancedRun, completed]
  exact traverse query.val 0#usize input (by simp) evaluated

open FormalProof4FHE.HasteBoots in
/-- Use the same native compression matrices and stored row words as the
in-place packed evaluator, then return the completed vector to the collector. -/
def nttPackedClaimCallback (copy : core.marker.Copy Std.U64) (numVars width : Std.Usize)
    (compression : Slice (statement.GroupPair Std.U64)) :
    core.ops.function.FnMut Unit (alloc.vec.Vec Std.U64) (core.result.Result (alloc.vec.Vec Std.U64) String) :=
  let evaluate := fun input : alloc.vec.Vec Std.U64 => do
    let guard ← statement.ntt_packed_guard numVars width (Slice.len (alloc.vec.Vec.deref input))
      (Slice.len compression)
    if guard = 1#u8 then
      return .Err "invalid matrix-weighted shape: variable count overflow"
    if guard = 2#u8 then
      return .Err "invalid matrix-weighted shape: table length or width"
    if guard = 3#u8 then
      return .Err "invalid matrix-weighted shape: query variable count"
    let folded ← statement.ntt_packed_fold_loop (nttPackedFoldCallback copy width) compression
      (alloc.vec.Vec.deref input) ()
    match folded with
    | .Ok output => ok (.Ok ⟨output.val, output.property⟩)
    | .Err error => ok (.Err error)
  { FnOnceInst := ⟨fun _ => evaluate⟩
    call_mut := fun state row => do
      let result ← evaluate row
      ok (result, state) }

open FormalProof4FHE.HasteBoots in
/-- Successful model compression certifies the native fold and the original
claim words, using the native compression array without rebuilding its matrices. -/
theorem ntt_packed_claim_callback_exact
    (target : System.Platform.numBits = 64) (shape : NativeGoldNttRelationWire.Shape)
    (copy : core.marker.Copy Std.U64) (numVars width : Std.Usize) (widthAt : width.val = shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables shape)
    (compression : Slice (statement.GroupPair Std.U64)) (pairs : List NativeGoldCoefficientsQuery.Pair)
    (compressionAt : compression.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) = pairs)
    (input : alloc.vec.Vec Std.U64) (response : NativeLookupRequestWire.Row)
    (computed : NativeGoldNttRelationData.compressedValue shape pairs (batchLiveRowModel target input) = some response) :
    ∃ actual, (nttPackedClaimCallback copy numVars width compression).call_mut () input = ok (.Ok actual, ()) ∧
      batchLiveRowModel target actual = response := by
  obtain ⟨words, evaluated, framed⟩ := Option.bind_eq_some_iff.mp computed
  have frame := NativeGoldNttRelationData.vector_spec _ _ framed
  let table : NativeGoldPackedFold.Table :=
    ⟨NativeGoldNttRelationWire.coefficientVariables shape, shape.width.val, input.val.map wireWord⟩
  change NativeGoldPackedFold.evaluate table pairs = some words at evaluated
  have arity := congrArg List.length compressionAt
  rw [List.length_map] at arity
  obtain ⟨_, nonzero, size, count⟩ :=
    ntt_packed_evaluator_guards shape width widthAt input compression pairs arity words evaluated
  have guard := ntt_packed_extracted_guard_accepts target numVars width
    (Slice.len (alloc.vec.Vec.deref input)) (Slice.len compression) nonzero
    (by rw [numVarsAt]; exact size) (by rw [numVarsAt]; exact count)
  have exactPairs : (compression.val.map (fun pair => (pair.zero.values.val, pair.one.values.val))).map
      (packedRawPair width) = pairs := by
    rw [← compressionAt, List.map_map]
    apply List.map_congr_left
    intro pair member
    have known := packed_evaluation_matrix_widths table pairs words evaluated
      (NativeGoldPcsWire.pairModel (batchLivePairModel target pair))
      (compressionAt ▸ List.mem_map.mpr ⟨pair, member, rfl⟩)
    change pair.zero.width.val = shape.width.val ∧ pair.one.width.val = shape.width.val at known
    simp only [Function.comp_def, packedRawPair, batchLivePairModel, batchLiveMatrixModel, batchLiveRowModel,
      NativeGoldPcsWire.pairModel, NativeGoldPcsWire.Matrix.model, known.1, known.2, widthAt]
  obtain ⟨output, ran, outputAt⟩ := packed_buffer_evaluate_exact table pairs words evaluated copy width
    widthAt _ exactPairs (alloc.vec.Vec.deref input) rfl
  refine ⟨⟨output.val, output.property⟩, ?_, ?_⟩
  · have loopRun := ntt_packed_fold_loop_exact copy width compression (alloc.vec.Vec.deref input) output ran
    simp [nttPackedClaimCallback, guard, loopRun, bind_tc_ok]
  · exact Subtype.ext (outputAt.trans frame.symm)

open FormalProof4FHE.HasteBoots in
/-- Instantiate both extracted claim collectors with the checked packed-buffer
callback and recover the two prepared claim arrays. -/
theorem sampled_ntt_packed_claim_arrays_exact
    (target : System.Platform.numBits = 64) (ctx : NativeGoldNttRelationProgram.Context)
    (world : InputIndexedOracle.World) (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (numVars width : Std.Usize) (widthAt : width.val = ctx.shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (compression : Slice (statement.GroupPair Std.U64))
    (compressionAt : compression.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
      work.compression.pairs)
    (coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (coefficientRowsAt : coefficientRows.val.map (batchLiveRowModel target) = ctx.proof.coefficients.val)
    (evaluationRowsAt : evaluationRows.val.map (batchLiveRowModel target) = ctx.proof.evaluations.val) :
    let build := nttPackedClaimCallback copy numVars width compression
    ∃ coefficients evaluations,
      statement.ntt_collect_rows build coefficientRows () = ok (.Ok coefficients) ∧
      statement.ntt_collect_rows build evaluationRows () = ok (.Ok evaluations) ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  intro build
  have prepared := (NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled).2.2.2.2.2.2
  have specs := NativeGoldNttRelationData.prepare_spec ctx.shape ctx.proof work.points work.compression.pairs
    work.obligations prepared
  have checked (row : alloc.vec.Vec Std.U64) (response : NativeLookupRequestWire.Row)
      (computed : NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs
        (batchLiveRowModel target row) = some response) (state : Unit) :
      ∃ actual updated, build.call_mut state row = ok (.Ok actual, updated) ∧
        batchLiveRowModel target actual = response := by
    cases state
    obtain ⟨actual, ran, words⟩ := ntt_packed_claim_callback_exact target ctx.shape copy numVars width widthAt numVarsAt
      compression work.compression.pairs compressionAt row response computed
    exact ⟨actual, (), ran, words⟩
  obtain ⟨coefficients, coRun, coAt⟩ := ntt_collect_rows_model_exact build coefficientRows ()
    (batchLiveRowModel target) (batchLiveRowModel target)
    (NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs)
    work.obligations.coefficients.val (by rw [coefficientRowsAt]; exact specs.2.1) checked
  obtain ⟨evaluations, evRun, evAt⟩ := ntt_collect_rows_model_exact build evaluationRows ()
    (batchLiveRowModel target) (batchLiveRowModel target)
    (NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs)
    work.obligations.evaluations.val (by rw [evaluationRowsAt]; exact specs.2.2) checked
  exact ⟨coefficients, evaluations, coRun, evRun, coAt, evAt⟩

open FormalProof4FHE.HasteBoots in
/-- The prepared opening inputs use the checked packed evaluator for both
claim arrays. The source-query callback supplies the remaining array. -/
theorem sampled_ntt_packed_opening_inputs_exact {Q : Type}
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (numVars width : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (compression : Slice (statement.GroupPair Std.U64))
    (compressionAt : compression.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
      work.compression.pairs)
    (points coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (pointsAt : points.val.map (fun row => row.val.map wireWord) = work.points)
    (coefficientRowsAt : coefficientRows.val.map (batchLiveRowModel target) = ctx.proof.coefficients.val)
    (evaluationRowsAt : evaluationRows.val.map (batchLiveRowModel target) = ctx.proof.evaluations.val)
    (buildQuery : core.ops.function.FnMut Q (alloc.vec.Vec Std.U64)
      (core.result.Result (alloc.vec.Vec (statement.GroupPair Std.U64)) String))
    (queryState : Q)
    (queryExact : ∀ (point : alloc.vec.Vec Std.U64) query, calibratedNttSourceQuery target ctx.shape
      work.compression.pairs (point.val.map wireWord) = some query → ∀ state,
      ∃ actual updated, buildQuery.call_mut state point = ok (.Ok actual, updated) ∧
        batchLiveQueryModel target actual = query) :
    let build := nttPackedClaimCallback copy numVars width compression
    ∃ queries coefficients evaluations,
      statement.ntt_collect_opening_inputs buildQuery build build points coefficientRows evaluationRows queryState () () =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  intro build
  have checked (row : alloc.vec.Vec Std.U64) (response : NativeLookupRequestWire.Row)
      (computed : NativeGoldNttRelationData.compressedValue ctx.shape work.compression.pairs
        (batchLiveRowModel target row) = some response) (state : Unit) :
      ∃ actual updated, build.call_mut state row = ok (.Ok actual, updated) ∧
        batchLiveRowModel target actual = response := by
    cases state
    obtain ⟨actual, ran, words⟩ := ntt_packed_claim_callback_exact target ctx.shape copy numVars width widthAt numVarsAt
      compression work.compression.pairs compressionAt row response computed
    exact ⟨actual, (), ran, words⟩
  exact sampled_ntt_collect_arrays_exact target ctx world work sampled points coefficientRows evaluationRows
    pointsAt coefficientRowsAt evaluationRowsAt buildQuery build build queryState () () queryExact checked checked

open FormalProof4FHE.HasteBoots in
/-- All three collectors use the checked raw builders for their opening inputs. -/
theorem sampled_ntt_raw_opening_inputs_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (numVars width : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (compression : Slice (statement.GroupPair Std.U64))
    (compressionAt : compression.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
      work.compression.pairs)
    (points coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (pointsAt : points.val.map (fun row => row.val.map wireWord) = work.points)
    (coefficientRowsAt : coefficientRows.val.map (batchLiveRowModel target) = ctx.proof.coefficients.val)
    (evaluationRowsAt : evaluationRows.val.map (batchLiveRowModel target) = ctx.proof.evaluations.val) :
    let build := nttPackedClaimCallback copy numVars width compression
    ∃ queries coefficients evaluations,
      statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
        build build points coefficientRows evaluationRows () () () =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  apply sampled_ntt_packed_opening_inputs_exact target ctx world work sampled copy numVars width widthAt numVarsAt
    compression compressionAt points coefficientRows evaluationRows pointsAt coefficientRowsAt evaluationRowsAt
  intro point query computed state
  cases state
  obtain ⟨actual, ran, words⟩ := ntt_source_query_constructor_exact target ctx.shape width widthAt
    positive fits compression work.compression.pairs compressionAt point query computed
  exact ⟨actual, (), ran, words⟩

open FormalProof4FHE.HasteBoots in
/-- Feed the raw atomic row challenge into the checked NTT opening-input collectors. -/
theorem sampled_ntt_from_row_challenge_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (numVars width chunk : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (rowChallenge : Slice Std.U64) (challengeAt : rowChallenge.val.map wireWord = work.rows.values)
    (compression : Slice (statement.GroupPair Std.U64))
    (compressionAt : compression.val.map (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) =
      work.compression.pairs)
    (coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (coefficientRowsAt : coefficientRows.val.map (batchLiveRowModel target) = ctx.proof.coefficients.val)
    (evaluationRowsAt : evaluationRows.val.map (batchLiveRowModel target) = ctx.proof.evaluations.val) :
    let build := nttPackedClaimCallback copy numVars width compression
    ∃ points queries coefficients evaluations,
      nttRawPointBuffer width chunk rowChallenge = ok (some points) ∧
      statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
        build build points coefficientRows evaluationRows () () () =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  have origin := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape
    ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  obtain ⟨points, built, pointsAt⟩ := ntt_raw_point_buffer_exact ctx.shape width chunk widthAt chunkAt
    rowChallenge work.points (by rw [challengeAt]; exact origin.2.2.2.1)
  obtain ⟨queries, coefficients, evaluations, result, queryAt, coefficientAt, evaluationAt⟩ :=
    sampled_ntt_raw_opening_inputs_exact target ctx world work sampled copy numVars width widthAt numVarsAt
      positive fits compression compressionAt points coefficientRows evaluationRows pointsAt coefficientRowsAt evaluationRowsAt
  exact ⟨points, queries, coefficients, evaluations, built, result, queryAt, coefficientAt, evaluationAt⟩

/-- Pass each completed native compression pair to the ordered Rust collector. -/
def nttCompressionPairCallback (copy : core.marker.Copy Std.U64) (width : Std.Usize) :
    core.ops.function.FnMut Unit (alloc.vec.Vec (alloc.vec.Vec Std.U64))
      (core.result.Result (statement.GroupPair Std.U64) String) :=
  let build := fun weights : alloc.vec.Vec (alloc.vec.Vec Std.U64) => do
    let pair ← nttRawCompressionPair copy width (weights.val.map alloc.vec.Vec.deref)
    ok (.Ok pair)
  { FnOnceInst := ⟨fun _ => build⟩
    call_mut := fun state weights => do
      let result ← build weights
      ok (result, state) }

open FormalProof4FHE.HasteBoots in
private def nttCompressionWeightsAt (width : Std.Usize)
    (weights : alloc.vec.Vec (alloc.vec.Vec Std.U64))
    (entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair) : Prop :=
  List.Forall₂ (fun (row : Slice Std.U64) point =>
    NativeGoldLagrangeWeights.weights (2 * width.val) point = some (row.val.map wireWord))
    (weights.val.map alloc.vec.Vec.deref) entry.1.values

open FormalProof4FHE.HasteBoots in
private theorem sampled_ntt_compression_entry_exact
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (width : Std.Usize) (widthAt : width.val = ctx.shape.width.val)
    (entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair)
    (member : entry ∈ work.compression.entries) :
    width.val = entry.1.values.length ∧
      NativeGoldPackedChallengePair.challengePair entry.1.values = some entry.2 := by
  have initialized := NativeGoldNttRelationSampling.initialized ctx.tables ctx.parent ctx.shape ctx.coefficients
    ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  have requests := NativeGoldNttRelationSampling.initialized_requests ctx.tables ctx.parent ctx.shape ctx.coefficients
    ctx.evaluations ctx.proof ctx.fieldFuel world work sampled
  obtain ⟨finished, pairAt⟩ := initialized.2.1 entry member
  have count := NativePrimeRequest.finished_length _ _ _ _ _ _ _ _ _ finished
  rw [(requests entry member).2] at count
  exact ⟨by rw [NativeGoldNttRelationSampling.Draw.values, List.length_map, count, widthAt], pairAt⟩

open FormalProof4FHE.HasteBoots in
/-- Build the native compression array in the order of completed sampler draws. -/
theorem sampled_ntt_raw_compression_array_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (width : Std.Usize) (widthAt : width.val = ctx.shape.width.val)
    (small : 2 * width.val ≤ NativeFields.goldilocksModulus)
    (weightDraws : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    (weightDrawsAt : List.Forall₂ (nttCompressionWeightsAt width) weightDraws.val work.compression.entries) :
    ∃ native, statement.ntt_collect_rows (nttCompressionPairCallback copy width) weightDraws () = ok (.Ok native) ∧
      (alloc.vec.Vec.deref native).val.map
        (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) = work.compression.pairs := by
  let model := fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)
  let cb := nttCompressionPairCallback copy width
  apply ntt_collect_rows_exact cb weightDraws () model work.compression.pairs
  have traverse (buffer : List (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
      (entries : List (NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair))
      (aligned : List.Forall₂ (nttCompressionWeightsAt width) buffer entries)
      (member : ∀ entry ∈ entries, entry ∈ work.compression.entries) :
      List.Forall₂ (fun weights expected => ∀ current, ∃ actual updated,
        cb.call_mut current weights = ok (.Ok actual, updated) ∧ model actual = expected)
        buffer (entries.map Prod.snd) := by
    induction aligned with
    | nil => exact .nil
    | @cons weights entry tail rest head _ ih =>
      apply List.Forall₂.cons _ (ih (fun item inRest => member item (List.mem_cons_of_mem _ inRest)))
      intro state
      cases state
      obtain ⟨len, computed⟩ := sampled_ntt_compression_entry_exact ctx world work sampled width widthAt
        entry (member entry List.mem_cons_self)
      obtain ⟨actual, built, decoded⟩ := ntt_raw_compression_pair_exact target copy width
        (weights.val.map alloc.vec.Vec.deref) entry.1.values len small head entry.2 computed
      exact ⟨actual, (), by simp only [cb, nttCompressionPairCallback, built, bind_tc_ok], decoded⟩
  exact traverse weightDraws.val work.compression.entries weightDrawsAt (fun _ h => h)

open FormalProof4FHE.HasteBoots in
/-- Build the compression array from the completed raw coefficient challenges. -/
theorem sampled_ntt_compression_from_challenges_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (width : Std.Usize) (widthAt : width.val = ctx.shape.width.val)
    (small : 2 * width.val ≤ NativeFields.goldilocksModulus)
    (challenges : Slice (alloc.vec.Vec Std.U64))
    (challengesAt : challenges.val.map (fun row => row.val.map wireWord) =
      work.compression.entries.map (fun entry => entry.1.values)) :
    ∃ native, statement.ntt_collect_rows (nttCompressionFromChallenge copy width) challenges () = ok (.Ok native) ∧
      (alloc.vec.Vec.deref native).val.map
        (fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)) = work.compression.pairs := by
  let model := fun pair => NativeGoldPcsWire.pairModel (batchLivePairModel target pair)
  let cb := nttCompressionFromChallenge copy width
  apply ntt_collect_rows_exact cb challenges () model work.compression.pairs
  have traverse (buffer : List (alloc.vec.Vec Std.U64))
      (entries : List (NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair))
      (aligned : buffer.map (fun row => row.val.map wireWord) = entries.map (fun entry => entry.1.values))
      (member : ∀ entry ∈ entries, entry ∈ work.compression.entries) :
      List.Forall₂ (fun challenge expected => ∀ current, ∃ actual updated,
        cb.call_mut current challenge = ok (.Ok actual, updated) ∧ model actual = expected)
        buffer (entries.map Prod.snd) := by
    induction buffer generalizing entries with
    | nil =>
      cases entries with
      | nil => exact .nil
      | cons entry rest => simp at aligned
    | cons challenge tail ih =>
      cases entries with
      | nil => simp at aligned
      | cons entry rest =>
        simp only [List.map_cons, List.cons.injEq] at aligned
        obtain ⟨head, tailAt⟩ := aligned
        apply List.Forall₂.cons _ (ih rest tailAt (fun item inRest => member item (List.mem_cons_of_mem _ inRest)))
        intro state
        cases state
        obtain ⟨len, computed⟩ := sampled_ntt_compression_entry_exact ctx world work sampled width widthAt
          entry (member entry List.mem_cons_self)
        have challengeLength : width.val = challenge.val.length := by
          have same := congrArg List.length head
          rw [List.length_map] at same
          exact len.trans same.symm
        obtain ⟨actual, built, decoded⟩ := ntt_compression_from_challenge_exact target copy width small
          challenge challengeLength entry.2 (by rw [head]; exact computed)
        exact ⟨actual, (), built, decoded⟩
  exact traverse challenges.val work.compression.entries challengesAt (fun _ h => h)

open FormalProof4FHE.HasteBoots in
private theorem ntt_compression_weight_count_fits (width : Std.Usize)
    (fits : width.val * width.val < 2 ^ 64) :
    2 * width.val ≤ NativeFields.goldilocksModulus := by
  have widthBound : width.val < 2 ^ 32 := by
    by_contra! tooWide
    have square := Nat.mul_le_mul tooWide tooWide
    omega
  unfold NativeFields.goldilocksModulus
  omega

open FormalProof4FHE.HasteBoots in
/-- Construct the opening arrays from the raw row challenge and ordered weight draws. -/
theorem sampled_ntt_from_raw_weights_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (numVars width chunk : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (rowChallenge : Slice Std.U64) (challengeAt : rowChallenge.val.map wireWord = work.rows.values)
    (weightDraws : Slice (alloc.vec.Vec (alloc.vec.Vec Std.U64)))
    (weightDrawsAt : List.Forall₂ (nttCompressionWeightsAt width) weightDraws.val work.compression.entries)
    (coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (coefficientRowsAt : coefficientRows.val.map (batchLiveRowModel target) = ctx.proof.coefficients.val)
    (evaluationRowsAt : evaluationRows.val.map (batchLiveRowModel target) = ctx.proof.evaluations.val) :
    ∃ nativeCompression points queries coefficients evaluations,
      statement.ntt_collect_rows (nttCompressionPairCallback copy width) weightDraws () =
        ok (.Ok nativeCompression) ∧
      nttRawPointBuffer width chunk rowChallenge = ok (some points) ∧
      (let compression := alloc.vec.Vec.deref nativeCompression
       let build := nttPackedClaimCallback copy numVars width compression
       statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
         build build points coefficientRows evaluationRows () () ()) =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  have small := ntt_compression_weight_count_fits width fits
  obtain ⟨compression, compressed, compressionAt⟩ := sampled_ntt_raw_compression_array_exact target ctx world
    work sampled copy width widthAt small weightDraws weightDrawsAt
  obtain ⟨points, queries, coefficients, evaluations, built, opened, queryAt, coefficientAt, evaluationAt⟩ :=
    sampled_ntt_from_row_challenge_exact target ctx world work sampled copy numVars width chunk widthAt
      numVarsAt chunkAt positive fits rowChallenge challengeAt (alloc.vec.Vec.deref compression) compressionAt
      coefficientRows evaluationRows coefficientRowsAt evaluationRowsAt
  exact ⟨compression, points, queries, coefficients, evaluations, compressed, built, opened,
    queryAt, coefficientAt, evaluationAt⟩

open FormalProof4FHE.HasteBoots in
/-- Construct the opening arrays directly from the raw row and coefficient challenges. -/
theorem sampled_ntt_from_raw_challenges_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (copy : core.marker.Copy Std.U64) (numVars width chunk : Std.Usize)
    (widthAt : width.val = ctx.shape.width.val)
    (numVarsAt : numVars.val = NativeGoldNttRelationWire.coefficientVariables ctx.shape)
    (chunkAt : chunk.val = NativeGoldNttRelationWire.rowVariables ctx.shape)
    (positive : 0 < width.val) (fits : width.val * width.val < 2 ^ 64)
    (rowChallenge : Slice Std.U64) (challengeAt : rowChallenge.val.map wireWord = work.rows.values)
    (challenges : Slice (alloc.vec.Vec Std.U64))
    (challengesAt : challenges.val.map (fun row => row.val.map wireWord) =
      work.compression.entries.map (fun entry => entry.1.values))
    (coefficientRows evaluationRows : Slice (alloc.vec.Vec Std.U64))
    (coefficientRowsAt : coefficientRows.val.map (batchLiveRowModel target) = ctx.proof.coefficients.val)
    (evaluationRowsAt : evaluationRows.val.map (batchLiveRowModel target) = ctx.proof.evaluations.val) :
    ∃ nativeCompression points queries coefficients evaluations,
      statement.ntt_collect_rows (nttCompressionFromChallenge copy width) challenges () =
        ok (.Ok nativeCompression) ∧
      nttRawPointBuffer width chunk rowChallenge = ok (some points) ∧
      (let compression := alloc.vec.Vec.deref nativeCompression
       let build := nttPackedClaimCallback copy numVars width compression
       statement.ntt_collect_opening_inputs (nttSourceQueryCallback width compression)
         build build points coefficientRows evaluationRows () () ()) =
        ok (.Ok (queries, coefficients, evaluations)) ∧
      (alloc.vec.Vec.deref queries).val.map (batchLiveQueryModel target) = work.obligations.queries.val ∧
      (alloc.vec.Vec.deref coefficients).val.map (batchLiveRowModel target) = work.obligations.coefficients.val ∧
      (alloc.vec.Vec.deref evaluations).val.map (batchLiveRowModel target) = work.obligations.evaluations.val := by
  have small := ntt_compression_weight_count_fits width fits
  obtain ⟨compression, compressed, compressionAt⟩ := sampled_ntt_compression_from_challenges_exact target ctx world
    work sampled copy width widthAt small challenges challengesAt
  obtain ⟨points, queries, coefficients, evaluations, built, opened, queryAt, coefficientAt, evaluationAt⟩ :=
    sampled_ntt_from_row_challenge_exact target ctx world work sampled copy numVars width chunk widthAt
      numVarsAt chunkAt positive fits rowChallenge challengeAt (alloc.vec.Vec.deref compression) compressionAt
      coefficientRows evaluationRows coefficientRowsAt evaluationRowsAt
  exact ⟨compression, points, queries, coefficients, evaluations, compressed, built, opened,
    queryAt, coefficientAt, evaluationAt⟩

open FormalProof4FHE.HasteBoots in
/-- Run the checked worker schedule on the guarded encoder's returned
buffers and pass its exact Rust result into the extracted finish tail. -/
theorem replayCapturedRayon_batch_encoded_finish_return
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (responses : Result (core.result.Result (Slice Std.U64 × List (Slice Std.U64)) String))
    (test : Slice Std.U64) (evaluations : List (Slice Std.U64))
    (encoded : responses = ok (.Ok (test, evaluations)))
    (callback : Slice Std.U64 → List (Slice Std.U64) → Fin work.jobs.length →
      Result (statement.rayon_control.Flow String))
    (checkedCallbacks : checkCapturedRayonCallbacks drive (callback test evaluations) = true)
    (copy : core.marker.Copy Std.U64) (width cols nativeCount : Std.Usize)
    (widthAt : width.val = ctx.parameters.width.val)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    (do
      match ← responses with
      | .Err error => ok (.Err error)
      | .Ok (testRows, valueRows) =>
        let indexed := drive.mapJobs (Fin.ofNat work.jobs.length)
        let workerResult ← indexed.runCallbacks (callback testRows valueRows) >>=
          statement.rayon_control.result_finish
        statement.batch_finish_tail
          (batchNativeClaimCallback (preparedBatchComparison target ctx work copy width cols)
            "incorrect batch opening value") workerResult () nativeCount) =
      ok (match result with
      | .Err error => .Err error
      | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
          then .Ok () else .Err "incorrect batch opening value") := by
  obtain ⟨_, _, reduced⟩ := replayCapturedRayonDrive_checked_callbacks_returned workers work.jobs.length
    capture result flag drive checked (callback test evaluations) checkedCallbacks
  simp only [encoded, bind_tc_ok, reduced]
  have finished := prepared_batch_extracted_finish_return target ctx world work prepared result
    copy width cols widthAt colsAt nativeCount countAt
  cases result <;> exact finished

/-- Execute the column callbacks once, then pass their reduction to the
extracted finish tail. A count rejection returns before the worker loop. -/
def batchExtractedUnsplitFinish {jobs claims : Nat}
    (responses : Result (core.result.Result (Slice Std.U64 × List (Slice Std.U64)) String))
    (callback : Slice Std.U64 → List (Slice Std.U64) → Fin jobs → Result (statement.rayon_control.Flow String))
    (compare : Fin claims → Result Bool) (nativeCount : Std.Usize) :
    Result (core.result.Result Unit String) := do
  match ← responses with
  | .Err error => ok (.Err error)
  | .Ok (test, evaluations) =>
    let (_, drive) ← runRayonUnsplit (callback test evaluations) (List.finRange jobs) []
    let returned ← drive.reduction.returned
    statement.batch_finish_tail
      (batchNativeClaimCallback compare "incorrect batch opening value") returned () nativeCount

open FormalProof4FHE.HasteBoots in
/-- A finished legal drive is total on its executed callbacks and reaches
the same acceptance decision for any split or cancellation schedule. -/
theorem prepared_batch_finished_drive_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (callback : Fin work.jobs.length → Result (statement.rayon_control.Flow String))
    (flag : Bool) (drive : RayonDrive (Fin work.jobs.length) String)
    (legal : RayonRun (List.finRange work.jobs.length) flag drive) (done : drive.finished flag)
    (returns : ∀ slot flow, (slot, flow) ∈ drive.completed → callback slot = ok flow)
    (copy : core.marker.Copy Std.U64) (width cols nativeCount : Std.Usize)
    (widthAt : width.val = ctx.parameters.width.val)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    ∃ result, (do
        let workers ← drive.runCallbacks callback >>= statement.rayon_control.result_finish
        statement.batch_finish_tail
          (batchNativeClaimCallback (preparedBatchComparison target ctx work copy width cols)
            "incorrect batch opening value") workers () nativeCount) = ok result ∧
      (result = .Ok () ↔
        (∀ slot, callback slot = ok (.Continue ())) ∧
        NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()) := by
  simp only [rayon_run_callbacks_exact drive callback returns, ← rayon_reduction_returned_exact]
  obtain ⟨flow, reduced⟩ : ∃ flow, drive.reduction.run = ok flow := ⟨_, rayon_reduction_exact _⟩
  have agrees := rayon_callbacks_schedule_independent (List.finRange work.jobs.length) callback flag drive legal done returns
  rw [rayon_run_callbacks_exact drive _ returns, reduced, Result.ok.injEq] at agrees
  have all : flow = .Continue () ↔ ∀ slot, callback slot = ok (.Continue ()) := by
    simpa only [List.mem_finRange, true_implies] using agrees
  have returned := rayon_reduction_returned_exact drive.reduction
  rw [reduced, bind_tc_ok] at returned
  cases flow with
  | Continue value =>
    cases value
    have workers : drive.reduction.returned = ok (.Ok ()) := returned
    refine ⟨if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
      then .Ok () else .Err "incorrect batch opening value", ?_, ?_⟩
    · simp only [bind_tc_ok, workers]
      exact prepared_batch_extracted_finish_return target ctx world work prepared (.Ok ()) copy width cols
        widthAt colsAt nativeCount countAt
    · rw [← all]
      by_cases accepted : NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
      · simp [accepted]
      · simp [accepted]
  | Break error =>
    have workers : drive.reduction.returned = ok (.Err error) := returned
    refine ⟨.Err error, ?_, ?_⟩
    · simp only [bind_tc_ok, workers]
      exact prepared_batch_extracted_finish_return target ctx world work prepared (.Err error) copy width cols
        widthAt colsAt nativeCount countAt
    · rw [← all]
      simp

open FormalProof4FHE.HasteBoots in
/-- On prepared operands, the unsplit suffix is total and accepts
precisely when the native callbacks and model claim check all succeed. -/
theorem prepared_batch_unsplit_finish_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (responses : Result (core.result.Result (Slice Std.U64 × List (Slice Std.U64)) String))
    (test : Slice Std.U64) (evaluations : List (Slice Std.U64))
    (encoded : responses = ok (.Ok (test, evaluations)))
    (callback : Slice Std.U64 → List (Slice Std.U64) → Fin work.jobs.length →
      Result (statement.rayon_control.Flow String))
    (total : ∀ slot, ∃ flow, callback test evaluations slot = ok flow)
    (copy : core.marker.Copy Std.U64) (width cols nativeCount : Std.Usize)
    (widthAt : width.val = ctx.parameters.width.val)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    ∃ result, batchExtractedUnsplitFinish responses callback
        (preparedBatchComparison target ctx work copy width cols) nativeCount = ok result ∧
      (result = .Ok () ↔
        (∀ slot, callback test evaluations slot = ok (.Continue ())) ∧
        NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()) := by
  obtain ⟨flag, drive, executed, legal, done, returns⟩ :=
    rayon_unsplit_callback_run (List.finRange work.jobs.length) (callback test evaluations)
      (fun slot _ => total slot)
  obtain ⟨result, finished, accepted⟩ := prepared_batch_finished_drive_exact target ctx world work prepared
    (callback test evaluations) flag drive legal done returns copy width cols nativeCount widthAt colsAt countAt
  refine ⟨result, ?_, accepted⟩
  simpa only [rayon_run_callbacks_exact drive _ returns, ← rayon_reduction_returned_exact,
    batchExtractedUnsplitFinish, encoded, executed, bind_tc_ok] using finished

open FormalProof4FHE.HasteBoots in
/-- The concrete worker callbacks are total and yield the modeled batch
acceptance decision under every finished legal schedule that executes them. -/
theorem prepared_batch_sha512_finish_exact
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 =
      .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (columns : ∀ slot : Fin work.jobs.length, PreparedBatchColumnRead work slot)
    (random test : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : List (Slice Std.U64)) (fits : evaluations.length ≤ Usize.max)
    (width rows stride block cols nativeCount : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (testAt : test.val.map wireWord = work.test)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (evaluationsAt : evaluations.map (fun row => row.val.map wireWord) = work.evaluations)
    (copy : core.marker.Copy NativeRootMessage.Digest) (claimCopy : core.marker.Copy Std.U64)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let callback := preparedBatchSha512Callbacks hasAvx2 work columns random test structured evaluations
      fits width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy
    (∀ slot, ∃ flow, callback slot = ok flow) ∧
    ∀ (flag : Bool) (drive : RayonDrive (Fin work.jobs.length) String),
      RayonRun (List.finRange work.jobs.length) flag drive → drive.finished flag →
      (∀ slot flow, (slot, flow) ∈ drive.completed → callback slot = ok flow) →
      ∃ result, (do
          let workers ← drive.runCallbacks callback >>= statement.rayon_control.result_finish
          statement.batch_finish_tail
            (batchNativeClaimCallback (preparedBatchComparison target ctx work claimCopy width cols)
              "incorrect batch opening value") workers () nativeCount) = ok result ∧
        (result = .Ok () ↔
          (∀ slot, (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
            world).run.1 = true) ∧
          NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()) := by
  intro world callback
  have callbacks := prepared_batch_sha512_callbacks_exact target hasAvx2 partition complete squeeze
    ctx work prepared tables message blockSize blowup constructed columns random test structured
    evaluations fits width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt
    structuredAt evaluationsAt copy
  have ctxWidth : width.val = ctx.parameters.width.val :=
    widthAt.trans (NativeGoldBatchPcsProgram.prepared_binding ctx world work prepared).2.1
  refine ⟨fun slot => (callbacks slot).1, ?_⟩
  intro flag drive legal done returns
  obtain ⟨result, completed, accepted⟩ := prepared_batch_finished_drive_exact target ctx world work prepared
    callback flag drive legal done returns claimCopy width cols nativeCount ctxWidth colsAt countAt
  refine ⟨result, completed, accepted.trans (and_congr ?_ Iff.rfl)⟩
  exact forall_congr' (fun slot => (callbacks slot).2)

open FormalProof4FHE.HasteBoots in
/-- Prepare the SHA-512 callbacks from the live opening and captured index
reply, then transfer each finished schedule's exact native finish verdict. -/
theorem prepared_batch_sha512_finish_of_live_opening
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 =
      .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : ctx.opening = wireBatchOpeningModel target opening)
    (key reply : InputIndexedOracle.Input) (indices : alloc.vec.Vec Std.Usize)
    (random test : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : List (Slice Std.U64)) (fits : evaluations.length ≤ Usize.max)
    (width rows stride block cols nativeCount : Std.Usize)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (testAt : test.val.map wireWord = work.test)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (evaluationsAt : evaluations.map (fun row => row.val.map wireWord) = work.evaluations)
    (copy : core.marker.Copy NativeRootMessage.Digest) (claimCopy : core.marker.Copy Std.U64)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    ∀ (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
        some (.output key 0 reply))
      (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
        ctx.parameters.queries.val reply) = indices.val.map UScalar.val),
    let columns := preparedBatchColumnReadsOfLiveOpening target ctx world work prepared
      opening openingAt key reply indices observed decoded
    let callback := preparedBatchSha512Callbacks hasAvx2 work columns random test structured evaluations
      fits width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy
    (∀ slot, ∃ flow, callback slot = ok flow) ∧
    ∀ (flag : Bool) (drive : RayonDrive (Fin work.jobs.length) String),
      RayonRun (List.finRange work.jobs.length) flag drive → drive.finished flag →
      (∀ slot flow, (slot, flow) ∈ drive.completed → callback slot = ok flow) →
      ∃ result, (do
          let workers ← drive.runCallbacks callback >>= statement.rayon_control.result_finish
          statement.batch_finish_tail
            (batchNativeClaimCallback (preparedBatchComparison target ctx work claimCopy width cols)
              "incorrect batch opening value") workers () nativeCount) = ok result ∧
        (result = .Ok () ↔
          (∀ slot, (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
            world).run.1 = true) ∧
          NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()) := by
  intro world observed decoded columns
  exact prepared_batch_sha512_finish_exact target hasAvx2 partition complete squeeze
    ctx work prepared tables message blockSize blowup constructed columns random test structured
    evaluations fits width rows stride block cols nativeCount widthAt rowsAt strideAt blockAt
    randomAt testAt structuredAt evaluationsAt copy claimCopy colsAt countAt

open FormalProof4FHE.HasteBoots in
/-- Checked encoder returns from the live opening supply the response words
used by the extracted SHA-512 callbacks and batch finish. -/
theorem prepared_batch_sha512_finish_after_live_encoding
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 =
      .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : ctx.opening = wireBatchOpeningModel target opening)
    (key reply : InputIndexedOracle.Input) (indices : alloc.vec.Vec Std.Usize)
    (random test : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : Slice (Slice Std.U64))
    (domain : CalibratedNttSize) (eight : Bool) (n : Std.Usize) (scratch : Slice Std.U64)
    (size : n.val = 2 ^ domain.log) (widthFits : ctx.parameters.width.val ≤ Usize.max)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (testTree : EncoderRowTree ctx.parameters.width.val)
    (trees : List (EncoderRowTree ctx.parameters.width.val))
    (treesAt : trees.length = (wireBatchEvaluationView opening).val.length)
    (collect : EncoderRowTree (((wireBatchEvaluationView opening).val.zip trees).length))
    (width rows stride block cols nativeCount : Std.Usize)
    (capacity : ctx.parameters.width.val * stride.val ≤ Usize.max)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (copy : core.marker.Copy NativeRootMessage.Digest) (claimCopy : core.marker.Copy Std.U64)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    NativeGoldRowEncoding.check code = true →
    code.logSize = domain.log →
    code.planRoot = domain.root →
    block.val = code.blockWidth →
    stride.val = 2 ^ code.logSize * code.blockWidth →
    batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
      n block stride claimCopy scratch capacity (alloc.vec.Vec.deref opening.test, testTree)
      ((wireBatchEvaluationView opening).val.zip trees) collect = ok (test, evaluations.val) →
    ∃ (testAt : test.val.map wireWord = work.test)
      (evaluationsAt : evaluations.val.map (fun row => row.val.map wireWord) = work.evaluations),
    ∀ (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
        some (.output key 0 reply))
      (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
        ctx.parameters.queries.val reply) = indices.val.map UScalar.val),
    let columns := preparedBatchColumnReadsOfLiveOpening target ctx world work prepared
      opening openingAt key reply indices observed decoded
    let callback := preparedBatchSha512Callbacks hasAvx2 work columns random test structured evaluations.val
      evaluations.property width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy
    (∀ slot, ∃ flow, callback slot = ok flow) ∧
    ∀ (flag : Bool) (drive : RayonDrive (Fin work.jobs.length) String),
      RayonRun (List.finRange work.jobs.length) flag drive → drive.finished flag →
      (∀ slot flow, (slot, flow) ∈ drive.completed → callback slot = ok flow) →
      ∃ result, (do
          let workers ← drive.runCallbacks callback >>= statement.rayon_control.result_finish
          statement.batch_finish_tail
            (batchNativeClaimCallback (preparedBatchComparison target ctx work claimCopy width cols)
              "incorrect batch opening value") workers () nativeCount) = ok result ∧
        (result = .Ok () ↔
          (∀ slot, (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
            world).run.1 = true) ∧
          NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()) := by
  intro world code valid logAt rootAt blockSizeAt strideSizeAt encoded
  obtain ⟨testOut, valuesOut, returned, testWords, evaluationWords⟩ :=
    prepared_batch_response_drive_of_live_opening target ctx world work prepared opening openingAt
      domain eight n block stride claimCopy scratch size widthFits initial capacity testTree trees treesAt collect
      valid logAt rootAt blockSizeAt strideSizeAt
  obtain ⟨testEq, evaluationsEq⟩ := Prod.mk.inj (Result.ok.inj (returned.symm.trans encoded))
  have testAt : test.val.map wireWord = work.test := testEq ▸ testWords
  have evaluationsAt : evaluations.val.map (fun row => row.val.map wireWord) = work.evaluations :=
    evaluationsEq ▸ evaluationWords
  refine ⟨testAt, evaluationsAt, ?_⟩
  exact prepared_batch_sha512_finish_of_live_opening target hasAvx2 partition complete squeeze
    ctx work prepared tables message blockSize blowup constructed opening openingAt key reply indices
    random test structured evaluations.val evaluations.property width rows stride block cols nativeCount
    widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy claimCopy colsAt countAt

open FormalProof4FHE.HasteBoots in
/-- Check the captured schedule and its concrete worker returns on the live
encoder buffers before using the captured reduction in the native finish. -/
theorem replayCapturedRayon_batch_live_encoding_finish
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 =
      .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : ctx.opening = wireBatchOpeningModel target opening)
    (key reply : InputIndexedOracle.Input) (indices : alloc.vec.Vec Std.Usize)
    (random test : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : Slice (Slice Std.U64))
    (domain : CalibratedNttSize) (eight : Bool) (n : Std.Usize) (scratch : Slice Std.U64)
    (size : n.val = 2 ^ domain.log) (widthFits : ctx.parameters.width.val ≤ Usize.max)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (testTree : EncoderRowTree ctx.parameters.width.val)
    (trees : List (EncoderRowTree ctx.parameters.width.val))
    (treesAt : trees.length = (wireBatchEvaluationView opening).val.length)
    (collect : EncoderRowTree (((wireBatchEvaluationView opening).val.zip trees).length))
    (width rows stride block cols nativeCount : Std.Usize)
    (capacity : ctx.parameters.width.val * stride.val ≤ Usize.max)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (copy : core.marker.Copy NativeRootMessage.Digest) (claimCopy : core.marker.Copy Std.U64)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (countAt : nativeCount.val = work.binding.queries.val.length)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive)) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    NativeGoldRowEncoding.check code = true →
    code.logSize = domain.log →
    code.planRoot = domain.root →
    block.val = code.blockWidth →
    stride.val = 2 ^ code.logSize * code.blockWidth →
    batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
      n block stride claimCopy scratch capacity (alloc.vec.Vec.deref opening.test, testTree)
      ((wireBatchEvaluationView opening).val.zip trees) collect = ok (test, evaluations.val) →
    ∃ (testAt : test.val.map wireWord = work.test)
      (evaluationsAt : evaluations.val.map (fun row => row.val.map wireWord) = work.evaluations),
    ∀ (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
        some (.output key 0 reply))
      (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
        ctx.parameters.queries.val reply) = indices.val.map UScalar.val),
    let columns := preparedBatchColumnReadsOfLiveOpening target ctx world work prepared
      opening openingAt key reply indices observed decoded
    let callback := preparedBatchSha512Callbacks hasAvx2 work columns random test structured evaluations.val
      evaluations.property width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy
    checkCapturedRayonCallbacks drive callback = true →
    ∃ returned, statement.batch_finish_tail
      (batchNativeClaimCallback (preparedBatchComparison target ctx work claimCopy width cols)
        "incorrect batch opening value") result () nativeCount = ok returned ∧
      (returned = .Ok () ↔
        (∀ slot, (OracleProgram.run (NativeHashOracleBridge.compile (NativeGoldBatchPcsProgram.workers work slot))
          world).run.1 = true) ∧
        NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()) := by
  intro world code valid logAt rootAt blockSizeAt strideSizeAt encoded
  obtain ⟨testAt, evaluationsAt, finish⟩ :=
    prepared_batch_sha512_finish_after_live_encoding target hasAvx2 partition complete squeeze
      ctx work prepared tables message blockSize blowup constructed opening openingAt key reply indices
      random test structured evaluations domain eight n scratch size widthFits initial testTree trees treesAt
      collect width rows stride block cols nativeCount capacity widthAt rowsAt strideAt blockAt randomAt
      structuredAt copy claimCopy colsAt countAt valid logAt rootAt blockSizeAt strideSizeAt encoded
  refine ⟨testAt, evaluationsAt, ?_⟩
  intro observed decoded columns callback certified
  let indexed := drive.mapJobs (Fin.ofNat work.jobs.length)
  obtain ⟨legal, done, reduced⟩ := replayCapturedRayonDrive_checked_callbacks_returned
    workers work.jobs.length capture result flag drive checked callback certified
  have checkedReturn := (checkCapturedRayonCallbacks_iff workers work.jobs.length capture result flag drive
    checked callback).mp certified
  have returns : ∀ slot flow, (slot, flow) ∈ indexed.completed → callback slot = ok flow := by
    intro slot flow member
    change (slot, flow) ∈ (drive.mapJobs (Fin.ofNat work.jobs.length)).completed at member
    rw [RayonDrive.mapJobs_completed] at member
    obtain ⟨⟨index, recorded⟩, present, same⟩ := List.mem_map.mp member
    cases same
    have bound := replayCapturedRayonDrive_slot_bound workers work.jobs.length capture result flag drive
      checked index recorded present
    let slot : Fin work.jobs.length := ⟨index, bound⟩
    have slotAt : Fin.ofNat work.jobs.length index = slot := Fin.ext (Nat.mod_eq_of_lt bound)
    rw [slotAt]
    exact checkedReturn slot recorded present
  obtain ⟨returned, completed, accepted⟩ := (finish observed decoded).2 flag indexed legal done returns
  change (indexed.runCallbacks callback >>= statement.rayon_control.result_finish) = ok result at reduced
  rw [reduced, bind_tc_ok] at completed
  exact ⟨returned, completed, accepted⟩

open FormalProof4FHE.HasteBoots OracleSpec OracleComp in
/-- The checked native capture supplies the exact extracted finish return,
the NTT receipt decision, and the modeled ordered observations. -/
theorem replayCapturedRayon_batch_extracted_finish
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context)
    (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 = .prepared work)
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (tables : NativeGoldBlockCode.Tables) (message block blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message block blowup = .ok ctx.parameters.code)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (authenticated : NativeGoldBatchPcsProgram.checkAuthenticationCapture
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze) work events = true)
    (exhausted : checkCompletedBatchAuthentication
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)
      work events drive = true)
    (copy : core.marker.Copy NativeRootMessage.Digest)
    (callbacks : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      ∃ columnOffset indexOffset, rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        ∃ (operands : PreparedBatchVectorOperands work slot) (path : Slice NativeRootMessage.Digest),
          path.val = (work.jobs.get slot).column.path.val ∧
          (do
            let item ← batchNativeSha512Column hasAvx2 work slot operands copy path
            statement.rayon_control.result_branch (batchNativeCallbackItem item)) = ok flow)
    (extra : Nat) (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (call : NativeGoldNttRelationOpenings.Call)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2^(ctx.parameters.numVariables.val-ctx.parameters.leftVariables.val))
    (nativeCount : Std.Usize) (countAt : nativeCount.val = work.binding.queries.val.length) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler (extra + events.length) before.memory) world).run
    ∃ returned, statement.batch_finish_tail
      (batchNativeClaimCallback (preparedBatchComparison target ctx work c width cols)
        "incorrect batch opening value") result () nativeCount = ok returned ∧
      (returned = .Ok () ↔ (NativeGoldNttRelationOpenings.advance before call execution.1).isSome = true) ∧
      execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
        events.map Prod.snd := by
  dsimp only
  rw [extracted_batch_finish_tail_eq]
  exact replayCapturedRayon_batch_sha512_flows target hasAvx2 partition complete squeeze ctx work prepared
    workers capture result flag drive checked tables message block blowup constructed events authenticated
    exhausted copy callbacks extra before call pending c width cols w right nativeCount countAt
    ⟨_, prepared_batch_claim_loop_exact target ctx _ work prepared c width cols w right⟩

open FormalProof4FHE.HasteBoots in
/-- The live encoder, captured producer offsets, and checked native worker
returns supply the NTT receipt decision and its ordered authentication log.
On acceptance the next opening inherits the sampled transcript and the recorded
schedule with the consumed opening cleared. The verdict and ordered log also
provide the corresponding step of the NTT opening loop. -/
theorem replayCapturedRayon_batch_live_opening_receipt
    (target : System.Platform.numBits = 64)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared) [NeZero work.jobs.length]
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx)
      (ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze)).run.1 =
      .prepared work)
    (tables : NativeGoldBlockCode.Tables) (message blockSize blowup : NativeUsizeMessage.Usize)
    (constructed : NativeGoldBlockCode.build tables message blockSize blowup = .ok ctx.parameters.code)
    (opening : statement.WireBatchOpening statement.native_field.Goldilocks statement.Digest512)
    (openingAt : ctx.opening = wireBatchOpeningModel target opening)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = ctx.queries.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = ctx.values.val)
    (left : Std.Usize) (leftAt : left.val = ctx.parameters.leftVariables.val)
    (key reply : InputIndexedOracle.Input) (indices : alloc.vec.Vec Std.Usize)
    (random test : Slice Std.U64) (structured : Slice (alloc.vec.Vec Std.U64))
    (evaluations : Slice (Slice Std.U64))
    (domain : CalibratedNttSize) (eight : Bool) (n : Std.Usize) (scratch : Slice Std.U64)
    (size : n.val = 2 ^ domain.log) (widthFits : ctx.parameters.width.val ≤ Usize.max)
    (initial : scratch.val = List.replicate (2 ^ domain.log) (0#u64))
    (testTree : EncoderRowTree ctx.parameters.width.val)
    (trees : List (EncoderRowTree ctx.parameters.width.val))
    (treesAt : trees.length = (wireBatchEvaluationView opening).val.length)
    (collect : EncoderRowTree (((wireBatchEvaluationView opening).val.zip trees).length))
    (width rows stride block cols : Std.Usize)
    (capacity : ctx.parameters.width.val * stride.val ≤ Usize.max)
    (widthAt : width.val = work.width) (rowsAt : rows.val = work.geometry.rows)
    (strideAt : stride.val = work.geometry.stride) (blockAt : block.val = work.geometry.blockWidth)
    (randomAt : random.val.map wireWord = work.random)
    (structuredAt : structured.val.map (fun row => row.val.map wireWord) = work.weights)
    (copy : core.marker.Copy NativeRootMessage.Digest) (claimCopy : core.marker.Copy Std.U64)
    (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (workers : Nat) (capture : List (List Bool × RayonCapturedEvent String))
    (result : core.result.Result Unit String) (flag : Bool) (drive : RayonDrive Nat String)
    (checked : replayCapturedRayonDrive workers work.jobs.length capture = some (result, flag, drive))
    (offsets : List (Nat × Nat)) (offsetsChecked : checkCapturedRayonOperands drive offsets = true)
    (events : List (Fin work.jobs.length × NativeTranscript.Observation))
    (workerFuel fieldFuel index : Nat) (enough : events.length ≤ workerFuel)
    (query : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (item : NativeGoldNttRelationOpenings.Item) (rest : List NativeGoldNttRelationOpenings.Item)
    (before : NativeGoldNttRelationOpenings.Progress RecordedOpeningSchedules)
    (call : NativeGoldNttRelationOpenings.Call)
    (callAt : call = ⟨index, item.1.1, query, item.1.2, item.2⟩)
    (contextAt : ctx = call.context tables fieldFuel before.parent)
    (pending : before.memory (recordedBatchOpeningScheduleKey work) = events.map (fun event => event.1.val)) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let code := NativeGoldBlockCode.encoding ctx.parameters.code work.planRoot
    NativeGoldRowEncoding.check code = true →
    code.logSize = domain.log →
    code.planRoot = domain.root →
    block.val = code.blockWidth →
    stride.val = 2 ^ code.logSize * code.blockWidth →
    batchResponseDrive ctx.parameters.width.val code.messageLength domain eight
      n block stride claimCopy scratch capacity (alloc.vec.Vec.deref opening.test, testTree)
      ((wireBatchEvaluationView opening).val.zip trees) collect = ok (test, evaluations.val) →
    ∃ (testAt : test.val.map wireWord = work.test)
      (evaluationsAt : evaluations.val.map (fun row => row.val.map wireWord) = work.evaluations),
    ∀ (observed : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2.getLast? =
        some (.output key 0 reply))
      (decoded : NativeIndexRequest.distinct (NativeIndexRequest.ordered ctx.parameters.code.blocks.val
        ctx.parameters.queries.val reply) = indices.val.map UScalar.val),
    let columns := preparedBatchColumnReadsOfLiveOpening target ctx world work prepared
      opening openingAt key reply indices observed decoded
    let callback := preparedBatchSha512Callbacks hasAvx2 work columns random test structured evaluations.val
      evaluations.property width rows stride block widthAt rowsAt strideAt blockAt randomAt testAt structuredAt evaluationsAt copy
    checkCapturedRayonCallbacks drive callback = true →
    NativeGoldBatchPcsProgram.checkAuthenticationCapture world work events = true →
    checkCompletedBatchAuthentication world work events drive = true →
    let execution := (OracleProgram.run (NativeGoldBatchPcsProgram.program ctx
      recordedBatchOpeningScheduler workerFuel before.memory) world).run
    ∃ returned,
      batchGroupedClaimFinish queries (alloc.vec.Vec.deref opening.evaluations) values
        left claimCopy width cols result = ok returned ∧
      (returned = .Ok () ↔ (NativeGoldNttRelationOpenings.advance before call execution.1).isSome = true) ∧
      execution.2 = (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.2 ++
        events.map Prod.snd ∧
      (∀ after, NativeGoldNttRelationOpenings.advance before call execution.1 = some after →
        after.parent = work.sample.transcript ∧
        after.memory = Function.update before.memory (recordedBatchOpeningScheduleKey work) [] ∧
        ∃ completion : NativeGoldBatchPcsProgram.Completion RecordedOpeningSchedules work.jobs.length,
          execution.1 = .completed work completion ∧
          after.receipts = before.receipts ++
            [⟨call, before.parent, before.memory, work, completion, work.sample.transcript⟩]) ∧
      (match NativeGoldNttRelationOpenings.advance before call execution.1 with
      | none => NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler
          workerFuel world index (item :: rest) before (.stopped before call execution.1) execution.2
      | some after => ∀ final later,
          NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler
            workerFuel world (index + 1) rest after final later →
          NativeGoldNttRelationOpenings.Trace tables query fieldFuel recordedBatchOpeningScheduler
            workerFuel world index (item :: rest) before final (execution.2 ++ later)) := by
  intro world code valid logAt rootAt blockSizeAt strideSizeAt encoded
  have binding := NativeGoldBatchPcsProgram.prepared_binding ctx world work prepared
  have queriesBound := queriesAt.trans (congrArg Subtype.val binding.2.2.1).symm
  have valuesBound := valuesAt.trans (congrArg Subtype.val binding.2.2.2).symm
  let nativeCount := Slice.len queries
  have countAt : nativeCount.val = work.binding.queries.val.length := by
    change (Slice.len queries).val = _
    rw [Slice.len_val, ← queriesBound, List.length_map]
  obtain ⟨testAt, evaluationsAt, _⟩ :=
    prepared_batch_sha512_finish_after_live_encoding target hasAvx2 partition complete squeeze
      ctx work prepared tables message blockSize blowup constructed opening openingAt key reply indices
      random test structured evaluations domain eight n scratch size widthFits initial testTree trees treesAt
      collect width rows stride block cols nativeCount capacity widthAt rowsAt strideAt blockAt randomAt
      structuredAt copy claimCopy colsAt countAt valid logAt rootAt blockSizeAt strideSizeAt encoded
  refine ⟨testAt, evaluationsAt, ?_⟩
  intro observed decoded columns callback callbacksChecked authenticated exhausted execution
  have checkedReturn := (checkCapturedRayonCallbacks_iff workers work.jobs.length capture result flag drive
    checked callback).mp callbacksChecked
  have widths : width.val = ctx.parameters.width.val :=
    widthAt.trans binding.2.1
  have callbacks : ∀ (slot : Fin work.jobs.length) flow, (slot.val, flow) ∈ drive.completed →
      ∃ columnOffset indexOffset, rayonZipSlotOfOffsets columnOffset indexOffset = some slot.val ∧
        ∃ (operands : PreparedBatchVectorOperands work slot) (path : Slice NativeRootMessage.Digest),
          path.val = (work.jobs.get slot).column.path.val ∧
          (do
            let item ← batchNativeSha512Column hasAvx2 work slot operands copy path
            statement.rayon_control.result_branch (batchNativeCallbackItem item)) = ok flow := by
    intro slot flow completed
    obtain ⟨columnOffset, indexOffset, _, paired⟩ :=
      checkCapturedRayonOperands_sound drive offsets offsetsChecked slot.val flow completed
    let read := columns slot
    let operands := preparedBatchOperandsOfEncoded work slot random test read.values structured evaluations.val
      evaluations.property width rows stride read.index block widthAt rowsAt strideAt read.indexAt blockAt
      randomAt testAt read.valuesAt structuredAt evaluationsAt
    exact ⟨columnOffset, indexOffset, paired, operands, read.path, read.pathAt, checkedReturn slot flow completed⟩
  let extra := workerFuel - events.length
  have fuelAt : extra + events.length = workerFuel := Nat.sub_add_cancel enough
  obtain ⟨returned, finished, verdict, observations⟩ :=
    replayCapturedRayon_batch_extracted_finish target hasAvx2 partition complete squeeze ctx work prepared
      workers capture result flag drive checked tables message blockSize blowup constructed events authenticated
      exhausted copy callbacks extra before call pending claimCopy width cols widths colsAt nativeCount countAt
  rw [fuelAt] at verdict observations
  have responsesAt : (alloc.vec.Vec.deref opening.evaluations).val.map (batchLiveRowModel target) =
      ctx.opening.evaluations.val := by
    rw [openingAt]
    simp only [wireBatchOpeningModel, wireOpeningModel, goldWireTable]
    apply List.map_congr_left
    intro row _
    rfl
  have liveFinished := prepared_batch_grouped_claim_finish_return target ctx world work prepared
    queries (alloc.vec.Vec.deref opening.evaluations) values queriesBound responsesAt valuesBound
    left leftAt claimCopy width cols widths colsAt result
  have modeledFinished := prepared_batch_extracted_finish_return target ctx world work prepared result
    claimCopy width cols widths colsAt nativeCount countAt
  refine ⟨returned, liveFinished.trans (modeledFinished.symm.trans finished), verdict, observations, ?_, ?_⟩
  · obtain ⟨final, _, executed⟩ := checked_batch_authentication_opening_state ctx world work prepared
      events authenticated extra before.memory pending
    rw [fuelAt] at executed
    change execution = _ at executed
    rw [executed]
    let pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest
        RecordedOpeningSchedules work.jobs.length :=
      ⟨final, Function.update before.memory (recordedBatchOpeningScheduleKey work) []⟩
    change ∀ after, NativeGoldNttRelationOpenings.advance before call
      (.completed work ⟨pool, NativeGoldBatchPcsProgram.status ctx work pool⟩) = some after → _
    intro after advanced
    cases status : NativeGoldBatchPcsProgram.status ctx work pool with
    | accepted parent =>
      have parentAt := ((NativeGoldBatchPcsProgram.status_accepted ctx work pool parent).mp status).2.2
      subst parent
      simp only [NativeGoldNttRelationOpenings.advance, status, Option.some.injEq] at advanced
      subst after
      exact ⟨rfl, rfl, _, rfl, rfl⟩
    | columns | suspended | claim _ =>
      simp [NativeGoldNttRelationOpenings.advance, status] at advanced
  · have executed :
        (OracleProgram.run (NativeGoldBatchPcsProgram.program
          ((⟨index, item.1.1, query, item.1.2, item.2⟩ : NativeGoldNttRelationOpenings.Call).context
            tables fieldFuel before.parent) recordedBatchOpeningScheduler workerFuel before.memory) world).run =
          (execution.1, execution.2) := by
      rw [← callAt, ← contextAt]
      rfl
    cases advanced : NativeGoldNttRelationOpenings.advance before call execution.1 with
    | none =>
      rw [callAt] at advanced ⊢
      exact .stopped _ _ _ _ _ _ executed advanced
    | some after =>
      intro final later tail
      rw [callAt] at advanced
      exact .passed _ _ _ _ _ _ _ _ _ executed advanced tail

open FormalProof4FHE.HasteBoots NativeGoldNttRelationOpenings in
/-- Compose the exact native returns for the two opening callbacks with the
canonical child execution. The evaluation evidence starts from the transcript
and schedule produced by the coefficient opening, and is needed only if it accepts. -/
theorem ntt_opening_tail_exact_return_and_log {E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result Unit E)) (native : F)
    (ctx : NativeGoldNttRelationProgram.Context) (world : InputIndexedOracle.World)
    (memory : RecordedOpeningSchedules) (work : NativeGoldNttRelationSampling.Prepared)
    (sampled : (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.1 = .prepared work)
    (coefficientResult : core.result.Result Unit E) (afterCoefficient : F)
    (coefficientCalled : call.call_mut native 0#usize = ok (coefficientResult, afterCoefficient)) :
    let coefficient : Item := ((ctx.coefficients, work.obligations.coefficients), ctx.proof.coefficientOpening)
    let evaluation : Item := ((ctx.evaluations, work.obligations.evaluations), ctx.proof.evaluationOpening)
    let before : Progress RecordedOpeningSchedules := ⟨work.compression.parent, memory, []⟩
    let firstCall : Call := ⟨0, coefficient.1.1, work.obligations.queries, coefficient.1.2, coefficient.2⟩
    let first := (OracleProgram.run (NativeGoldBatchPcsProgram.program
      (firstCall.context ctx.tables ctx.fieldFuel before.parent) recordedBatchOpeningScheduler
      ctx.workerFuel before.memory) world).run
    let firstStep := advance before firstCall first.1
    (coefficientResult = .Ok () ↔ firstStep.isSome = true) →
    (∀ after, firstStep = some after →
      let secondCall : Call := ⟨1, evaluation.1.1, work.obligations.queries, evaluation.1.2, evaluation.2⟩
      let second := (OracleProgram.run (NativeGoldBatchPcsProgram.program
        (secondCall.context ctx.tables ctx.fieldFuel after.parent) recordedBatchOpeningScheduler
        ctx.workerFuel after.memory) world).run
      ∃ evaluationResult afterEvaluation,
        call.call_mut afterCoefficient 1#usize = ok (evaluationResult, afterEvaluation) ∧
          (evaluationResult = .Ok () ↔ (advance after secondCall second.1).isSome = true)) →
    ∃ returned result openingLog,
      statement.ntt_opening_tail call native = ok returned ∧
      (OracleProgram.run (NativeGoldNttRelationProgram.program ctx recordedBatchOpeningScheduler memory) world).run =
        (.verification work result, (OracleProgram.run (NativeGoldNttRelationProgram.sampling ctx) world).run.2 ++ openingLog) ∧
      (returned = .Ok () ↔ ∃ after, result = .done after) ∧
      (match firstStep with
      | none => returned = coefficientResult ∧ openingLog = first.2
      | some after =>
        let secondCall : Call := ⟨1, evaluation.1.1, work.obligations.queries, evaluation.1.2, evaluation.2⟩
        let second := (OracleProgram.run (NativeGoldBatchPcsProgram.program
          (secondCall.context ctx.tables ctx.fieldFuel after.parent) recordedBatchOpeningScheduler
          ctx.workerFuel after.memory) world).run
        openingLog = first.2 ++ second.2 ∧
          ∃ updated, call.call_mut afterCoefficient 1#usize = ok (returned, updated)) := by
  intro coefficient evaluation before firstCall first firstStep coefficientVerdict nextOpening
  cases firstAdvanced : firstStep with
  | none =>
    have trace : Trace ctx.tables work.obligations.queries ctx.fieldFuel recordedBatchOpeningScheduler
        ctx.workerFuel world 0 [coefficient, evaluation] before (.stopped before firstCall first.1) first.2 :=
      .stopped _ _ _ _ _ _ rfl firstAdvanced
    have executed := recorded_ntt_relation_program_exact ctx world work memory sampled _ _ trace
    cases coefficientResult with
    | Ok value =>
      cases value
      simp [firstAdvanced] at coefficientVerdict
    | Err error =>
      refine ⟨.Err error, _, _, ?_, executed, ?_, rfl, rfl⟩
      · simp only [statement.ntt_opening_tail, coefficientCalled, bind_tc_ok]
        rfl
      · simp
  | some after =>
    have coefficientAccepted := coefficientVerdict.mpr (by simp [firstAdvanced])
    obtain ⟨evaluationResult, afterEvaluation, evaluationCalled, evaluationVerdict⟩ :=
      nextOpening after firstAdvanced
    let secondCall : Call := ⟨1, evaluation.1.1, work.obligations.queries, evaluation.1.2, evaluation.2⟩
    let second := (OracleProgram.run (NativeGoldBatchPcsProgram.program
      (secondCall.context ctx.tables ctx.fieldFuel after.parent) recordedBatchOpeningScheduler
      ctx.workerFuel after.memory) world).run
    change (evaluationResult = .Ok () ↔ (advance after secondCall second.1).isSome = true) at evaluationVerdict
    have returned : statement.ntt_opening_tail call native = ok evaluationResult := by
      rw [coefficientAccepted] at coefficientCalled
      cases evaluationResult <;> simp only [statement.ntt_opening_tail, coefficientCalled, bind_tc_ok] <;>
        rw [show _ = _ from evaluationCalled] <;> rfl
    have assemble (result : NativeGoldNttRelationOpenings.Result RecordedOpeningSchedules)
        (tail : Trace ctx.tables work.obligations.queries ctx.fieldFuel recordedBatchOpeningScheduler
          ctx.workerFuel world 1 [evaluation] after result second.2) :=
      recorded_ntt_relation_program_exact ctx world work memory sampled result (first.2 ++ second.2)
        (Trace.passed 0 coefficient [evaluation] before after first.1 first.2 result second.2 rfl firstAdvanced tail)
    cases secondAdvanced : advance after secondCall second.1 with
    | none =>
      exact ⟨evaluationResult, _, _, returned, assemble _
        (.stopped 1 evaluation [] after second.1 second.2 rfl secondAdvanced),
        by simp [secondAdvanced] at evaluationVerdict; simp [evaluationVerdict], rfl, afterEvaluation, evaluationCalled⟩
    | some final =>
      have trace := Trace.passed 1 evaluation [] after final second.1 second.2 (.done final) []
        (show (OracleProgram.run (NativeGoldBatchPcsProgram.program
          (secondCall.context ctx.tables ctx.fieldFuel after.parent) recordedBatchOpeningScheduler
          ctx.workerFuel after.memory) world).run = (second.1, second.2) from rfl) secondAdvanced
        (Trace.done (tables := ctx.tables) (query := work.obligations.queries)
          (fieldFuel := ctx.fieldFuel) (choose := recordedBatchOpeningScheduler)
          (workerFuel := ctx.workerFuel) (world := world) 2 final)
      refine ⟨evaluationResult, .done final, _, returned, assemble (.done final) ?_, ?_, rfl, afterEvaluation, evaluationCalled⟩
      · simpa only [List.append_nil] using trace
      · simpa [secondAdvanced] using evaluationVerdict

end HasteBootsExtractedStatement
