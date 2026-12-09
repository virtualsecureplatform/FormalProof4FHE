namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private def goldStructuredExpand {O : Type}
    (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (width : Std.Usize) :
    core.ops.function.FnOnce Unit (Slice (statement.GroupPair Std.U64))
      (core.result.Result (alloc.vec.Vec (statement.GroupMatrix Std.U64)) Unit) :=
  ⟨fun _ selected => do
    let payload ← statement.matrix_identity_values copy zero oneCall width () one
    match payload with
    | none => ok (.Err ())
    | some words =>
      let identity : statement.GroupMatrix Std.U64 := ⟨width, words⟩
      let valid ← identity.dimensions_valid width
      if valid then
        statement.matrix_weights_from_identity (goldWeightStepCallback copy copyOp zero width)
          selected (.Ok identity) ()
      else ok (.Err ())⟩

private def goldStructuredPack (copy : core.marker.Copy Std.U64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (width : Std.Usize) :
    core.ops.function.FnOnce Unit (Slice (statement.GroupMatrix Std.U64)) (alloc.vec.Vec Std.U64) :=
  ⟨fun _ weights => statement.structured_weight_buffer copy zero goldStructuredWeightValues weights width () ()⟩

/-- Connect the extracted left-prefix slice, checked weight expansion, and
lane-major buffer into the structured-weight result consumed by PCS. -/
theorem gold_structured_query_exact {O : Type}
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (oneAt : oneCall.call one () = ok 1#u64)
    (width leftVars : Std.Usize) (query : Slice (statement.GroupPair Std.U64))
    (prefixFits : leftVars.val ≤ query.val.length)
    (positive : width.val ≠ 0) (squareFits : width.val * width.val < 2 ^ 64)
    (valid : NativeGoldMatrixWeights.QueryValid width.val ((query.val.map goldWeightPairModel).take leftVars.val))
    (bufferFits : width.val * (2 ^ leftVars.val * width.val) ≤ Std.Usize.max) :
    ∃ finished, statement.structured_weight_from_query
        (goldStructuredExpand copy copyOp zero oneCall one width) (goldStructuredPack copy zero width)
        query leftVars () () = ok (.Ok finished) ∧
      NativeGoldPcsArithmetic.structured width.val leftVars.val (query.val.map goldWeightPairModel) =
        some (finished.val.map (fun word => word.bv.toFin)) := by
  obtain ⟨selected, sliced, prefixWords, prefixLength⟩ := WP.spec_imp_exists
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨leftVars⟩ query (by
      change leftVars.val ≤ query.val.length
      exact prefixFits))
  have count : selected.val.length = leftVars.val := prefixLength
  have prefixAt : selected.val.map goldWeightPairModel =
      (query.val.map goldWeightPairModel).take leftVars.val := by
    rw [prefixWords]
    simp [List.slice, List.map_take]
  have queryAt : leftVars.val ≤ (query.val.map goldWeightPairModel).length := by
    simpa only [List.length_map] using prefixFits
  have bufferAt : width.val * (2 ^ ((query.val.map goldWeightPairModel).take leftVars.val).length * width.val) ≤
      Std.Usize.max := by
    rwa [List.length_take, Nat.min_eq_left queryAt]
  have fits : 2 ^ selected.val.length ≤ Std.Usize.max := by
    have widthAt : 1 ≤ width.val := by omega
    have inner := Nat.mul_le_mul_left (2 ^ leftVars.val) widthAt
    rw [Nat.mul_one] at inner
    have outer := Nat.mul_le_mul_right (2 ^ leftVars.val * width.val) widthAt
    rw [Nat.one_mul] at outer
    rw [count]
    exact inner.trans (outer.trans bufferFits)
  obtain ⟨words, returned, initialized, expanded, modeled⟩ :=
    gold_matrix_weights_initialized_exact target copy copyOp cloneZero zero zeroAt oneCall one oneAt
      width selected positive squareFits fits
  have validPrefix : NativeGoldMatrixWeights.QueryValid width.val (selected.val.map goldWeightPairModel) := by
    rwa [prefixAt]
  obtain ⟨matrices, computed, _, _⟩ :=
    NativeGoldMatrixWeights.weights_complete width.val _ positive squareFits validPrefix
  have identityWords : words.val.map (fun word => word.bv.toFin) =
      (NativeGoldMatrixWeights.identity width.val).values := by
    have limit : Std.Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
    obtain ⟨expected, ran, payload⟩ :=
      gold_matrix_identity_values_exact copy cloneZero zero oneCall () one width zeroAt oneAt (by omega)
    have same := Option.some.inj (Result.ok.inj (initialized.symm.trans ran))
    exact same.symm ▸ payload
  have identityCheck : (statement.GroupMatrix.mk width words).dimensions_valid width = ok true := by
    rw [gold_weight_matrix_dimensions_exact target]
    have identityModel : goldWeightMatrixModel ⟨width, words⟩ = NativeGoldMatrixWeights.identity width.val :=
      congrArg (NativeGoldMatrix.Matrix.mk width.val) identityWords
    rw [identityModel, NativeGoldMatrixWeights.identity_valid width.val positive squareFits]
  cases returned with
  | Err error => simp [decodedWeightProducts, computed] at modeled
  | Ok weights =>
    have fromPrefix : NativeGoldMatrixWeights.weights width.val ((query.val.map goldWeightPairModel).take leftVars.val) =
        some (weights.val.map goldWeightMatrixModel) := by
      simpa only [decodedWeightProducts, prefixAt] using modeled.symm
    obtain ⟨finished, packed, result⟩ :=
      gold_structured_weight_buffer_exact copy cloneZero zero zeroAt weights width leftVars.val
        (query.val.map goldWeightPairModel) queryAt positive squareFits valid fromPrefix bufferAt
    refine ⟨finished, ?_, result⟩
    have expandedPrefix : (goldStructuredExpand copy copyOp zero oneCall one width).call_once () selected =
        ok (.Ok weights) := by
      simp only [goldStructuredExpand, initialized, bind_tc_ok, identityCheck, ite_true, expanded]
    simp [statement.structured_weight_from_query, core.slice.index.Slice.index, sliced,
      expandedPrefix, core.result.Result.Insts.CoreOpsTry.branch, goldStructuredPack, packed]

end HasteBootsExtractedStatement
