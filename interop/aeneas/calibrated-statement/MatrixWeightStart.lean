namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The Rust caller pushes the checked identity as the singleton seed and
passes the original query to the complete expansion. -/
theorem gold_matrix_weights_start_exact
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (width : Std.Usize) (query : Slice (statement.GroupPair Std.U64))
    (identity : statement.GroupMatrix Std.U64)
    (fits : 2 ^ query.val.length ≤ Std.Usize.max)
    (identityAt : NativeGoldMatrixWeights.start width.val = some (NativeGoldMatrixWeights.identity width.val))
    (decoded : goldWeightMatrixModel identity = NativeGoldMatrixWeights.identity width.val) :
    ∃ returned, statement.matrix_weights_from_identity (goldWeightStepCallback copy copyOp zero width)
        query (.Ok identity) () = ok returned ∧
      decodedWeightProducts goldWeightMatrixModel returned =
        NativeGoldMatrixWeights.weights width.val (query.val.map goldWeightPairModel) := by
  let empty := alloc.vec.Vec.with_capacity (statement.GroupMatrix Std.U64) 1#usize
  have emptyAt : empty.val = [] := rfl
  have limit : Std.Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
  obtain ⟨initial, pushed, initialAt⟩ := WP.spec_imp_exists
    (alloc.vec.Vec.push_spec empty identity (by rw [emptyAt]; simp only [List.length_nil]; omega))
  have singleton : initial.val = [identity] := by rw [initialAt, emptyAt]; rfl
  obtain ⟨returned, expanded, words⟩ := gold_matrix_weights_from_identity_exact target copy copyOp
    cloneZero zero zeroAt width query initial
    (by simpa only [singleton, List.length_singleton, Nat.mul_one] using fits)
    identityAt (by simp only [singleton, List.map_cons, List.map_nil, decoded])
  refine ⟨returned, ?_, words⟩
  change alloc.vec.Vec.push (alloc.vec.Vec.with_capacity (statement.GroupMatrix Std.U64) 1#usize)
    identity = ok initial at pushed
  simp only [statement.matrix_weights_from_identity, core.result.Result.Insts.CoreOpsTry.branch,
    bind_tc_ok, pushed, expanded]

/-- For supported geometry, the extracted initializer and caller together
supply the model's complete raw matrix weight list. -/
theorem gold_matrix_weights_initialized_exact {O : Type}
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (oneAt : oneCall.call one () = ok 1#u64)
    (width : Std.Usize) (query : Slice (statement.GroupPair Std.U64))
    (positive : width.val ≠ 0) (squareFits : width.val * width.val < 2 ^ 64)
    (fits : 2 ^ query.val.length ≤ Std.Usize.max) :
    ∃ values returned,
      statement.matrix_identity_values copy zero oneCall width () one = ok (some values) ∧
      statement.matrix_weights_from_identity (goldWeightStepCallback copy copyOp zero width)
        query (.Ok ⟨width, values⟩) () = ok returned ∧
      decodedWeightProducts goldWeightMatrixModel returned =
        NativeGoldMatrixWeights.weights width.val (query.val.map goldWeightPairModel) := by
  have limit : Std.Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
  obtain ⟨values, initialized, words⟩ :=
    gold_matrix_identity_values_exact copy cloneZero zero oneCall () one width zeroAt oneAt (by omega)
  have valid := NativeGoldMatrixWeights.identity_valid width.val positive squareFits
  have identityAt : NativeGoldMatrixWeights.start width.val = some (NativeGoldMatrixWeights.identity width.val) := by
    unfold NativeGoldMatrixWeights.start
    rw [ite_eq_left squareFits]
    have checked := (NativeGoldMatrix.validate_iff _ _).mp valid
    exact (NativeGoldMatrix.checked_iff _ _ _).mpr ⟨positive, squareFits, checked.2.2.2, rfl⟩
  have decoded : goldWeightMatrixModel ⟨width, values⟩ = NativeGoldMatrixWeights.identity width.val :=
    congrArg (NativeGoldMatrix.Matrix.mk width.val) words
  obtain ⟨returned, expanded, result⟩ := gold_matrix_weights_start_exact target copy copyOp cloneZero zero zeroAt
    width query ⟨width, values⟩ fits identityAt decoded
  exact ⟨values, returned, initialized, expanded, result⟩

end HasteBootsExtractedStatement
