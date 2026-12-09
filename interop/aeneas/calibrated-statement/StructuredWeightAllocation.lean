namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The allocation and layout code preserve the ordered matrices' raw words
in the exact lane-major buffer read by the verifier. -/
theorem structured_weight_allocation_exact {T M Z A : Type} (copy : core.marker.Copy T)
    (zeroCall : core.ops.function.FnOnce Z Unit T) (access : core.ops.function.Fn A M (Slice T))
    (weights : Slice M) (width : Std.Usize) (zero : Z) (values : A)
    (zeroWord : T) (zeroAt : zeroCall.call_once zero () = ok zeroWord)
    (cloneZero : copy.cloneInst.clone zeroWord = ok zeroWord)
    (matrices : List NativeGoldMatrix.Matrix) (valid : NativeGoldMatrixWeights.Valid width.val matrices)
    (weightsAt : weights.val.length = matrices.length)
    (rowsFit : matrices.length * width.val ≤ Std.Usize.max)
    (bufferFits : width.val * (matrices.length * width.val) ≤ Std.Usize.max)
    (decode : T → NativeFieldRepresentation.GoldWord)
    (sourceAt : ∀ index : Fin weights.val.length, ∃ source,
      access.call values (weights.val.get index) = ok source ∧
        source.val.map decode = (matrices.get ⟨index.val, index.isLt.trans_eq weightsAt⟩).values) :
    ∃ finished, statement.structured_weight_buffer copy zeroCall access weights width zero values = ok finished ∧
      finished.val.map decode = NativeGoldPcsArithmetic.layout width.val matrices := by
  obtain ⟨rows, counted, rowsAt⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := Slice.len weights) (y := width) (by
      simpa only [Slice.len_val, weightsAt] using rowsFit))
  change rows.val = weights.val.length * width.val at rowsAt
  rw [weightsAt] at rowsAt
  obtain ⟨length, multiplied, lengthAt⟩ := WP.spec_imp_exists
    (Usize.mul_spec (x := width) (y := rows) (by rw [rowsAt]; exact bufferFits))
  obtain ⟨initial, allocated, words, _⟩ := WP.spec_imp_exists
    (alloc.vec.from_elem_spec copy.cloneInst zeroWord length cloneZero)
  let buffer : Slice T := ⟨initial.val, initial.property⟩
  have bufferAt : buffer.val.length = width.val * rows.val := by
    change initial.val.length = _
    rw [words, List.length_replicate, lengthAt]
  obtain ⟨finished, populated, layout⟩ :=
    production_structured_weight_buffer_exact copy access weights buffer width rows values matrices valid
      weightsAt rowsAt bufferAt decode sourceAt
  refine ⟨⟨finished.val, finished.property⟩, ?_, layout⟩
  simp only [statement.structured_weight_buffer, counted, zeroAt, multiplied, allocated,
    alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  change (do
    let words ← statement.copy_structured_weight_buffer copy access weights buffer width rows values
    ok (⟨words.val, words.property⟩ : alloc.vec.Vec T)) = ok ⟨finished.val, finished.property⟩
  simp only [populated, bind_tc_ok]

/-- Read the live matrix's coefficient vector as the borrowed slice used by
the structured-weight copy. -/
private def goldStructuredWeightValues :
    core.ops.function.Fn Unit (statement.GroupMatrix Std.U64) (Slice Std.U64) :=
  let read (matrix : statement.GroupMatrix Std.U64) := ok (alloc.vec.Vec.deref matrix.values)
  { FnMutInst := {
      FnOnceInst := ⟨fun _ => read⟩
      call_mut := fun state matrix => do
        let words ← read matrix
        ok (words, state) }
    call := fun _ => read }

/-- Once query expansion returns the checked ordered matrices, the native
buffer allocation and copy realize the structured arithmetic model. -/
theorem gold_structured_weight_buffer_exact
    (copy : core.marker.Copy Std.U64) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (weights : alloc.vec.Vec (statement.GroupMatrix Std.U64)) (width : Std.Usize) (leftVars : Nat)
    (query : List NativeGoldCoefficientsQuery.Pair) (prefixFits : leftVars ≤ query.length)
    (positive : width.val ≠ 0) (squareFits : width.val * width.val < 2 ^ 64)
    (valid : NativeGoldMatrixWeights.QueryValid width.val (query.take leftVars))
    (weightsAt : NativeGoldMatrixWeights.weights width.val (query.take leftVars) =
      some (weights.val.map goldWeightMatrixModel))
    (bufferFits : width.val * (2 ^ (query.take leftVars).length * width.val) ≤ Std.Usize.max) :
    ∃ finished, statement.structured_weight_buffer copy zero goldStructuredWeightValues
        (alloc.vec.Vec.deref weights) width () () = ok finished ∧
      NativeGoldPcsArithmetic.structured width.val leftVars query =
        some (finished.val.map (fun word => word.bv.toFin)) := by
  obtain ⟨matrices, computed, size, checked⟩ :=
    NativeGoldMatrixWeights.weights_complete width.val (query.take leftVars) positive squareFits valid
  have same : matrices = weights.val.map goldWeightMatrixModel := Option.some.inj (computed.symm.trans weightsAt)
  subst matrices
  let source := alloc.vec.Vec.deref weights
  have weightLength : source.val.length = (weights.val.map goldWeightMatrixModel).length :=
    (List.length_map _).symm
  have fits : width.val * ((weights.val.map goldWeightMatrixModel).length * width.val) ≤ Std.Usize.max := by
    rwa [size]
  have rowsFit : (weights.val.map goldWeightMatrixModel).length * width.val ≤ Std.Usize.max := by
    have bound := Nat.mul_le_mul_right ((weights.val.map goldWeightMatrixModel).length * width.val)
      (show 1 ≤ width.val by omega)
    rw [Nat.one_mul] at bound
    exact bound.trans fits
  have accessor (index : Fin source.val.length) :
      ∃ words, goldStructuredWeightValues.call () (source.val.get index) = ok words ∧
        words.val.map (fun word => word.bv.toFin) =
          ((weights.val.map goldWeightMatrixModel).get ⟨index.val, index.isLt.trans_eq weightLength⟩).values := by
    refine ⟨alloc.vec.Vec.deref (source.val.get index).values, rfl, ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    rfl
  obtain ⟨finished, populated, layout⟩ := structured_weight_allocation_exact copy zero goldStructuredWeightValues
    source width () () 0#u64 zeroAt cloneZero (weights.val.map goldWeightMatrixModel) checked weightLength
    rowsFit fits (fun word => word.bv.toFin) accessor
  refine ⟨finished, populated, ?_⟩
  simp only [NativeGoldPcsArithmetic.structured, ite_eq_left prefixFits, weightsAt, Option.map_some, layout]

end HasteBootsExtractedStatement
