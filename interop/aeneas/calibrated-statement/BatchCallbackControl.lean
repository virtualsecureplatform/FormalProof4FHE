namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

open FormalProof4FHE.HasteBoots in
/-- The extracted authentication and range control returns success exactly
when every batch coordinate check succeeds on the verified arrays. -/
theorem batch_check_authenticated_from_arrays {E F : Type}
    (call : core.ops.function.FnMut F (Std.Usize × Std.Usize) Bool)
    (g : NativeBrakedownParameters.Geometry) (random test values : List Std.U64)
    (groups : List (List Std.U64 × List Std.U64)) (width block : Std.Usize)
    (index : Nat) (check : F) (authError coordinateError : E) (authenticated : Bool)
    (blockSize : block.val = g.blockWidth) (layout : g.stride = g.blocks * g.blockWidth)
    (inColumn : index < g.blocks)
    (randomSize : random.length = width.val * g.rows) (testSize : test.length = width.val * g.stride)
    (columnSize : values.length = g.rows * g.blockWidth)
    (groupSizes : ∀ group ∈ groups, group.1.length = width.val * g.rows ∧ group.2.length = width.val * g.stride)
    (agrees : authenticated = true → ∀ lane coordinate : Std.Usize, lane.val < width.val →
      coordinate.val < block.val → call.call_mut check (lane, coordinate) = (do
        let verdict ← batchRawCoordinate g random test values groups index lane.val coordinate.val
        ok (verdict, check))) :
    statement.single_check_authenticated call authenticated width block check authError coordinateError =
      ok (.Ok ()) ↔
        (if authenticated then (List.range width.val).allM (fun lane => (List.range g.blockWidth).allM
          (batchRawCoordinate g random test values groups index lane)) else ok false) = ok true := by
  cases authenticated with
  | false => simp [statement.single_check_authenticated]
  | true =>
    let valid := NativeGoldBatchColumnWorker.coordinate g (random.map wireWord) (test.map wireWord)
      (values.map wireWord) (batchGroupWords groups) index
    have callback (lane coordinate : Std.Usize) (_ : (0#usize : Std.Usize).val ≤ lane.val)
        (within : lane.val < width.val) (inside : coordinate.val < block.val) :
        call.call_mut check (lane, coordinate) = ok (valid lane.val coordinate.val, check) := by
      rw [agrees rfl lane coordinate within inside,
        batch_coordinate_from_arrays g random test values groups width.val index lane.val coordinate.val
          layout inColumn within (blockSize ▸ inside) randomSize testSize columnSize groupSizes, bind_tc_ok]
    have traversal := single_check_coordinates_range_exact call ⟨0#usize, width⟩ block check coordinateError
      valid callback
    change statement.single_check_coordinates call width block check coordinateError = ok (.Ok ()) ↔
      (∀ lane, 0 ≤ lane → lane < width.val → ∀ coordinate, coordinate < block.val →
        valid lane coordinate = true) at traversal
    simp only [statement.single_check_authenticated, eq_self, ite_true]
    rw [batch_column_checks_from_arrays g random test values groups width.val index layout inColumn
        randomSize testSize columnSize groupSizes, Result.ok.injEq]
    simpa only [Nat.zero_le, true_implies, blockSize, NativeGoldBatchColumnWorker.check,
      List.all_eq_true, List.mem_range, valid] using traversal

end HasteBootsExtractedStatement
