namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots NativeGoldMatrixProductLoop

private theorem matrix_product_accumulate_rows_loop_unfold
    (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (left right output : Slice Std.U64) (width row : Std.Usize) :
    statement.matrix_product_accumulate_rows_loop copy copyOp goldMatrixProductAccumulate
        left right output width () row =
      match statement.matrix_product_accumulate_rows_loop.body copy copyOp goldMatrixProductAccumulate
          left right width () output row with
      | ok (.cont (updated, next)) =>
        statement.matrix_product_accumulate_rows_loop copy copyOp goldMatrixProductAccumulate
          left right updated width () next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.matrix_product_accumulate_rows_loop
  rw [loop]
  dsimp only
  cases statement.matrix_product_accumulate_rows_loop.body copy copyOp goldMatrixProductAccumulate
      left right width () output row with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- Starting from the zero matrix, the complete extracted Rust traversal
produces the native model's row-major raw product payload. -/
theorem gold_matrix_product_rows_exact
    (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (left right output : Slice Std.U64) (width : Std.Usize)
    (leftState rightState : State width.val)
    (leftAt : left.val.map (fun word => word.bv.toFin) = flatten leftState)
    (rightAt : right.val.map (fun word => word.bv.toFin) = flatten rightState)
    (outputAt : output.val = List.replicate (width.val * width.val) 0#u64) :
    ∃ finished, statement.matrix_product_accumulate_rows copy copyOp goldMatrixProductAccumulate
        left right output width () = ok finished ∧
      finished.val.map (fun word => word.bv.toFin) =
        (NativeGoldMatrixProductPayload.run leftState rightState).values := by
  let initial : State width.val := fun _ _ => 0
  have zeroAt : output.val.map (fun word => word.bv.toFin) = flatten initial := by
    have flat := congrArg NativeGoldMatrixProductPayload.Payload.values
      (NativeGoldMatrixProductPayload.serialize_zero width.val)
    change flatten initial = List.replicate (width.val * width.val) 0 at flat
    rw [flat, outputAt, List.map_replicate]
    rfl
  have leftLength : left.val.length = width.val * width.val := by
    rw [← List.length_map (f := fun (word : Std.U64) => word.bv.toFin), leftAt, flatten_length]
  have squareFits : width.val * width.val ≤ Std.Usize.max :=
    leftLength ▸ left.length_ineq
  have stateAt (x y : Nat) (hx : x ≤ width.val) (hy : y ≤ width.val) (same : x = y) :
      aLoop leftState rightState x hx initial = aLoop leftState rightState y hy initial := by
    subst y
    rfl
  have traverse (remaining : Nat) (current : Slice Std.U64) (row : Std.Usize)
      (bound : row.val ≤ width.val) (count : width.val - row.val = remaining)
      (invariant : current.val.map (fun word => word.bv.toFin) =
        flatten (aLoop leftState rightState row.val bound initial)) :
      ∃ finished, statement.matrix_product_accumulate_rows_loop copy copyOp goldMatrixProductAccumulate
          left right current width () row = ok finished ∧
        finished.val.map (fun word => word.bv.toFin) = flatten (product leftState rightState) := by
    induction remaining generalizing current row with
    | zero =>
      have inactive : ¬ row < width := by change ¬ row.val < width.val; omega
      have done : row.val = width.val := by omega
      refine ⟨current, ?_, invariant.trans (congrArg flatten (stateAt _ _ bound (Nat.le_refl _) done))⟩
      rw [matrix_product_accumulate_rows_loop_unfold]
      simp only [statement.matrix_product_accumulate_rows_loop.body, ite_eq_right inactive]
    | succ remaining ih =>
      have inside : row.val < width.val := by omega
      have active : row < width := inside
      let a : Fin width.val := ⟨row.val, inside⟩
      obtain ⟨outputStart, multiplied, outputStartAt⟩ := WP.spec_imp_exists
        (Usize.mul_spec (x := row) (y := width) ((Nat.mul_le_mul_right width.val bound).trans squareFits))
      obtain ⟨updated, accumulated, words⟩ :=
        gold_matrix_product_cLoop_exact copy copyOp left right current width outputStart
          leftState rightState (aLoop leftState rightState row.val bound initial) a
          leftAt rightAt invariant outputStartAt
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := row) (y := 1#usize) (by scalar_tac))
      change next.val = row.val + 1 at nextAt
      have nextBound : next.val ≤ width.val := by omega
      have nextInvariant : updated.val.map (fun word => word.bv.toFin) =
          flatten (aLoop leftState rightState next.val nextBound initial) := by
        rw [stateAt next.val (row.val + 1) nextBound (by omega) nextAt]
        exact words
      obtain ⟨finished, ran, result⟩ := ih updated next nextBound (by omega) nextInvariant
      refine ⟨finished, ?_, result⟩
      rw [matrix_product_accumulate_rows_loop_unfold]
      simp only [statement.matrix_product_accumulate_rows_loop.body, ite_eq_left active,
        multiplied, accumulated, advanced, bind_tc_ok, ran]
  obtain ⟨finished, ran, words⟩ := traverse width.val output 0#usize (by simp) (by simp) zeroAt
  refine ⟨finished, ran, ?_⟩
  rw [NativeGoldMatrixProductPayload.run_eq_serialize]
  exact words

end HasteBootsExtractedStatement
