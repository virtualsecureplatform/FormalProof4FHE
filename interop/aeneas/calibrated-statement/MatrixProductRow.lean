namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private theorem matrix_product_accumulate_row_loop_unfold {T Op : Type}
    (call : core.ops.function.Fn Op (T × T × T) T) (right output : Slice T)
    (width rightStart outputStart : Std.Usize) (coefficient : T) (op : Op) (column : Std.Usize) :
    statement.matrix_product_accumulate_row_loop call right output width rightStart outputStart coefficient op column =
      match statement.matrix_product_accumulate_row_loop.body call right width rightStart outputStart coefficient op output column with
      | ok (.cont (updated, next)) =>
        statement.matrix_product_accumulate_row_loop call right updated width rightStart outputStart coefficient op next
      | ok (.done finished) => ok finished
      | fail error => fail error
      | div => div := by
  unfold statement.matrix_product_accumulate_row_loop
  rw [loop]
  dsimp only
  cases statement.matrix_product_accumulate_row_loop.body call right width rightStart outputStart coefficient op output column with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The innermost native matrix multiplication loop accumulates once into
each selected output column and preserves every word outside the output row. -/
theorem matrix_product_accumulate_row_exact {T Op : Type} (copy : core.marker.Copy T)
    (call : core.ops.function.Fn Op (T × T × T) T) (right output : Slice T)
    (width rightStart outputStart : Std.Usize) (coefficient : T) (op : Op)
    (step : T → T → T → T) (stepAt : ∀ x y z, call.call op (x,y,z) = ok (step x y z))
    (rightFits : rightStart.val + width.val ≤ right.val.length)
    (outputFits : outputStart.val + width.val ≤ output.val.length) :
    let expected (j : Nat) := (output.val[outputStart.val + j]?).bind fun prior =>
      (right.val[rightStart.val + j]?).map (step prior coefficient)
    ∃ finished, statement.matrix_product_accumulate_row copy call right output width rightStart outputStart coefficient op =
        ok finished ∧
      finished.val.length = output.val.length ∧
      (∀ j < width.val, finished.val[outputStart.val + j]? = expected j) ∧
      ∀ index, index < outputStart.val ∨ outputStart.val + width.val ≤ index →
        finished.val[index]? = output.val[index]? := by
  let expected (j : Nat) := (output.val[outputStart.val + j]?).bind fun prior =>
    (right.val[rightStart.val + j]?).map (step prior coefficient)
  have rightRoom := right.length_ineq
  have outputRoom := output.length_ineq
  change right.val.length ≤ Std.Usize.max at rightRoom
  change output.val.length ≤ Std.Usize.max at outputRoom
  have traverse (remaining : Nat) (current : Slice T) (column : Std.Usize)
      (lengthAt : current.val.length = output.val.length)
      (columnBound : column.val ≤ width.val) (count : width.val - column.val = remaining)
      (written : ∀ j < column.val, current.val[outputStart.val + j]? = expected j)
      (outside : ∀ index, index < outputStart.val ∨ outputStart.val + column.val ≤ index →
        current.val[index]? = output.val[index]?) :
      ∃ finished, statement.matrix_product_accumulate_row_loop call right current width rightStart outputStart coefficient op column =
          ok finished ∧
        finished.val.length = output.val.length ∧
        (∀ j < width.val, finished.val[outputStart.val + j]? = expected j) ∧
        ∀ index, index < outputStart.val ∨ outputStart.val + width.val ≤ index →
          finished.val[index]? = output.val[index]? := by
    induction remaining generalizing current column with
    | zero =>
      have inactive : ¬ column < width := by change ¬ column.val < width.val; omega
      refine ⟨current, ?_, lengthAt, fun j inRow => written j (by omega), ?_⟩
      · rw [matrix_product_accumulate_row_loop_unfold]
        simp only [statement.matrix_product_accumulate_row_loop.body, ite_eq_right inactive]
      · intro index location
        exact outside index (location.imp_right (by omega))
    | succ remaining ih =>
      have inside : column.val < width.val := by omega
      have active : column < width := inside
      obtain ⟨dst, addedDst, dstAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := outputStart) (y := column) (by omega))
      have dstFits : dst.val < current.val.length := by omega
      obtain ⟨prior, readDst, priorAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec current dst dstFits)
      obtain ⟨src, addedSrc, srcAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := rightStart) (y := column) (by omega))
      have srcFits : src.val < right.val.length := by omega
      obtain ⟨word, readSrc, wordAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec right src srcFits)
      let value := step prior coefficient word
      obtain ⟨_, wrote, rfl⟩ := WP.spec_imp_exists (Slice.update_spec current dst value dstFits)
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := column) (y := 1#usize) (by scalar_tac))
      change next.val = column.val + 1 at nextAt
      have nextLength : (current.set dst value).val.length = output.val.length := by
        simpa only [Slice.set_val_eq, List.length_set] using lengthAt
      have expectedAt : expected column.val = some value := by
        unfold expected
        rw [← dstAt, ← srcAt, ← outside dst.val (Or.inr (by omega)),
          List.getElem?_eq_getElem dstFits, List.getElem?_eq_getElem srcFits, ← priorAt, ← wordAt]
        rfl
      have nextWritten : ∀ j < next.val, (current.set dst value).val[outputStart.val + j]? = expected j := by
        intro j bound
        rw [Slice.set_val_eq, List.getElem?_set]
        by_cases same : j = column.val
        · subst j
          rw [← dstAt, expectedAt]
          simp [dstFits]
        · have other : outputStart.val + j ≠ dst.val := by omega
          simp [Ne.symm other, written j (by omega)]
      have nextOutside : ∀ index, index < outputStart.val ∨ outputStart.val + next.val ≤ index →
          (current.set dst value).val[index]? = output.val[index]? := by
        intro index location
        have other : index ≠ dst.val := by rcases location with h | h <;> omega
        rw [Slice.set_val_eq, List.getElem?_set]
        simp [Ne.symm other, outside index (location.imp_right (by omega))]
      obtain ⟨finished, ran, length, accumulated, unchanged⟩ :=
        ih (current.set dst value) next nextLength (by omega) (by omega) nextWritten nextOutside
      refine ⟨finished, ?_, length, accumulated, unchanged⟩
      rw [matrix_product_accumulate_row_loop_unfold]
      simp only [statement.matrix_product_accumulate_row_loop.body, ite_eq_left active, addedDst, readDst,
        addedSrc, readSrc, stepAt, wrote, advanced, bind_tc_ok, ran, value]
  simpa only [statement.matrix_product_accumulate_row] using traverse width.val output 0#usize rfl
    (by simp) (by simp) (by intro _ h; change _ < 0 at h; omega) (by intro _ _; rfl)

end HasteBootsExtractedStatement
