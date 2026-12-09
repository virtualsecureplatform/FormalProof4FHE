namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private theorem packed_matrix_accumulate_loop_unfold {T F : Type}
    (copy : core.marker.Copy T) (call : core.ops.function.FnMut F (T × T × T) T)
    (coefficients values out : Slice T) (width : Std.Usize) (step : F)
    (count lane start : Std.Usize) :
    statement.packed_matrix_accumulate_loop copy call coefficients values out width step count lane start =
      match statement.packed_matrix_accumulate_loop.body copy call coefficients values width step count out lane start with
      | ok (.cont (updated, next, offset)) =>
        statement.packed_matrix_accumulate_loop copy call coefficients values updated width step count next offset
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.packed_matrix_accumulate_loop
  rw [loop]
  dsimp only
  cases statement.packed_matrix_accumulate_loop.body copy call coefficients values width step count out lane start with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- A validated square matrix accumulates each row into the corresponding
original output lane using the extracted Rust row loop. -/
theorem packed_matrix_accumulate_exact (copy : core.marker.Copy Std.U64)
    (copyStep : core.marker.Copy Unit) (coefficients values initial : Slice Std.U64) (width : Std.Usize)
    (positive : 0 < width.val) (square : coefficients.length = width.val * width.val)
    (outputSize : initial.length = width.val) :
    ∃ result,
      statement.packed_matrix_accumulate copy copyStep (rowAccumulateCallback singleDotStep)
        coefficients values initial width () = ok result ∧
      result.length = initial.length ∧
      ∀ j (inside : j < initial.val.length), ∃ word, result.val[j]? = some word ∧
        packedRowAccumulate (coefficients.val.slice (j * width.val) ((j + 1) * width.val))
          values.val initial.val[j] = ok word := by
  let call := rowAccumulateCallback singleDotStep
  let writtenAt := fun (out : Slice Std.U64) (j : Nat) (_ : j < initial.val.length) =>
    ∃ word, out.val[j]? = some word ∧
      packedRowAccumulate (coefficients.val.slice (j * width.val) ((j + 1) * width.val))
        values.val initial.val[j] = ok word
  have run (n : Nat) (out : Slice Std.U64) (lane start : Std.Usize)
      (size : out.length = initial.length) (remaining : width.val - lane.val = n)
      (offset : start.val = lane.val * width.val)
      (prior : ∀ j (inside : j < initial.val.length), j < lane.val → writtenAt out j inside)
      (untouched : ∀ j, lane.val ≤ j → out.val[j]? = initial.val[j]?) :
      ∃ result,
        statement.packed_matrix_accumulate_loop copy call coefficients values out width () width lane start = ok result ∧
        result.length = initial.length ∧ ∀ j inside, writtenAt result j inside := by
    induction n generalizing out lane start with
    | zero =>
      have done : ¬ lane < width := by change ¬ lane.val < width.val; omega
      refine ⟨out, ?_, size, ?_⟩
      · rw [packed_matrix_accumulate_loop_unfold]
        simp only [statement.packed_matrix_accumulate_loop.body, ite_eq_right done]
      · intro j inside
        exact prior j inside (by change j < initial.length at inside; omega)
    | succ n ih =>
      have active : lane < width := by change lane.val < width.val; omega
      have fits := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt (show lane.val < width.val by exact active))
      rw [Nat.succ_mul, ← offset, ← square] at fits
      have capacity := coefficients.length_ineq
      change coefficients.length ≤ Usize.max at capacity
      obtain ⟨stop, added, stopAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := start) (y := width) (by omega))
      obtain ⟨row, sliced, rowAt, _⟩ := WP.spec_imp_exists
        (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨start, stop⟩ coefficients
          (by change start.val ≤ stop.val; omega) (by change stop.val ≤ coefficients.length; omega))
      change row.val = coefficients.val.slice start.val stop.val at rowAt
      have laneAt : lane.val < out.val.length := by change lane.val < out.length; omega
      have initialAt : lane.val < initial.val.length := by change lane.val < initial.length; omega
      obtain ⟨acc, loaded, accAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec out lane laneAt)
      have original : acc = initial.val[lane.val] := by
        have same := untouched lane.val le_rfl
        rw [List.getElem?_eq_getElem laneAt, List.getElem?_eq_getElem initialAt, ← accAt] at same
        exact Option.some.inj same
      obtain ⟨word, accumulated, _⟩ := single_dot_accumulation (row.val.zip values.val) acc
      have model : packedRowAccumulate row.val values.val acc = ok word := accumulated
      have copied : statement.packed_row_accumulate copy call row values acc () = ok word :=
        (packed_row_accumulate_gold_exact copy row values acc).trans model
      obtain ⟨updated, wrote, rfl⟩ := WP.spec_imp_exists (Slice.update_spec out lane word laneAt)
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := lane) (y := 1#usize) (by scalar_tac))
      change next.val = lane.val + 1 at nextAt
      have nextOffset : stop.val = next.val * width.val := by rw [nextAt, Nat.succ_mul, ← offset, stopAt]
      have newPrior : ∀ j (inside : j < initial.val.length), j < next.val → writtenAt (out.set lane word) j inside := by
        intro j inside passed
        by_cases current : j = lane.val
        · subst j
          refine ⟨word, ?_, ?_⟩
          · rw [Slice.set_val_eq, List.getElem?_set]
            simp [laneAt]
          · simpa only [rowAt, offset, stopAt, Nat.succ_mul, original] using model
        · obtain ⟨previous, was, computed⟩ := prior j inside (by omega)
          exact ⟨previous, by rw [Slice.set_val_eq, List.getElem?_set_ne (Ne.symm current), was], computed⟩
      have newUntouched : ∀ j, next.val ≤ j → (out.set lane word).val[j]? = initial.val[j]? := by
        intro j after
        rw [Slice.set_val_eq, List.getElem?_set_ne (show lane.val ≠ j by omega)]
        exact untouched j (by omega)
      obtain ⟨result, ran, lengthAt, words⟩ := ih (out.set lane word) next stop
        (by simpa using size) (by omega) nextOffset newPrior newUntouched
      refine ⟨result, ?_, lengthAt, words⟩
      rw [packed_matrix_accumulate_loop_unfold]
      simp only [statement.packed_matrix_accumulate_loop.body, ite_eq_left active, added,
        Slice.index_SliceIndexRangeUsizeSliceInst, sliced, loaded, copied, wrote, advanced, bind_tc_ok, ran]
  obtain ⟨count, divided, countAt⟩ := UScalar.div_spec (Slice.len coefficients) (y := width) (Nat.ne_of_gt positive)
  change count.val = coefficients.length / width.val at countAt
  have countEq : count = width := UScalar.eq_of_val_eq (by rw [countAt, square, Nat.mul_div_cancel _ positive])
  have outputEq : Slice.len initial = width := UScalar.eq_of_val_eq (by rw [Slice.len_val, outputSize])
  have minEq : core.cmp.impls.OrdUsize.min width width = width := by
    apply UScalar.eq_of_val_eq
    simp
  simp only [statement.packed_matrix_accumulate, divided, countEq, outputEq, lift, minEq, bind_tc_ok]
  exact run width.val initial 0#usize 0#usize rfl (by simp) (by simp) (by simp) (by simp)

end HasteBootsExtractedStatement
