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

open FormalProof4FHE.HasteBoots in
open NativeGoldMatrixProductLoop in
/-- The extracted loop realizes the raw matrix model's complete inner loop,
including the unchanged rows and the original left/right operand order. -/
theorem matrix_product_accumulate_row_matches_bLoop {Op : Type}
    (copy : core.marker.Copy Std.U64) (call : core.ops.function.Fn Op (Std.U64 × Std.U64 × Std.U64) Std.U64)
    (right output : Slice Std.U64) (width rightStart outputStart : Std.Usize)
    (coefficient : Std.U64) (op : Op) (leftState rightState outState : State width.val)
    (a c : Fin width.val)
    (rightAt : right.val.map (fun word => word.bv.toFin) = flatten rightState)
    (outputAt : output.val.map (fun word => word.bv.toFin) = flatten outState)
    (rightStartAt : rightStart.val = c.val * width.val)
    (outputStartAt : outputStart.val = a.val * width.val)
    (coefficientAt : coefficient.bv.toFin = leftState a c)
    (arithmetic : ∀ x y z, ∃ word, call.call op (x,y,z) = ok word ∧
      word.bv.toFin = NativeGoldArithmetic.add x.bv.toFin (NativeGoldArithmetic.mul y.bv.toFin z.bv.toFin)) :
    ∃ finished, statement.matrix_product_accumulate_row copy call right output width rightStart outputStart coefficient op =
        ok finished ∧
      finished.val.map (fun word => word.bv.toFin) =
        flatten (bLoop leftState rightState a c width.val (Nat.le_refl _) outState) := by
  let step (x y z : Std.U64) : Std.U64 :=
    ⟨BitVec.ofFin (NativeGoldArithmetic.add x.bv.toFin (NativeGoldArithmetic.mul y.bv.toFin z.bv.toFin))⟩
  have stepAt x y z : call.call op (x,y,z) = ok (step x y z) := by
    obtain ⟨word, ran, value⟩ := arithmetic x y z
    have same : word = step x y z :=
      UScalar.eq_of_val_eq (congrArg Fin.val value)
    rwa [same] at ran
  have rightLength : right.val.length = width.val * width.val := by
    rw [← List.length_map (f := fun (word : Std.U64) => word.bv.toFin), rightAt, flatten_length]
  have outputLength : output.val.length = width.val * width.val := by
    rw [← List.length_map (f := fun (word : Std.U64) => word.bv.toFin), outputAt, flatten_length]
  have rowExtent (row : Fin width.val) : row.val * width.val + width.val ≤ width.val * width.val := by
    simpa only [Nat.succ_mul] using Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt row.isLt)
  obtain ⟨finished, ran, lengthAt, written, unchanged⟩ :=
    matrix_product_accumulate_row_exact copy call right output width rightStart outputStart coefficient op
      step stepAt (by rw [rightStartAt, rightLength]; exact rowExtent c)
      (by rw [outputStartAt, outputLength]; exact rowExtent a)
  refine ⟨finished, ran, ?_⟩
  let target := bLoop leftState rightState a c width.val (Nat.le_refl _) outState
  have mapped {buffer : Slice Std.U64} {state : State width.val}
      (rel : buffer.val.map (fun word => word.bv.toFin) = flatten state)
      (row column : Fin width.val) :
      (buffer.val[row.val * width.val + column.val]?).map (fun word => word.bv.toFin) =
        some (state row column) := by
    rw [← List.getElem?_map, rel, List.getElem?_eq_getElem (by
      rw [flatten_length]; exact NativeGoldMatrixMeaning.address_bound width.val row column), flatten_get]
  have atCoordinate (row column : Fin width.val) :
      (finished.val[row.val * width.val + column.val]?).map (fun word => word.bv.toFin) =
        some (target row column) := by
    unfold target
    rw [bLoop_get]
    by_cases same : row = a
    · subst row
      rw [ite_eq_left ⟨rfl, column.isLt⟩, ← outputStartAt,
        written column.val column.isLt, outputStartAt, rightStartAt]
      have prior := mapped outputAt a column
      have rhs := mapped rightAt c column
      cases outRead : output.val[a.val * width.val + column.val]? with
      | none => simp [outRead] at prior
      | some old =>
        cases rightRead : right.val[c.val * width.val + column.val]? with
        | none => simp [rightRead] at rhs
        | some word =>
          simp only [outRead, Option.map_some, Option.some.injEq] at prior
          simp only [rightRead, Option.map_some, Option.some.injEq] at rhs
          simp only [outRead, rightRead, Option.bind_some, Option.map_some, step,
            prior, rhs, coefficientAt]
    · rw [ite_eq_right (fun h => same h.1), unchanged _]
      · exact mapped outputAt row column
      · rw [outputStartAt]
        rcases lt_or_gt_of_ne (fun h => same (Fin.ext h)) with earlier | later
        · have limit := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt earlier)
          rw [Nat.succ_mul] at limit
          have := column.isLt
          omega
        · have limit := Nat.mul_le_mul_right width.val (Nat.succ_le_of_lt later)
          rw [Nat.succ_mul] at limit
          omega
  apply List.ext_getElem?
  intro index
  have finishedLength : finished.val.length = width.val * width.val := lengthAt.trans outputLength
  rw [List.getElem?_map]
  by_cases inside : index < width.val * width.val
  · let coordinates : Fin width.val × Fin width.val := finProdFinEquiv.symm ⟨index, inside⟩
    have address : coordinates.1.val * width.val + coordinates.2.val = index := by
      have got := congrArg Fin.val (finProdFinEquiv.apply_symm_apply (⟨index, inside⟩ : Fin (width.val * width.val)))
      change coordinates.2.val + width.val * coordinates.1.val = index at got
      simpa only [Nat.mul_comm width.val coordinates.1.val, Nat.add_comm] using got
    rw [← address, atCoordinate, List.getElem?_eq_getElem (by rw [flatten_length]; omega), flatten_get]
  · rw [List.getElem?_eq_none (by rw [finishedLength]; omega),
      List.getElem?_eq_none (by rw [flatten_length]; omega)]

    rfl

def goldMatrixProductAccumulate :
    core.ops.function.Fn Unit (Std.U64 × Std.U64 × Std.U64) Std.U64 :=
  let run (args : Std.U64 × Std.U64 × Std.U64) :=
    singleDotStep args.1 args.2.1 args.2.2
  { FnMutInst := {
      FnOnceInst := ⟨fun _ => run⟩
      call_mut := fun state args => do
        let word ← run args
        ok (word, state) }
    call := fun _ => run }

open FormalProof4FHE.HasteBoots in
open NativeGoldMatrixProductLoop in
/-- With the extracted Goldilocks multiply-add, the Rust inner loop produces
the raw payload of the model, including lazy field representatives. -/
theorem gold_matrix_product_bLoop_exact
    (copy : core.marker.Copy Std.U64) (right output : Slice Std.U64)
    (width rightStart outputStart : Std.Usize) (coefficient : Std.U64)
    (leftState rightState outState : State width.val) (a c : Fin width.val)
    (rightAt : right.val.map (fun word => word.bv.toFin) = flatten rightState)
    (outputAt : output.val.map (fun word => word.bv.toFin) = flatten outState)
    (rightStartAt : rightStart.val = c.val * width.val)
    (outputStartAt : outputStart.val = a.val * width.val)
    (coefficientAt : coefficient.bv.toFin = leftState a c) :
    ∃ finished, statement.matrix_product_accumulate_row copy goldMatrixProductAccumulate
        right output width rightStart outputStart coefficient () = ok finished ∧
      finished.val.map (fun word => word.bv.toFin) =
        flatten (bLoop leftState rightState a c width.val (Nat.le_refl _) outState) :=
  matrix_product_accumulate_row_matches_bLoop copy goldMatrixProductAccumulate right output
    width rightStart outputStart coefficient () leftState rightState outState a c
    rightAt outputAt rightStartAt outputStartAt coefficientAt single_dot_step_exact

end HasteBootsExtractedStatement
