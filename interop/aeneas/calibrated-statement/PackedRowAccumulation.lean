namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private def rowAccumulateCallback {T : Type} (step : T → T → T → Result T) :
    core.ops.function.FnMut Unit (T × T × T) T where
  FnOnceInst := ⟨fun _ args => step args.1 args.2.1 args.2.2⟩
  call_mut _ args := do
    let next ← step args.1 args.2.1 args.2.2
    ok (next, ())

private theorem packed_row_accumulate_loop_unfold {T F : Type}
    (call : core.ops.function.FnMut F (T × T × T) T)
    (coefficients values : Slice T) (acc : T) (state : F) (count index : Std.Usize) :
    statement.packed_row_accumulate_loop call coefficients values acc state count index =
      match statement.packed_row_accumulate_loop.body call coefficients values count acc state index with
      | ok (.cont (next, updated, advanced)) =>
        statement.packed_row_accumulate_loop call coefficients values next updated count advanced
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.packed_row_accumulate_loop
  rw [loop]
  dsimp only
  cases statement.packed_row_accumulate_loop.body call coefficients values count acc state index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The Rust row loop visits the paired inputs in order, with the same
shorter-slice boundary as the iterator zip. -/
theorem packed_row_accumulate_exact {T : Type} (copy : core.marker.Copy T)
    (step : T → T → T → Result T) (coefficients values : Slice T) (initial : T) :
    statement.packed_row_accumulate copy (rowAccumulateCallback step) coefficients values initial () =
      (coefficients.val.zip values.val).foldlM (fun acc term => step acc term.1 term.2) initial := by
  let count := core.cmp.impls.OrdUsize.min (Slice.len coefficients) (Slice.len values)
  have countAt : count.val = min coefficients.val.length values.val.length := by simp [count]
  have run (n : Nat) (index : Std.Usize) (acc : T) (remaining : count.val - index.val = n) :
      statement.packed_row_accumulate_loop (rowAccumulateCallback step) coefficients values acc () count index =
        ((coefficients.val.drop index.val).zip (values.val.drop index.val)).foldlM
          (fun a term => step a term.1 term.2) acc := by
    induction n generalizing index acc with
    | zero =>
      have finished : ¬ index < count := by change ¬ index.val < count.val; omega
      have empty : ((coefficients.val.drop index.val).zip (values.val.drop index.val)) = [] := by
        apply List.length_eq_zero_iff.mp
        simp only [List.length_zip, List.length_drop]
        omega
      rw [packed_row_accumulate_loop_unfold]
      simp only [statement.packed_row_accumulate_loop.body, ite_eq_right finished, empty, List.foldlM_nil, pure]
    | succ n ih =>
      have active : index < count := by change index.val < count.val; omega
      have lhs : index.val < coefficients.val.length := by omega
      have rhs : index.val < values.val.length := by omega
      obtain ⟨coefficient, readL, coeffAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec coefficients index lhs)
      obtain ⟨value, readR, valueAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec values index rhs)
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      change next.val = index.val + 1 at nextAt
      rw [packed_row_accumulate_loop_unfold]
      simp only [statement.packed_row_accumulate_loop.body, ite_eq_left active, readL, readR, bind_tc_ok,
        rowAccumulateCallback, List.drop_eq_getElem_cons lhs, List.drop_eq_getElem_cons rhs,
        List.zip_cons_cons, List.foldlM_cons, ← coeffAt, ← valueAt]
      cases stepped : step acc coefficient value with
      | fail _ | div => rfl
      | ok updated =>
        simp only [bind_tc_ok, advanced]
        exact (ih next updated (by omega)).trans (by rw [nextAt])
  have zero : (0#usize : Std.Usize).val = 0 := rfl
  simpa only [statement.packed_row_accumulate, lift, bind_tc_ok, count, zero, List.drop_zero] using
    run count.val 0#usize initial (by simp)

/-- Instantiate the live traversal with the extracted Goldilocks arithmetic. -/
theorem packed_row_accumulate_gold_exact (copy : core.marker.Copy Std.U64)
    (coefficients values : Slice Std.U64) (initial : Std.U64) :
    statement.packed_row_accumulate copy (rowAccumulateCallback singleDotStep) coefficients values initial () =
      packedRowAccumulate coefficients.val values.val initial :=
  packed_row_accumulate_exact copy singleDotStep coefficients values initial

open FormalProof4FHE.HasteBoots in
/-- The two live row accumulations compute one lane of the packed fold,
threading the first matrix product's exact word into the second. -/
theorem packed_fold_lane_native_accumulation_exact (copy : core.marker.Copy Std.U64)
    (width : Nat) (pair : NativeGoldCoefficientsQuery.Pair)
    (left right zeroRow oneRow : Slice Std.U64) (lane : Fin width)
    (zeroRead : zeroRow.val.map wireWord = NativeGoldMatrix.row pair.zero lane.val)
    (oneRead : oneRow.val.map wireWord = NativeGoldMatrix.row pair.one lane.val) :
    ∃ out, (do
      let first ← statement.packed_row_accumulate copy (rowAccumulateCallback singleDotStep) zeroRow left 0#u64 ()
      statement.packed_row_accumulate copy (rowAccumulateCallback singleDotStep) oneRow right first ()) = ok out ∧
      wireWord out = (NativeGoldPackedFold.combine width pair (left.val.map wireWord) (right.val.map wireWord))[lane.val]'(by
        rw [NativeGoldPackedFold.combine_length]
        exact lane.isLt) := by
  simpa only [packed_row_accumulate_gold_exact] using
    packed_fold_lane_exact width pair left.val right.val zeroRow.val oneRow.val lane zeroRead oneRead

end HasteBootsExtractedStatement
