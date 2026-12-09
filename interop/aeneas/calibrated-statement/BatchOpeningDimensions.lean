namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private theorem batch_dimensions_loop_unfold {T F : Type}
    (valid : core.ops.function.FnMut F T Bool)
    (items : Slice T) (state : F) (index : Std.Usize) :
    statement.batch_dimensions_all_loop valid items state index =
      match statement.batch_dimensions_all_loop.body valid items state index with
      | ok (.cont (updated, next)) => statement.batch_dimensions_all_loop valid items updated next
      | ok (.done result) => ok result
      | fail error => fail error
      | div => div := by
  unfold statement.batch_dimensions_all_loop
  rw [loop]
  dsimp only
  cases statement.batch_dimensions_all_loop.body valid items state index with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The bounded Rust traversal checks all remaining entries in order and
stops at the first false predicate. -/
theorem batch_dimensions_all_exact {T F : Type} (valid : core.ops.function.FnMut F T Bool)
    (items : Slice T) (state : F) (check : T → Bool)
    (invariant : F → Prop) (initial : invariant state)
    (checked : ∀ current, invariant current → ∀ item,
      ∃ updated, valid.call_mut current item = ok (check item, updated) ∧ invariant updated) :
    statement.batch_dimensions_all valid items state = ok (items.val.all check) := by
  have run (remaining : Nat) (current : F) (index : Std.Usize)
      (count : items.val.length - index.val = remaining) (holds : invariant current) :
      statement.batch_dimensions_all_loop valid items current index =
        ok ((items.val.drop index.val).all check) := by
    induction remaining generalizing current index with
    | zero =>
      have exhausted : items.val.length ≤ index.val := by omega
      have inactive : ¬ index < Slice.len items := by
        change ¬ index.val < (Slice.len items).val
        rw [Slice.len_val]
        change ¬ index.val < items.val.length
        omega
      rw [batch_dimensions_loop_unfold]
      simp only [statement.batch_dimensions_all_loop.body, ite_eq_right inactive,
        List.drop_of_length_le exhausted, List.all_nil]
    | succ remaining ih =>
      have inside : index.val < items.val.length := by omega
      have active : index < Slice.len items := by
        change index.val < (Slice.len items).val
        rwa [Slice.len_val]
      obtain ⟨item, read, itemAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec items index inside)
      obtain ⟨updated, ran, retained⟩ := checked current holds item
      have room := items.length_ineq
      obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
        (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
      have nextValue : next.val = index.val + 1 := nextAt
      rw [batch_dimensions_loop_unfold]
      simp only [statement.batch_dimensions_all_loop.body, ite_eq_left active, read, bind_tc_ok,
        ran, List.drop_eq_getElem_cons inside, ← itemAt, List.all_cons]
      cases check item
      · simp only [Bool.false_eq_true, ite_false, Bool.false_and]
      · simp only [ite_true, advanced, bind_tc_ok, Bool.true_and]
        rw [ih updated next (by omega) retained, nextValue]
  simpa only [statement.batch_dimensions_all, show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] using
    run items.val.length state 0#usize (by simp) initial

/-- The production guard checks the test, grouped responses and columns
without changing the input slices. -/
theorem batch_opening_dimensions_exact {T C F : Type}
    (valid : core.ops.function.FnMut F C Bool) (test : Slice T)
    (evaluations : Slice (alloc.vec.Vec T)) (columns : Slice C)
    (response groups maxColumns : Std.Usize) (state : F) (columnValid : C → Bool)
    (checked : ∀ current item, ∃ updated, valid.call_mut current item = ok (columnValid item, updated)) :
    statement.batch_opening_dimensions valid test evaluations columns response groups maxColumns state =
      ok (decide (test.val.length = response.val) && decide (evaluations.val.length = groups.val) &&
        evaluations.val.all (fun row => decide (row.val.length = response.val)) &&
        decide (columns.val ≠ []) && decide (columns.val.length ≤ maxColumns.val) &&
        columns.val.all columnValid) := by
  have sizeEq (x y : Std.Usize) : (x = y) ↔ x.val = y.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  have rows := batch_dimensions_all_exact
    (statement.batch_opening_dimensions.closure.Insts.CoreOpsFunctionFnMutTupleSharedVecBool T valid)
    evaluations response (fun row => decide (row.val.length = response.val))
    (· = response) rfl (by
      intro current same row
      subst current
      refine ⟨response, ?_, rfl⟩
      simp only [statement.batch_opening_dimensions.closure.Insts.CoreOpsFunctionFnMutTupleSharedVecBool.call_mut,
        sizeEq, alloc.vec.Vec.len_val])
  have cols := batch_dimensions_all_exact valid columns state columnValid (fun _ => True) trivial
    (fun current _ item => by
      obtain ⟨updated, ran⟩ := checked current item
      exact ⟨updated, ran, trivial⟩)
  simp only [statement.batch_opening_dimensions, rows, cols, bind_tc_ok]
  simp [sizeEq, List.length_eq_zero_iff]
  split_ifs <;> simp_all

end HasteBootsExtractedStatement
