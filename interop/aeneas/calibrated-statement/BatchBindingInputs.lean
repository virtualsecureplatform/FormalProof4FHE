namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

private def batchBindPointResult {Q V : Type} (matrix : Q → Bool)
    (arity width : Nat) (point : alloc.vec.Vec Q × alloc.vec.Vec V) :
    core.result.Result Unit statement.BatchBindRejection :=
  if point.1.val.length ≠ arity ∨ point.2.val.length ≠ width then .Err .Dimensions
  else if point.1.val.all matrix then .Ok () else .Err .Matrix

private def batchBindPointResults {Q V : Type} (matrix : Q → Bool) (arity width : Nat) :
    List (alloc.vec.Vec Q × alloc.vec.Vec V) → core.result.Result Unit statement.BatchBindRejection
  | [] => .Ok ()
  | point :: rest =>
    match batchBindPointResult matrix arity width point with
    | .Ok _ => batchBindPointResults matrix arity width rest
    | .Err error => .Err error

private theorem batchBindPointResults_success {Q V : Type} (matrix : Q → Bool) (arity width : Nat)
    (points : List (alloc.vec.Vec Q × alloc.vec.Vec V)) :
    batchBindPointResults matrix arity width points = .Ok () ↔
      points.all (fun point => decide (point.1.val.length = arity) &&
        decide (point.2.val.length = width) && point.1.val.all matrix) = true := by
  induction points with
  | nil => simp [batchBindPointResults]
  | cons point rest ih =>
    by_cases q : point.1.val.length = arity <;> by_cases v : point.2.val.length = width <;>
      cases m : point.1.val.all matrix <;>
      simp [batchBindPointResults, batchBindPointResult, q, v, m, ih]

set_option backward.isDefEq.respectTransparency false in
/-- The extracted binding checks return the first point-count, point-shape
or matrix error in Rust order. -/
theorem batch_bind_inputs_exact {Q V F : Type} (copy : core.marker.Copy F)
    (valid : core.ops.function.FnMut F Q Bool)
    (queries : Slice (alloc.vec.Vec Q)) (values : Slice (alloc.vec.Vec V))
    (arity width : Std.Usize) (state : F) (matrix : Q → Bool)
    (invariant : F → Prop) (initial : invariant state)
    (checked : ∀ current, invariant current → ∀ item,
      ∃ updated, valid.call_mut current item = ok (matrix item, updated) ∧ invariant updated) :
    statement.batch_bind_inputs copy valid queries values arity width state =
      ok (if queries.val = [] ∨ queries.val.length ≠ values.val.length then .Err .Count
        else batchBindPointResults matrix arity.val width.val (queries.val.zip values.val)) := by
  have sizeEq (x y : Std.Usize) : (x = y) ↔ x.val = y.val :=
    ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
  have matrices (query : alloc.vec.Vec Q) :
      statement.batch_dimensions_all valid (alloc.vec.Vec.deref query) state = ok (query.val.all matrix) :=
    batch_dimensions_all_exact valid _ state matrix invariant initial checked
  unfold statement.batch_bind_inputs
  by_cases empty : queries.val = []
  · simp [sizeEq, empty]
  by_cases same : queries.val.length = values.val.length
  · have nonzero : (Slice.len queries) ≠ 0#usize := by
      intro zero
      apply empty
      have size := congrArg UScalar.val zero
      simpa using size
    have lengthEq : Slice.len queries = Slice.len values :=
      UScalar.eq_of_val_eq (by simpa using same)
    have nonzeroValues : Slice.len values ≠ 0#usize := fun zero => nonzero (lengthEq.trans zero)
    simp only [lengthEq, ite_eq_right nonzeroValues, bne_self_eq_false, Bool.false_eq_true, ite_false,
      empty, same, ne_eq, not_true_eq_false, or_self]
    let call := statement.batch_bind_inputs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultTupleBatchBindRejection
      V copy valid
    let start : statement.batch_bind_inputs.closure Q V F := (queries, arity, values, width, state)
    change statement.classical_child_calls call start (Slice.len values) =
      ok (batchBindPointResults matrix arity.val width.val (queries.val.zip values.val))
    rw [classical_child_calls_exact]
    have run (remaining : Nat) (index : Std.Usize) (count : queries.val.length - index.val = remaining) :
        runClassicalChildCalls call remaining index start =
          ok (batchBindPointResults matrix arity.val width.val
            ((queries.val.drop index.val).zip (values.val.drop index.val))) := by
      induction remaining generalizing index with
      | zero =>
        have exhausted : queries.val.length ≤ index.val := by omega
        rw [runClassicalChildCalls, List.drop_of_length_le exhausted]
        rfl
      | succ remaining ih =>
        have inQueries : index.val < queries.val.length := by omega
        have inValues : index.val < values.val.length := by omega
        obtain ⟨query, readQuery, queryAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec queries index inQueries)
        obtain ⟨value, readValue, valueAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec values index inValues)
        have room := queries.length_ineq
        obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := index) (y := 1#usize) (by scalar_tac))
        have nextValue : next.val = index.val + 1 := nextAt
        have tail := ih next (by omega)
        rw [List.drop_eq_getElem_cons inQueries, List.drop_eq_getElem_cons inValues, ← queryAt, ← valueAt]
        simp only [runClassicalChildCalls, call, start,
          statement.batch_bind_inputs.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultTupleBatchBindRejection.call_mut,
          readQuery, readValue, bind_tc_ok, matrices,
          List.zip_cons_cons, batchBindPointResults, batchBindPointResult]
        by_cases q : query.val.length = arity.val
        · by_cases v : value.val.length = width.val
          · cases query.val.all matrix
            · simp [q, v]
            · simp [q, v, advanced]
              simpa only [nextValue] using tail
          · simp [q, v]
        · simp [q]
    simpa [same] using run queries.val.length 0#usize (by simp)
  · have differ : Slice.len queries ≠ Slice.len values := fun eq => same (by
      simpa using congrArg UScalar.val eq)
    have nonzero : (Slice.len queries) ≠ 0#usize := by
      intro zero
      apply empty
      simpa using congrArg UScalar.val zero
    simp [nonzero, differ, same]

/-- Success of the extracted binding checks is pointwise validity of the
original ordered query and value arrays. -/
theorem batch_bind_inputs_acceptance {Q V F : Type} (copy : core.marker.Copy F)
    (valid : core.ops.function.FnMut F Q Bool)
    (queries : Slice (alloc.vec.Vec Q)) (values : Slice (alloc.vec.Vec V))
    (arity width : Std.Usize) (state : F) (matrix : Q → Bool)
    (invariant : F → Prop) (initial : invariant state)
    (checked : ∀ current, invariant current → ∀ item,
      ∃ updated, valid.call_mut current item = ok (matrix item, updated) ∧ invariant updated) :
    statement.batch_bind_inputs copy valid queries values arity width state = ok (.Ok ()) ↔
      queries.val ≠ [] ∧ queries.val.length = values.val.length ∧
      (queries.val.zip values.val).all (fun point => decide (point.1.val.length = arity.val) &&
        decide (point.2.val.length = width.val) && point.1.val.all matrix) = true := by
  rw [batch_bind_inputs_exact copy valid queries values arity width state matrix invariant initial checked]
  by_cases empty : queries.val = [] <;> by_cases same : queries.val.length = values.val.length <;>
    simp [empty, same, batchBindPointResults_success]

end HasteBootsExtractedStatement
