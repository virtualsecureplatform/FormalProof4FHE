namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result ControlFlow

/-- Collect in representative order, returning the first preparation error. -/
def batchStructuredRows {W E I : Type} (prepare : I → Except E W) : List I → Except E (List W)
  | [] => .ok []
  | index :: rest =>
    match prepare index with
    | .error error => .error error
    | .ok row => (batchStructuredRows prepare rest).map (List.cons row)

private theorem batch_collect_structured_loop_unfold {W E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result W E))
    (representatives : Slice Std.Usize) (prepare : F) (weights : alloc.vec.Vec W) (slot : Std.Usize) :
    statement.batch_collect_structured_loop call representatives prepare weights slot =
      match statement.batch_collect_structured_loop.body call representatives prepare weights slot with
      | ok (.cont (updated, output, next)) =>
        statement.batch_collect_structured_loop call representatives updated output next
      | ok (.done output) => ok output
      | fail error => fail error
      | div => div := by
  unfold statement.batch_collect_structured_loop
  rw [loop]
  dsimp only
  cases statement.batch_collect_structured_loop.body call representatives prepare weights slot with
  | ok action => cases action <;> rfl
  | fail _ | div => rfl

/-- The live collection loop reads each representative from its original
slot, preserves the row order, and propagates the first Rust error. -/
theorem batch_collect_structured_exact {W E F : Type}
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result W E))
    (representatives : Slice Std.Usize) (initial : F) (prepare : Std.Usize → Except E W)
    (calls : ∀ current index, index ∈ representatives.val →
      ∃ updated, call.call_mut current index =
        ok ((match prepare index with
          | .ok row => .Ok row
          | .error error => .Err error), updated)) :
    ∃ returned, statement.batch_collect_structured call representatives initial = ok returned ∧
      (match returned with
        | .Ok rows => Except.ok rows.val
        | .Err error => Except.error error) = batchStructuredRows prepare representatives.val := by
  have traverse (remaining : Nat) (current : F) (weights : alloc.vec.Vec W) (slot : Std.Usize)
      (count : representatives.val.length - slot.val = remaining) (size : weights.val.length = slot.val) :
      ∃ returned, statement.batch_collect_structured_loop call representatives current weights slot = ok returned ∧
        (match returned with
          | .Ok rows => Except.ok rows.val
          | .Err error => Except.error error) =
          (batchStructuredRows prepare (representatives.val.drop slot.val)).map (weights.val ++ ·) := by
    induction remaining generalizing current weights slot with
    | zero =>
      have exhausted : representatives.val.length ≤ slot.val := by omega
      have guard : ¬ slot < Slice.len representatives := by
        change ¬ slot.val < (Slice.len representatives).val
        rw [Slice.len_val]
        exact Nat.not_lt.mpr exhausted
      refine ⟨.Ok weights, ?_, ?_⟩
      · rw [batch_collect_structured_loop_unfold]
        simp only [statement.batch_collect_structured_loop.body, ite_eq_right guard]
      · simp [List.drop_of_length_le exhausted, batchStructuredRows, Except.map]
    | succ remaining ih =>
      have inside : slot.val < representatives.val.length := by omega
      have guard : slot < Slice.len representatives := by
        change slot.val < (Slice.len representatives).val
        rwa [Slice.len_val]
      obtain ⟨index, read, atSlot⟩ := WP.spec_imp_exists (Slice.index_usize_spec representatives slot inside)
      obtain ⟨updated, ran⟩ := calls current index (atSlot ▸ List.getElem_mem inside)
      have suffix : representatives.val.drop slot.val = index :: representatives.val.drop (slot.val + 1) := by
        rw [List.drop_eq_getElem_cons inside, ← atSlot]
      cases computed : prepare index with
      | error error =>
        refine ⟨.Err error, ?_, ?_⟩
        · rw [batch_collect_structured_loop_unfold]
          simp [statement.batch_collect_structured_loop.body, guard, read, ran, computed,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
            bind_tc_ok]
        · simp [batchStructuredRows, suffix, computed, Except.map]
      | ok row =>
        have cap := representatives.length_ineq
        obtain ⟨appended, pushed, appendedAt⟩ := WP.spec_imp_exists
          (alloc.vec.Vec.push_spec weights row (by omega))
        obtain ⟨next, advanced, nextAt⟩ := WP.spec_imp_exists
          (Usize.add_spec (x := slot) (y := 1#usize) (by
            change slot.val + 1 ≤ Usize.max
            omega))
        change next.val = slot.val + 1 at nextAt
        obtain ⟨returned, continued, result⟩ :=
          ih updated appended next (by omega) (by simp [appendedAt, size, nextAt])
        refine ⟨returned, ?_, ?_⟩
        · rw [batch_collect_structured_loop_unfold]
          simp [statement.batch_collect_structured_loop.body, guard, read, ran, computed,
            core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, pushed, advanced, continued]
        · rw [result, appendedAt, nextAt, suffix, batchStructuredRows, computed]
          cases batchStructuredRows prepare (representatives.val.drop (slot.val + 1)) <;>
            simp [Except.map, List.append_assoc]
  obtain ⟨returned, ran, result⟩ := traverse representatives.val.length initial
    (alloc.vec.Vec.with_capacity W (Slice.len representatives)) 0#usize (by simp) (by rfl)
  refine ⟨returned, ran, ?_⟩
  rw [result]
  change (batchStructuredRows prepare (representatives.val.drop 0)).map ([] ++ ·) = _
  simp only [List.drop_zero, List.nil_append]
  cases batchStructuredRows prepare representatives.val <;> rfl

private def batchCollectOptions {I W : Type} (prepare : I → Option W) : List I → Option (List W)
  | [] => some []
  | index :: rest => (prepare index).bind fun row => (batchCollectOptions prepare rest).map (List.cons row)

private theorem batch_structured_rows_project {I J W V E : Type}
    (prepare : I → Except E W) (model : J → Option V) (position : I → J) (decode : W → V)
    (indices : List I)
    (agrees : ∀ index ∈ indices, (prepare index).toOption.map decode = model (position index)) :
    (batchStructuredRows prepare indices).toOption.map (List.map decode) =
      batchCollectOptions model (indices.map position) := by
  induction indices with
  | nil => rfl
  | cons index rest ih =>
    have head := agrees index List.mem_cons_self
    have tail := ih (fun current member => agrees current (List.mem_cons_of_mem _ member))
    cases compiled : prepare index with
    | error error =>
      rw [compiled] at head
      have failed : model (position index) = none := head.symm
      simp [batchStructuredRows, batchCollectOptions, compiled, failed, Except.toOption]
    | ok row =>
      rw [compiled] at head
      have produced : model (position index) = some (decode row) := head.symm
      simp only [batchStructuredRows, batchCollectOptions, compiled, List.map_cons, produced, Option.bind_some]
      cases computed : batchStructuredRows prepare rest <;>
        simp [computed, Except.map, Except.toOption] at tail ⊢ <;> simp [← tail]

open FormalProof4FHE.HasteBoots in
private theorem batch_collect_model_representatives
    (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query) :
    batchCollectOptions
        (fun index => queries.val[index]?.bind fun query =>
          NativeGoldPcsArithmetic.structured parameters.width.val parameters.leftVariables.val query.models)
        (batchRepresentativePositions parameters.leftVariables.val queries) =
      NativeGoldBatchColumns.structured parameters queries := by
  let weight := fun query : NativeGoldPcsWire.Query =>
    NativeGoldPcsArithmetic.structured parameters.width.val parameters.leftVariables.val query.models
  have positions : (batchRepresentativePositions parameters.leftVariables.val queries).map
      (fun position => queries.val[position]?) =
      (NativeGoldBatchColumns.representatives parameters queries).map some := by
    unfold batchRepresentativePositions NativeGoldBatchColumns.representatives
    rw [List.map_ofFn, List.map_ofFn]
    congr 1
    funext group
    change queries.val[(NativeGoldQueryGroups.representative parameters.leftVariables.val queries group).val]? =
      some (queries.val.get (NativeGoldQueryGroups.representative parameters.leftVariables.val queries group))
    rw [List.getElem?_eq_getElem (NativeGoldQueryGroups.representative
      parameters.leftVariables.val queries group).isLt]
    rfl
  have viaLookup (indices : List Nat) :
      batchCollectOptions (fun index => queries.val[index]?.bind weight) indices =
        batchCollectOptions (fun query => query.bind weight) (indices.map (fun index => queries.val[index]?)) := by
    induction indices with
    | nil => rfl
    | cons index rest ih => simp only [batchCollectOptions, List.map_cons, ih]
  have viaRows (rows : List NativeGoldPcsWire.Query) :
      batchCollectOptions (fun query => query.bind weight) (rows.map some) =
        NativeGoldBatchColumns.collect parameters.width.val parameters.leftVariables.val rows := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      simp only [List.map_cons, batchCollectOptions, Option.bind_some, weight, ih, NativeGoldBatchColumns.collect]
  rw [viaLookup, positions, viaRows]
  rfl

open FormalProof4FHE.HasteBoots in
/-- The representative vector computed during batch binding drives the
structured-weight collector in model order. The per-query arithmetic
contract supplies the decoded lane-major row. -/
theorem production_batch_structured_weights_exact {W E F : Type}
    (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (call : core.ops.function.FnMut F Std.Usize (core.result.Result W E))
    (representatives : Slice Std.Usize)
    (positionsAt : representatives.val.map UScalar.val =
      batchRepresentativePositions parameters.leftVariables.val queries)
    (initial : F) (prepare : Std.Usize → Except E W)
    (decode : W → List NativeFieldRepresentation.GoldWord)
    (arith : ∀ index ∈ representatives.val, (prepare index).toOption.map decode =
      queries.val[index.val]?.bind fun query =>
        NativeGoldPcsArithmetic.structured parameters.width.val parameters.leftVariables.val query.models)
    (calls : ∀ current index, index ∈ representatives.val →
      ∃ updated, call.call_mut current index =
        ok ((match prepare index with
          | .ok row => .Ok row
          | .error error => .Err error), updated)) :
    ∃ returned, statement.batch_collect_structured call representatives initial = ok returned ∧
      (match returned with
        | .Ok rows => some (rows.val.map decode)
        | .Err _ => none) = NativeGoldBatchColumns.structured parameters queries := by
  obtain ⟨returned, ran, exactAt⟩ := batch_collect_structured_exact call representatives initial prepare calls
  have decoded := congrArg (fun rows : Except E (List W) => rows.toOption.map (List.map decode)) exactAt
  have projected := batch_structured_rows_project prepare
    (fun index => queries.val[index]?.bind fun query =>
      NativeGoldPcsArithmetic.structured parameters.width.val parameters.leftVariables.val query.models)
    UScalar.val decode representatives.val arith
  rw [positionsAt, batch_collect_model_representatives] at projected
  refine ⟨returned, ran, ?_⟩
  have result := decoded.trans projected
  cases returned <;> exact result

end HasteBootsExtractedStatement
