namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private def batchGoldStructuredAt {O : Type}
    (copy : core.marker.Copy Std.U64) (copyOp : core.marker.Copy Unit)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (width leftVars : Std.Usize)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) :
    core.ops.function.FnMut Unit Std.Usize (core.result.Result (alloc.vec.Vec Std.U64) Unit) :=
  let prepare : core.ops.function.FnOnce Unit (Slice (statement.GroupPair Std.U64))
      (core.result.Result (alloc.vec.Vec Std.U64) Unit) :=
    ⟨fun _ query => statement.structured_weight_from_query
      (goldStructuredExpand copy copyOp zero oneCall one width) (goldStructuredPack copy zero width)
      query leftVars () ()⟩
  let run index := statement.batch_structured_at prepare queries index ()
  { FnOnceInst := ⟨fun _ => run⟩
    call_mut := fun state index => do
      let result ← run index
      ok (result, state) }

/-- The extracted batch collector reads each original query at its proved
representative position and produces the exact model structured weights. -/
theorem gold_batch_structured_query_exact {O : Type}
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (oneAt : oneCall.call one () = ok 1#u64)
    (parameters : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (width leftVars : Std.Usize) (widthAt : width.val = parameters.width.val)
    (leftAt : leftVars.val = parameters.leftVariables.val)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (modeled : NativePrefixCodec.Vector NativeGoldPcsWire.Query)
    (queriesAt : queries.val.map (fun query => query.val.map goldWeightPairModel) =
      modeled.val.map NativeGoldPcsWire.Query.models)
    (representatives : Slice Std.Usize)
    (positionsAt : representatives.val.map UScalar.val =
      batchRepresentativePositions parameters.leftVariables.val modeled)
    (positive : width.val ≠ 0) (squareFits : width.val * width.val < 2 ^ 64)
    (valid : ∀ query ∈ modeled.val, leftVars.val ≤ query.models.length ∧
      NativeGoldMatrixWeights.QueryValid width.val (query.models.take leftVars.val))
    (bufferFits : width.val * (2 ^ leftVars.val * width.val) ≤ Std.Usize.max) :
    ∃ returned, statement.batch_collect_structured
        (batchGoldStructuredAt copy copyOp zero oneCall one width leftVars queries) representatives () = ok returned ∧
      (match returned with
        | .Ok rows => some (rows.val.map (fun row => row.val.map (fun word => word.bv.toFin)))
        | .Err _ => none) = NativeGoldBatchColumns.structured parameters modeled := by
  classical
  let callback := batchGoldStructuredAt copy copyOp zero oneCall one width leftVars queries
  let decode (row : alloc.vec.Vec Std.U64) := row.val.map (fun word => word.bv.toFin)
  have queryCount : queries.val.length = modeled.val.length := by
    simpa only [List.length_map] using congrArg List.length queriesAt
  have callbackAt (index : Std.Usize) (representative : index ∈ representatives.val) :
      ∃ row, callback.call_mut () index = ok (.Ok row, ()) ∧
        modeled.val[index.val]?.bind
          (fun query => NativeGoldPcsArithmetic.structured parameters.width.val parameters.leftVariables.val query.models) =
            some (decode row) := by
    have member : index.val ∈ batchRepresentativePositions parameters.leftVariables.val modeled := by
      rw [← positionsAt]
      exact List.mem_map.mpr ⟨index, representative, rfl⟩
    obtain ⟨group, groupAt⟩ := List.mem_ofFn.mp member
    have modelInside : index.val < modeled.val.length := by
      rw [← groupAt]
      exact (NativeGoldQueryGroups.representative parameters.leftVariables.val modeled group).isLt
    have inside : index.val < queries.val.length := by rwa [queryCount]
    let modelQuery := modeled.val[index.val]'modelInside
    obtain ⟨actual, read, actualAt⟩ := WP.spec_imp_exists (Slice.index_usize_spec queries index inside)
    have related : actual.val.map goldWeightPairModel = modelQuery.models := by
      have same := congrArg (fun all : List (List NativeGoldCoefficientsQuery.Pair) => all[index.val]?) queriesAt
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem inside, List.getElem?_eq_getElem modelInside,
        ← actualAt] at same
      exact Option.some.inj same
    have admissible := valid modelQuery (List.getElem_mem modelInside)
    have prefixFits : leftVars.val ≤ actual.val.length := by
      rw [← related, List.length_map] at admissible
      exact admissible.1
    have shape : NativeGoldMatrixWeights.QueryValid width.val ((actual.val.map goldWeightPairModel).take leftVars.val) := by
      rw [related]
      exact admissible.2
    obtain ⟨row, ran, structured⟩ := gold_structured_query_exact target copy copyOp cloneZero zero zeroAt
      oneCall one oneAt width leftVars (alloc.vec.Vec.deref actual) prefixFits positive squareFits shape bufferFits
    refine ⟨row, ?_, ?_⟩
    · simp only [callback, batchGoldStructuredAt, statement.batch_structured_at, read, bind_tc_ok, ran]
    · rw [List.getElem?_eq_getElem modelInside, Option.bind_some, ← widthAt, ← leftAt, ← related]
      exact structured
  let prepare (index : Std.Usize) : Except Unit (alloc.vec.Vec Std.U64) :=
    if member : index ∈ representatives.val then .ok (Classical.choose (callbackAt index member)) else .error ()
  have arith (index : Std.Usize) (member : index ∈ representatives.val) :
      (prepare index).toOption.map decode =
        modeled.val[index.val]?.bind (fun query =>
          NativeGoldPcsArithmetic.structured parameters.width.val parameters.leftVariables.val query.models) := by
    have result := (Classical.choose_spec (callbackAt index member)).2
    simp only [prepare, dite_eq_left member, Except.toOption, Option.map_some]
    exact result.symm
  obtain ⟨returned, ran, result⟩ := production_batch_structured_weights_exact parameters modeled
    callback representatives positionsAt () prepare decode arith (by
      intro current index member
      cases current
      have ran := (Classical.choose_spec (callbackAt index member)).1
      exact ⟨(), by simpa only [prepare, dite_eq_left member] using ran⟩)
  exact ⟨returned, ran, by cases returned <;> exact result⟩

end HasteBootsExtractedStatement
