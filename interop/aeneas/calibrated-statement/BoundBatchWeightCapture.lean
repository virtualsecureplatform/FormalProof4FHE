namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- A successful batch binding and checked geometry supply the query and
allocation hypotheses for every native representative weight read. -/
theorem bound_batch_structured_weights_exact {O : Type}
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (oneAt : oneCall.call one () = ok 1#u64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (bound : NativeGoldBatchBinding.Bound) (geometry : NativeBrakedownParameters.Geometry)
    (geometryAt : NativeBrakedownParameters.build NativeGoldBlockCode.description ctx.parameters = some geometry)
    (binding : (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1 = some bound)
    (width leftVars : Std.Usize) (widthAt : width.val = ctx.parameters.width.val)
    (leftAt : leftVars.val = ctx.parameters.leftVariables.val)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = bound.queries.val)
    (representatives : Slice Std.Usize)
    (positionsAt : representatives.val.map UScalar.val =
      batchRepresentativePositions ctx.parameters.leftVariables.val bound.queries) :
    ∃ returned, statement.batch_collect_structured
        (batchGoldStructuredAt copy copyOp zero oneCall one width leftVars queries) representatives () = ok returned ∧
      (match returned with
        | .Ok rows => some (rows.val.map (fun row => row.val.map (fun word => word.bv.toFin)))
        | .Err _ => none) = NativeGoldBatchColumns.structured ctx.parameters bound.queries := by
  have shape := NativeBrakedownParameters.build_spec _ _ _ geometryAt
  have positive : width.val ≠ 0 := widthAt ▸ shape.basic.1
  have large : 2 ^ leftVars.val * width.val * width.val < 2 ^ 64 := by
    rw [leftAt, widthAt]
    exact shape.allocations.2.2.2.2.1
  have squareFits : width.val * width.val < 2 ^ 64 := by
    have powerPositive : 0 < (2 : Nat) ^ leftVars.val := by positivity
    have bound := Nat.mul_le_mul_right (width.val * width.val) (Nat.succ_le_of_lt powerPositive)
    rw [Nat.one_mul, ← Nat.mul_assoc] at bound
    exact bound.trans_lt large
  have limit : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
  have bufferFits : width.val * (2 ^ leftVars.val * width.val) ≤ Usize.max := by
    rw [Nat.mul_comm width.val]
    omega
  have modelsAt : queries.val.map (fun query => query.val.map goldWeightPairModel) =
      bound.queries.val.map NativeGoldPcsWire.Query.models := by
    rw [← queriesAt, List.map_map]
    apply List.map_congr_left
    intro query _
    simp only [Function.comp_def, batchLiveQueryModel, NativeGoldPcsWire.Query.models, List.map_map]
    rfl
  have valid (query : NativeGoldPcsWire.Query) (member : query ∈ bound.queries.val) :
      leftVars.val ≤ query.models.length ∧
        NativeGoldMatrixWeights.QueryValid width.val (query.models.take leftVars.val) := by
    obtain ⟨boundValid, _, _, same, _⟩ := NativeGoldBatchBinding.bound_origin NativeGoldBlockCode.description.row
      ctx.parameters ctx.parent ctx.root ctx.queries ctx.values world bound binding
    rw [same] at member
    obtain ⟨index, queryAt⟩ := List.mem_iff_get.mp member
    have checks := (NativeGoldBatchBinding.check_iff _ _ _).mp boundValid
    have valueInside : index.val < ctx.values.val.length := by rw [← checks.2.1]; exact index.isLt
    have model := NativeGoldPcsColumnsShape.binding_models ctx.parameters (ctx.queries.val.get index)
      ctx.values.val[index.val] (checks.2.2.get index.isLt valueInside)
    rw [queryAt] at model
    refine ⟨by rw [leftAt, model.1]; exact shape.basic.2.1, ?_⟩
    intro pair inPrefix
    rw [widthAt]
    exact model.2 pair (List.mem_of_mem_take inPrefix)
  obtain ⟨returned, ran, result⟩ := gold_batch_structured_query_exact target copy copyOp cloneZero zero zeroAt
    oneCall one oneAt ctx.parameters width leftVars widthAt leftAt queries bound.queries modelsAt
    representatives positionsAt positive squareFits valid bufferFits
  exact ⟨returned, ran, by cases returned <;> exact result⟩

/-- Once the native batch is prepared, its structured-weight collector
returns the actual rows retained by that batch. -/
theorem prepared_batch_structured_weights_return {O : Type}
    (target : System.Platform.numBits = 64) (copy : core.marker.Copy Std.U64)
    (copyOp : core.marker.Copy Unit) (cloneZero : copy.cloneInst.clone 0#u64 = ok 0#u64)
    (zero : core.ops.function.FnOnce Unit Unit Std.U64) (zeroAt : zero.call_once () () = ok 0#u64)
    (oneCall : core.ops.function.Fn O Unit Std.U64) (one : O) (oneAt : oneCall.call one () = ok 1#u64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 =
      .prepared work)
    (width leftVars : Std.Usize) (widthAt : width.val = ctx.parameters.width.val)
    (leftAt : leftVars.val = ctx.parameters.leftVariables.val)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (representatives : Slice Std.Usize)
    (positionsAt : representatives.val.map UScalar.val =
      batchRepresentativePositions ctx.parameters.leftVariables.val work.binding.queries) :
    ∃ rows, statement.batch_collect_structured
        (batchGoldStructuredAt copy copyOp zero oneCall one width leftVars queries) representatives () =
          ok (.Ok rows) ∧
      rows.val.map (fun row => row.val.map (fun word => word.bv.toFin)) = work.weights := by
  obtain ⟨geometry, binding, state, weights, sample, root, test, evaluations, jobs,
    columns, _, _, _, _, rfl⟩ := NativeGoldBatchPcsProgram.prepared_origin ctx world work prepared
  obtain ⟨parent, prelude, structured, _, _⟩ := NativeGoldBatchColumns.columns_origin
    NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening
    ctx.fieldFuel world geometry binding state weights sample columns
  obtain ⟨geometryAt, bindingAt, _, _⟩ := NativeGoldBatchPrelude.sampling_origin
    NativeGoldBlockCode.description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values ctx.opening
    ctx.fieldFuel world geometry binding (.finished state parent) prelude
  obtain ⟨returned, ran, decoded⟩ := bound_batch_structured_weights_exact target copy copyOp cloneZero
    zero zeroAt oneCall one oneAt ctx world binding geometry geometryAt bindingAt width leftVars
    widthAt leftAt queries queriesAt representatives positionsAt
  rw [structured] at decoded
  cases returned with
  | Err _ => contradiction
  | Ok rows => exact ⟨rows, ran, Option.some.inj decoded⟩

end HasteBootsExtractedStatement
