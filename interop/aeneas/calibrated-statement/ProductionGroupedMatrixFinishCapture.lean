namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Group the prepared queries and run the extracted claim loop with the
matrix-backed finish for each dispatched operand tuple. -/
def productionGroupedMatrixFinish
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64))
    (numVars left width : Std.Usize)
    (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (workers : core.result.Result Unit String) : Result (core.result.Result Unit String) :=
  productionBatchGroupedFinishWith queries responses values left
    (productionMatrixSelectedClaim copy copyStep numVars left width) workers

open FormalProof4FHE.HasteBoots in
/-- The production post-worker claim loop runs on the group array computed
before the workers and preserves their return on failure. -/
theorem prepared_matrix_finish_claims_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (responsesAt : responses.val.map (batchLiveRowModel target) = ctx.opening.evaluations.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = work.binding.values.val)
    (groups : Slice Std.Usize)
    (groupsAt : groups.val.map UScalar.val = (BatchGrouping.compute
      (NativeGoldQueryGroups.keys ctx.parameters.leftVariables.val work.binding.queries)).2)
    (numVars left width : Std.Usize)
    (numAt : numVars.val = ctx.parameters.numVariables.val)
    (leftAt : left.val = ctx.parameters.leftVariables.val)
    (widthAt : width.val = ctx.parameters.width.val)
    (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (cols : Std.Usize) (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (workers : core.result.Result Unit String) :
    statement.batch_finish_claims
      (batchClaimOperandsCallback (productionMatrixSelectedClaim copy copyStep numVars left width))
      workers queries responses values groups () =
      ok (match workers with
        | .Err error => .Err error
        | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
            then .Ok () else .Err "incorrect batch opening value") := by
  rw [batch_finish_claims_indexed_exact]
  have count : (Slice.len queries).val = work.binding.queries.val.length := by
    rw [Slice.len_val, ← queriesAt, List.length_map]
  let claim := batchIndexedClaimCallback
    (batchClaimOperandsCallback (productionMatrixSelectedClaim copy copyStep numVars left width))
    queries responses values groups
  have claimed (index : Std.Usize) (inside : index.val < work.binding.queries.val.length) :
      claim.call_mut () index =
        ok (if NativeGoldBatchPcsProgram.claim ctx.parameters work.binding ctx.opening ⟨index.val, inside⟩ = .ok ()
          then .Ok () else .Err "incorrect batch opening value", ()) := by
    have checked := prepared_matrix_selected_claim_exact target ctx world work prepared queries responses values
      groups index ⟨index.val, inside⟩ rfl queriesAt responsesAt valuesAt groupsAt
      copy copyStep numVars left width numAt leftAt widthAt
    simp only [claim, batchIndexedClaimCallback, batchClaimOperandsCallback]
    rw [← bind_assoc_eq, checked, bind_tc_ok]
  have finished := prepared_batch_live_claim_finish_return target ctx world work prepared workers copy width cols
    widthAt colsAt (Slice.len queries) count claim (fun _ => claimed)
  cases workers <;> exact finished

open FormalProof4FHE.HasteBoots in
/-- The extracted grouping and batch claim loop preserve worker errors
and return the modeled verdict after a successful worker run. -/
theorem prepared_grouped_matrix_finish_exact
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = work.binding.queries.val)
    (responsesAt : responses.val.map (batchLiveRowModel target) = ctx.opening.evaluations.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = work.binding.values.val)
    (numVars left width : Std.Usize)
    (numAt : numVars.val = ctx.parameters.numVariables.val)
    (leftAt : left.val = ctx.parameters.leftVariables.val)
    (widthAt : width.val = ctx.parameters.width.val)
    (copy : core.marker.Copy Std.U64) (copyStep : core.marker.Copy Unit)
    (cols : Std.Usize) (colsAt : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (workers : core.result.Result Unit String) :
    productionGroupedMatrixFinish queries responses values numVars left width copy copyStep workers =
      ok (match workers with
        | .Err error => .Err error
        | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
            then .Ok () else .Err "incorrect batch opening value") := by
  obtain ⟨_, groups, grouped, groupsAt⟩ :=
    prepared_batch_groups_exact target ctx world work prepared queries queriesAt left leftAt
  simp only [productionGroupedMatrixFinish, productionBatchGroupedFinishWith, grouped, bind_tc_ok]
  exact prepared_matrix_finish_claims_exact target ctx world work prepared queries responses values
    queriesAt responsesAt valuesAt (alloc.vec.Vec.deref groups) groupsAt
    numVars left width numAt leftAt widthAt copy copyStep cols colsAt workers

end HasteBootsExtractedStatement
