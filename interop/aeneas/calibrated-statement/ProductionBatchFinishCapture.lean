namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Check the response and value belonging to the dispatched query. -/
def batchClaimOperandsCallback {Q R V : Type}
    (responseWords : R → Slice Std.U64) (valueWords : V → Slice Std.U64)
    (coefficients : Q → List (List Std.U64 × List Std.U64))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize) :
    core.ops.function.FnMut Unit (Q × R × V) (core.result.Result Unit String) :=
  let check := checkBatchClaimOperands responseWords valueWords coefficients c width cols
  { FnOnceInst := ⟨fun _ => check⟩
    call_mut := fun state operands => do
      let returned ← check operands
      ok (returned, state) }

/-- The production loop dispatches the same checks as the selected-claim tail. -/
theorem batch_finish_claims_selected_exact {Q R V : Type}
    (queries : Slice Q) (responses : Slice R) (values : Slice V) (groups : Slice Std.Usize)
    (responseWords : R → Slice Std.U64) (valueWords : V → Slice Std.U64)
    (coefficients : Q → List (List Std.U64 × List Std.U64))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (workers : core.result.Result Unit String) :
    statement.batch_finish_claims
      (batchClaimOperandsCallback responseWords valueWords coefficients c width cols)
      workers queries responses values groups () =
    statement.batch_finish_tail
      (selectedBatchClaimCallback queries responses values groups responseWords valueWords coefficients c width cols)
      workers () (Slice.len queries) := by
  rw [batch_finish_claims_indexed_exact]
  cases workers with
  | Err _ => rfl
  | Ok value =>
    cases value
    rw [batch_finish_tail_exact, batch_finish_tail_exact]
    apply batch_claim_calls_congr
    intro index _
    simp only [batchIndexedClaimCallback, selectedBatchClaimCallback, selectedBatchClaim,
      batchClaimOperandsCallback, bind_assoc_eq]

/-- Group the original queries and run the extracted production claim loop. -/
def productionBatchGroupedFinish
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64))
    (count : Std.Usize) (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (workers : core.result.Result Unit String) : Result (core.result.Result Unit String) :=
  do
    let eq := statement.GroupPair.Insts.CoreCmpPartialEqGroupPair
      statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
    let (_, groups) ← statement.batch_group_queries eq queries count
    statement.batch_finish_claims
      (batchClaimOperandsCallback alloc.vec.Vec.deref alloc.vec.Vec.deref
        (batchLiveRightCoefficients count) c width cols)
      workers queries responses values (alloc.vec.Vec.deref groups) ()

/-- The production grouping and finish helper return the audited grouped verdict. -/
theorem production_batch_grouped_finish_exact
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64)))
    (responses values : Slice (alloc.vec.Vec Std.U64))
    (count : Std.Usize) (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (workers : core.result.Result Unit String) :
    productionBatchGroupedFinish queries responses values count c width cols workers =
      batchGroupedClaimFinish queries responses values count c width cols workers := by
  simp only [productionBatchGroupedFinish, batchGroupedClaimFinish, batch_finish_claims_selected_exact]

end HasteBootsExtractedStatement
