namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The live finish uses the original query count and the extracted callback
that selects one grouped response for each original claim. -/
theorem batch_finish_claims_exact {Q R V E F : Type}
    (check : core.ops.function.FnMut F (Q × R × V) (core.result.Result Unit E))
    (workers : core.result.Result Unit E)
    (queries : Slice Q) (responses : Slice R) (values : Slice V)
    (groups : Slice Std.Usize) (start : F) :
    statement.batch_finish_claims check workers queries responses values groups start =
      statement.batch_finish_tail
        (statement.batch_finish_claims.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultTupleE check)
        workers (queries, responses, values, groups, start) (Slice.len queries) := rfl

/-- The live callback passes the selected operands unchanged and retains the
updated checker state for the next claim. -/
theorem batch_finish_claims_callback_exact {Q R V E F : Type}
    (check : core.ops.function.FnMut F (Q × R × V) (core.result.Result Unit E))
    (queries : Slice Q) (responses : Slice R) (values : Slice V)
    (groups : Slice Std.Usize) (state : F) (index : Std.Usize) :
    (statement.batch_finish_claims.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultTupleE check).call_mut
      (queries, responses, values, groups, state) index = (do
        let operands ← statement.batch_claim_operands queries responses values groups index
        let (result, updated) ← check.call_mut state operands
        ok (result, (queries, responses, values, groups, updated))) := by
  simp only [statement.batch_finish_claims.closure.Insts.CoreOpsFunctionFnMutTupleUsizeResultTupleE.call_mut]

end HasteBootsExtractedStatement
