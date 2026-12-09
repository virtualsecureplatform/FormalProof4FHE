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

/-- The index callback used in the finish model keeps only the checker state
as mutable state. The borrowed operand arrays are fixed across calls. -/
def batchIndexedClaimCallback {Q R V E F : Type}
    (check : core.ops.function.FnMut F (Q × R × V) (core.result.Result Unit E))
    (queries : Slice Q) (responses : Slice R) (values : Slice V)
    (groups : Slice Std.Usize) :
    core.ops.function.FnMut F Std.Usize (core.result.Result Unit E) where
  FnOnceInst := ⟨fun state index => do
    let operands ← statement.batch_claim_operands queries responses values groups index
    check.FnOnceInst.call_once state operands⟩
  call_mut state index := do
    let operands ← statement.batch_claim_operands queries responses values groups index
    check.call_mut state operands

set_option backward.isDefEq.respectTransparency false in
/-- The extracted finish returns exactly what the index callback returns
through the audited tail, including worker and callback errors. -/
theorem batch_finish_claims_indexed_exact {Q R V E F : Type}
    (check : core.ops.function.FnMut F (Q × R × V) (core.result.Result Unit E))
    (workers : core.result.Result Unit E)
    (queries : Slice Q) (responses : Slice R) (values : Slice V)
    (groups : Slice Std.Usize) (start : F) :
    statement.batch_finish_claims check workers queries responses values groups start =
      statement.batch_finish_tail (batchIndexedClaimCallback check queries responses values groups)
        workers start (Slice.len queries) := by
  rw [batch_finish_claims_exact, batch_finish_tail_exact, batch_finish_tail_exact]
  cases workers with
  | Err _ => rfl
  | Ok value =>
    cases value
    rw [classical_child_calls_exact, classical_child_calls_exact]
    generalize (Slice.len queries).val = remaining
    generalize (0#usize : Std.Usize) = index
    induction remaining generalizing index start with
    | zero => rfl
    | succ remaining ih =>
      rw [runClassicalChildCalls, runClassicalChildCalls, batch_finish_claims_callback_exact]
      simp only [batchIndexedClaimCallback]
      cases statement.batch_claim_operands queries responses values groups index with
      | fail _ | div => rfl
      | ok operands =>
        simp only [bind_tc_ok]
        cases check.call_mut start operands with
        | fail _ | div => rfl
        | ok returned =>
          obtain ⟨returned, updated⟩ := returned
          cases returned with
          | Err _ => rfl
          | Ok value =>
            cases value
            simp only [bind_tc_ok]
            cases index + 1#usize with
            | fail _ | div => rfl
            | ok next => exact ih updated next

end HasteBootsExtractedStatement
