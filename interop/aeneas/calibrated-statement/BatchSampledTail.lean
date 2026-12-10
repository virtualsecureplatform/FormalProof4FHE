namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The live suffix rejects a count mismatch before encoding. Otherwise it
passes the encoded rows to the workers and their result to the claim finish. -/
theorem batch_verify_sampled_tail_exact {T E A W C : Type}
    (encode : core.ops.function.FnOnce A Unit T)
    (workers : core.ops.function.FnOnce W T (core.result.Result Unit E))
    (finish : core.ops.function.FnOnce C (core.result.Result Unit E) (core.result.Result Unit E))
    (indices columns : Std.Usize) (countError : E)
    (encoder : A) (worker : W) (finisher : C) :
    statement.batch_verify_sampled_tail encode workers finish
      indices columns countError encoder worker finisher =
      (if indices.val ≠ columns.val then ok (.Err countError)
      else do
        let encoded ← encode.call_once encoder ()
        let checked ← workers.call_once worker encoded
        finish.call_once finisher checked) := by
  simp only [statement.batch_verify_sampled_tail, batch_column_count_mismatch_exact, bind_tc_ok, decide_eq_true_eq]

end HasteBootsExtractedStatement
