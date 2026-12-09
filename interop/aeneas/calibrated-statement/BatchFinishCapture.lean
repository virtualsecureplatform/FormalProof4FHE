namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- Instantiate the extracted finish tail with the prepared-claim callback. -/
theorem extracted_batch_finish_tail_eq {E : Type} {count : Nat}
    (workers : core.result.Result Unit E) (compare : Fin count → Result Bool)
    (mismatch : E) (nativeCount : Std.Usize) :
    statement.batch_finish_tail (batchNativeClaimCallback compare mismatch) workers () nativeCount =
      batchNativeFinish workers compare mismatch nativeCount := by
  rw [batch_finish_tail_exact]
  cases workers <;> rfl

open FormalProof4FHE.HasteBoots in
/-- The prepared comparison supplies the exact Rust return, including the
original Rayon error or the pinned original-claim mismatch label. -/
theorem prepared_batch_extracted_finish_return
    (target : System.Platform.numBits = 64)
    (ctx : NativeGoldBatchPcsProgram.Context) (world : InputIndexedOracle.World)
    (work : NativeGoldBatchPcsProgram.Prepared)
    (prepared : (OracleProgram.run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (workers : core.result.Result Unit String)
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize)
    (w : width.val = ctx.parameters.width.val)
    (right : cols.val = 2 ^ (ctx.parameters.numVariables.val - ctx.parameters.leftVariables.val))
    (nativeCount : Std.Usize) (countAt : nativeCount.val = work.binding.queries.val.length) :
    statement.batch_finish_tail
      (batchNativeClaimCallback (preparedBatchComparison target ctx work c width cols)
        "incorrect batch opening value") workers () nativeCount =
      ok (match workers with
      | .Err error => .Err error
      | .Ok _ => if NativeGoldBatchPcsProgram.finish ctx.parameters work.binding ctx.opening = .ok ()
          then .Ok () else .Err "incorrect batch opening value") := by
  rw [extracted_batch_finish_tail_eq, batch_native_finish_return_exact workers
    (preparedBatchComparison target ctx work c width cols) "incorrect batch opening value"
    nativeCount countAt _ (prepared_batch_claim_loop_exact target ctx world work prepared c width cols w right)]
  cases workers <;> simp

end HasteBootsExtractedStatement
