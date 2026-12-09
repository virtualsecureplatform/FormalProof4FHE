namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The production checker propagates a finish error before comparing the
finished vector against the selected claim. -/
theorem batch_check_finished_claim_exact {T E : Type}
    (eq : core.cmp.PartialEq T T)
    (finished : core.result.Result (alloc.vec.Vec T) E)
    (value : Slice T) (mismatch : E) :
    claim_compare.batch_check_finished_claim eq finished value mismatch =
      (match finished with
      | .Err error => ok (.Err error)
      | .Ok out => do
        let bad ← claim_compare.mismatch eq out value
        ok (if bad then .Err mismatch else .Ok () : core.result.Result Unit E)) := by
  cases finished with
  | Err _ => rfl
  | Ok _ =>
    simp only [claim_compare.batch_check_finished_claim, claim_compare.mismatch,
      core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, apply_ite]

/-- Feeding the packed suffix result to the extracted checker produces the
verdict used by the audited grouped finish. -/
theorem batch_check_finished_claim_packed_exact {Q R V : Type}
    (responseWords : R → Slice Std.U64) (valueWords : V → Slice Std.U64)
    (coefficients : Q → List (List Std.U64 × List Std.U64))
    (c : core.marker.Copy Std.U64) (width cols : Std.Usize) (query : Q) (response : R) (value : V) :
    (do
      let initial ← packedResponseBuffer c (responseWords response) width cols
      let out ← packedBufferSuffix c width initial (coefficients query)
      claim_compare.batch_check_finished_claim
        statement.native_field.Goldilocks.Insts.CoreCmpPartialEqGoldilocks
        (.Ok ⟨out.val, out.property⟩) (valueWords value) "incorrect batch opening value") =
      checkBatchClaimOperands responseWords valueWords coefficients c width cols
        (query, response, value) := by
  simp only [checkBatchClaimOperands, batch_check_finished_claim_exact]

end HasteBootsExtractedStatement
