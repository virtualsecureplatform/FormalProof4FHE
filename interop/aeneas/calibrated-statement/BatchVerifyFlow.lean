namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The live verifier returns the transcript from the last reached stage.
An early Rust error skips all later callbacks. -/
theorem batch_verify_flow_exact {S T U E P D F : Type}
    (prepare : core.ops.function.FnOnce P S (core.result.Result T E × S))
    (sample : core.ops.function.FnOnce D (S × T) (core.result.Result U E × S))
    (finish : core.ops.function.FnOnce F U (core.result.Result Unit E))
    (transcript : S) (preparation : P) (sampler : D) (finisher : F) :
    statement.batch_verify_flow prepare sample finish transcript preparation sampler finisher =
      (do
        let (ready, afterPrepare) ← prepare.call_once preparation transcript
        match ready with
        | .Err error => ok (.Err error, afterPrepare)
        | .Ok operands =>
          let (drawn, afterSample) ← sample.call_once sampler (afterPrepare, operands)
          match drawn with
          | .Err error => ok (.Err error, afterSample)
          | .Ok samples =>
            let result ← finish.call_once finisher samples
            ok (result, afterSample)) := by
  unfold statement.batch_verify_flow
  cases prepare.call_once preparation transcript with
  | fail _ | div => rfl
  | ok step =>
    obtain ⟨ready, afterPrepare⟩ := step
    cases ready with
    | Err _ => rfl
    | Ok operands =>
      simp only [bind_tc_ok]
      cases sample.call_once sampler (afterPrepare, operands) with
      | fail _ | div => rfl
      | ok step =>
        obtain ⟨drawn, _⟩ := step
        cases drawn <;> rfl

end HasteBootsExtractedStatement
