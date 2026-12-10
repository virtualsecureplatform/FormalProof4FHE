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

/-- The prefix rejection is returned with the prefix transcript. -/
theorem batch_verify_flow_prefix_rejection {S T U E P D F : Type}
    (prepare : core.ops.function.FnOnce P S (core.result.Result T E × S))
    (sample : core.ops.function.FnOnce D (S × T) (core.result.Result U E × S))
    (finish : core.ops.function.FnOnce F U (core.result.Result Unit E))
    (start afterPrepare : S) (preparation : P) (sampler : D) (finisher : F) (error : E)
    (prefixReturn : prepare.call_once preparation start = ok (.Err error, afterPrepare)) :
    statement.batch_verify_flow prepare sample finish start preparation sampler finisher =
      ok (.Err error, afterPrepare) := by
  simp only [batch_verify_flow_exact, prefixReturn, bind_tc_ok]

/-- The sampler rejection is returned with the transcript from the failed draw. -/
theorem batch_verify_flow_sampler_rejection {S T U E P D F : Type}
    (prepare : core.ops.function.FnOnce P S (core.result.Result T E × S))
    (sample : core.ops.function.FnOnce D (S × T) (core.result.Result U E × S))
    (finish : core.ops.function.FnOnce F U (core.result.Result Unit E))
    (start afterPrepare afterSample : S) (preparation : P) (sampler : D) (finisher : F)
    (operands : T) (error : E)
    (prefixReturn : prepare.call_once preparation start = ok (.Ok operands, afterPrepare))
    (sampleReturn : sample.call_once sampler (afterPrepare, operands) = ok (.Err error, afterSample)) :
    statement.batch_verify_flow prepare sample finish start preparation sampler finisher =
      ok (.Err error, afterSample) := by
  simp only [batch_verify_flow_exact, prefixReturn, sampleReturn, bind_tc_ok]

/-- Once binding and sampling succeed, the driver forwards the tail's
Rust return and retains the sampled transcript, including on tail rejection. -/
theorem batch_verify_flow_return_of_sample {S T U E P D F : Type}
    (prepare : core.ops.function.FnOnce P S (core.result.Result T E × S))
    (sample : core.ops.function.FnOnce D (S × T) (core.result.Result U E × S))
    (finish : core.ops.function.FnOnce F U (core.result.Result Unit E))
    (start afterPrepare afterSample : S) (preparation : P) (sampler : D) (finisher : F)
    (operands : T) (sampled : U) (verdict : core.result.Result Unit E)
    (prefixReturn : prepare.call_once preparation start = ok (.Ok operands, afterPrepare))
    (sampleReturn : sample.call_once sampler (afterPrepare, operands) = ok (.Ok sampled, afterSample))
    (tailReturn : finish.call_once finisher sampled = ok verdict) :
    statement.batch_verify_flow prepare sample finish start preparation sampler finisher =
      ok (verdict, afterSample) := by
  simp only [batch_verify_flow_exact, prefixReturn, sampleReturn, tailReturn, bind_tc_ok]

/-- An accepting Rust return gives the operands passed from the prefix to
sampling, the sampled input actually passed to the tail, and the final
transcript returned by sampling. -/
theorem batch_verify_flow_acceptance_iff {S T U E P D F : Type}
    (prepare : core.ops.function.FnOnce P S (core.result.Result T E × S))
    (sample : core.ops.function.FnOnce D (S × T) (core.result.Result U E × S))
    (finish : core.ops.function.FnOnce F U (core.result.Result Unit E))
    (transcript final : S) (preparation : P) (sampler : D) (finisher : F) :
    statement.batch_verify_flow prepare sample finish transcript preparation sampler finisher =
      ok (.Ok (), final) ↔
      ∃ operands afterPrepare samples,
        prepare.call_once preparation transcript = ok (.Ok operands, afterPrepare) ∧
        sample.call_once sampler (afterPrepare, operands) = ok (.Ok samples, final) ∧
        finish.call_once finisher samples = ok (.Ok ()) := by
  rw [batch_verify_flow_exact]
  constructor
  · intro accepted
    cases hPrepare : prepare.call_once preparation transcript with
    | fail _ | div => simp [hPrepare, bind_tc_fail, bind_tc_div] at accepted
    | ok ready =>
      obtain ⟨ready, afterPrepare⟩ := ready
      cases ready with
      | Err _ => simp [hPrepare, bind_tc_ok] at accepted
      | Ok operands =>
        cases hSample : sample.call_once sampler (afterPrepare, operands) with
        | fail _ | div => simp [hPrepare, hSample, bind_tc_ok, bind_tc_fail, bind_tc_div] at accepted
        | ok drawn =>
          obtain ⟨drawn, afterSample⟩ := drawn
          cases drawn with
          | Err _ => simp [hPrepare, hSample, bind_tc_ok] at accepted
          | Ok samples =>
            cases hFinish : finish.call_once finisher samples with
            | fail _ | div =>
              simp [hPrepare, hSample, hFinish, bind_tc_ok, bind_tc_fail, bind_tc_div] at accepted
            | ok verdict =>
              simp only [hPrepare, hSample, hFinish, bind_tc_ok, Result.ok.injEq,
                Prod.mk.injEq] at accepted
              obtain ⟨verdictAt, rfl⟩ := accepted
              exact ⟨operands, afterPrepare, samples, rfl, hSample, by rw [hFinish, verdictAt]⟩
  · rintro ⟨operands, afterPrepare, samples, hPrepare, hSample, hFinish⟩
    simp only [hPrepare, hSample, hFinish, bind_tc_ok]

end HasteBootsExtractedStatement
