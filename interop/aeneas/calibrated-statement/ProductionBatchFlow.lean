namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots OracleSpec OracleComp

/-- Lift the sampled tail verdict through the Rust driver at the operands
returned by the prefix and sampler. The Rust acceptance carries exactly the
sampled transcript, which represents the transcript committed by the model. -/
theorem production_batch_flow_verdict {S T U P D F M : Type}
    (ctx : NativeGoldBatchPcsProgram.Context) (work : NativeGoldBatchPcsProgram.Prepared)
    (pool : HashWorkerPool.Outcome InputIndexedOracle.Input NativeRootMessage.Digest M work.jobs.length)
    (prepare : core.ops.function.FnOnce P S (core.result.Result T String × S))
    (sample : core.ops.function.FnOnce D (S × T) (core.result.Result U String × S))
    (finish : core.ops.function.FnOnce F U (core.result.Result Unit String))
    (preparation : P) (sampler : D) (finisher : F)
    (start afterPrepare afterSample : S) (operands : T) (sampled : U)
    (represents : S → NativeTranscript.Transcript)
    (prefixReturn : prepare.call_once preparation start = ok (.Ok operands, afterPrepare))
    (sampleReturn : sample.call_once sampler (afterPrepare, operands) = ok (.Ok sampled, afterSample))
    (transcriptAt : represents afterSample = work.sample.transcript)
    (tailVerdict : finish.call_once finisher sampled = ok (.Ok ()) ↔
      NativeGoldBatchPcsProgram.status ctx work pool = .accepted work.sample.transcript)
    (final : S) :
    statement.batch_verify_flow prepare sample finish start preparation sampler finisher =
      ok (.Ok (), final) ↔
      final = afterSample ∧
        NativeGoldBatchPcsProgram.status ctx work pool = .accepted (represents final) := by
  simp only [batch_verify_flow_exact, prefixReturn, sampleReturn, bind_tc_ok]
  constructor
  · intro accepted
    obtain ⟨result, returned⟩ : ∃ result,
        finish.call_once finisher sampled = ok result ∧
        (result, afterSample) = (.Ok (), final) := by
      cases reached : finish.call_once finisher sampled with
      | fail _ | div => simp [reached] at accepted
      | ok result => exact ⟨result, rfl, by simpa only [reached, bind_tc_ok, Result.ok.injEq] using accepted⟩
    obtain ⟨verdict, rfl⟩ := Prod.mk.inj returned.2
    refine ⟨rfl, ?_⟩
    rw [transcriptAt]
    exact tailVerdict.mp (returned.1.trans (congrArg ok verdict))
  · rintro ⟨rfl, accepted⟩
    rw [transcriptAt] at accepted
    rw [tailVerdict.mpr accepted, bind_tc_ok]

end HasteBootsExtractedStatement
