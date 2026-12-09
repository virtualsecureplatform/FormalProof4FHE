namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The extracted callback selects the PCS source, converts a PCS error,
and returns the transcript produced by the selected call on either verdict. -/
theorem ntt_open_batch_exact {C E G O F : Type}
    (openBatch : core.ops.function.FnMut O C (core.result.Result Unit G))
    (convert : core.ops.function.FnOnce F G E)
    (index : Std.Usize) (coefficients evaluations : C)
    (openStart : O) (convertStart : F) :
    statement.ntt_open_batch openBatch convert index coefficients evaluations openStart convertStart =
      (do
        let source := if index = 0#usize then coefficients else evaluations
        let (verdict, after) ← openBatch.call_mut openStart source
        match verdict with
        | .Ok _ => ok (.Ok (), after)
        | .Err error =>
          let mapped ← convert.call_once convertStart error
          ok (.Err mapped, after)) := by
  by_cases coefficient : index = 0#usize
  · simp only [statement.ntt_open_batch, ite_eq_left coefficient, bind_tc_ok]
  · simp only [statement.ntt_open_batch, ite_eq_right coefficient, bind_tc_ok]

/-- Adapt the extracted side selector to the callback passed to
`ntt_verify_opening_inputs`. The mutable callback state is the transcript. -/
def nttExtractedBatchCallback {Q R P C E G O F : Type}
    (openBatch : Slice Q → Slice R → P → core.ops.function.FnMut O C (core.result.Result Unit G))
    (convert : core.ops.function.FnOnce F G E) (convertStart : F)
    (coefficients evaluations : C) :
    core.ops.function.FnMut O (Std.Usize × Slice Q × Slice R × P) (core.result.Result Unit E) :=
  let run := fun state (args : Std.Usize × Slice Q × Slice R × P) =>
    let (index, queries, values, opening) := args
    statement.ntt_open_batch (openBatch queries values opening) convert
      index coefficients evaluations state convertStart
  { FnOnceInst := ⟨fun state args => Prod.fst <$> run state args⟩
    call_mut := run }

/-- A PCS call's result and updated transcript determine the extracted
NTT callback return, including conversion of the rejection. -/
theorem ntt_extracted_batch_callback_return {Q R P C E G O F : Type}
    (openBatch : Slice Q → Slice R → P → core.ops.function.FnMut O C (core.result.Result Unit G))
    (convert : core.ops.function.FnOnce F G E) (convertStart : F) (mapError : G → E)
    (converted : ∀ error, convert.call_once convertStart error = ok (mapError error))
    (coefficients evaluations : C)
    (queries : Slice Q) (values : Slice R) (opening : P) (index : Std.Usize)
    (before after : O) (verdict : core.result.Result Unit G)
    (called : (openBatch queries values opening).call_mut before
      (if index = 0#usize then coefficients else evaluations) = ok (verdict, after)) :
    (nttExtractedBatchCallback openBatch convert convertStart coefficients evaluations).call_mut before
      (index, queries, values, opening) =
      ok ((match verdict with
        | .Ok _ => .Ok ()
        | .Err error => .Err (mapError error)), after) := by
  simp only [nttExtractedBatchCallback, ntt_open_batch_exact, called, bind_tc_ok]
  cases verdict with
  | Ok _ => rfl
  | Err error =>
    change (do
      let mapped ← convert.call_once convertStart error
      ok (core.result.Result.Err (T := Unit) mapped, after)) =
      ok (core.result.Result.Err (T := Unit) (mapError error), after)
    rw [converted, bind_tc_ok]

end HasteBootsExtractedStatement
