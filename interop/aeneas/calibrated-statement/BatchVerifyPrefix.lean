namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The live prefix preserves the binding error. Successful binding passes its
transcript onward only after preparing the operands and checking dimensions. -/
theorem batch_verify_prefix_exact {S T E B P V : Type}
    (bind : core.ops.function.FnOnce B S (core.result.Result S E))
    (prepare : core.ops.function.FnOnce P Unit T)
    (validate : core.ops.function.FnOnce V T Bool)
    (transcript : S) (dimensionError : E) (binder : B) (preparation : P) (validation : V) :
    statement.batch_verify_prefix bind prepare validate transcript dimensionError binder preparation validation =
      (do
        let bound ← bind.call_once binder transcript
        match bound with
        | .Err error => ok (.Err error)
        | .Ok next =>
          let operands ← prepare.call_once preparation ()
          let valid ← validate.call_once validation operands
          if valid then ok (.Ok (next, operands)) else ok (.Err dimensionError)) := by
  unfold statement.batch_verify_prefix
  cases bind.call_once binder transcript with
  | fail _ | div => rfl
  | ok bound => cases bound <;> rfl

end HasteBootsExtractedStatement
