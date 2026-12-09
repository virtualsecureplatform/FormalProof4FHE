namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The literal byte slice used by the Rust batch binding helper. -/
def batchBindingMessageLabel : Slice Std.U8 :=
  Array.to_slice (Array.make 22#usize [
    109#u8, 119#u8, 32#u8, 98#u8, 97#u8, 116#u8, 99#u8, 104#u8, 101#u8,
    100#u8, 32#u8, 114#u8, 111#u8, 119#u8, 45#u8, 99#u8, 111#u8, 100#u8,
    101#u8, 32#u8, 118#u8, 49#u8])

/-- The extracted binding tail hashes only after validation, then appends
exactly one payload with the digest, commitment and original caller arrays. -/
theorem batch_bind_message_exact {D C Q V E F G : Type}
    (digest : core.ops.function.FnOnce F Unit (core.result.Result D E))
    (append : core.ops.function.FnMut G (Slice Std.U8 × (D × C × Slice Q × Slice V)) Unit)
    (checked : core.result.Result Unit E) (commitment : C) (queries : Slice Q) (values : Slice V)
    (digestStart : F) (before : G) :
    statement.batch_bind_message digest append checked commitment queries values digestStart before =
      (match checked with
      | .Err error => ok (.Err error, before)
      | .Ok _ => do
        let computed ← digest.call_once digestStart ()
        match computed with
        | .Err error => ok (.Err error, before)
        | .Ok context =>
          let (_, after) ← append.call_mut before (batchBindingMessageLabel, (context, commitment, queries, values))
          ok (.Ok (), after)) := by
  cases checked with
  | Err _ => rfl
  | Ok value =>
    cases value
    simp only [statement.batch_bind_message, core.result.Result.Insts.CoreOpsTry.branch,
      bind_tc_ok, batchBindingMessageLabel]
    cases digest.call_once digestStart () with
    | ok returned => cases returned <;> rfl
    | fail _ | div => rfl

end HasteBootsExtractedStatement
