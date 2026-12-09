namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result

/-- The literal first update in the native parameter hash. -/
def contextDigestDomain : Slice Std.U8 :=
  Array.to_slice (Array.make 27#usize [
    72#u8, 97#u8, 115#u8, 116#u8, 101#u8, 66#u8, 111#u8, 111#u8, 116#u8,
    115#u8, 47#u8, 109#u8, 119#u8, 45#u8, 112#u8, 97#u8, 114#u8, 97#u8,
    109#u8, 101#u8, 116#u8, 101#u8, 114#u8, 115#u8, 47#u8, 118#u8, 50#u8])

/-- The native digest hashes the domain before serialization, skips the
second update and finalization on error, and otherwise finishes both updates. -/
theorem context_digest_updates_exact {S D E U M F : Type}
    (update : core.ops.function.FnMut U (S × Slice Std.U8) S)
    (metadata : core.ops.function.FnOnce M Unit (core.result.Result (alloc.vec.Vec Std.U8) E))
    (finish : core.ops.function.FnOnce F S D)
    (state : S) (updateStart : U) (metadataStart : M) (finishStart : F) :
    statement.context_digest_updates update metadata finish state updateStart metadataStart finishStart =
      (do
        let (afterDomain, next) ← update.call_mut updateStart (state, contextDigestDomain)
        let result ← metadata.call_once metadataStart ()
        match result with
        | .Err error => ok (.Err error)
        | .Ok bytes =>
          let (afterMetadata, _) ← update.call_mut next (afterDomain, alloc.vec.Vec.deref bytes)
          let digest ← finish.call_once finishStart afterMetadata
          ok (.Ok digest)) := by
  simp only [statement.context_digest_updates, lift, bind_tc_ok]
  apply congrArg (fun next => update.call_mut updateStart (state, contextDigestDomain) >>= next)
  funext updated
  apply congrArg (fun next => metadata.call_once metadataStart () >>= next)
  funext result
  cases result <;> rfl

end HasteBootsExtractedStatement
