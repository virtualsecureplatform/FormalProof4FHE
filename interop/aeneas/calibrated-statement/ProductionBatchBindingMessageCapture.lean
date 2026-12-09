namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The extracted label is the model's batch binding domain separator. -/
theorem batch_binding_message_label_exact :
    batchBindingMessageLabel.val.map (fun byte => byte.bv.toFin) =
      NativeTranscript.utf8 "mw batched row-code v1" := by decide

private def batchBindingInputError : statement.BatchBindRejection → String
  | .Count => "empty or mismatched batch point count"
  | .Dimensions => "batch query/value dimensions"
  | .Matrix => "invalid batch matrix"

private def batchBindingCheckedResult (result : core.result.Result Unit statement.BatchBindRejection) :
    core.result.Result Unit String :=
  match result with
  | .Ok value => .Ok value
  | .Err error => .Err (batchBindingInputError error)

/-- Run the Rust binding tail on the exact output of the concrete operand
checks, with the context digest and transcript append supplied by the caller. -/
def productionBatchBind {F G : Type} (copy : core.marker.Copy Unit)
    (digest : core.ops.function.FnOnce F Unit (core.result.Result NativeRootMessage.Digest String))
    (append : core.ops.function.FnMut G
      (Slice Std.U8 × (NativeRootMessage.Digest × NativeRootMessage.Digest ×
        Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) × Slice (alloc.vec.Vec Std.U64))) Unit)
    (root : NativeRootMessage.Digest)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (arity width : Std.Usize) (digestStart : F) (before : G) : Result (core.result.Result Unit String × G) := do
  let checked ← productionBatchBindInputs copy queries values arity width
  statement.batch_bind_message digest append (batchBindingCheckedResult checked) root queries values digestStart before

/-- The extracted binding control produces the model's bound transcript.
A rejected operand check or context digest preserves the caller state. -/
theorem production_batch_bind_message_refines {F G : Type}
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (world : InputIndexedOracle.World)
    (copy : core.marker.Copy Unit)
    (digest : core.ops.function.FnOnce F Unit (core.result.Result NativeRootMessage.Digest String))
    (append : core.ops.function.FnMut G
      (Slice Std.U8 × (NativeRootMessage.Digest × NativeRootMessage.Digest ×
        Slice (alloc.vec.Vec (statement.GroupPair Std.U64)) × Slice (alloc.vec.Vec Std.U64))) Unit)
    (queries : Slice (alloc.vec.Vec (statement.GroupPair Std.U64))) (values : Slice (alloc.vec.Vec Std.U64))
    (queriesAt : queries.val.map (batchLiveQueryModel target) = ctx.queries.val)
    (valuesAt : values.val.map (batchLiveRowModel target) = ctx.values.val)
    (arity width : Std.Usize) (arityAt : arity.val = ctx.parameters.numVariables.val)
    (widthAt : width.val = ctx.parameters.width.val)
    (checked : core.result.Result Unit statement.BatchBindRejection)
    (checkedAt : productionBatchBindInputs copy queries values arity width = ok checked)
    (digestStart : F) (before : G)
    (represents : G → NativeTranscript.Transcript) (parentAt : represents before = ctx.parent)
    (digestAt : ∃ computed, digest.call_once digestStart () = ok computed ∧
      (OracleProgram.run (NativeBrakedownContext.context NativeGoldBlockCode.description.row
        ctx.parameters) world).run.1 = match computed with | .Ok context => some context | .Err _ => none)
    (appendAt : ∀ context, ∃ after,
      append.call_mut before (batchBindingMessageLabel, (context, ctx.root, queries, values)) = ok ((), after) ∧
      represents after = NativeGoldBatchBinding.appendBound (represents before) context ctx.root ctx.queries ctx.values) :
    ∃ returned after, productionBatchBind copy digest append ctx.root queries values
      arity width digestStart before = ok (returned, after) ∧
      (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1.map NativeGoldBatchBinding.Bound.parent =
        (match returned with | .Ok _ => some (represents after) | .Err _ => none) ∧
      (returned = .Ok () ∨ after = before) := by
  have accepts := production_batch_matrix_binding_acceptance target ctx queries values
    queriesAt valuesAt arity width arityAt widthAt copy
  rw [checkedAt, Result.ok.injEq] at accepts
  simp only [productionBatchBind, checkedAt, bind_tc_ok, batch_bind_message_exact]
  cases checked with
  | Err error =>
    have invalid : NativeGoldBatchBinding.check ctx.parameters ctx.queries ctx.values ≠ true :=
      fun accepted => by cases accepts.mpr accepted
    refine ⟨.Err (batchBindingInputError error), before, rfl, ?_, Or.inr rfl⟩
    rw [NativeGoldBatchBinding.rejected _ _ _ _ _ _ _ invalid]
    rfl
  | Ok value =>
    cases value
    obtain ⟨computed, digestRan, contextAt⟩ := digestAt
    have valid := accepts.mp rfl
    simp only [batchBindingCheckedResult, digestRan, bind_tc_ok]
    cases computed with
    | Err error =>
      refine ⟨.Err error, before, rfl, ?_, Or.inr rfl⟩
      simp only [NativeGoldBatchBinding.protocol, valid, ite_true, OracleProgram.run_bind,
        ObservationReplay.run_bind, contextAt, OracleProgram.run, CanonicalTranscriptSampler.run_pure, Option.map_none]
    | Ok context =>
      obtain ⟨after, ran, represented⟩ := appendAt context
      refine ⟨.Ok (), after, ?_, ?_, Or.inl rfl⟩
      · dsimp only
        rw [ran, bind_tc_ok]
      · simp only [NativeGoldBatchBinding.protocol, valid, ite_true, OracleProgram.run_bind,
          ObservationReplay.run_bind, contextAt, OracleProgram.run, CanonicalTranscriptSampler.run_pure, Option.map_some]
        rw [represented, parentAt]

end HasteBootsExtractedStatement
