namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The five updates to the classical transcript's SHAKE state for a
serialized batch binding frame. -/
def batchBindingFrameWrites (context root : NativeRootMessage.Digest)
    (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query) (values : NativeLookupRequestWire.Table) :
    List InputIndexedOracle.Input :=
  let label := batchBindingMessageLabel.val.map (fun byte => byte.bv.toFin)
  let message := compiledBatchBindingPayload context root queries values
  [[1], TranscriptFrame.littleEndian 8 label.length, label,
    TranscriptFrame.littleEndian 8 message.length, message]

theorem batch_binding_frame_writes_exact (context root : NativeRootMessage.Digest)
    (queries : NativePrefixCodec.Vector NativeGoldPcsWire.Query) (values : NativeLookupRequestWire.Table) :
    (batchBindingFrameWrites context root queries values).flatten =
      TranscriptFrame.encode ⟨1, NativeTranscript.utf8 "mw batched row-code v1",
        NativeGoldBatchBinding.payload context root queries values⟩ := by
  rw [batchBindingFrameWrites, batch_binding_message_label_exact, compiled_batch_binding_payload_exact,
    native_append_frame]

/-- The batch binding handoff follows from the compiled serializer's byte
stream and the exact native label, with no modeled payload assumption. -/
theorem production_batch_bind_serialized_message_refines {F G : Type}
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
      represents after = { represents before with input :=
        (represents before).input ++ (batchBindingFrameWrites context ctx.root ctx.queries ctx.values).flatten }) :
    ∃ returned after, productionBatchBind copy digest append ctx.root queries values
      arity width digestStart before = ok (returned, after) ∧
      (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1.map NativeGoldBatchBinding.Bound.parent =
        (match returned with | .Ok _ => some (represents after) | .Err _ => none) ∧
      (returned = .Ok () ∨ after = before) := by
  apply production_batch_bind_message_refines target ctx world copy digest append queries values
    queriesAt valuesAt arity width arityAt widthAt checked checkedAt digestStart before represents
    parentAt digestAt
  intro context
  obtain ⟨after, ran, serialized⟩ := appendAt context
  refine ⟨after, ran, ?_⟩
  rw [serialized, batch_binding_frame_writes_exact]
  rfl

end HasteBootsExtractedStatement
