namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- Compose the extracted SHA-512 context digest with batch binding and the
compiled transcript frame, using the serialized metadata and live frame writes. -/
theorem production_batch_bind_with_context_digest {F G : Type}
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (copy : core.marker.Copy Unit)
    (metadata : core.ops.function.FnOnce F Unit (core.result.Result (alloc.vec.Vec Std.U8) String))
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
    (serialized : core.result.Result (alloc.vec.Vec Std.U8) String)
    (serializedAt : metadata.call_once digestStart () = ok serialized)
    (metadataAt : NativeBrakedownContext.metadata NativeGoldBlockCode.description.row ctx.parameters =
      contextMetadataBytes serialized)
    (appendAt : ∀ context, ∃ after,
      append.call_mut before (batchBindingMessageLabel, (context, ctx.root, queries, values)) = ok ((), after) ∧
      represents after = { represents before with input :=
        (represents before).input ++ (batchBindingFrameWrites context ctx.root ctx.queries ctx.values).flatten }) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    ∃ returned after, productionBatchBind copy (productionContextDigest hasAvx2 metadata) append ctx.root queries values
      arity width digestStart before = ok (returned, after) ∧
      (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1.map NativeGoldBatchBinding.Bound.parent =
        (match returned with | .Ok _ => some (represents after) | .Err _ => none) ∧
      (returned = .Ok () ∨ after = before) := by
  intro world
  have computed := production_context_digest_refines hasAvx2 partition complete squeeze
    NativeGoldBlockCode.description.row ctx.parameters metadata digestStart serialized serializedAt metadataAt
  obtain ⟨result, ran, model⟩ := computed
  apply production_batch_bind_serialized_message_refines target ctx world copy
    (productionContextDigest hasAvx2 metadata) append queries values queriesAt valuesAt arity width arityAt widthAt
    checked checkedAt digestStart before represents parentAt _ appendAt
  refine ⟨result, ran, ?_⟩
  have resultAt := congrArg Prod.fst model
  cases result <;> exact resultAt

end HasteBootsExtractedStatement
