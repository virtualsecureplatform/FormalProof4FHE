namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- Use the source-derived Goldilocks metadata writer and SHA-512 digest
in the extracted batch binding handoff, for a checked row-code modulus. -/
theorem production_batch_bind_with_compiled_context {G : Type}
    (target : System.Platform.numBits = 64) (ctx : NativeGoldBatchPcsProgram.Context)
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (copy : core.marker.Copy Unit)
    (modulusAt : ctx.parameters.code.modulus = NativeBrakedownContext.modulus)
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
    (before : G)
    (represents : G → NativeTranscript.Transcript) (parentAt : represents before = ctx.parent)
    (appendAt : ∀ context, ∃ after,
      append.call_mut before (batchBindingMessageLabel, (context, ctx.root, queries, values)) = ok ((), after) ∧
      represents after = { represents before with input :=
        (represents before).input ++ (batchBindingFrameWrites context ctx.root ctx.queries ctx.values).flatten }) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    ∃ returned after, productionBatchBind copy (productionGoldContextDigest target hasAvx2 ctx.parameters modulusAt) append ctx.root queries values
      arity width () before = ok (returned, after) ∧
      (OracleProgram.run (NativeGoldBatchBinding.protocol NativeGoldBlockCode.description.row
        ctx.parameters ctx.parent ctx.root ctx.queries ctx.values) world).run.1.map NativeGoldBatchBinding.Bound.parent =
        (match returned with | .Ok _ => some (represents after) | .Err _ => none) ∧
      (returned = .Ok () ∨ after = before) := by
  intro world
  exact production_batch_bind_with_context_digest target ctx hasAvx2 partition complete squeeze copy
    ⟨fun _ _ => ok (.Ok (compiledGoldContextMetadataVector target ctx.parameters modulusAt))⟩
    append queries values queriesAt valuesAt arity width arityAt widthAt checked checkedAt
    () before represents parentAt (.Ok (compiledGoldContextMetadataVector target ctx.parameters modulusAt)) rfl
    (compiled_gold_context_metadata_vector_exact target ctx.parameters modulusAt) appendAt

end HasteBootsExtractedStatement
