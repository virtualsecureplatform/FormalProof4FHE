namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private theorem context_string_encoding_bound (text : NativePrefixCodec.Vector InputIndexedOracle.Byte) :
    (NativeByteCodec.bytes.encode text).length ≤ 9 + text.val.length := by
  rw [NativeByteCodec.bytes_encode, List.length_append]
  have length := NativeUsizeMessage.encode_length ⟨text.val.length, text.property⟩
  omega

private theorem compiled_gold_context_metadata_small
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (modulusAt : params.code.modulus = NativeBrakedownContext.modulus) :
    (compiledGoldContextMetadata params).length ≤ 256 := by
  have modulusLength : NativeBrakedownContext.modulus.val.length ≤ 32 := by decide
  have domainLength : NativeGoldBlockCode.domain.val.length ≤ 32 := by decide
  have modulusBytes := context_string_encoding_bound NativeBrakedownContext.modulus
  have domainBytes := context_string_encoding_bound NativeGoldBlockCode.domain
  have message := NativeUsizeMessage.encode_length params.code.messageLength
  have block := NativeUsizeMessage.encode_length params.code.blockWidth
  have padded := NativeUsizeMessage.encode_length params.code.messageBlocks
  have blocks := NativeUsizeMessage.encode_length params.code.blocks
  have root := NativeUsizeMessage.encode_length params.code.domainRoot
  have numVars := NativeUsizeMessage.encode_length params.numVariables
  have width := NativeUsizeMessage.encode_length params.width
  have left := NativeUsizeMessage.encode_length params.leftVariables
  have queries := NativeUsizeMessage.encode_length params.queries
  simp only [compiledGoldContextMetadata, single_code_description_exact, NativeGoldBlockCode.description,
    single_block_bytes_exact, NativeGoldBlockCode.serialize_fields, NativeFieldWire.gold, modulusAt,
    List.length_append]
  omega

/-- Interpret the audited Serde writer as the byte vector it returns for a
calibrated context, with the native allocation length bound established. -/
def compiledGoldContextMetadataVector (target : System.Platform.numBits = 64)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (modulusAt : params.code.modulus = NativeBrakedownContext.modulus) : alloc.vec.Vec Std.U8 :=
  ⟨(compiledGoldContextMetadata params).map (fun byte => ⟨BitVec.ofFin byte⟩), by
    rw [List.length_map]
    have length := compiled_gold_context_metadata_small params modulusAt
    have maxAt : Usize.max + 1 = 2 ^ 64 := by rw [Usize.max_succ_eq_pow, target]
    omega⟩

private theorem compiled_gold_context_metadata_vector_exact (target : System.Platform.numBits = 64)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (modulusAt : params.code.modulus = NativeBrakedownContext.modulus) :
    NativeBrakedownContext.metadata NativeGoldBlockCode.description.row params =
      contextMetadataBytes (.Ok (compiledGoldContextMetadataVector target params modulusAt) :
        core.result.Result (alloc.vec.Vec Std.U8) String) := by
  rw [compiled_gold_context_metadata_exact]
  simp only [contextMetadataBytes, compiledGoldContextMetadataVector, List.map_map, Function.comp_def,
    List.map_id']

/-- Supply the compiled metadata bytes to the extracted context digest. -/
def productionGoldContextDigest (target : System.Platform.numBits = 64) (hasAvx2 : Bool)
    (params : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored)
    (modulusAt : params.code.modulus = NativeBrakedownContext.modulus) :
    core.ops.function.FnOnce Unit Unit (core.result.Result NativeRootMessage.Digest String) :=
  productionContextDigest hasAvx2 ⟨fun _ _ => ok (.Ok (compiledGoldContextMetadataVector target params modulusAt))⟩

/-- Run the verified digest writer for each ordered parent role. -/
theorem production_parent_context_digests
    (target : System.Platform.numBits = 64) (hasAvx2 : Bool)
    (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (parameters : List {p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored //
      p.code.modulus = NativeBrakedownContext.modulus}) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let digest := fun p => InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p)
    (parameters.mapM (m := Result) (fun p =>
      (productionGoldContextDigest target hasAvx2 p.val p.property).call_once () ())) =
      ok (parameters.map (fun p => .Ok (digest p.val))) ∧
    (OracleProgram.run (NativeGoldPbsParameters.collect (parameters.map Subtype.val)) world).run =
      (some (parameters.map (fun p => digest p.val)),
       parameters.map (fun p => .hash (NativeGoldPbsParameters.contextInput p.val) (List.ofFn (digest p.val)))) := by
  intro world digest
  constructor
  · induction parameters with
    | nil => rfl
    | cons p rest ih =>
      let encoded := compiledGoldContextMetadataVector target p.val p.property
      let metadata : core.ops.function.FnOnce Unit Unit (core.result.Result (alloc.vec.Vec Std.U8) String) :=
        ⟨fun _ _ => ok (.Ok encoded)⟩
      obtain ⟨returned, native, modeled⟩ := production_context_digest_refines hasAvx2 partition complete squeeze
        NativeGoldBlockCode.description.row p.val metadata () (.Ok encoded) rfl
        (compiled_gold_context_metadata_vector_exact target p.val p.property)
      rw [NativeGoldPbsParameters.context_exact] at modeled
      have returnedAt : returned = .Ok (digest p.val) := by
        cases returned with
        | Err error => cases congrArg Prod.fst modeled
        | Ok actual =>
          exact congrArg core.result.Result.Ok (Option.some.inj (congrArg Prod.fst modeled)).symm
      have headAt :
          (productionGoldContextDigest target hasAvx2 p.val p.property).call_once () () =
            ok (.Ok (digest p.val)) := native.trans (congrArg ok returnedAt)
      simp only [List.mapM_cons, List.map_cons, headAt, ih, bind_tc_ok, pure]
  · simp only [collected_context_trace, List.map_map, Function.comp_def, digest]

/-- Collect the calibrated role digests through a verified Rust vector
collector and identify the returned vector with the parent binding model. -/
theorem production_parent_context_collector
    (target : System.Platform.numBits = 64) (hasAvx2 : Bool)
    (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (roles : NativeGoldPbsParameters.Roles)
    (rows : Slice {p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored //
      p.code.modulus = NativeBrakedownContext.modulus})
    (roleOrder : rows.val.map Subtype.val = List.ofFn roles) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let call : core.ops.function.FnMut Unit _ (core.result.Result NativeRootMessage.Digest String) :=
      ⟨⟨fun _ p => (productionGoldContextDigest target hasAvx2 p.val p.property).call_once () ()⟩,
       fun _ p => do
         let digest ← (productionGoldContextDigest target hasAvx2 p.val p.property).call_once () ()
         ok (digest, ())⟩
    ∃ returned,
      statement.ntt_collect_rows call rows () = ok (.Ok returned) ∧
      (OracleProgram.run (NativeGoldPbsParameters.contexts roles) world).run.1.map Subtype.val =
        some returned.val := by
  intro world call
  let digest := fun p => InputIndexedOracle.sha512 world (NativeGoldPbsParameters.contextInput p)
  have related : ∀ entries : List _, List.Forall₂ (fun p expected => ∀ current, ∃ actual updated,
      call.call_mut current p = ok (.Ok actual, updated) ∧ id actual = expected)
      entries (entries.map (fun p => digest p.val)) := by
    intro entries
    induction entries with
    | nil => exact .nil
    | cons p rest ih =>
      refine .cons (fun current => ?_) ih
      have head :=
        (production_parent_context_digests target hasAvx2 partition complete squeeze [p]).1
      simp only [List.mapM_cons, List.mapM_nil, List.map_cons, List.map_nil, pure] at head
      cases callAt : (productionGoldContextDigest target hasAvx2 p.val p.property).call_once () () with
      | fail error => simp [callAt, bind_tc_fail] at head
      | div => simp [callAt, bind_tc_div] at head
      | ok result =>
        have equality : result = .Ok (digest p.val) := by
          simpa [callAt, bind_tc_ok, pure, digest, world] using head
        exact ⟨digest p.val, (), by simp only [call, callAt, equality, bind_tc_ok], rfl⟩
  obtain ⟨returned, computed, values⟩ := ntt_collect_rows_exact call rows () id _ (related rows.val)
  refine ⟨returned, computed, ?_⟩
  simp only [List.map_id] at values
  have ordered : rows.val.map (fun p => digest p.val) = (List.ofFn roles).map digest := by
    rw [← roleOrder, List.map_map]
    rfl
  rw [values, ordered]
  simp only [NativeGoldPbsParameters.contexts, OracleProgram.run_bind, ObservationReplay.run_bind,
    collected_context_trace, List.length_map, List.length_ofFn]
  rw [dite_eq_left (by decide)]
  rfl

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
