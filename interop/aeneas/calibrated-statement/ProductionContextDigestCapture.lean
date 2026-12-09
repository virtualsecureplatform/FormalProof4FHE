namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

private def contextDigestUpdate :
    core.ops.function.FnMut Unit (List InputIndexedOracle.Input × Slice Std.U8) (List InputIndexedOracle.Input) where
  FnOnceInst := ⟨fun _ (chunks, bytes) => ok (chunks ++ [bytes.val.map (fun byte => byte.bv.toFin)])⟩
  call_mut := fun _ (chunks, bytes) => ok (chunks ++ [bytes.val.map (fun byte => byte.bv.toFin)], ())

/-- Model the native context digest with the two Rust writes and the audited
streaming SHA-512 finalizer. -/
def productionContextDigest {M E : Type} (hasAvx2 : Bool)
    (metadata : core.ops.function.FnOnce M Unit (core.result.Result (alloc.vec.Vec Std.U8) E)) :
    core.ops.function.FnOnce M Unit (core.result.Result NativeRootMessage.Digest E) :=
  ⟨fun start _ => statement.context_digest_updates contextDigestUpdate metadata
    ⟨fun _ chunks => sha512UnixX86Updates hasAvx2 chunks⟩ [] () start ()⟩

/-- The literal in the extracted update is the context domain separator. -/
theorem context_digest_domain_exact :
    contextDigestDomain.val.map (fun byte => byte.bv.toFin) = NativeBrakedownContext.domain := by decide

private def contextMetadataBytes {E : Type}
    (serialized : core.result.Result (alloc.vec.Vec Std.U8) E) : Option InputIndexedOracle.Input :=
  match serialized with
  | .Ok bytes => some (bytes.val.map (fun byte => byte.bv.toFin))
  | .Err _ => none

/-- A successful metadata write yields the modeled SHA-512 value and its
single observation. A serialization failure never finalizes a hash. -/
theorem production_context_digest_refines {C M E : Type}
    (hasAvx2 : Bool) (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (row : NativeBrakedownContext.RowDescription C) (parameters : NativeBrakedownContext.Parameters C)
    (metadata : core.ops.function.FnOnce M Unit (core.result.Result (alloc.vec.Vec Std.U8) E))
    (start : M) (serialized : core.result.Result (alloc.vec.Vec Std.U8) E)
    (serializedAt : metadata.call_once start () = ok serialized)
    (metadataAt : NativeBrakedownContext.metadata row parameters = contextMetadataBytes serialized) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    ∃ returned, (productionContextDigest hasAvx2 metadata).call_once start () = ok returned ∧
      (OracleProgram.run (NativeBrakedownContext.context row parameters) world).run =
        ((match returned with | .Ok digest => some digest | .Err _ => none),
          (match returned, serialized with
          | .Ok digest, .Ok bytes =>
            [.hash (NativeBrakedownContext.domain ++ bytes.val.map (fun byte => byte.bv.toFin))
              (List.ofFn digest)]
          | _, _ => [])) := by
  intro world
  simp only [productionContextDigest, context_digest_updates_exact, contextDigestUpdate,
    context_digest_domain_exact, serializedAt, bind_tc_ok, List.nil_append]
  cases serialized with
  | Err error =>
    exact ⟨.Err error, rfl, NativeBrakedownContext.context_failure row parameters
      (by simp only [NativeBrakedownContext.input, metadataAt, contextMetadataBytes, Option.map_none]) world⟩
  | Ok bytes =>
    let input := NativeBrakedownContext.domain ++ bytes.val.map (fun byte => byte.bv.toFin)
    have inputAt : NativeBrakedownContext.input row parameters = some input := by
      simp only [NativeBrakedownContext.input, metadataAt, contextMetadataBytes, Option.map_some, input]
    refine ⟨.Ok (InputIndexedOracle.sha512 world input), ?_, ?_⟩
    · change (do
        let digest ← sha512UnixX86Updates hasAvx2
          [NativeBrakedownContext.domain, bytes.val.map (fun byte => byte.bv.toFin)]
        ok (core.result.Result.Ok (E := E) digest)) =
          ok (core.result.Result.Ok (InputIndexedOracle.sha512 world input))
      have flattened : ([NativeBrakedownContext.domain, bytes.val.map (fun byte => byte.bv.toFin)] :
          List InputIndexedOracle.Input).flatten = input := by simp [input]
      rw [sha512_unix_x86_updates_exact hasAvx2 partition complete, flattened, bind_tc_ok]
      rfl
    · exact NativeBrakedownContext.context_success row parameters input inputAt world

end HasteBootsExtractedStatement
