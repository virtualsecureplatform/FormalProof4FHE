namespace HasteBootsExtractedStatement

open Aeneas Aeneas.Std Result
open FormalProof4FHE.HasteBoots

/-- The extracted role traversal returns the modeled vector with the calibrated
metadata writer and SHA-512 callback. -/
theorem production_parent_role_collector
    (target : System.Platform.numBits = 64) (hasAvx2 : Bool)
    (partition : InputIndexedOracle.Input → List InputIndexedOracle.Input)
    (complete : ∀ input, (partition input).flatten = input)
    (squeeze : InputIndexedOracle.Input → Nat → InputIndexedOracle.Byte)
    (roles : NativeGoldPbsParameters.Roles)
    (pp : role_collector.Parameters {p : NativeBrakedownContext.Parameters NativeGoldBlockCode.Stored //
      p.code.modulus = NativeBrakedownContext.modulus})
    (roleOrder : (role_collector.roleValues pp).map Subtype.val = List.ofFn roles) :
    let world := ConstructedGoldPbsExternalVerifier.concreteHashWorld (sha512UnixX86Oracle hasAvx2 partition) squeeze
    let call : core.ops.function.FnMut Unit _ (core.result.Result NativeRootMessage.Digest String) :=
      ⟨⟨fun _ p => (productionGoldContextDigest target hasAvx2 p.val p.property).call_once () ()⟩,
       fun _ p => do
         let digest ← (productionGoldContextDigest target hasAvx2 p.val p.property).call_once () ()
         ok (digest, ())⟩
    ∃ returned,
      role_collector.contexts call pp () = ok (.Ok returned) ∧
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
      have called := production_gold_context_digest_success target hasAvx2 partition complete squeeze p
      exact ⟨digest p.val, (), by simp only [call, called, bind_tc_ok]; rfl, rfl⟩
  obtain ⟨returned, computed, values⟩ :=
    parent_contexts_return call pp () id _ (related (role_collector.roleValues pp))
  refine ⟨returned, computed, ?_⟩
  simp only [List.map_id] at values
  have ordered : (role_collector.roleValues pp).map (fun p => digest p.val) = (List.ofFn roles).map digest := by
    rw [← roleOrder, List.map_map]
    rfl
  rw [values, ordered]
  simp only [NativeGoldPbsParameters.contexts, OracleProgram.run_bind, ObservationReplay.run_bind,
    collected_context_trace, List.length_map, List.length_ofFn]
  rw [dite_eq_left (by decide)]
  rfl

end HasteBootsExtractedStatement
