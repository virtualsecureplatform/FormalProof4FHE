module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchWire
@[expose] public section

/-! Native final-stage preflight and original complete binding. Context
calls are not deduplicated: five geometry contexts, key, helper, then six
binding contexts. The shared-comparison domain precedes all these calls. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding
open NativeGoldKeySwitchWire (Input)
open NativePrefixCodec (Vector vector)
open NativeGoldBlockCode (Stored)
open NativeSharedLookupParent (Oracle)
open NativeRootMessage (Digest)
open NativeUsizeMessage (Usize)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)

def shared (parent : Transcript) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "canonical shared-comparison final key switch v1") []
def preflight (input : Input) : Program (Option Usize) :=
  bind (NativeGoldPbsValidation.checkTasks (NativeGoldKeySwitchWire.tasks input)) (fun checked =>
    if checked then match NativeGoldKeySwitchWire.digits input.key.config with
      | none => .pure none
      | some count => if NativeGoldKeySwitchWire.dimensions input count then
          bind (NativeGoldPbsParameters.publicKey (input.parameters 2) input.key.context input.key.roots) (fun keys => match keys with
            | none => .pure none
            | some _ => bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row (input.parameters 5))
                (fun helper => .pure (helper.map (fun _ => count))))
        else .pure none
    else .pure none)
def payload (input : Input) (contexts : Vector Digest) : InputIndexedOracle.Input :=
  NativeGoldPbsSetupWire.keyCodec.encode input.key ++
    (NativeUsizeMessage.encode 3 ++ ((vector NativeByteCodec.digest).encode contexts ++
    (NativeLookupRequestWire.rowCodec.encode input.accumulator ++ (NativeLookupRequestWire.rowCodec.encode input.outputA ++
    (NativeFieldWire.gold input.outputB ++ (NativeGoldPbsSetupWire.rootsCodec.encode input.proof.coefficients ++
    (NativeGoldPbsSetupWire.rootsCodec.encode input.proof.evaluations ++ List.ofFn input.proof.input)))))))
def append (parent : Transcript) (input : Input) (contexts : Vector Digest) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed canonical backend original key switch v1") (payload input contexts)
structure Bound where
  digits : Usize
  contexts : Vector Digest
  parent : Transcript
def binding (parent : Transcript) (input : Input) : Program (Option Bound) :=
  let parent := shared parent
  bind (preflight input) (fun valid => match valid with
    | none => .pure none
    | some _ => match NativeGoldKeySwitchWire.digits input.key.config with
        | none => .pure none
        | some count => if NativeGoldKeySwitchWire.privateCounts input count then
            bind (NativeGoldPbsParameters.collect (List.ofFn input.parameters)) (fun contexts => match contexts with
              | none => .pure none
              | some contexts => if fits : contexts.length < 2^64 then
                  .pure (some ⟨count,⟨contexts,fits⟩,append parent input ⟨contexts,fits⟩⟩)
                else .pure none)
          else .pure none)

theorem preflight_origin (input : Input) (world : World) (count : Usize)
    (computed : (run (preflight input) world).run.1 = some count) :
    (run (NativeGoldPbsValidation.checkTasks (NativeGoldKeySwitchWire.tasks input)) world).run.1 = true ∧
      NativeGoldKeySwitchWire.digits input.key.config = some count ∧ NativeGoldKeySwitchWire.dimensions input count = true ∧
      ∃ keys helper, (run (NativeGoldPbsParameters.publicKey (input.parameters 2) input.key.context input.key.roots) world).run.1 = some keys ∧
        (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (input.parameters 5)) world).run.1 = some helper := by
  simp only [preflight,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases checked : (run (NativeGoldPbsValidation.checkTasks (NativeGoldKeySwitchWire.tasks input)) world).run.1 with
  | false => simp only [checked,Bool.false_eq_true,ite_false,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | true =>
      simp only [checked,ite_true] at computed
      cases countAt : NativeGoldKeySwitchWire.digits input.key.config with
      | none => simp only [countAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some actual =>
          simp only [countAt] at computed
          split at computed
          · rename_i dimensions
            simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed
            cases keysAt : (run (NativeGoldPbsParameters.publicKey (input.parameters 2) input.key.context input.key.roots) world).run.1 with
            | none => simp only [keysAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
            | some keys =>
                simp only [keysAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
                obtain ⟨helper,helperAt,same⟩ := Option.map_eq_some_iff.mp computed
                cases same
                exact ⟨rfl,rfl,dimensions,keys,helper,rfl,helperAt⟩
          · cases computed
theorem binding_origin (parent : Transcript) (input : Input) (world : World) (bound : Bound)
    (computed : (run (binding parent input) world).run.1 = some bound) :
    (∃ count, (run (preflight input) world).run.1 = some count) ∧
      NativeGoldKeySwitchWire.digits input.key.config = some bound.digits ∧ NativeGoldKeySwitchWire.privateCounts input bound.digits = true ∧
      (run (NativeGoldPbsParameters.collect (List.ofFn input.parameters)) world).run.1 = some bound.contexts.val ∧
      bound.parent = append (shared parent) input bound.contexts := by
  simp only [binding,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases preflightAt : (run (preflight input) world).run.1 with
  | none => simp only [preflightAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some count =>
      simp only [preflightAt] at computed
      cases countAt : NativeGoldKeySwitchWire.digits input.key.config with
      | none => simp only [countAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some actual =>
          simp only [countAt] at computed
          split at computed
          · rename_i counts
            simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed
            cases contextsAt : (run (NativeGoldPbsParameters.collect (List.ofFn input.parameters)) world).run.1 with
            | none => simp only [contextsAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
            | some contexts =>
                simp only [contextsAt] at computed
                split at computed
                · cases Option.some.inj computed
                  exact ⟨⟨count,rfl⟩,rfl,counts,rfl,rfl⟩
                · cases computed
          · cases computed

end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBinding
