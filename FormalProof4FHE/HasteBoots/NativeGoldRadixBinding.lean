module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgram
public import FormalProof4FHE.HasteBoots.NativeGoldLookupVerification
public import FormalProof4FHE.HasteBoots.NativeGoldPbsValidation
@[expose] public section

/-! Shared radix decomposition binding from actual source/digit objects.
The empty shared-domain frame precedes configuration validation. Original
source/digit contexts are hashed before borrow and helper contexts, then
serialized with the native config/modulus/extension-degree field order. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRadixBinding
open NativeUsizeMessage (Usize)
open NativeGoldPbsDigits (Bits)
open NativePrefixCodec (Codec Vector product transport usize)
open NativeGoldBlockCode (Stored)
open NativeBrakedownContext (Parameters)
open NativeSharedLookupParent (Oracle)
open NativeTranscript (Transcript)
open NativeRootMessage (Digest)
open InputIndexedOracle (Input World)
open OracleProgram (Program bind run)

structure Config where
  bits : Bits
  logicalLength : Usize
  repetitions : Usize
def configEquiv : (Bits × Usize × Usize) ≃ Config where
  toFun := fun x => ⟨x.1,x.2.1,x.2.2⟩
  invFun := fun x => (x.bits,x.logicalLength,x.repetitions)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
def configCodec : Codec Config := transport (product NativeGoldPbsSetupWire.bitsCodec (product usize usize)) configEquiv
def count (config : Config) : Option Usize := NativeGoldPbsDigits.count config.bits config.logicalLength config.repetitions
structure Input where
  config : Config
  source : Oracle Stored
  borrow : Parameters Stored
  helper : Parameters Stored
  digits : Vector (Oracle Stored)
structure Geometry where
  digits : Usize
  scalarVariables : Usize
def geometry (input : Input) : Option Geometry :=
  (count input.config).bind (fun digits =>
    if input.digits.val.length ≠ digits.val then none else
      let pp := input.source.parameters
      let scalar := pp.numVariables.val+pp.width.val.log2
      if pp.width.val = 0 ∨ ¬scalar < 64 then none else
        if valid : pp.numVariables.val ≠ 0 ∧ NativeGoldPbsValidation.power pp.width.val = true ∧ 3 ≤ pp.width.val ∧
            input.config.logicalLength.val ≤ 2^scalar ∧ (input.helper.width = pp.width ∨ input.helper.width.val = 3) ∧
            input.helper.numVariables.val = scalar ∧ input.borrow.width = pp.width ∧ input.borrow.numVariables = pp.numVariables ∧
            ∀ digit ∈ input.digits.val, digit.parameters.width = pp.width ∧ digit.parameters.numVariables = pp.numVariables then
          some ⟨digits,⟨scalar,by omega⟩⟩
        else none)
def shared (parent : Transcript) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed canonical shared radix decomposition v1") []
def originalSources (input : Input) : List (Oracle Stored) := input.source::input.digits.val
def payload (input : Input) (borrow helper : Digest) (keys : Vector NativeCanonicalLookupWire.Source) : InputIndexedOracle.Input :=
  configCodec.encode input.config ++ (NativeByteCodec.bytes.encode NativeBrakedownContext.modulus ++
    (NativeUsizeMessage.encode 3 ++ (List.ofFn borrow ++ (List.ofFn helper ++
      (NativePrefixCodec.vector (product NativeByteCodec.digest NativeByteCodec.digest)).encode keys))))
def append (parent : Transcript) (input : Input) (borrow helper : Digest) (keys : Vector NativeCanonicalLookupWire.Source) : Transcript :=
  NativeTranscript.appendBytes parent (NativeTranscript.utf8 "packed canonical backend radix decomposition v1") (payload input borrow helper keys)
structure Bound where
  geometry : Geometry
  keys : Vector NativeCanonicalLookupWire.Source
  borrowContext : Digest
  helperContext : Digest
  parent : Transcript
def binding (parent : Transcript) (input : Input) : Program (Option Bound) :=
  let parent := shared parent
  match geometry input with
  | none => .pure none
  | some geometry => bind (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row (originalSources input)) (fun keys => match keys with
      | none => .pure none
      | some keys => if fits : keys.length < 2^64 then
          bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row input.borrow) (fun borrow => match borrow with
            | none => .pure none
            | some borrow => bind (NativeBrakedownContext.context NativeGoldBlockCode.description.row input.helper) (fun helper => match helper with
                | none => .pure none
                | some helper => .pure (some ⟨geometry,⟨keys,fits⟩,borrow,helper,append parent input borrow helper ⟨keys,fits⟩⟩)))
        else .pure none)

theorem config_prefix (config : Config) (suffix : InputIndexedOracle.Input) :
    configCodec.read (configCodec.encode config ++ suffix) = some (config,suffix) := configCodec.read_encode _ _
theorem geometry_spec (input : Input) (out : Geometry) (computed : geometry input = some out) :
    count input.config = some out.digits ∧ input.digits.val.length = out.digits.val ∧
      input.source.parameters.numVariables.val ≠ 0 ∧ input.borrow.width = input.source.parameters.width ∧
      input.borrow.numVariables = input.source.parameters.numVariables ∧
      ∀ digit ∈ input.digits.val, digit.parameters.width = input.source.parameters.width ∧
        digit.parameters.numVariables = input.source.parameters.numVariables := by
  obtain ⟨digits,countAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  split at rest
  · cases rest
  · rename_i same
    dsimp only at rest
    split at rest
    · cases rest
    · split at rest
      · rename_i valid
        cases Option.some.inj rest
        exact ⟨countAt,not_not.mp same,valid.1,valid.2.2.2.2.2.2.1,valid.2.2.2.2.2.2.2.1,valid.2.2.2.2.2.2.2.2⟩
      · cases rest

theorem binding_origin (parent : Transcript) (input : Input) (world : World) (out : Bound)
    (computed : (run (binding parent input) world).run.1 = some out) :
    geometry input = some out.geometry ∧
      (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row (originalSources input)) world).run.1 = some out.keys.val ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row input.borrow) world).run.1 = some out.borrowContext ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row input.helper) world).run.1 = some out.helperContext ∧
      out.parent = append (shared parent) input out.borrowContext out.helperContext out.keys := by
  unfold binding at computed
  cases geometryAt : geometry input with
  | none => simp only [geometryAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some geometry =>
      simp only [geometryAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
      cases keysAt : (run (NativeSharedLookupParent.contexts NativeGoldBlockCode.description.row (originalSources input)) world).run.1 with
      | none => simp only [keysAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some keys =>
          simp only [keysAt] at computed
          split at computed
          · simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at computed
            cases borrowAt : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row input.borrow) world).run.1 with
            | none => simp only [borrowAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
            | some borrow =>
                simp only [borrowAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
                cases helperAt : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row input.helper) world).run.1 with
                | none => simp only [helperAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
                | some helper =>
                    simp only [helperAt,run,CanonicalTranscriptSampler.run_pure] at computed
                    cases Option.some.inj computed
                    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
          · cases computed

end FormalProof4FHE.HasteBoots.NativeGoldRadixBinding
