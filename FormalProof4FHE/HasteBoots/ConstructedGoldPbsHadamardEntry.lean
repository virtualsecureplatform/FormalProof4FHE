module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardContract
public import FormalProof4FHE.HasteBoots.NativeGoldRelationEqualityContract
@[expose] public section

/-! Original-size Gold arithmetic acceptance through the actual native inner
binding/key checks and the allocated classical role objects. Public expected
keys are trusted setup inputs; their cryptographic preprocessing, the earlier
profile/public-input prefix and the remaining PBS stages are still separate. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry
open NativeGoldPbsSetupWire (Config Setup Statement Sources BinaryKey SwitchingKey)
open NativeGoldPbsHadamardEntry (Proof Execution Outcome runtime)
open NativeGoldPbsHadamardContext (Built)
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldPbsParameters (retained)
open NativeUsizeMessage (Usize)
open NativeGoldPackedExpressionMeaning (factorWord)
open NativeFieldRepresentation (goldValue)
open ConstructedGoldPbsHadamardContract (goldShape)
open NativeFields (Goldilocks)
open scoped BigOperators
noncomputable section

def config (lutStep repetitions : Usize) : Config := ⟨1024,728,8,5,lutStep,repetitions⟩
def setup (lutStep repetitions : Usize) (binary : BinaryKey) (switching : SwitchingKey) : Setup :=
  ⟨config lutStep repetitions,binary,switching⟩

def program {NttChild RadixChild Memory : Type} (bundle : Bundle) (lutStep repetitions : Usize)
    (binary : BinaryKey) (switching : SwitchingKey) (statement : Statement) (proof : Proof NttChild RadixChild)
    (execution : Execution) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) :
    OracleProgram.Program (Outcome Memory) :=
  NativeGoldPbsHadamardEntry.program (retained bundle) (setup lutStep repetitions binary switching) statement proof execution choose memory

theorem original_input (bundle : Bundle) (lutStep repetitions : Usize) (binary : BinaryKey) (switching : SwitchingKey)
    (sources : Sources) (length digits : Usize)
    (computed : NativeGoldPbsValidation.decomposition (config lutStep repetitions) = some (length,digits)) :
    NativeGoldPbsHadamardEntry.input (retained bundle) (setup lutStep repetitions binary switching) sources length =
      ConstructedGoldPbsHadamardContext.input bundle 8 repetitions sources.evaluations binary.roots := by
  have spec := (NativeGoldPbsValidation.decomposition_spec _ length digits computed).1
  have actual : length = ConstructedGoldPbsHadamardContext.logicalLength := by
    apply Fin.ext
    change length.val = 2097152
    exact spec.trans (by change 1024*NativeGoldPbsValidation.padded (728 : Usize)*2 = 2097152; decide +kernel)
  rw [actual]
  rfl

theorem initialized {NttChild RadixChild Memory : Type} (bundle : Bundle) (lutStep repetitions : Usize)
    (binary : BinaryKey) (switching : SwitchingKey) (statement : Statement) (proof : Proof NttChild RadixChild)
    (execution : Execution) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : InputIndexedOracle.World) (binding : NativeGoldPbsInnerBinding.Output)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) (built : Built)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (parent : NativeTranscript.Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (OracleProgram.run (program bundle lutStep repetitions binary switching statement proof execution choose memory) world).run.1 =
      .entered binding keys built (.verification prepared machine claim query parent (.done progress))) :
    built.context.shape = goldShape ∧ progress.receipts.length = 33 ∧
      NativeGoldParameterStore.registry bundle.entries (ConstructedGoldPbsHadamardContext.references built.context.sources) = some built.context.sources ∧
      binding.contexts.val.length = 17 ∧
      binding.parent = NativeGoldPbsInnerBinding.append execution.parent (setup lutStep repetitions binary switching) statement proof.sources binding.contexts ∧
      keys = NativeGoldPbsParameters.publicSources (retained bundle 2) binary.roots ∧
      prepared.parent = NativeGoldRelationPreflight.bindSources binding.parent built.context.shape prepared.keys := by
  have origin := NativeGoldPbsHadamardEntry.program_origin (retained bundle) _ statement proof execution choose memory world binding keys built _ executed
  obtain ⟨length,digits,decomposed,_,_,constructed⟩ := origin.2.1
  rw [original_input bundle lutStep repetitions binary switching proof.sources length digits decomposed] at constructed
  have objects := ConstructedGoldPbsHadamardContext.initialized bundle repetitions proof.sources.evaluations binary.roots _ built
    constructed choose memory world prepared machine claim query parent progress origin.2.2.2
  have actualShape := ConstructedGoldPbsHadamardContract.shape bundle repetitions proof.sources.evaluations binary.roots _ built constructed
  have entry := NativeGoldPbsHadamardEntry.initialized (retained bundle) _ statement proof execution choose memory world binding keys built
    prepared machine claim query parent progress executed
  exact ⟨actualShape,objects.2.2.2.1,objects.2.2.2.2,entry.1,entry.2.1,entry.2.2.2.1,entry.2.2.2.2.1⟩

def Equation (built : Built) (claim : NativeGoldPackedZeroVerifier.Subclaim) : Prop :=
  ∃ (count : built.context.proof.values.val.length = 33)
    (widths : ∀ row ∈ built.context.proof.values.val, row.val.length = 4)
    (equalitySize : claim.equality.length = 4) (expectedSize : claim.expected.length = 4),
    ∀ lane : Fin 4,
      ((∑ index : Fin 16,
        goldValue (factorWord goldShape built.context.proof.values.val count widths (⟨2*index.val,by have := index.isLt; omega⟩ : Fin 33) lane) *
        goldValue (factorWord goldShape built.context.proof.values.val count widths (⟨2*index.val+1,by have := index.isLt; omega⟩ : Fin 33) lane)) -
        goldValue (factorWord goldShape built.context.proof.values.val count widths (32 : Fin 33) lane)) *
        NativeGoldPackedTerminalMeaning.fieldVector 4 claim.equality equalitySize lane =
        NativeGoldPackedTerminalMeaning.fieldVector 4 claim.expected expectedSize lane

theorem initialized_equation {NttChild RadixChild Memory : Type} (bundle : Bundle) (lutStep repetitions : Usize)
    (binary : BinaryKey) (switching : SwitchingKey) (statement : Statement) (proof : Proof NttChild RadixChild)
    (execution : Execution) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : InputIndexedOracle.World) (binding : NativeGoldPbsInnerBinding.Output)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) (built : Built)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (parent : NativeTranscript.Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (OracleProgram.run (program bundle lutStep repetitions binary switching statement proof execution choose memory) world).run.1 =
      .entered binding keys built (.verification prepared machine claim query parent (.done progress))) : Equation built claim := by
  have origin := NativeGoldPbsHadamardEntry.program_origin (retained bundle) _ statement proof execution choose memory world binding keys built _ executed
  obtain ⟨length,digits,decomposed,_,_,constructed⟩ := origin.2.1
  rw [original_input bundle lutStep repetitions binary switching proof.sources length digits decomposed] at constructed
  exact ConstructedGoldPbsHadamardContract.initialized_equation bundle repetitions proof.sources.evaluations binary.roots _ built
    constructed choose memory world prepared machine claim query parent progress origin.2.2.2

theorem initialized_equality {NttChild RadixChild Memory : Type} (bundle : Bundle) (lutStep repetitions : Usize)
    (binary : BinaryKey) (switching : SwitchingKey) (statement : Statement) (proof : Proof NttChild RadixChild)
    (execution : Execution) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : InputIndexedOracle.World) (binding : NativeGoldPbsInnerBinding.Output)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) (built : Built)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (parent : NativeTranscript.Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (OracleProgram.run (program bundle lutStep repetitions binary switching statement proof execution choose memory) world).run.1 =
      .entered binding keys built (.verification prepared machine claim query parent (.done progress))) :
    ∃ draw points, NativeGoldSingleEqualityData.Facts world prepared.parent built.context.shape machine.inner draw points ∧
      draw.request.before = NativeGoldSingleZeroWire.bindShape
        (NativeGoldRelationPreflight.bindSources
          (NativeGoldPbsInnerBinding.append execution.parent (setup lutStep repetitions binary switching) statement proof.sources binding.contexts)
          built.context.shape prepared.keys) built.context.shape ∧ draw.request.count.val = 72 := by
  have origin := NativeGoldPbsHadamardEntry.program_origin (retained bundle) _ statement proof execution choose memory world binding keys built _ executed
  obtain ⟨actualShape,_,_,_,boundAt,_,preparedAt⟩ := initialized bundle lutStep repetitions binary switching statement proof execution
    choose memory world binding keys built prepared machine claim query parent progress executed
  obtain ⟨draw,points,facts⟩ := NativeGoldRelationEqualityContract.data built.context choose memory world prepared machine claim query parent progress origin.2.2.2
  refine ⟨draw,points,facts,?_,?_⟩
  · rw [facts.header.2.1,preparedAt,boundAt]
  · have size := facts.header.2.2.2
    rw [actualShape] at size
    exact size

end
end FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry
