module
public import FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry
public import FormalProof4FHE.HasteBoots.ConstructedGoldPbsHadamardEntry
@[expose] public section

/-! Construct the native schedule-five descriptor from the same immutable
specification that allocated the actual roles, then execute the classical
wrapper through the single Hadamard verifier. The incoming parent boundary
is eliminated. Whole-PBS tail execution and expected-work soundness remain. -/
namespace FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry
open ClassicalGoldRoleBundle (Bundle)
open NativeGoldPbsSetupWire (Statement BinaryKey SwitchingKey)
open NativeGoldClassicalPbsEntry (Proof Runtime Expected execution)
open NativeGoldProfileWire (Profile)
open NativeGoldPbsParameters (retained)
open NativeGoldPbsHadamardContext (Built)
open NativeUsizeMessage (Usize)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

def expected (id : Digest) (lutStep repetitions : Usize) (binary : BinaryKey) (switching : SwitchingKey) : Expected :=
  ⟨id,ConstructedGoldPbsHadamardEntry.setup lutStep repetitions binary switching⟩

inductive Outcome (Memory : Type) where
  | profileUnavailable (error : NativeGoldProfileConstruction.Error)
  | ran (profile : Profile) (result : NativeGoldClassicalPbsEntry.Outcome Memory)

def program {NttChild RadixChild Memory : Type} (bundle : Bundle) (id : Digest) (lutStep repetitions : Usize)
    (binary : BinaryKey) (switching : SwitchingKey) (statement : Statement) (proof : Proof NttChild RadixChild)
    (runtime : Runtime) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  match NativeGoldProfileConstruction.build bundle.specification with
  | .error error => .pure (.profileUnavailable error)
  | .ok profile => bind (NativeGoldClassicalPbsEntry.program profile (retained bundle)
      (expected id lutStep repetitions binary switching) statement proof runtime choose memory)
      (fun result => .pure (.ran profile result))

theorem program_origin {NttChild RadixChild Memory : Type} (bundle : Bundle) (id : Digest) (lutStep repetitions : Usize)
    (binary : BinaryKey) (switching : SwitchingKey) (statement : Statement) (proof : Proof NttChild RadixChild)
    (runtime : Runtime) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (profile : Profile) (result : NativeGoldClassicalPbsEntry.Outcome Memory)
    (executed : (run (program bundle id lutStep repetitions binary switching statement proof runtime choose memory) world).run.1 = .ran profile result) :
    NativeGoldProfileConstruction.build bundle.specification = .ok profile ∧
      (run (NativeGoldClassicalPbsEntry.program profile (retained bundle) (expected id lutStep repetitions binary switching)
        statement proof runtime choose memory) world).run.1 = result := by
  unfold program at executed
  cases built : NativeGoldProfileConstruction.build bundle.specification with
  | error error => simp only [built,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
  | ok actualProfile =>
      simp only [built,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at executed
      cases executed
      exact ⟨rfl,rfl⟩

theorem initialized {NttChild RadixChild Memory : Type} (bundle : Bundle) (id : Digest) (lutStep repetitions : Usize)
    (binary : BinaryKey) (switching : SwitchingKey) (statement : Statement) (proof : Proof NttChild RadixChild)
    (runtime : Runtime) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (profile : Profile) (parent : Transcript) (inputs : NativeGoldPbsPublicInputs.Output)
    (binding : NativeGoldPbsInnerBinding.Output)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) (built : Built)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (terminal : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program bundle id lutStep repetitions binary switching statement proof runtime choose memory) world).run.1 =
      .ran profile (.entered parent inputs (.entered binding keys built (.verification prepared machine claim query terminal (.done progress))))) :
    profile = NativeGoldProfileConstruction.description bundle.specification ∧
      parent = NativeGoldProfileParent.parent profile (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)) ∧
      proof.protocolVersion = 12 ∧ NativeGoldPbsPublicInputs.build (expected id lutStep repetitions binary switching).inner.config statement = some inputs ∧
      built.context.shape = ConstructedGoldPbsHadamardContract.goldShape ∧ progress.receipts.length = 33 ∧
      ConstructedGoldPbsHadamardEntry.Equation built claim := by
  have origin := program_origin bundle id lutStep repetitions binary switching statement proof runtime choose memory world profile _ executed
  have outer := NativeGoldClassicalPbsEntry.program_origin profile (retained bundle) (expected id lutStep repetitions binary switching)
    statement proof runtime choose memory world parent inputs _ origin.2
  have parentAt := (NativeGoldProfileParent.start_origin profile world parent outer.2.2.2.1).2
  have inner := outer.2.2.2.2.2.2.2
  have objects := ConstructedGoldPbsHadamardEntry.initialized bundle lutStep repetitions binary switching statement proof.payload (execution runtime parent)
    choose memory world binding keys built prepared machine claim query terminal progress inner
  have equation := ConstructedGoldPbsHadamardEntry.initialized_equation bundle lutStep repetitions binary switching statement proof.payload (execution runtime parent)
    choose memory world binding keys built prepared machine claim query terminal progress inner
  exact ⟨(NativeGoldProfileConstruction.build_spec _ _ origin.1).1,parentAt,outer.2.2.2.2.1,outer.2.2.2.2.2.2.1,objects.1,objects.2.1,equation⟩

theorem initialized_equality {NttChild RadixChild Memory : Type} (bundle : Bundle) (id : Digest) (lutStep repetitions : Usize)
    (binary : BinaryKey) (switching : SwitchingKey) (statement : Statement) (proof : Proof NttChild RadixChild)
    (runtime : Runtime) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (profile : Profile) (parent : Transcript) (inputs : NativeGoldPbsPublicInputs.Output)
    (binding : NativeGoldPbsInnerBinding.Output)
    (keys : NativePrefixCodec.Vector (NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored)) (built : Built)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (terminal : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program bundle id lutStep repetitions binary switching statement proof runtime choose memory) world).run.1 =
      .ran profile (.entered parent inputs (.entered binding keys built (.verification prepared machine claim query terminal (.done progress))))) :
    ∃ draw points, NativeGoldSingleEqualityData.Facts world prepared.parent built.context.shape machine.inner draw points ∧
      draw.request.before = NativeGoldSingleZeroWire.bindShape
        (NativeGoldRelationPreflight.bindSources
          (NativeGoldPbsInnerBinding.append
            (NativeGoldProfileParent.parent profile (InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile)))
            (expected id lutStep repetitions binary switching).inner statement proof.payload.sources binding.contexts)
          built.context.shape prepared.keys) built.context.shape ∧ draw.request.count.val = 72 := by
  have origin := program_origin bundle id lutStep repetitions binary switching statement proof runtime choose memory world profile _ executed
  have outer := NativeGoldClassicalPbsEntry.program_origin profile (retained bundle) (expected id lutStep repetitions binary switching)
    statement proof runtime choose memory world parent inputs _ origin.2
  have parentAt := (NativeGoldProfileParent.start_origin profile world parent outer.2.2.2.1).2
  have inner := outer.2.2.2.2.2.2.2
  obtain ⟨draw,points,facts,before,count⟩ := ConstructedGoldPbsHadamardEntry.initialized_equality bundle lutStep repetitions binary switching
    statement proof.payload (execution runtime parent) choose memory world binding keys built prepared machine claim query terminal progress inner
  refine ⟨draw,points,facts,?_,count⟩
  simpa only [execution,expected,parentAt] using before

end
end FormalProof4FHE.HasteBoots.ConstructedGoldClassicalPbsEntry
