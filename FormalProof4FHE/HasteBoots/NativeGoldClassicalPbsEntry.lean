module
public import FormalProof4FHE.HasteBoots.NativeGoldProfileParent
public import FormalProof4FHE.HasteBoots.NativeGoldPbsPublicInputs
public import FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry
@[expose] public section

/-! The classical wrapper and canonical verifier prefix through Hadamard:
field/profile checks, repeated identifier computation, schedule parent,
payload version, first validation and actual public-input construction.
No parent, field, plan or initialization certificate is supplied. The
remaining NTT/decomposition/accumulator/key-switch children remain separate. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry
open NativeGoldProfileWire (Profile)
open NativeGoldPbsParameters (Roles)
open NativeGoldPbsSetupWire (Setup Statement)
open NativeGoldPbsDigits (Bits)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript)
open NativeGoldPbsPublicInputs (Output)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)

structure Expected where
  profileId : Digest
  inner : Setup
structure Proof (NttChild RadixChild : Type) where
  profileId : Digest
  protocolVersion : Bits
  payload : NativeGoldPbsHadamardEntry.Proof NttChild RadixChild
structure Runtime where
  tables : NativeGoldBlockCode.Tables
  zeroFuel : ℕ
  fieldFuel : ℕ
  workerFuel : ℕ

def execution (runtime : Runtime) (parent : Transcript) : NativeGoldPbsHadamardEntry.Execution :=
  ⟨runtime.tables,parent,runtime.zeroFuel,runtime.fieldFuel,runtime.workerFuel⟩

inductive Outcome (Memory : Type) where
  | fieldRejected
  | profileRejected
  | parentRejected
  | versionRejected (parent : Transcript)
  | parametersRejected (parent : Transcript)
  | configurationRejected (parent : Transcript)
  | publicRejected (parent : Transcript)
  | entered (parent : Transcript) (inputs : Output) (result : NativeGoldPbsHadamardEntry.Outcome Memory)

def afterParent {NttChild RadixChild Memory : Type} (pp : Roles) (setup : Expected) (statement : Statement)
    (proof : Proof NttChild RadixChild) (runtime : Runtime) (parent : Transcript)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  if proof.protocolVersion ≠ 12 then .pure (.versionRejected parent) else
    bind (NativeGoldPbsValidation.validate pp setup.inner) (fun valid => if !valid then .pure (.parametersRejected parent) else
      match NativeGoldPbsValidation.decomposition setup.inner.config with
      | none => .pure (.configurationRejected parent)
      | some _ => match NativeGoldPbsPublicInputs.build setup.inner.config statement with
        | none => .pure (.publicRejected parent)
        | some inputs => bind (NativeGoldPbsHadamardEntry.program pp setup.inner statement proof.payload (execution runtime parent) choose memory)
            (fun result => .pure (.entered parent inputs result)))

def program {NttChild RadixChild Memory : Type} (profile : Profile) (pp : Roles) (setup : Expected) (statement : Statement)
    (proof : Proof NttChild RadixChild) (runtime : Runtime) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) : Program (Outcome Memory) :=
  if !NativeGoldProfileConstruction.fieldValid profile then .pure .fieldRejected else
    bind (NativeGoldProfileParent.identifier profile) (fun id =>
      if id ≠ setup.profileId ∨ id ≠ proof.profileId then .pure .profileRejected else
        bind (NativeGoldProfileParent.start profile) (fun parent => match parent with
          | none => .pure .parentRejected
          | some parent => afterParent pp setup statement proof runtime parent choose memory))

/-- After the outer guards pass, the classical prefix preserves the
initial validation observations before those of the Hadamard entry. -/
theorem afterParent_observations {N R M : Type} (pp : Roles) (setup : Expected) (statement : Statement)
    (proof : Proof N R) (runtime : Runtime) (parent : Transcript)
    (choose : NativeGoldPcsProgram.Scheduler M) (memory : M) (world : World)
    (version : proof.protocolVersion = 12)
    (valid : (run (NativeGoldPbsValidation.validate pp setup.inner) world).run.1 = true)
    (geometry : ∃ result, NativeGoldPbsValidation.decomposition setup.inner.config = some result)
    (prepared : ∃ inputs, NativeGoldPbsPublicInputs.build setup.inner.config statement = some inputs) :
    (run (afterParent pp setup statement proof runtime parent choose memory) world).run.2 =
      (run (NativeGoldPbsValidation.validate pp setup.inner) world).run.2 ++
      (run (NativeGoldPbsHadamardEntry.program pp setup.inner statement proof.payload
        (execution runtime parent) choose memory) world).run.2 := by
  obtain ⟨result, geometry⟩ := geometry
  obtain ⟨inputs, prepared⟩ := prepared
  have accepted : ¬ proof.protocolVersion ≠ 12 := fun bad => bad version
  simp only [afterParent, ite_eq_right accepted, ite_false, OracleProgram.run_bind,
    ObservationReplay.run_bind, valid, Bool.not_true, Bool.false_eq_true, geometry, prepared,
    run, CanonicalTranscriptSampler.run_pure, List.append_nil]

theorem after_origin {NttChild RadixChild Memory : Type} (pp : Roles) (setup : Expected) (statement : Statement)
    (proof : Proof NttChild RadixChild) (runtime : Runtime) (before : Transcript)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (parent : Transcript) (inputs : Output) (result : NativeGoldPbsHadamardEntry.Outcome Memory)
    (executed : (run (afterParent pp setup statement proof runtime before choose memory) world).run.1 = .entered parent inputs result) :
    parent = before ∧ proof.protocolVersion = 12 ∧
      (run (NativeGoldPbsValidation.validate pp setup.inner) world).run.1 = true ∧
      NativeGoldPbsPublicInputs.build setup.inner.config statement = some inputs ∧
      (run (NativeGoldPbsHadamardEntry.program pp setup.inner statement proof.payload (execution runtime parent) choose memory) world).run.1 = result := by
  unfold afterParent at executed
  split at executed
  · cases executed
  · rename_i version
    have version := not_not.mp version
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at executed
    cases valid : (run (NativeGoldPbsValidation.validate pp setup.inner) world).run.1 with
    | false => simp only [valid,Bool.not_false,ite_true,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
    | true =>
        simp only [valid,Bool.not_true,Bool.false_eq_true,ite_false] at executed
        cases decomposed : NativeGoldPbsValidation.decomposition setup.inner.config with
        | none => simp only [decomposed,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
        | some pair =>
            simp only [decomposed] at executed
            cases prepared : NativeGoldPbsPublicInputs.build setup.inner.config statement with
            | none => simp only [prepared,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
            | some actualInputs =>
                simp only [prepared,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at executed
                cases executed
                exact ⟨rfl,version,rfl,rfl,rfl⟩

theorem program_origin {NttChild RadixChild Memory : Type} (profile : Profile) (pp : Roles) (setup : Expected) (statement : Statement)
    (proof : Proof NttChild RadixChild) (runtime : Runtime) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (parent : Transcript) (inputs : Output) (result : NativeGoldPbsHadamardEntry.Outcome Memory)
    (executed : (run (program profile pp setup statement proof runtime choose memory) world).run.1 = .entered parent inputs result) :
    NativeGoldProfileConstruction.fieldValid profile = true ∧
      setup.profileId = InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile) ∧
      proof.profileId = InputIndexedOracle.sha512 world (NativeGoldProfileParent.idInput profile) ∧
      (run (NativeGoldProfileParent.start profile) world).run.1 = some parent ∧
      proof.protocolVersion = 12 ∧ (run (NativeGoldPbsValidation.validate pp setup.inner) world).run.1 = true ∧
      NativeGoldPbsPublicInputs.build setup.inner.config statement = some inputs ∧
      (run (NativeGoldPbsHadamardEntry.program pp setup.inner statement proof.payload (execution runtime parent) choose memory) world).run.1 = result := by
  unfold program at executed
  split at executed
  · cases executed
  · rename_i field
    have field : NativeGoldProfileConstruction.fieldValid profile = true := by simpa using field
    simp only [OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldProfileParent.identifier_exact] at executed
    split at executed
    · cases executed
    · rename_i identifiers
      simp only [not_or,not_not] at identifiers
      simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at executed
      cases started : (run (NativeGoldProfileParent.start profile) world).run.1 with
      | none => simp only [started,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
      | some before =>
          simp only [started] at executed
          have origin := after_origin pp setup statement proof runtime before choose memory world parent inputs result executed
          cases origin.1
          exact ⟨field,identifiers.1.symm,identifiers.2.symm,rfl,origin.2⟩

end FormalProof4FHE.HasteBoots.NativeGoldClassicalPbsEntry
