module
public import FormalProof4FHE.HasteBoots.NativeGoldPbsInnerBinding
public import FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardContext
@[expose] public section

/-! The native inner prefix from `bind_inner` through its single Hadamard
call. NTT/decomposition child payloads stay opaque and unchanged: this prefix
reads their actual vector lengths only. Earlier profile dispatch/public-input
computation and the remaining PBS children are outside this boundary. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry
open NativeGoldPbsSetupWire (Setup Statement Sources)
open NativeGoldPbsParameters (Roles)
open NativeGoldPbsInnerBinding (Output)
open NativeGoldPbsHadamardContext (Built)
open NativeUsizeMessage (Usize)
open NativePrefixCodec (Vector)
open NativeSharedLookupParent (Oracle)
open NativeGoldBlockCode (Stored)
open NativeTranscript (Transcript)
open OracleProgram (Program bind run)
open InputIndexedOracle (World)

structure Proof (NttChild RadixChild : Type) where
  sources : Sources
  ntt : Vector NttChild
  decomposition : Vector RadixChild
  hadamard : NativeGoldRelationVerification.Proof

structure Execution where
  tables : NativeGoldBlockCode.Tables
  parent : Transcript
  zeroFuel : ℕ
  fieldFuel : ℕ
  workerFuel : ℕ

def input (pp : Roles) (setup : Setup) (sources : Sources) (length : Usize) : NativeGoldPbsHadamardContext.Input :=
  ⟨setup.config.brBits,length,setup.config.repetitions,pp 0,pp 1,pp 2,sources.evaluations,setup.br.roots⟩

def runtime {NttChild RadixChild : Type} (execution : Execution) (binding : Output) (proof : Proof NttChild RadixChild) :
    NativeGoldPbsHadamardContext.Runtime :=
  ⟨execution.tables,binding.parent,proof.hadamard,execution.zeroFuel,execution.fieldFuel,execution.workerFuel⟩

inductive Outcome (Memory : Type) where
  | bindingRejected
  | configurationRejected (binding : Output)
  | childrenRejected (binding : Output)
  | keyRejected (binding : Output)
  | constructionRejected (binding : Output)
  | entered (binding : Output) (keys : Vector (Oracle Stored)) (built : Built)
      (result : NativeGoldRelationVerification.Outcome Memory)

def afterBinding {NttChild RadixChild Memory : Type} (pp : Roles) (setup : Setup) (proof : Proof NttChild RadixChild)
    (execution : Execution) (binding : Output) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  match NativeGoldPbsValidation.decomposition setup.config with
  | none => .pure (.configurationRejected binding)
  | some (length,digits) => if proof.ntt.val.length ≠ 2*digits.val+1 ∨ proof.decomposition.val.length ≠ 2 then
      .pure (.childrenRejected binding)
    else bind (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots) (fun keys => match keys with
      | none => .pure (.keyRejected binding)
      | some keys => match NativeGoldPbsHadamardContext.construct (input pp setup proof.sources length) (runtime execution binding proof) with
        | none => .pure (.constructionRejected binding)
        | some built => bind (NativeGoldRelationVerification.program built.context choose memory)
            (fun result => .pure (.entered binding keys built result)))

def program {NttChild RadixChild Memory : Type} (pp : Roles) (setup : Setup) (statement : Statement)
    (proof : Proof NttChild RadixChild) (execution : Execution) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldPbsInnerBinding.start pp setup statement proof.sources execution.parent) (fun binding => match binding with
    | none => .pure .bindingRejected
    | some binding => afterBinding pp setup proof execution binding choose memory)

theorem after_origin {NttChild RadixChild Memory : Type} (pp : Roles) (setup : Setup) (proof : Proof NttChild RadixChild)
    (execution : Execution) (before : Output) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (binding : Output) (keys : Vector (Oracle Stored)) (built : Built)
    (result : NativeGoldRelationVerification.Outcome Memory)
    (executed : (run (afterBinding pp setup proof execution before choose memory) world).run.1 = .entered binding keys built result) :
    binding = before ∧ (∃ length digits, NativeGoldPbsValidation.decomposition setup.config = some (length,digits) ∧
      proof.ntt.val.length = 2*digits.val+1 ∧ proof.decomposition.val.length = 2 ∧
      NativeGoldPbsHadamardContext.construct (input pp setup proof.sources length) (runtime execution binding proof) = some built) ∧
      (run (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots) world).run.1 = some keys ∧
      (run (NativeGoldRelationVerification.program built.context choose memory) world).run.1 = result := by
  unfold afterBinding at executed
  cases decomposed : NativeGoldPbsValidation.decomposition setup.config with
  | none => simp only [decomposed,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
  | some pair =>
      rcases pair with ⟨length,digits⟩
      simp only [decomposed] at executed
      split at executed
      · cases executed
      · rename_i children
        simp only [not_or,not_not] at children
        simp only [OracleProgram.run_bind,ObservationReplay.run_bind] at executed
        cases keyAt : (run (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots) world).run.1 with
        | none => simp only [keyAt,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
        | some actualKeys =>
            simp only [keyAt] at executed
            cases constructed : NativeGoldPbsHadamardContext.construct (input pp setup proof.sources length) (runtime execution before proof) with
            | none => simp only [constructed,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
            | some actualBuilt =>
                simp only [constructed,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at executed
                cases executed
                exact ⟨rfl,⟨length,digits,rfl,children.1,children.2,constructed⟩,rfl,rfl⟩

theorem program_origin {NttChild RadixChild Memory : Type} (pp : Roles) (setup : Setup) (statement : Statement)
    (proof : Proof NttChild RadixChild) (execution : Execution) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (binding : Output) (keys : Vector (Oracle Stored)) (built : Built)
    (result : NativeGoldRelationVerification.Outcome Memory)
    (executed : (run (program pp setup statement proof execution choose memory) world).run.1 = .entered binding keys built result) :
    (run (NativeGoldPbsInnerBinding.start pp setup statement proof.sources execution.parent) world).run.1 = some binding ∧
      (∃ length digits, NativeGoldPbsValidation.decomposition setup.config = some (length,digits) ∧
        proof.ntt.val.length = 2*digits.val+1 ∧ proof.decomposition.val.length = 2 ∧
        NativeGoldPbsHadamardContext.construct (input pp setup proof.sources length) (runtime execution binding proof) = some built) ∧
      (run (NativeGoldPbsParameters.publicKey (pp 2) setup.br.context setup.br.roots) world).run.1 = some keys ∧
      (run (NativeGoldRelationVerification.program built.context choose memory) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at executed
  cases bound : (run (NativeGoldPbsInnerBinding.start pp setup statement proof.sources execution.parent) world).run.1 with
  | none => simp only [bound,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
  | some before =>
      simp only [bound] at executed
      have origin := after_origin pp setup proof execution before choose memory world binding keys built result executed
      cases origin.1
      exact ⟨rfl,origin.2⟩

theorem initialized {NttChild RadixChild Memory : Type} (pp : Roles) (setup : Setup) (statement : Statement)
    (proof : Proof NttChild RadixChild) (execution : Execution) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (binding : Output) (keys : Vector (Oracle Stored)) (built : Built)
    (prepared : NativeGoldRelationPreflight.Prepared) (machine : NativeGoldSingleZeroVerifier.Machine)
    (claim : NativeGoldPackedZeroVerifier.Subclaim) (query : NativeGoldPcsWire.Query) (parent : Transcript)
    (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program pp setup statement proof execution choose memory) world).run.1 =
      .entered binding keys built (.verification prepared machine claim query parent (.done progress))) :
    binding.contexts.val.length = 17 ∧
      binding.parent = NativeGoldPbsInnerBinding.append execution.parent setup statement proof.sources binding.contexts ∧
      (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (pp 2)) world).run.1 = some setup.br.context ∧
      keys = NativeGoldPbsParameters.publicSources (pp 2) setup.br.roots ∧
      prepared.parent = NativeGoldRelationPreflight.bindSources binding.parent built.context.shape prepared.keys ∧
      progress.receipts.length = 4*built.digits.val+1 := by
  have origin := program_origin pp setup statement proof execution choose memory world binding keys built _ executed
  have frame := NativeGoldPbsInnerBinding.start_origin pp setup statement proof.sources execution.parent world binding origin.1
  have contexts := NativeGoldPbsParameters.contexts_origin pp world binding.contexts frame.2.2.1
  have publicOrigin := NativeGoldPbsParameters.public_origin (pp 2) setup.br.context setup.br.roots world keys origin.2.2.1
  obtain ⟨length,_,_,_,_,constructed⟩ := origin.2.1
  have gate := NativeGoldPbsHadamardContext.initialized _ _ built constructed choose memory world prepared machine claim query parent progress origin.2.2.2
  exact ⟨contexts.1,frame.2.2.2,publicOrigin.1,publicOrigin.2,gate.2.2.1,gate.1⟩

end FormalProof4FHE.HasteBoots.NativeGoldPbsHadamardEntry
