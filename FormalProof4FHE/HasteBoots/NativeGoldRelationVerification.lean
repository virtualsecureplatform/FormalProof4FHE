module
public import FormalProof4FHE.HasteBoots.NativeGoldRelationOpenings
@[expose] public section

/-! Actual single canonical relation verifier used by protocol 12: canonical
source binding, single packed ZeroCheck, one terminal-value frame, then one
single PCS verification for each original factor. No deferred/shared batch
authentication is substituted. Analysis prefixes retain the single machine. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldRelationVerification
open NativeGoldBlockCode (Stored Tables)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (First Instance)
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldRelationPreflight (Prepared)
open NativeSharedLookupParent (Oracle)
open NativeGoldPcsWire (Query)
open NativeGoldPcsOpening (Opening)
open NativePrefixCodec (Vector)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Proof where
  zero : Instance
  values : First
  openings : Vector Opening
structure Context where
  tables : Tables
  parent : Transcript
  shape : Shape
  sources : Vector (Oracle Stored)
  proof : Proof
  zeroFuel : ℕ
  fieldFuel : ℕ
  workerFuel : ℕ

def items (ctx : Context) : List NativeGoldRelationOpenings.Item := (ctx.sources.val.zip ctx.proof.values.val).zip ctx.proof.openings.val

inductive Outcome (Memory : Type) where
  | preflight (parent : Transcript)
  | algebraSuspended (prepared : Prepared) (machine : Machine)
  | algebraRejected (prepared : Prepared) (machine : Machine)
  | terminalRejected (prepared : Prepared) (machine : Machine)
  | queryUnavailable (prepared : Prepared) (machine : Machine)
  | verification (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
      (result : NativeGoldRelationOpenings.Result Memory)

def afterZero {Memory : Type} (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  match machine.inner.control with
  | .ready _ | .sampling _ _ => .pure (.algebraSuspended prepared machine)
  | .failed _ => .pure (.algebraRejected prepared machine)
  | .finished [claim] =>
      match NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim ctx.proof.values with
      | none => .pure (.terminalRejected prepared machine)
      | some parent => match NativeGoldPcsWire.fromPairs claim.query with
          | none => .pure (.queryUnavailable prepared machine)
          | some query => bind (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0
              (items ctx) ⟨parent,memory,[]⟩) (fun result => .pure (.verification prepared machine claim query parent result))
  | .finished _ => .pure (.algebraRejected prepared machine)

def continueProgram {Memory : Type} (ctx : Context) (prepared : Prepared) (machine : Machine) (fuel : ℕ)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldSingleZeroVerifier.steps ctx.shape ctx.proof.zero fuel machine) (fun next => afterZero ctx prepared next choose memory)

def program {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length)
    (fun (parent,prepared) => match prepared with
      | none => .pure (.preflight parent)
      | some prepared => continueProgram ctx prepared
          (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) ctx.zeroFuel choose memory)

theorem afterZero_origin {Memory : Type} (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (actualPrepared : Prepared) (actualMachine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (result : NativeGoldRelationOpenings.Result Memory)
    (executed : (run (afterZero ctx prepared machine choose memory) world).run.1 =
      .verification actualPrepared actualMachine claim query parent result) :
    actualPrepared = prepared ∧ actualMachine = machine ∧ machine.inner.control = .finished [claim] ∧
      NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim ctx.proof.values = some parent ∧
      NativeGoldPcsWire.fromPairs claim.query = some query ∧
      (run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx) ⟨parent,memory,[]⟩) world).run.1 = result := by
  unfold afterZero at executed
  split at executed
  · simp only [run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
  · simp only [run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
  · simp only [run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
  · rename_i actualClaim control
    cases terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape actualClaim ctx.proof.values with
    | none => simp only [terminal,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
    | some bound =>
        simp only [terminal] at executed
        cases converted : NativeGoldPcsWire.fromPairs actualClaim.query with
        | none => simp only [converted,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
        | some wire =>
            simp only [converted,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at executed
            obtain ⟨preparedAt,machineAt,claimAt,queryAt,parentAt,resultAt⟩ := Outcome.verification.inj executed
            subst actualPrepared
            subst actualMachine
            subst actualClaim
            subst query
            subst parent
            exact ⟨rfl,rfl,control,terminal,converted,resultAt⟩
  · simp only [run,CanonicalTranscriptSampler.run_pure] at executed; cases executed

theorem program_origin {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (result : NativeGoldRelationOpenings.Result Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent result) :
    ∃ before,
      (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run.1 = (before,some prepared) ∧
      machine = (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
        (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).1 ∧
      machine.inner.control = .finished [claim] ∧
      NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim ctx.proof.values = some parent ∧
      NativeGoldPcsWire.fromPairs claim.query = some query ∧
      (run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx) ⟨parent,memory,[]⟩) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at executed
  cases preflight : (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run.1 with
  | mk before initialized =>
      cases initialized with
      | none => simp only [preflight,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
      | some actual =>
          simp only [preflight,continueProgram,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldSingleZeroVerifier.run_steps] at executed
          obtain ⟨preparedAt,machineAt,finished,terminal,converted,verified⟩ := afterZero_origin ctx actual _ choose memory world prepared machine claim query parent result executed
          subst actual
          subst machine
          exact ⟨before,rfl,rfl,finished,terminal,converted,verified⟩

theorem afterZero_run {Memory : Type} (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (claim : Subclaim) (query : Query) (parent : Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query) :
    (run (afterZero ctx prepared machine choose memory) world).run =
      (.verification prepared machine claim query parent
        (run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx) ⟨parent,memory,[]⟩) world).run.1,
        (run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx) ⟨parent,memory,[]⟩) world).run.2) := by
  simp only [afterZero,finished,terminal,converted,OracleProgram.run_bind,ObservationReplay.run_bind,run,
    CanonicalTranscriptSampler.run_pure,List.append_nil]

theorem program_observations {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim) (query : Query) (parent : Transcript)
    (result : NativeGoldRelationOpenings.Result Memory)
    (executed : (run (program ctx choose memory) world).run.1 = .verification prepared machine claim query parent result) :
    (run (program ctx choose memory) world).run.2 =
      (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run.2 ++
        ((NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
          (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).2 ++
        (run (NativeGoldRelationOpenings.loop ctx.tables query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx) ⟨parent,memory,[]⟩) world).run.2) := by
  obtain ⟨before,preflight,machineAt,finished,terminal,converted,_⟩ := program_origin ctx choose memory world prepared machine claim query parent result executed
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,preflight,continueProgram,
    NativeGoldSingleZeroVerifier.run_steps,←machineAt,afterZero_run ctx prepared machine choose memory world claim query parent finished terminal converted]

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationVerification
