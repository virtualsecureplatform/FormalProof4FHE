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

/-- The opening trace after zerocheck determines the relation verifier's
full opening result and observations, for both acceptance and rejection. -/
theorem afterZero_trace_exact {Memory : Type}
    (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (claim : Subclaim) (query : Query) (parent : Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim
      ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query)
    (result : NativeGoldRelationOpenings.Result Memory) (observations : List NativeTranscript.Observation)
    (trace : NativeGoldRelationOpenings.Trace ctx.tables query ctx.fieldFuel choose ctx.workerFuel world
      0 (items ctx) ⟨parent, memory, []⟩ result observations) :
    (run (afterZero ctx prepared machine choose memory) world).run =
      (.verification prepared machine claim query parent result, observations) := by
  have openings := trace.exact
  simp only [afterZero, finished, terminal, converted, OracleProgram.run_bind,
    ObservationReplay.run_bind, openings, run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A first opening that cannot advance ends the relation at that call and
retains its observations after zerocheck. -/
theorem afterZero_first_opening_stopped {Memory : Type}
    (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : InputIndexedOracle.World)
    (claim : Subclaim) (query : NativeGoldPcsWire.Query) (parent : Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim
      ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query)
    (item : NativeGoldRelationOpenings.Item) (rest : List NativeGoldRelationOpenings.Item)
    (queued : items ctx = item :: rest)
    (outcome : NativeGoldPcsProgram.Outcome Memory) (observations : List NativeTranscript.Observation) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
    (run (NativeGoldPcsProgram.program (call.context ctx.tables ctx.fieldFuel parent)
      choose ctx.workerFuel memory) world).run = (outcome, observations) →
    NativeGoldRelationOpenings.advance ⟨parent, memory, []⟩ call outcome = none →
    (run (afterZero ctx prepared machine choose memory) world).run =
      (.verification prepared machine claim query parent
        (.stopped ⟨parent, memory, []⟩ call outcome), observations) := by
  dsimp only
  intro executed stopped
  simp only [afterZero, finished, terminal, converted, queued, NativeGoldRelationOpenings.loop,
    OracleProgram.run_bind, ObservationReplay.run_bind, executed, stopped,
    run, CanonicalTranscriptSampler.run_pure, List.append_nil]

/-- A PCS preparation rejection on the first Hadamard opening ends the
relation at that call and retains only its observations after zerocheck. -/
theorem afterZero_first_opening_rejected {Memory : Type}
    (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : InputIndexedOracle.World)
    (claim : Subclaim) (query : NativeGoldPcsWire.Query) (parent : Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim
      ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query)
    (item : NativeGoldRelationOpenings.Item) (rest : List NativeGoldRelationOpenings.Item)
    (queued : items ctx = item :: rest)
    (prior : NativeGoldPcsWorkers.Outcome) (observations : List NativeTranscript.Observation) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
    (run (NativeGoldPcsProgram.program (call.context ctx.tables ctx.fieldFuel parent)
      choose ctx.workerFuel memory) world).run = (.prefix prior, observations) →
    (run (afterZero ctx prepared machine choose memory) world).run =
      (.verification prepared machine claim query parent
        (.stopped ⟨parent, memory, []⟩ call (.prefix prior)), observations) := by
  dsimp only
  intro executed
  exact afterZero_first_opening_stopped ctx prepared machine choose memory world
    claim query parent finished terminal converted item rest queued (.prefix prior) observations executed rfl

/-- A column authentication rejection stops the first opening without
appending an opening receipt or evaluating the remaining openings. -/
theorem afterZero_first_opening_columns_rejected {Memory : Type}
    (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : InputIndexedOracle.World)
    (claim : Subclaim) (query : NativeGoldPcsWire.Query) (parent : Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim
      ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query)
    (item : NativeGoldRelationOpenings.Item) (rest : List NativeGoldRelationOpenings.Item)
    (queued : items ctx = item :: rest)
    (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (rejected : completion.status = .columns) (observations : List NativeTranscript.Observation) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
    (run (NativeGoldPcsProgram.program (call.context ctx.tables ctx.fieldFuel parent)
      choose ctx.workerFuel memory) world).run = (.completed work completion, observations) →
    (run (afterZero ctx prepared machine choose memory) world).run =
      (.verification prepared machine claim query parent
        (.stopped ⟨parent, memory, []⟩ call (.completed work completion)), observations) := by
  dsimp only
  intro executed
  apply afterZero_first_opening_stopped ctx prepared machine choose memory world
    claim query parent finished terminal converted item rest queued (.completed work completion) observations executed
  simp only [NativeGoldRelationOpenings.advance, rejected]

/-- Any completed first opening that fails to accept stops the relation and
retains the full observations of that opening. -/
theorem afterZero_first_opening_unaccepted {Memory : Type}
    (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : InputIndexedOracle.World)
    (claim : Subclaim) (query : NativeGoldPcsWire.Query) (parent : Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim
      ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query)
    (item : NativeGoldRelationOpenings.Item) (rest : List NativeGoldRelationOpenings.Item)
    (queued : items ctx = item :: rest)
    (work : NativeGoldPcsWorkers.Prepared)
    (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (rejected : ∀ next, completion.status ≠ .accepted next) (observations : List NativeTranscript.Observation) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
    (run (NativeGoldPcsProgram.program (call.context ctx.tables ctx.fieldFuel parent)
      choose ctx.workerFuel memory) world).run = (.completed work completion, observations) →
    (run (afterZero ctx prepared machine choose memory) world).run =
      (.verification prepared machine claim query parent
        (.stopped ⟨parent, memory, []⟩ call (.completed work completion)), observations) := by
  dsimp only
  intro executed
  apply afterZero_first_opening_stopped ctx prepared machine choose memory world
    claim query parent finished terminal converted item rest queued (.completed work completion) observations executed
  cases statusEq : completion.status with
  | accepted next => exact False.elim (rejected next statusEq)
  | columns | suspended | claim _ =>
    simp only [NativeGoldRelationOpenings.advance, statusEq]

/-- Once the first opening has been prepared, its accepting transcript
is determined. Ruling out that verdict stops the relation at that opening. -/
theorem afterZero_first_opening_verdict_rejected {Memory : Type}
    (ctx : Context) (prepared : Prepared) (machine : Machine)
    (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : InputIndexedOracle.World)
    (claim : Subclaim) (query : Query) (parent : Transcript)
    (finished : machine.inner.control = .finished [claim])
    (terminal : NativeGoldRelationTerminal.terminal machine.inner.state.transcript ctx.shape claim
      ctx.proof.values = some parent)
    (converted : NativeGoldPcsWire.fromPairs claim.query = some query)
    (item : NativeGoldRelationOpenings.Item) (rest : List NativeGoldRelationOpenings.Item)
    (queued : items ctx = item :: rest)
    (work : NativeGoldPcsWorkers.Prepared)
    (outcome : NativeGoldPcsProgram.Outcome Memory) (observations : List NativeTranscript.Observation) :
    let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context ctx.tables ctx.fieldFuel parent
    (run opening.prefix world).run.1 = .prepared work →
    (run (NativeGoldPcsProgram.program opening choose ctx.workerFuel memory) world).run =
      (outcome, observations) →
    ¬ (match outcome with
      | .prefix _ => False
      | .completed _ completion => completion.status = .accepted work.transcript) →
    (run (afterZero ctx prepared machine choose memory) world).run =
      (.verification prepared machine claim query parent
        (.stopped ⟨parent, memory, []⟩ call outcome), observations) := by
  dsimp only
  intro ready executed rejected
  cases outcome with
  | «prefix» prior =>
    exact afterZero_first_opening_rejected ctx prepared machine choose memory world claim query parent
      finished terminal converted item rest queued prior observations executed
  | completed completedWork completion =>
    apply afterZero_first_opening_unaccepted ctx prepared machine choose memory world claim query parent
      finished terminal converted item rest queued completedWork completion _ observations executed
    intro next accepted
    let call : NativeGoldRelationOpenings.Call := ⟨0, item.1.1, query, item.1.2, item.2⟩
    let opening := call.context ctx.tables ctx.fieldFuel parent
    have outcomeEq := congrArg (fun result :
      NativeGoldPcsProgram.Outcome Memory × List NativeTranscript.Observation => result.1) executed
    have origin := NativeGoldPcsProgram.completed_origin opening choose ctx.workerFuel memory world
      completedWork completion outcomeEq
    have same := NativeGoldPcsWorkers.Outcome.prepared.inj (origin.prepared.symm.trans ready)
    have fixed := (NativeGoldPcsProgram.accepted_flags opening choose ctx.workerFuel memory world
      completedWork completion outcomeEq next accepted).2.2
    exact rejected (by rwa [fixed, congrArg NativeGoldPcsWorkers.Prepared.transcript same] at accepted)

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

/-- A completed relation run checks one opening per factor in source order. -/
theorem completed_opening_calls {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim)
    (query : Query) (parent : Transcript) (after : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (program ctx choose memory) world).run.1 =
      .verification prepared machine claim query parent (.done after)) :
    after.receipts.length = ctx.shape.numFactors.val ∧
    after.receipts.map NativeGoldRelationOpenings.Receipt.call =
      ((items ctx).zipIdx).map (fun entry =>
        (⟨entry.2,entry.1.1.1,query,entry.1.1.2,entry.1.2⟩ : NativeGoldRelationOpenings.Call)) := by
  obtain ⟨before,preflight,_,_,_,_,completed⟩ :=
    program_origin ctx choose memory world prepared machine claim query parent _ executed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables query ctx.fieldFuel choose ctx.workerFuel
    0 (items ctx) ⟨parent,memory,[]⟩ world
  have ordered := trace.done_calls after completed
  have initial := (NativeGoldRelationPreflight.begin_origin _ _ _ _ _ _ world before prepared preflight).1
  obtain ⟨_,_,sources,values,openings,_⟩ := (NativeGoldRelationPreflight.initialCheck_iff _ _ _ _).mp initial
  constructor
  · simpa [items,sources,values,openings] using congrArg List.length ordered
  · exact ordered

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

/-- Source order and all observations up to a stopped opening in the relation verifier. -/
theorem stopped_opening_observations {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (prepared : Prepared) (machine : Machine) (claim : Subclaim)
    (query : Query) (parent : Transcript) (final : NativeGoldRelationOpenings.Progress Memory)
    (call : NativeGoldRelationOpenings.Call) (outcome : NativeGoldPcsProgram.Outcome Memory)
    (executed : (run (program ctx choose memory) world).run.1 =
      .verification prepared machine claim query parent (.stopped final call outcome)) :
    ∃ rest earlier observed,
      ((items ctx).zipIdx).map (fun entry =>
        (⟨entry.2,entry.1.1.1,query,entry.1.1.2,entry.1.2⟩ : NativeGoldRelationOpenings.Call)) =
        final.receipts.map NativeGoldRelationOpenings.Receipt.call ++ call :: rest ∧
      (run (program ctx choose memory) world).run.2 =
        (run (NativeGoldRelationPreflight.begin NativeGoldBlockCode.description.row ctx.parent ctx.shape
          ctx.sources ctx.proof.values ctx.proof.openings.val.length) world).run.2 ++
        (NativeGoldSingleZeroVerifier.execute ctx.shape ctx.proof.zero ctx.zeroFuel
          (NativeGoldSingleZeroVerifier.initial prepared.parent ctx.shape ctx.proof.zero) world).2 ++
        earlier ++ observed ∧
      (run (NativeGoldPcsProgram.program (call.context ctx.tables ctx.fieldFuel final.parent)
        choose ctx.workerFuel final.memory) world).run = (outcome,observed) ∧
      NativeGoldRelationOpenings.advance final call outcome = none := by
  obtain ⟨_,_,_,_,_,_,stopped⟩ := program_origin ctx choose memory world prepared machine claim query parent _ executed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables query ctx.fieldFuel choose ctx.workerFuel
    0 (items ctx) ⟨parent,memory,[]⟩ world
  obtain ⟨rest,earlier,observed,calls,logs,last,failed⟩ := trace.stopped_calls final call outcome stopped
  refine ⟨rest,earlier,observed,calls,?_,last,failed⟩
  rw [program_observations ctx choose memory world prepared machine claim query parent _ executed,logs]
  simp only [List.append_assoc]

end
end FormalProof4FHE.HasteBoots.NativeGoldRelationVerification
