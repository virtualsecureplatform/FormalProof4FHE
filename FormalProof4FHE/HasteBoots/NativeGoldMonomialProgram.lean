module
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialPreparation
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroReturned
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData
@[expose] public section

/-! Canonical public monomial verification in native order: binding, two NTT
links, one single ZeroCheck, computed public factor, and two single openings.
The PCS parent is the actual returned ZeroCheck parent, with no extra frame. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram
open NativeGoldMonomialPreparation (Context Start)
open NativeGoldMonomialWire (productShape)
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeGoldRelationOpenings (Result Progress)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Work (Memory : Type) where
  start : Start
  ntt : NativeGoldPbsNttLoop.Progress Memory
  machine : Machine
  claim : Subclaim
  terminal : NativeGoldMonomialTerminal.Prepared
def items {Memory : Type} (ctx : Context) (work : Work Memory) : List NativeGoldRelationOpenings.Item :=
  (work.start.evaluations.val.zip ctx.proof.values.val).zip ctx.proof.openings.val
def openings {Memory : Type} (ctx : Context) (work : Work Memory) (single : NativeGoldPcsProgram.Scheduler Memory) :=
  NativeGoldRelationOpenings.loop ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0 (items ctx work)
    ⟨work.machine.inner.state.transcript,work.ntt.memory,[]⟩
inductive Outcome (Memory : Type) where
  | preparation (result : NativeGoldMonomialPreparation.Outcome)
  | nttStopped (start : Start) (result : NativeGoldPbsNttLoop.Result Memory)
  | algebraSuspended (start : Start) (ntt : NativeGoldPbsNttLoop.Progress Memory) (machine : Machine)
  | algebraRejected (start : Start) (ntt : NativeGoldPbsNttLoop.Progress Memory) (machine : Machine)
  | terminalRejected (start : Start) (ntt : NativeGoldPbsNttLoop.Progress Memory) (machine : Machine)
  | verification (work : Work Memory) (result : Result Memory)
def afterZero {Memory : Type} (ctx : Context) (start : Start) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (machine : Machine) (single : NativeGoldPcsProgram.Scheduler Memory) : Program (Outcome Memory) :=
  match machine.inner.control with
  | .ready _ | .sampling _ _ => .pure (.algebraSuspended start ntt machine)
  | .failed _ => .pure (.algebraRejected start ntt machine)
  | .finished [claim] => match NativeGoldMonomialTerminal.prepare ctx.tables ctx.plan ctx.evaluations ctx.proof claim with
      | none => .pure (.terminalRejected start ntt machine)
      | some terminal =>
          let work : Work Memory := ⟨start,ntt,machine,claim,terminal⟩
          bind (openings ctx work single) (fun result => .pure (.verification work result))
  | .finished _ => .pure (.algebraRejected start ntt machine)
def afterNTT {Memory : Type} (ctx : Context) (start : Start) (single : NativeGoldPcsProgram.Scheduler Memory) :
    NativeGoldPbsNttLoop.Result Memory → Program (Outcome Memory)
  | .done ntt => bind (NativeGoldSingleZeroVerifier.steps (productShape ctx.evaluations) ctx.proof.product ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial ntt.parent (productShape ctx.evaluations) ctx.proof.product))
        (fun machine => afterZero ctx start ntt machine single)
  | result => .pure (.nttStopped start result)
def afterPreparation {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : NativeGoldMonomialPreparation.Outcome → Program (Outcome Memory)
  | .prepared start => bind (NativeGoldMonomialPreparation.nttProgram ctx start batch memory) (afterNTT ctx start single)
  | result => .pure (.preparation result)
def program {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldMonomialPreparation.program ctx) (afterPreparation ctx batch single memory)

/-- Count rejection after monomial binding preserves exactly the binding
observations and prevents the NTT and opening continuations from running. -/
theorem program_count_rejection {Memory : Type}
    (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (bound : NativeGoldMonomialWire.Bound)
    (boundAt : (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations
      ctx.coefficients) world).run.1 = some bound)
    (rejected : NativeGoldMonomialWire.counts ctx.evaluations ctx.proof = false) :
    (run (program ctx batch single memory) world).run =
      (.preparation (.countsRejected bound),
        (run (NativeGoldMonomialWire.binding ctx.tables ctx.parent ctx.plan ctx.evaluations
          ctx.coefficients) world).run.2) := by
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind,
    NativeGoldMonomialPreparation.program_count_rejection ctx world bound boundAt rejected,
    afterPreparation, run, CanonicalTranscriptSampler.run_pure, List.append_nil]

theorem afterZero_origin {Memory : Type} (ctx : Context) (start : Start) (ntt : NativeGoldPbsNttLoop.Progress Memory)
    (machine : Machine) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World) (work : Work Memory) (result : Result Memory)
    (computed : (run (afterZero ctx start ntt machine single) world).run.1 = .verification work result) :
    work.start = start ∧ work.ntt = ntt ∧ work.machine = machine ∧ machine.inner.control = .finished [work.claim] ∧
      NativeGoldMonomialTerminal.prepare ctx.tables ctx.plan ctx.evaluations ctx.proof work.claim = some work.terminal ∧
      (run (openings ctx work single) world).run.1 = result := by
  unfold afterZero at computed
  split at computed
  · cases computed
  · cases computed
  · cases computed
  · rename_i claim finished
    cases terminalAt : NativeGoldMonomialTerminal.prepare ctx.tables ctx.plan ctx.evaluations ctx.proof claim with
    | none => simp only [terminalAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some terminal =>
        simp only [terminalAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
        cases computed
        exact ⟨rfl,rfl,rfl,finished,terminalAt,rfl⟩
  · cases computed
theorem afterNTT_origin {Memory : Type} (ctx : Context) (start : Start) (single : NativeGoldPcsProgram.Scheduler Memory)
    (ntt : NativeGoldPbsNttLoop.Result Memory) (world : World) (work : Work Memory) (result : Result Memory)
    (computed : (run (afterNTT ctx start single ntt) world).run.1 = .verification work result) :
    work.start = start ∧ ntt = .done work.ntt ∧
      work.machine = (NativeGoldSingleZeroVerifier.execute (productShape ctx.evaluations) ctx.proof.product ctx.zeroFuel
        (NativeGoldSingleZeroVerifier.initial work.ntt.parent (productShape ctx.evaluations) ctx.proof.product) world).1 ∧
      work.machine.inner.control = .finished [work.claim] ∧
      NativeGoldMonomialTerminal.prepare ctx.tables ctx.plan ctx.evaluations ctx.proof work.claim = some work.terminal ∧
      (run (openings ctx work single) world).run.1 = result := by
  cases ntt with
  | stopped _ _ _ => cases computed
  | done progress =>
      simp only [afterNTT,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldSingleZeroVerifier.run_steps] at computed
      have facts := afterZero_origin ctx start progress _ single world work result computed
      refine ⟨facts.1,congrArg NativeGoldPbsNttLoop.Result.done facts.2.1.symm,?_,?_,facts.2.2.2.2.1,facts.2.2.2.2.2⟩
      · simpa only [facts.2.1] using facts.2.2.1
      · rw [facts.2.2.1]
        exact facts.2.2.2.1
structure Origin {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory) (result : Result Memory) : Prop where
  prepared : (run (NativeGoldMonomialPreparation.program ctx) world).run.1 = .prepared work.start
  ntt : (run (NativeGoldMonomialPreparation.nttProgram ctx work.start batch memory) world).run.1 = .done work.ntt
  machine : work.machine = (NativeGoldSingleZeroVerifier.execute (productShape ctx.evaluations) ctx.proof.product ctx.zeroFuel
    (NativeGoldSingleZeroVerifier.initial work.ntt.parent (productShape ctx.evaluations) ctx.proof.product) world).1
  finished : work.machine.inner.control = .finished [work.claim]
  terminal : NativeGoldMonomialTerminal.prepare ctx.tables ctx.plan ctx.evaluations ctx.proof work.claim = some work.terminal
  opened : (run (openings ctx work single) world).run.1 = result
theorem afterPreparation_origin {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (prepared : NativeGoldMonomialPreparation.Outcome) (work : Work Memory) (result : Result Memory)
    (computed : (run (afterPreparation ctx batch single memory prepared) world).run.1 = .verification work result) :
    prepared = .prepared work.start ∧
      (run (NativeGoldMonomialPreparation.nttProgram ctx work.start batch memory) world).run.1 = .done work.ntt ∧
      work.machine = (NativeGoldSingleZeroVerifier.execute (productShape ctx.evaluations) ctx.proof.product ctx.zeroFuel
        (NativeGoldSingleZeroVerifier.initial work.ntt.parent (productShape ctx.evaluations) ctx.proof.product) world).1 ∧
      work.machine.inner.control = .finished [work.claim] ∧
      NativeGoldMonomialTerminal.prepare ctx.tables ctx.plan ctx.evaluations ctx.proof work.claim = some work.terminal ∧
      (run (openings ctx work single) world).run.1 = result := by
  cases prepared <;> try contradiction
  rename_i start
  simp only [afterPreparation,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  have facts := afterNTT_origin ctx start single _ world work result computed
  exact ⟨congrArg NativeGoldMonomialPreparation.Outcome.prepared facts.1.symm,by simpa only [facts.1] using facts.2⟩
theorem program_origin {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory) (result : Result Memory)
    (computed : (run (program ctx batch single memory) world).run.1 = .verification work result) :
    Origin ctx batch single memory world work result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  have facts := afterPreparation_origin ctx batch single memory world _ work result computed
  exact ⟨facts.1,facts.2.1,facts.2.2.1,facts.2.2.2.1,facts.2.2.2.2.1,facts.2.2.2.2.2⟩

theorem afterZero_run {Memory : Type} (ctx : Context) (work : Work Memory) (single : NativeGoldPcsProgram.Scheduler Memory) (world : World)
    (finished : work.machine.inner.control = .finished [work.claim])
    (terminal : NativeGoldMonomialTerminal.prepare ctx.tables ctx.plan ctx.evaluations ctx.proof work.claim = some work.terminal) :
    (run (afterZero ctx work.start work.ntt work.machine single) world).run =
      (.verification work (run (openings ctx work single) world).run.1,(run (openings ctx work single) world).run.2) := by
  simp only [afterZero,finished,terminal,OracleProgram.run_bind,ObservationReplay.run_bind,run,
    CanonicalTranscriptSampler.run_pure,List.append_nil]
/-- The stage facts also suffice to produce the verifier's outcome.
In particular, a completed opening loop yields monomial success. -/
theorem program_verification_iff {Memory : Type}
    (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work Memory) (result : Result Memory) :
    (run (program ctx batch single memory) world).run.1 = .verification work result ↔
      Origin ctx batch single memory world work result := by
  refine ⟨program_origin ctx batch single memory world work result, ?_⟩
  intro origin
  simp only [program, OracleProgram.run_bind, ObservationReplay.run_bind, origin.prepared,
    afterPreparation, origin.ntt, afterNTT, NativeGoldSingleZeroVerifier.run_steps, ← origin.machine,
    afterZero_run ctx work single world origin.finished origin.terminal, origin.opened]

theorem program_observations {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory) (result : Result Memory)
    (computed : (run (program ctx batch single memory) world).run.1 = .verification work result) :
    (run (program ctx batch single memory) world).run.2 =
      (run (NativeGoldMonomialPreparation.program ctx) world).run.2 ++
        ((run (NativeGoldMonomialPreparation.nttProgram ctx work.start batch memory) world).run.2 ++
        ((NativeGoldSingleZeroVerifier.execute (productShape ctx.evaluations) ctx.proof.product ctx.zeroFuel
          (NativeGoldSingleZeroVerifier.initial work.ntt.parent (productShape ctx.evaluations) ctx.proof.product) world).2 ++
        (run (openings ctx work single) world).run.2)) := by
  have origin := program_origin ctx batch single memory world work result computed
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,origin.prepared,afterPreparation,origin.ntt,
    afterNTT,NativeGoldSingleZeroVerifier.run_steps,←origin.machine,afterZero_run ctx work single world origin.finished origin.terminal]

theorem initialized_ordered {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory) (progress : Progress Memory)
    (computed : (run (program ctx batch single memory) world).run.1 = .verification work (.done progress)) :
    progress.receipts.map NativeGoldRelationOpenings.Receipt.call = ((items ctx work).zipIdx 0).map
      (fun entry => (⟨entry.2,entry.1.1.1,work.terminal.query,entry.1.1.2,entry.1.2⟩ : NativeGoldRelationOpenings.Call)) := by
  have origin := program_origin ctx batch single memory world work (.done progress) computed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0 (items ctx work)
    ⟨work.machine.inner.state.transcript,work.ntt.memory,[]⟩ world
  simpa only [List.map_nil,List.nil_append] using trace.done_calls progress origin.opened

theorem initialized {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory) (progress : Progress Memory)
    (computed : (run (program ctx batch single memory) world).run.1 = .verification work (.done progress)) :
    work.ntt.receipts.length = 2 ∧ progress.receipts.length = 2 ∧
      (∀ receipt ∈ work.ntt.receipts, NativeGoldPbsNttLoop.Checked ctx.tables work.start.shape ctx.fieldFuel batch ctx.workerFuel world receipt) ∧
      (∀ receipt ∈ progress.receipts, NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt) ∧
      NativeGoldMonomialEvaluation.evaluate ctx.tables ctx.plan ctx.evaluations.width work.claim.query = some work.terminal.publicValue.val ∧
      work.terminal.query.models = work.claim.query := by
  have origin := program_origin ctx batch single memory world work (.done progress) computed
  have preparation := NativeGoldMonomialPreparation.program_origin ctx world work.start origin.prepared
  have ntt := NativeGoldMonomialPreparation.initialized ctx batch memory world work.start work.ntt origin.prepared origin.ntt
  have counts := NativeGoldMonomialWire.counts_spec _ _ preparation.2.1
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0 (items ctx work)
    ⟨work.machine.inner.state.transcript,work.ntt.memory,[]⟩ world
  have ordered := trace.done_calls progress origin.opened
  have terminal := NativeGoldMonomialTerminal.prepare_spec _ _ _ _ _ _ origin.terminal
  refine ⟨ntt.1,?_,ntt.2.2,?_,terminal.1,terminal.2.2.2.2⟩
  · have length := congrArg List.length ordered
    simpa only [items,List.length_map,List.length_append,List.length_nil,List.length_zipIdx,List.length_zip,
      preparation.2.2.2.1,NativeGoldPbsParameters.publicSources,List.length_map,counts.1,counts.2.2.1,counts.2.2.2.1,Nat.min_self,Nat.zero_add] using length
  · intro receipt member
    rcases trace.receipts progress origin.opened receipt member with impossible | checked
    · cases impossible
    · exact checked.1
theorem initialized_zero {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory) (progress : Progress Memory)
    (computed : (run (program ctx batch single memory) world).run.1 = .verification work (.done progress)) :
    ∃ bound info, NativeGoldSingleZeroWire.begin work.ntt.parent (productShape ctx.evaluations) ctx.proof.product = .ok (bound,info) ∧
      ∃ (geometry : NativeGoldPackedZeroDimensions.Geometry (NativeGoldSingleZeroVerifier.statement (productShape ctx.evaluations))
        (NativeGoldSingleZeroVerifier.certificate ctx.proof.product)) (first : NativeGoldCoefficientsQuery.Pair),
        NativeGoldPackedZeroReturned.Contract geometry work.machine.inner first [work.claim] := by
  have origin := program_origin ctx batch single memory world work (.done progress) computed
  have finished := origin.finished
  rw [origin.machine] at finished
  obtain ⟨bound,info,began,geometry,first,contract,_⟩ := NativeGoldSingleZeroReturned.returned _ _ _ _ world [work.claim] finished
  exact ⟨bound,info,began,geometry,first,by simpa only [origin.machine] using contract⟩

theorem initialized_ntt_openings {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory) (progress : Progress Memory)
    (computed : (run (program ctx batch single memory) world).run.1 = .verification work (.done progress)) :
    ∀ receipt ∈ work.ntt.receipts, receipt.completion.receipts.length = 2 := by
  have checked := (initialized ctx batch single memory world work progress computed).2.2.1
  intro receipt member
  exact NativeGoldNttRelationProgram.initialized_two _ batch receipt.memory world receipt.work receipt.completion (checked receipt member)
theorem initialized_equalities {Memory : Type} (ctx : Context) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work Memory) (progress : Progress Memory)
    (computed : (run (program ctx batch single memory) world).run.1 = .verification work (.done progress)) :
    ∃ draw points, NativeGoldSingleEqualityData.Facts world work.ntt.parent (productShape ctx.evaluations) work.machine.inner draw points := by
  have origin := program_origin ctx batch single memory world work (.done progress) computed
  have finished := origin.finished
  rw [origin.machine] at finished
  simpa only [origin.machine] using NativeGoldSingleEqualityData.initialized _ _ _ _ world [work.claim] finished

end
end FormalProof4FHE.HasteBoots.NativeGoldMonomialProgram
