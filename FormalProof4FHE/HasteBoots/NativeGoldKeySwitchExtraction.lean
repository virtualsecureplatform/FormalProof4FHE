module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchTables
public import FormalProof4FHE.HasteBoots.NativeGoldMonomialWire
public import FormalProof4FHE.HasteBoots.NativeGoldSingleEqualityData
@[expose] public section

/-! Original output extraction: two computed public tables, single ZeroCheck,
native terminal equation, and one single PCS opening of coefficient root d.
No terminal-values frame or independent output relation is supplied. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
open NativeGoldKeySwitchWire (Input)
open NativeGoldPackedFold (Table)
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedZeroVerifier (Subclaim)
open NativeLookupRequestWire (Row)
open NativeGoldPcsWire (Query)
open NativeGoldRelationOpenings (Result Progress)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context where
  input : Input
  tables : NativeGoldBlockCode.Tables
  parent : Transcript
  digits : NativeUsizeMessage.Usize
  zeroFuel : ℕ
  fieldFuel : ℕ
  workerFuel : ℕ
def shape (ctx : Context) := NativeGoldMonomialWire.productShape (ctx.input.parameters 0)
structure Terminal where
  mask : Row
  target : Row
  query : Query
  source : NativeSharedLookupParent.Oracle NativeGoldBlockCode.Stored
def factors (ctx : Context) (terminal : Terminal) : List Row := [ctx.input.proof.extraction.value,terminal.mask,terminal.target]
def prepare (ctx : Context) (tables : Table × Table) (claim : Subclaim) : Option Terminal :=
  (NativeGoldPackedFold.evaluate tables.1 claim.query).bind (fun mask =>
    (NativeGoldPackedFold.evaluate tables.2 claim.query).bind (fun target =>
      (NativeGoldNttRelationData.vector mask).bind (fun mask =>
        (NativeGoldNttRelationData.vector target).bind (fun target =>
          if NativeGoldPackedTerminal.check (shape ctx) claim [ctx.input.proof.extraction.value,mask,target] then
            (NativeGoldPcsWire.fromPairs claim.query).bind (fun query =>
              (ctx.input.proof.coefficients.val[ctx.digits.val]?).map (fun root => ⟨mask,target,query,⟨ctx.input.parameters 0,root⟩⟩))
          else none))))
structure Work where
  tables : Table × Table
  machine : Machine
  claim : Subclaim
  terminal : Terminal
def items (ctx : Context) (work : Work) : List NativeGoldRelationOpenings.Item :=
  [((work.terminal.source,ctx.input.proof.extraction.value),ctx.input.proof.extraction.opening)]
def openings {Memory : Type} (ctx : Context) (work : Work) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) :=
  NativeGoldRelationOpenings.loop ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0 (items ctx work)
    ⟨work.machine.inner.state.transcript,memory,[]⟩
inductive Outcome (Memory : Type) where
  | tablesUnavailable
  | algebraSuspended (tables : Table × Table) (machine : Machine)
  | algebraRejected (tables : Table × Table) (machine : Machine)
  | terminalRejected (tables : Table × Table) (machine : Machine)
  | verification (work : Work) (result : Result Memory)
def afterZero {Memory : Type} (ctx : Context) (tables : Table × Table) (machine : Machine)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  match machine.inner.control with
  | .ready _ | .sampling _ _ => .pure (.algebraSuspended tables machine)
  | .failed _ => .pure (.algebraRejected tables machine)
  | .finished [claim] => match prepare ctx tables claim with
      | none => .pure (.terminalRejected tables machine)
      | some terminal =>
          let work : Work := ⟨tables,machine,claim,terminal⟩
          bind (openings ctx work single memory) (fun result => .pure (.verification work result))
  | .finished _ => .pure (.algebraRejected tables machine)
def program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  match NativeGoldKeySwitchTables.extraction ctx.input with
  | none => .pure .tablesUnavailable
  | some tables => bind (NativeGoldSingleZeroVerifier.steps (shape ctx) ctx.input.proof.extraction.zero ctx.zeroFuel
      (NativeGoldSingleZeroVerifier.initial ctx.parent (shape ctx) ctx.input.proof.extraction.zero))
        (fun machine => afterZero ctx tables machine single memory)

theorem prepare_spec (ctx : Context) (tables : Table × Table) (claim : Subclaim) (terminal : Terminal)
    (computed : prepare ctx tables claim = some terminal) :
    NativeGoldPackedFold.evaluate tables.1 claim.query = some terminal.mask.val ∧
      NativeGoldPackedFold.evaluate tables.2 claim.query = some terminal.target.val ∧
      NativeGoldPackedTerminal.check (shape ctx) claim (factors ctx terminal) = true ∧ terminal.query.models = claim.query ∧
      terminal.source.parameters = ctx.input.parameters 0 ∧ ctx.input.proof.coefficients.val[ctx.digits.val]? = some terminal.source.root := by
  obtain ⟨mask,maskAt,rest⟩ := Option.bind_eq_some_iff.mp computed
  obtain ⟨target,targetAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨packedMask,packedMaskAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨packedTarget,packedTargetAt,rest⟩ := Option.bind_eq_some_iff.mp rest
  split at rest
  · rename_i checked
    obtain ⟨query,queryAt,rest⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨root,rootAt,same⟩ := Option.map_eq_some_iff.mp rest
    cases same
    exact ⟨by rw [NativeGoldNttRelationData.vector_spec _ _ packedMaskAt]; exact maskAt,
      by rw [NativeGoldNttRelationData.vector_spec _ _ packedTargetAt]; exact targetAt,
      checked,NativeGoldPcsWire.fromPairs_spec _ _ queryAt,rfl,rootAt⟩
  · cases rest
theorem after_origin {Memory : Type} (ctx : Context) (tables : Table × Table) (machine : Machine)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World) (work : Work) (result : Result Memory)
    (computed : (run (afterZero ctx tables machine single memory) world).run.1 = .verification work result) :
    work.tables = tables ∧ work.machine = machine ∧ machine.inner.control = .finished [work.claim] ∧
      prepare ctx tables work.claim = some work.terminal ∧ (run (openings ctx work single memory) world).run.1 = result := by
  unfold afterZero at computed
  split at computed
  · cases computed
  · cases computed
  · cases computed
  · rename_i claim finished
    cases terminalAt : prepare ctx tables claim with
    | none => simp only [terminalAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
    | some terminal =>
        simp only [terminalAt,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
        cases computed
        exact ⟨rfl,rfl,finished,terminalAt,rfl⟩
  · cases computed
structure Origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (result : Result Memory) : Prop where
  tables : NativeGoldKeySwitchTables.extraction ctx.input = some work.tables
  machine : work.machine = (NativeGoldSingleZeroVerifier.execute (shape ctx) ctx.input.proof.extraction.zero ctx.zeroFuel
    (NativeGoldSingleZeroVerifier.initial ctx.parent (shape ctx) ctx.input.proof.extraction.zero) world).1
  finished : work.machine.inner.control = .finished [work.claim]
  terminal : prepare ctx work.tables work.claim = some work.terminal
  opened : (run (openings ctx work single memory) world).run.1 = result
theorem program_origin {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (result : Result Memory)
    (computed : (run (program ctx single memory) world).run.1 = .verification work result) : Origin ctx single memory world work result := by
  unfold program at computed
  cases tablesAt : NativeGoldKeySwitchTables.extraction ctx.input with
  | none => simp only [tablesAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some tables =>
      simp only [tablesAt,OracleProgram.run_bind,ObservationReplay.run_bind,NativeGoldSingleZeroVerifier.run_steps] at computed
      have facts := after_origin ctx tables _ single memory world work result computed
      refine ⟨tablesAt.trans (congrArg some facts.1.symm),facts.2.1,?_,?_,facts.2.2.2.2⟩
      · rw [facts.2.1]; exact facts.2.2.1
      · simpa only [facts.1] using facts.2.2.2.1
/-- The extraction tables, returned ZeroCheck, terminal check and output
opening determine the final extraction outcome in both directions. -/
theorem program_verification_iff {Memory : Type}
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (result : Result Memory) :
    (run (program ctx single memory) world).run.1 = .verification work result ↔
      Origin ctx single memory world work result := by
  refine ⟨program_origin ctx single memory world work result, ?_⟩
  intro origin
  simp only [program, origin.tables, OracleProgram.run_bind, ObservationReplay.run_bind,
    NativeGoldSingleZeroVerifier.run_steps, ← origin.machine, afterZero, origin.finished,
    origin.terminal, run, CanonicalTranscriptSampler.run_pure, origin.opened]

theorem initialized {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx single memory) world).run.1 = .verification work (.done progress)) :
    progress.receipts.length = 1 ∧ NativeGoldPackedTerminal.check (shape ctx) work.claim (factors ctx work.terminal) = true ∧
      work.terminal.source.parameters = ctx.input.parameters 0 ∧ ctx.input.proof.coefficients.val[ctx.digits.val]? = some work.terminal.source.root ∧
      ∀ receipt ∈ progress.receipts, NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt := by
  have origin := program_origin ctx single memory world work (.done progress) computed
  have prepared := prepare_spec _ _ _ _ origin.terminal
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel 0 (items ctx work)
    ⟨work.machine.inner.state.transcript,memory,[]⟩ world
  have count := congrArg List.length (trace.done_calls progress origin.opened)
  refine ⟨by simpa only [items,List.length_map,List.length_append,List.length_cons,List.length_nil,List.length_zipIdx] using count,
    prepared.2.2.1,prepared.2.2.2.2.1,prepared.2.2.2.2.2,?_⟩
  intro receipt member
  rcases trace.receipts progress origin.opened receipt member with impossible | checked
  · cases impossible
  · exact checked.1
/-- Completion identifies the sole original call, including its query, root,
claimed row and proof, and retains its observations in the extraction run. -/
theorem initialized_opening_receipt {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ receipt : NativeGoldRelationOpenings.Receipt Memory, progress.receipts = [receipt] ∧
      receipt.call = ⟨0, work.terminal.source, work.terminal.query, ctx.input.proof.extraction.value,
        ctx.input.proof.extraction.opening⟩ ∧
      NativeGoldRelationOpenings.Checked ctx.tables ctx.fieldFuel single ctx.workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)
        single ctx.workerFuel receipt.memory) world).run.2.Sublist (run (program ctx single memory) world).run.2 := by
  have origin := program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.terminal.query ctx.fieldFuel single ctx.workerFuel
    0 (items ctx work) ⟨work.machine.inner.state.transcript,memory,[]⟩ world
  have calls := trace.done_calls progress origin.opened
  change progress.receipts.map NativeGoldRelationOpenings.Receipt.call = [_] at calls
  obtain ⟨receipt, listEq, callEq⟩ := List.map_eq_singleton_iff.mp calls
  refine ⟨receipt, listEq, callEq, ?_⟩
  rcases trace.receipts progress origin.opened receipt (by simp [listEq]) with old | ⟨checked, observed⟩
  · cases old
  refine ⟨checked, observed.trans ?_⟩
  change (run (openings ctx work single memory) world).run.2.Sublist _
  rw [program, origin.tables, OracleProgram.run_bind, ObservationReplay.run_bind,
    NativeGoldSingleZeroVerifier.run_steps, ← origin.machine]
  apply List.Sublist.trans _ (List.sublist_append_right _ _)
  have finished := origin.finished
  have terminal := origin.terminal
  simp only [afterZero,finished,terminal,OracleProgram.run_bind,ObservationReplay.run_bind,
    run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact List.Sublist.refl _

theorem initialized_equalities {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Work) (progress : Progress Memory)
    (computed : (run (program ctx single memory) world).run.1 = .verification work (.done progress)) :
    ∃ draw points, NativeGoldSingleEqualityData.Facts world ctx.parent (shape ctx) work.machine.inner draw points := by
  have origin := program_origin ctx single memory world work (.done progress) computed
  have finished := origin.finished
  rw [origin.machine] at finished
  simpa only [origin.machine] using NativeGoldSingleEqualityData.initialized _ _ _ _ world [work.claim] finished

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchExtraction
