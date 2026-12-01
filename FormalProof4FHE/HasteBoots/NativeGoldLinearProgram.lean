module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearSampling
@[expose] public section

/-! Canonical linear verification draws the whole common matrix query before
examining proof counts or lane identities. It then verifies each original
source with the single PCS API, retaining aliases and native call order. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearProgram
open NativeGoldLinearWire (Relations Proof Bound)
open NativeGoldNttRelationSampling (Compression)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativePrefixCodec (Vector)
open NativeGoldPcsWire (Query)
open NativeTranscript (Transcript)
open NativeGoldRelationOpenings (Item Progress Result Receipt Checked)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context where
  tables : Tables
  parent : Transcript
  sources : Vector (Oracle Stored)
  relations : Relations
  proof : Proof
  fieldFuel : ℕ
  workerFuel : ℕ
structure Prepared where
  bound : Bound
  compression : Compression
  query : Query
def queryProgram (ctx : Context) (bound : Bound) :=
  NativeGoldLinearSampling.compress bound.first.parameters.width ctx.fieldFuel bound.first.parameters.numVariables.val ⟨bound.parent,[]⟩
def items (ctx : Context) : List Item := (ctx.sources.val.zip ctx.proof.values.val).zip ctx.proof.openings.val
def openings {Memory : Type} (ctx : Context) (work : Prepared) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) :=
  NativeGoldRelationOpenings.loop ctx.tables work.query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx) ⟨work.compression.parent,memory,[]⟩
inductive Outcome (Memory : Type) where
  | bindingRejected
  | sampling (bound : Bound) (result : NativeGoldNttRelationSampling.Result)
  | queryUnavailable (bound : Bound) (progress : Compression)
  | countsRejected (work : Prepared)
  | identityRejected (work : Prepared)
  | verification (work : Prepared) (result : Result Memory)
def afterQuery {Memory : Type} (ctx : Context) (bound : Bound) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) :
    NativeGoldNttRelationSampling.Result → Program (Outcome Memory)
  | .done progress => match NativeGoldPcsWire.fromPairs progress.pairs with
      | none => .pure (.queryUnavailable bound progress)
      | some query =>
          let work : Prepared := ⟨bound,progress,query⟩
          if NativeGoldLinearWire.counts ctx.sources ctx.proof then
            if NativeGoldLinearWire.check bound.first.parameters.width ctx.relations ctx.proof then
              bind (openings ctx work choose memory) (fun result => .pure (.verification work result))
            else .pure (.identityRejected work)
          else .pure (.countsRejected work)
  | result => .pure (.sampling bound result)
def program {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) : Program (Outcome Memory) :=
  bind (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) (fun bound => match bound with
    | none => .pure .bindingRejected
    | some bound => bind (queryProgram ctx bound) (afterQuery ctx bound choose memory))

theorem after_origin {Memory : Type} (ctx : Context) (bound : Bound) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (sampled : NativeGoldNttRelationSampling.Result) (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (afterQuery ctx bound choose memory sampled) world).run.1 = .verification work result) :
    work.bound = bound ∧ sampled = .done work.compression ∧ NativeGoldPcsWire.fromPairs work.compression.pairs = some work.query ∧
      NativeGoldLinearWire.counts ctx.sources ctx.proof = true ∧
      NativeGoldLinearWire.check bound.first.parameters.width ctx.relations ctx.proof = true ∧
      (run (openings ctx work choose memory) world).run.1 = result := by
  cases sampled with
  | suspended _ _ _ _ => cases computed
  | invalid _ _ => cases computed
  | done progress =>
      unfold afterQuery at computed
      cases queryAt : NativeGoldPcsWire.fromPairs progress.pairs with
      | none => simp only [queryAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
      | some query =>
          simp only [queryAt] at computed
          split at computed
          · rename_i counts
            split at computed
            · rename_i checked
              simp only [OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed
              cases computed
              exact ⟨rfl,rfl,queryAt,counts,checked,rfl⟩
            · cases computed
          · cases computed

theorem program_origin {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work result) :
    (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 = some work.bound ∧
      (run (queryProgram ctx work.bound) world).run.1 = .done work.compression ∧
      NativeGoldPcsWire.fromPairs work.compression.pairs = some work.query ∧
      NativeGoldLinearWire.counts ctx.sources ctx.proof = true ∧
      NativeGoldLinearWire.check work.bound.first.parameters.width ctx.relations ctx.proof = true ∧
      (run (openings ctx work choose memory) world).run.1 = result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases boundAt : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 with
  | none => simp only [boundAt,run,CanonicalTranscriptSampler.run_pure] at computed; cases computed
  | some bound =>
      simp only [boundAt,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
      have facts := after_origin ctx bound choose memory _ world work result computed
      exact ⟨congrArg some facts.1.symm,by simpa only [facts.1] using facts.2⟩

structure Facts {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory) : Prop where
  binding : (run (NativeGoldLinearWire.binding ctx.parent ctx.sources ctx.relations) world).run.1 = some work.bound
  sampled : (run (queryProgram ctx work.bound) world).run.1 = .done work.compression
  query : work.query.models = work.compression.pairs
  counts : ctx.proof.openings.val.length = ctx.sources.val.length ∧ ctx.proof.values.val.length = ctx.sources.val.length
  check : NativeGoldLinearWire.check work.bound.first.parameters.width ctx.relations ctx.proof = true
  draws : work.compression.entries.length = work.bound.first.parameters.numVariables.val
  checked : ∀ entry ∈ work.compression.entries, NativeGoldNttRelationSampling.Checked ctx.fieldFuel world entry
  requests : ∀ entry ∈ work.compression.entries,
    entry.1.request.label = NativeTranscript.utf8 "packed linear independent challenges" ∧ entry.1.request.count = work.bound.first.parameters.width
  calls : progress.receipts.map Receipt.call = ((items ctx).zipIdx 0).map
    (fun entry => (⟨entry.2,entry.1.1.1,work.query,entry.1.1.2,entry.1.2⟩ : NativeGoldRelationOpenings.Call))
  receipts : ∀ receipt ∈ progress.receipts, Checked ctx.tables ctx.fieldFuel choose ctx.workerFuel world receipt

theorem initialized {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work (.done progress)) : Facts ctx choose memory world work progress := by
  have origin := program_origin ctx choose memory world work (.done progress) computed
  have trace := NativeGoldLinearSampling.compress_trace work.bound.first.parameters.width ctx.fieldFuel
    work.bound.first.parameters.numVariables.val ⟨work.bound.parent,[]⟩ world
  have draws := trace.completed work.compression origin.2.1
  have requests := trace.requests work.compression origin.2.1
  have opened := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel choose ctx.workerFuel 0 (items ctx)
    ⟨work.compression.parent,memory,[]⟩ world
  refine ⟨origin.1,origin.2.1,NativeGoldPcsWire.fromPairs_spec _ _ origin.2.2.1,
    NativeGoldLinearWire.counts_spec _ _ origin.2.2.2.1,origin.2.2.2.2.1,by simpa using draws.1,?_,?_,?_,?_⟩
  · intro entry member
    rcases draws.2 entry member with impossible | checked
    · cases impossible
    · exact checked
  · intro entry member
    rcases requests entry member with impossible | requested
    · cases impossible
    · exact requested
  · simpa only [List.map_nil,List.nil_append] using opened.done_calls progress origin.2.2.2.2.2
  · intro receipt member
    rcases opened.receipts progress origin.2.2.2.2.2 receipt member with impossible | checked
    · cases impossible
    · exact checked.1

theorem initialized_count {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work (.done progress)) : progress.receipts.length = ctx.sources.val.length := by
  have facts := initialized ctx choose memory world work progress computed
  have count := congrArg List.length facts.calls
  simpa only [items,List.length_map,List.length_zipIdx,List.length_zip,facts.counts.1,facts.counts.2,Nat.min_self] using count

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearProgram
