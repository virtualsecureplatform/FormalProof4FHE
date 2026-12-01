module
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationOpenings
@[expose] public section

/-! Canonical NTT verification through both native batch PCS calls. All
queries and values are computed from the actual folded proof rows and
completed challenges. Initialization assumes only the actual execution;
local-transform and authentication receipts are derived in the same world. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
open NativeGoldNttRelationWire (Shape Proof)
open NativeGoldNttRelationSampling (Prepared)
open NativeGoldNttRelationOpenings (Progress Result Item Receipt Checked)
open NativeGoldBlockCode (Tables Stored)
open NativeSharedLookupParent (Oracle)
open NativeTranscript (Transcript)
open InputIndexedOracle (World)
open OracleProgram (Program bind run)
noncomputable section

structure Context where
  tables : Tables
  parent : Transcript
  shape : Shape
  coefficients : Oracle Stored
  evaluations : Oracle Stored
  proof : Proof
  fieldFuel : ℕ
  workerFuel : ℕ
def sampling (ctx : Context) := NativeGoldNttRelationSampling.program ctx.tables ctx.parent ctx.shape
  ctx.coefficients ctx.evaluations ctx.proof ctx.fieldFuel
def items (ctx : Context) (work : Prepared) : List Item :=
  [((ctx.coefficients,work.obligations.coefficients),ctx.proof.coefficientOpening),
   ((ctx.evaluations,work.obligations.evaluations),ctx.proof.evaluationOpening)]
def openings {Memory : Type} (ctx : Context) (work : Prepared) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) : Program (Result Memory) :=
  NativeGoldNttRelationOpenings.loop ctx.tables work.obligations.queries ctx.fieldFuel choose ctx.workerFuel 0
    (items ctx work) ⟨work.compression.parent,memory,[]⟩
inductive Outcome (Memory : Type) where
  | sampling (result : NativeGoldNttRelationSampling.Outcome)
  | verification (work : Prepared) (result : Result Memory)
def program {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) :
    Program (Outcome Memory) :=
  bind (sampling ctx) (fun sampled => match sampled with
    | .prepared work => bind (openings ctx work choose memory) (fun result => .pure (.verification work result))
    | prior => .pure (.sampling prior))

structure Origin {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (result : Result Memory) : Prop where
  sampled : (run (sampling ctx) world).run.1 = .prepared work
  opened : (run (openings ctx work choose memory) world).run.1 = result
  log : (run (program ctx choose memory) world).run.2 = (run (sampling ctx) world).run.2 ++
    (run (openings ctx work choose memory) world).run.2

theorem program_origin {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (result : Result Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work result) : Origin ctx choose memory world work result := by
  simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind] at computed
  cases sampled : (run (sampling ctx) world).run.1 <;>
    simp only [sampled,OracleProgram.run_bind,ObservationReplay.run_bind,run,CanonicalTranscriptSampler.run_pure] at computed <;>
    try cases computed
  exact ⟨sampled,rfl,by simp only [program,OracleProgram.run_bind,ObservationReplay.run_bind,sampled,run,CanonicalTranscriptSampler.run_pure,List.append_nil]⟩

structure Facts {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory) : Prop where
  origin : Origin ctx choose memory world work (.done progress)
  binding : (run (NativeGoldNttRelationWire.binding ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations) world).run.1 = some work.bound
  rowRequest : NativeGoldNttRelationSampling.rowRequest ctx.shape work.bound = some work.rows.request
  rows : (run (NativeGoldNttRelationSampling.sample ctx.fieldFuel work.rows.request) world).run.1 = .finished work.rows.state work.rows.after
  rowCount : work.rows.state.values.length = ctx.shape.width.val*NativeGoldNttRelationWire.rowVariables ctx.shape
  compressionCount : work.compression.entries.length = NativeGoldNttRelationWire.coefficientVariables ctx.shape
  compression : ∀ entry ∈ work.compression.entries, NativeGoldNttRelationSampling.Checked ctx.fieldFuel world entry
  compressionRequests : ∀ entry ∈ work.compression.entries,
    entry.1.request.label = NativeTranscript.utf8 "packed NTT coefficient compression" ∧ entry.1.request.count = ctx.shape.width
  folded : NativeGoldNttRelationData.check ctx.tables ctx.shape ctx.proof = true
  obligations : NativeGoldNttRelationData.prepare ctx.shape ctx.proof work.points work.compression.pairs = some work.obligations
  calls : progress.receipts.map Receipt.call =
    [⟨0,ctx.coefficients,work.obligations.queries,work.obligations.coefficients,ctx.proof.coefficientOpening⟩,
     ⟨1,ctx.evaluations,work.obligations.queries,work.obligations.evaluations,ctx.proof.evaluationOpening⟩]
  receipts : ∀ receipt ∈ progress.receipts, Checked ctx.tables ctx.fieldFuel choose ctx.workerFuel world receipt
  observed : ∀ receipt ∈ progress.receipts,
    (run (NativeGoldBatchPcsProgram.program (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) choose ctx.workerFuel receipt.memory) world).run.2.Sublist
      (run (program ctx choose memory) world).run.2

theorem initialized {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work (.done progress)) :
    Facts ctx choose memory world work progress := by
  have origin := program_origin ctx choose memory world work (.done progress) computed
  have sampled := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations ctx.proof
    ctx.fieldFuel world work origin.sampled
  have samplingFacts := NativeGoldNttRelationSampling.initialized ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations ctx.proof
    ctx.fieldFuel world work origin.sampled
  have trace := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries ctx.fieldFuel choose ctx.workerFuel 0
    (items ctx work) ⟨work.compression.parent,memory,[]⟩ world
  have ordered := trace.done_calls progress origin.opened
  have receipts := trace.receipts progress origin.opened
  have requests := NativeGoldNttRelationSampling.initialized_requests ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations ctx.proof
    ctx.fieldFuel world work origin.sampled
  refine ⟨origin,sampled.1,sampled.2.1,sampled.2.2.1,samplingFacts.2.2.2,samplingFacts.1,samplingFacts.2.1,requests,
    sampled.2.2.2.2.1,sampled.2.2.2.2.2.2,?_,?_,?_⟩
  · simpa only [items,List.map_nil,List.nil_append,List.zipIdx_cons,List.zipIdx_nil,List.map_cons,List.map_nil] using ordered
  · intro receipt member
    rcases receipts receipt member with impossible | checked
    · cases impossible
    · exact checked.1
  · intro receipt member
    rcases receipts receipt member with impossible | checked
    · cases impossible
    · rw [origin.log]
      exact checked.2.trans (List.sublist_append_right _ _)

theorem initialized_two {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory)
    (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (program ctx choose memory) world).run.1 = .verification work (.done progress)) : progress.receipts.length = 2 := by
  have count := congrArg List.length (initialized ctx choose memory world work progress computed).calls
  simpa only [List.length_map,List.length_cons,List.length_nil] using count

end
end FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
