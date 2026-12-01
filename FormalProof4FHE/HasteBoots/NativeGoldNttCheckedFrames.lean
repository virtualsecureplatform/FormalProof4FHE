module
public import FormalProof4FHE.HasteBoots.NativeGoldBatchCheckedFrames
public import FormalProof4FHE.HasteBoots.NativeGoldNttRelationProgram
@[expose] public section

/-! The actual NTT preparation fixes its batch query count to the sampled row
width. Its ordered batch calls preserve transcript ancestry under the original
small source parameters, without a received-message domain premise. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames
open NativeGoldNttRelationProgram (Context)
open NativeGoldNttRelationSampling (Prepared)
open NativeGoldNttRelationOpenings (Item Call Progress Result Trace Receipt)
open NativeGoldBlockCode (Tables)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem query_count {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (result : Result Memory)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work result) :
    work.obligations.queries.val.length = ctx.shape.width.val := by
  have origin := NativeGoldNttRelationProgram.program_origin ctx choose memory world work result executed
  have sampled := NativeGoldNttRelationSampling.program_origin ctx.tables ctx.parent ctx.shape ctx.coefficients ctx.evaluations ctx.proof
    ctx.fieldFuel world work origin.sampled
  have points := NativeGoldNttRelationData.rowPoints_spec ctx.shape work.rows.values work.points sampled.2.2.2.1
  have prepared := NativeGoldNttRelationData.prepare_spec ctx.shape ctx.proof work.points work.compression.pairs work.obligations sampled.2.2.2.2.2.2
  exact prepared.1.length_eq.symm.trans points.2.2

private theorem trace_using {Memory : Type} {tables : Tables} {query : NativePrefixCodec.Vector NativeGoldPcsWire.Query}
    {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (count : query.val.length ≤ 2^21)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21)
    (relation : NativeTranscript.Transcript → NativeTranscript.Transcript → Prop)
    (refl : ∀ state, relation state state)
    (trans : ∀ {first middle last}, relation first middle → relation middle last → relation first last)
    (accept : ∀ ctx work (memory : Memory) (completion : NativeGoldBatchPcsProgram.Completion Memory work.jobs.length)
      (next : NativeTranscript.Transcript),
      (run (NativeGoldBatchPcsProgram.program ctx choose workerFuel memory) world).run.1 = .completed work completion →
      completion.status = .accepted next → ctx.parameters.width.val ≤ 4 → ctx.parameters.numVariables.val ≤ 21 →
      ctx.queries.val.length ≤ 2^21 → relation ctx.parent next) :
    ∀ after, result = .done after → relation before.parent after.parent := by
  induction trace with
  | done index before => intro after same; cases same; exact refl _
  | stopped => intro after impossible; cases impossible
  | passed index item rest before after outcome log result later executed advanced tail ih =>
    intro final same
    obtain ⟨work,completion,next,sameOutcome,accepted,sameAfter⟩ :=
      NativeGoldNttRelationOpenings.advance_spec before _ outcome after advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have bounds := small item (by simp)
    have extension := accept
      ((⟨index,item.1.1,query,item.1.2,item.2⟩ : Call).context tables fieldFuel before.parent)
      work before.memory completion next completed accepted bounds.1 bounds.2 count
    have afterExtension : relation before.parent after.parent := by rw [sameAfter]; exact extension
    exact trans afterExtension (ih (fun value member => small value (List.mem_cons_of_mem item member)) final same)

theorem trace_extension {Memory : Type} {tables : Tables} {query : NativePrefixCodec.Vector NativeGoldPcsWire.Query}
    {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (count : query.val.length ≤ 2^21)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) :
    ∀ after, result = .done after → Extends before.parent after.parent :=
  trace_using trace count small Extends Extends.refl Extends.trans
    (fun ctx work memory completion next executed accepted width arity queries =>
      NativeGoldBatchCheckedFrames.accepted_extension ctx choose workerFuel memory world work completion
        executed next accepted width arity queries)

theorem trace_avoiding {Memory : Type} {tables : Tables} {query : NativePrefixCodec.Vector NativeGoldPcsWire.Query}
    {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List Item} {before : Progress Memory} {result : Result Memory} {log : List NativeTranscript.Observation}
    (trace : Trace tables query fieldFuel choose workerFuel world index items before result log)
    (count : query.val.length ≤ 2^21)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (safe : NativeGoldBatchTranscriptExtension.Marker marker) :
    ∀ after, result = .done after → NativeTranscriptFraming.AvoidingExtension marker before.parent after.parent :=
  trace_using trace count small (NativeTranscriptFraming.AvoidingExtension marker)
    (fun _ => ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩)
    NativeTranscriptFraming.AvoidingExtension.trans
    (fun ctx work memory completion next executed accepted width arity queries =>
      NativeGoldBatchCheckedFrames.accepted_avoiding ctx choose workerFuel memory world work completion
        executed next accepted width arity queries marker safe)

theorem program_extension {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (rows : ctx.shape.width.val ≤ 2^21)
    (coefficients : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (evaluations : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21) :
    Extends work.compression.parent progress.parent := by
  have origin := NativeGoldNttRelationProgram.program_origin ctx choose memory world work (.done progress) executed
  have actual := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldNttRelationProgram.items ctx work) ⟨work.compression.parent,memory,[]⟩ world
  have small : ∀ item ∈ NativeGoldNttRelationProgram.items ctx work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    simp only [NativeGoldNttRelationProgram.items,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact coefficients
    · exact evaluations
  have bounded := (query_count ctx choose memory world work (.done progress) executed).le.trans rows
  exact trace_extension actual bounded small progress origin.opened

theorem program_avoiding {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (rows : ctx.shape.width.val ≤ 2^21)
    (coefficients : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (evaluations : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21)
    (marker : TranscriptFrame.Frame) (safe : NativeGoldBatchTranscriptExtension.Marker marker) :
    NativeTranscriptFraming.AvoidingExtension marker work.compression.parent progress.parent := by
  have origin := NativeGoldNttRelationProgram.program_origin ctx choose memory world work (.done progress) executed
  have actual := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldNttRelationProgram.items ctx work) ⟨work.compression.parent,memory,[]⟩ world
  have small : ∀ item ∈ NativeGoldNttRelationProgram.items ctx work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    simp only [NativeGoldNttRelationProgram.items,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact coefficients
    · exact evaluations
  have bounded := (query_count ctx choose memory world work (.done progress) executed).le.trans rows
  exact trace_avoiding actual bounded small marker safe progress origin.opened

theorem receipt_domain {Memory : Type} (ctx : Context) (choose : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (rows : ctx.shape.width.val ≤ 2^21)
    (coefficients : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (evaluations : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21)
    (receipt : Receipt Memory) (member : receipt ∈ progress.receipts) :
    NativeGoldBatchTranscriptExtension.Domain (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) ∧
      Extends receipt.before receipt.after := by
  have facts := NativeGoldNttRelationProgram.initialized ctx choose memory world work progress executed
  have named : receipt.call ∈ progress.receipts.map Receipt.call := List.mem_map.mpr ⟨receipt,member,rfl⟩
  rw [facts.calls] at named
  simp only [List.mem_cons,List.not_mem_nil,or_false] at named
  have bounds : receipt.call.source.parameters.width.val ≤ 4 ∧ receipt.call.source.parameters.numVariables.val ≤ 21 := by
    rcases named with same | same
    · simpa only [same] using coefficients
    · simpa only [same] using evaluations
  have query : receipt.call.query = work.obligations.queries := by
    rcases named with same | same <;> exact congrArg Call.query same
  have count : receipt.call.query.val.length ≤ 2^21 := by
    rw [query,query_count ctx choose memory world work (.done progress) executed]
    exact rows
  have checked := facts.receipts receipt member
  have prefixAt := (NativeGoldBatchPcsProgram.completed_origin (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)
    choose ctx.workerFuel receipt.memory world receipt.work receipt.completion checked.1).prepared
  exact ⟨NativeGoldBatchCheckedFrames.prepared_domain _ world receipt.work prefixAt bounds.1 bounds.2 count,
    NativeGoldBatchCheckedFrames.accepted_extension _ choose ctx.workerFuel receipt.memory world receipt.work receipt.completion checked.1
      receipt.after checked.2 bounds.1 bounds.2 count⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldNttCheckedFrames
