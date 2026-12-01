module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearProgram
public import FormalProof4FHE.HasteBoots.NativeGoldRadixProgram
public import FormalProof4FHE.HasteBoots.SingleOpeningAvailability
@[expose] public section

/-! Every original linear source index has its literal sequential PCS receipt,
raw received row and opening. Equal roots retain separate occurrences. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts
open NativeGoldLinearProgram (Context Prepared)
open NativeGoldRelationOpenings (Receipt Progress Call Checked)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

structure Record {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (world : World) (work : Prepared) (progress : Progress Memory) (index : Fin ctx.sources.val.length) where
  receipt : Receipt Memory
  atReceipt : progress.receipts[index.val]? = some receipt
  member : receipt ∈ progress.receipts
  ordinal : receipt.call.index = index.val
  source : ctx.sources.val[index.val]? = some receipt.call.source
  value : ctx.proof.values.val[index.val]? = some receipt.call.value
  opening : ctx.proof.openings.val[index.val]? = some receipt.call.opening
  query : receipt.call.query = work.query
  checked : Checked ctx.tables ctx.fieldFuel choose ctx.workerFuel world receipt

theorem record {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (index : Fin ctx.sources.val.length) : Nonempty (Record ctx choose world work progress index) := by
  have facts := NativeGoldLinearProgram.initialized ctx choose memory world work progress computed
  have count := NativeGoldLinearProgram.initialized_count ctx choose memory world work progress computed
  let receipt := progress.receipts.get ⟨index.val,by rw [count]; exact index.isLt⟩
  have atReceipt : progress.receipts[index.val]? = some receipt := List.getElem?_eq_getElem _
  have inside : index.val < (NativeGoldLinearProgram.items ctx).length := by
    simpa only [NativeGoldLinearProgram.items,List.length_zip,facts.counts.1,facts.counts.2,Nat.min_self] using index.isLt
  have callAt := congrArg (fun calls : List Call => calls[index.val]?) facts.calls
  simp only [List.getElem?_map,atReceipt,Option.map_some] at callAt
  have zippedAt : ((NativeGoldLinearProgram.items ctx).zipIdx 0)[index.val]? =
      some (((NativeGoldLinearProgram.items ctx).zipIdx 0)[index.val]'(by simpa only [List.length_zipIdx] using inside)) :=
    List.getElem?_eq_getElem _
  rw [zippedAt,Option.map_some] at callAt
  have same := Option.some.inj callAt
  simp only [List.getElem_zipIdx,NativeGoldLinearProgram.items,List.getElem_zip,Nat.zero_add] at same
  refine ⟨⟨receipt,atReceipt,List.mem_of_getElem? atReceipt,congrArg Call.index same,?_,?_,?_,congrArg Call.query same,
    facts.receipts receipt (List.mem_of_getElem? atReceipt)⟩⟩
  · rw [congrArg Call.source same]
    exact List.getElem?_eq_getElem index.isLt
  · rw [congrArg Call.value same]
    exact List.getElem?_eq_getElem (by rw [facts.counts.2]; exact index.isLt)
  · rw [congrArg Call.opening same]
    exact List.getElem?_eq_getElem (by rw [facts.counts.1]; exact index.isLt)

/-- A receipt recovered from the verifier's trace carries the source,
value, and query at its own ordinal. -/
theorem member_data {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (receipt : Receipt Memory) (member : receipt ∈ progress.receipts) :
    ctx.sources.val[receipt.call.index]? = some receipt.call.source ∧
      ctx.proof.values.val[receipt.call.index]? = some receipt.call.value ∧
      receipt.call.query.models = work.compression.pairs := by
  obtain ⟨n, inside, atIndex⟩ := List.getElem_of_mem member
  have count := NativeGoldLinearProgram.initialized_count ctx choose memory world work progress computed
  let index : Fin ctx.sources.val.length := ⟨n, count ▸ inside⟩
  obtain ⟨record⟩ := record ctx choose memory world work progress computed index
  have present : progress.receipts[index.val]? = some receipt := by
    change progress.receipts[n]? = some receipt
    rw [List.getElem?_eq_getElem inside, atIndex]
  have same := Option.some.inj (record.atReceipt.symm.trans present)
  have ordinal := record.ordinal
  rw [same] at ordinal
  have facts := NativeGoldLinearProgram.initialized ctx choose memory world work progress computed
  refine ⟨?_, ?_, ?_⟩
  · rw [ordinal, ← same]
    exact record.source
  · rw [ordinal, ← same]
    exact record.value
  · rw [← same, record.query]
    exact facts.query

theorem openings_log {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress)) :
    (run (NativeGoldLinearProgram.openings ctx work choose memory) world).run.2.Sublist
      (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2 := by
  have actual := NativeGoldLinearProgram.program_origin ctx choose memory world work (.done progress) computed
  simp only [NativeGoldLinearProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,actual.1,
    NativeGoldLinearProgram.afterQuery,actual.2.1,actual.2.2.1,actual.2.2.2.1,actual.2.2.2.2.1,
    ite_true,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)

theorem accepted {Memory : Type} (ctx : Context) (choose : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Prepared) (progress : Progress Memory)
    (computed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    {index : Fin ctx.sources.val.length} (record : Record ctx choose world work progress index)
    (framed : SingleOpeningAvailability.Framed (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before))
    (history : List NativeTranscript.Observation)
    (observed : (run (NativeGoldLinearProgram.program ctx choose memory) world).run.2.Sublist history) :
    SingleOpeningAvailability.Accepted world history (record.receipt.call.context ctx.tables ctx.fieldFuel record.receipt.before)
      choose ctx.workerFuel record.receipt.memory record.receipt.work := by
  have actual := NativeGoldLinearProgram.program_origin ctx choose memory world work (.done progress) computed
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldLinearProgram.items ctx) ⟨work.compression.parent,memory,[]⟩ world
  have opened := trace.receipts progress actual.2.2.2.2.2 record.receipt record.member
  rcases opened with impossible | included
  · cases impossible
  · exact ⟨framed,record.receipt.completion,record.receipt.after,record.checked.1,record.checked.2,
      included.2.trans ((openings_log ctx choose memory world work progress computed).trans observed)⟩

theorem radix_log {Memory : Type} (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory) (result : NativeGoldLookupVerification.Outcome Memory)
    (computed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result) :
    (run (NativeGoldLinearProgram.program (NativeGoldRadixProgram.linearContext ctx reached.assembly reached.relations) single memory) world).run.2.Sublist
      (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.2 := by
  have original := NativeGoldRadixProgram.program_origin ctx single batch memory world reached result computed
  simp only [NativeGoldRadixProgram.program,OracleProgram.run_bind,ObservationReplay.run_bind,original.1,
    NativeGoldRadixProgram.afterBinding,original.2.1,original.2.2.1,original.2.2.2.1,
    NativeGoldRadixProgram.afterLinear,original.2.2.2.2.1,run,CanonicalTranscriptSampler.run_pure,List.append_nil]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearReceipts
