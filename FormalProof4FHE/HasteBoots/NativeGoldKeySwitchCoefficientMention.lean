module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchBindingTail
public import FormalProof4FHE.HasteBoots.NativeGoldBatchRootMentions
public import FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
import all Init.Data.String.Defs
@[expose] public section

/-! The coefficient batch opening of an NTT link of the final key switch
writes a batched row-code binding frame naming its context digest and root.
That frame stays in every later transcript of the same execution, so the
source key is a direct mention of the parent entering the extraction.

Claimed: this deterministic mention for accepted native executions with a
framed entry parent under the stated size bounds. Not claimed: any probability
bound, authentication of the root, or a statement about rejected runs. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCoefficientMention
open NativeGoldKeySwitchProgram (Product Reached)
open NativeGoldBlockCode (description)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

/-- A prepared batch opening on a framed parent mentions its source key. -/
theorem batch_mention (ctx : NativeGoldBatchPcsProgram.Context) (world : World) (work : NativeGoldBatchPcsProgram.Prepared)
    (executed : (run (NativeGoldBatchPcsProgram.prepareProgram ctx) world).run.1 = .prepared work)
    (domain : NativeGoldBatchTranscriptExtension.Domain ctx) (framed : Framed ctx.parent) :
    ∃ context, (run (NativeBrakedownContext.context description.row ctx.parameters) world).run.1 = some context ∧
      (context,ctx.root) ∈ NativeParentLedger.direct work.sample.transcript.input := by
  obtain ⟨geometry,binding,state,weights,sample,planRoot,test,evaluations,jobs,prior,_,_,_,_,rfl⟩ :=
    NativeGoldBatchPcsProgram.prepared_origin ctx world work executed
  obtain ⟨next,prelude,_,drawn,_⟩ := NativeGoldBatchColumns.columns_origin description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values
    ctx.opening ctx.fieldFuel world geometry binding state weights sample prior
  obtain ⟨_,bound,_,sampled⟩ := NativeGoldBatchPrelude.sampling_origin description ctx.parameters ctx.parent ctx.root ctx.queries ctx.values
    ctx.opening ctx.fieldFuel world geometry binding (.finished state next) prelude
  obtain ⟨_,context,hashed,same,_⟩ := NativeGoldBatchBinding.bound_origin description.row ctx.parameters ctx.parent ctx.root ctx.queries ctx.values world binding bound
  refine ⟨context,hashed,?_⟩
  have parentAt : binding.parent = NativeGoldBatchBinding.appendBound ctx.parent context ctx.root ctx.queries ctx.values :=
    congrArg NativeGoldBatchBinding.Bound.parent same
  have collect := NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus
    ctx.fieldFuel binding.parent .vector NativeGoldBatchPrelude.randomLabel geometry.randomCount world (by decide +kernel) state next sampled
  have responses := NativeGoldBatchTranscriptExtension.bind_responses next ctx.opening domain.2
  have index := NativePrimeIndexExtension.index_accepted _ NativeGoldBatchColumns.label
    (description.row.blocks ctx.parameters.code) ctx.parameters.queries world sample (by decide +kernel) drawn
  have later : Extends binding.parent sample.transcript := collect.trans (responses.trans index)
  obtain ⟨before,bytes,valid⟩ := framed
  have frameValid : ∀ frame ∈ before ++ [⟨1,utf8 "mw batched row-code v1",
      NativeGoldBatchBinding.payload context ctx.root ctx.queries ctx.values⟩], TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | new
    · exact valid frame old
    · cases List.mem_singleton.mp new
      simpa only [NativeGoldBatchExposure.frame,← NativeGoldBatchRootMentions.payload_encode] using
        NativeGoldBatchReadExposure.frame_valid context ctx.root ctx.queries ctx.values domain.1
  obtain ⟨found,parsed,member⟩ := NativeGoldBatchRootMentions.raw_complete ctx.parent before bytes context ctx.root
    ctx.queries ctx.values frameValid
  have boundFramed : Framed binding.parent := by
    rw [parentAt]
    exact ⟨_,NativeGoldBatchRootMentions.frames ctx.parent before bytes context ctx.root ctx.queries ctx.values,frameValid⟩
  have direct : (context,ctx.root) ∈ NativeParentLedger.direct binding.parent.input := by
    rw [parentAt]
    change _ ∈ (NativeRootInputView.raw _).getD []
    rw [parsed]
    exact member
  exact (NativeRootExtensionMentions.direct boundFramed later).subset direct

/-- Later batch openings of the same NTT link extend each accepted parent. -/
theorem openings_after {Memory : Type} {tables : NativeGoldBlockCode.Tables} {query : NativePrefixCodec.Vector NativeGoldPcsWire.Query}
    {fieldFuel : ℕ} {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List NativeGoldNttRelationOpenings.Item} {before : NativeGoldNttRelationOpenings.Progress Memory}
    {result : NativeGoldNttRelationOpenings.Result Memory} {log : List NativeTranscript.Observation}
    (trace : NativeGoldNttRelationOpenings.Trace tables query fieldFuel choose workerFuel world index items before result log)
    (count : query.val.length ≤ 2^21)
    (small : ∀ item ∈ items, item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) :
    ∀ after, result = .done after → ∀ receipt ∈ after.receipts, receipt ∉ before.receipts →
      Extends receipt.after after.parent := by
  induction trace with
  | done index before =>
    intro after same receipt member fresh
    cases same
    exact (fresh member).elim
  | stopped => intro after impossible; cases impossible
  | passed index item rest before middle outcome log result later executed advanced tail ih =>
    intro final same receipt member fresh
    have smallRest : ∀ value ∈ rest, value.1.1.parameters.width.val ≤ 4 ∧ value.1.1.parameters.numVariables.val ≤ 21 :=
      fun value member => small value (List.mem_cons_of_mem item member)
    by_cases retained : receipt ∈ middle.receipts
    · obtain ⟨work,completion,parent,_,_,middleAt⟩ := NativeGoldNttRelationOpenings.advance_spec before _ outcome middle advanced
      have following := NativeGoldNttCheckedFrames.trace_extension tail count smallRest final same
      rw [middleAt,List.mem_append] at retained
      rcases retained with old | current
      · exact (fresh old).elim
      · cases List.mem_singleton.mp current
        rw [middleAt] at following
        exact following
    · exact ih smallRest final same receipt member retained

/-- The coefficient batch of an accepted NTT link is mentioned by its final parent. -/
theorem child_mention {Memory : Type} (ctx : NativeGoldNttRelationProgram.Context)
    (choose : NativeGoldBatchPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : NativeGoldNttRelationSampling.Prepared) (progress : NativeGoldNttRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldNttRelationProgram.program ctx choose memory) world).run.1 = .verification work (.done progress))
    (width : ctx.shape.width.val ≤ 4) (polynomial : ctx.shape.polynomialSize.val ≤ 1024)
    (co : ctx.coefficients.parameters.width.val ≤ 4 ∧ ctx.coefficients.parameters.numVariables.val ≤ 21)
    (ev : ctx.evaluations.parameters.width.val ≤ 4 ∧ ctx.evaluations.parameters.numVariables.val ≤ 21)
    (framed : Framed ctx.parent)
    (receipt : NativeGoldNttRelationOpenings.Receipt Memory) (member : receipt ∈ progress.receipts)
    (first : receipt.call.index = 0)
    (checked : NativeGoldNttRelationOpenings.Checked ctx.tables ctx.fieldFuel choose ctx.workerFuel world receipt) :
    ∃ context, (run (NativeBrakedownContext.context description.row receipt.call.source.parameters) world).run.1 = some context ∧
      (context,receipt.call.source.root) ∈ NativeParentLedger.direct progress.parent.input := by
  obtain ⟨frames,bytes,valid,_⟩ := NativeGoldNttFullExtension.coefficient_framed ctx choose memory world work progress executed
    width polynomial co ev framed receipt member first
  have earlyFramed : Framed (receipt.call.context ctx.tables ctx.fieldFuel receipt.before).parent := ⟨frames,bytes,valid⟩
  have domain := (NativeGoldNttCheckedFrames.receipt_domain ctx choose memory world work progress executed
    (width.trans (by decide +kernel : 4 ≤ 2^21)) co ev receipt member).1
  have batchOrigin := NativeGoldBatchPcsProgram.completed_origin (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)
    choose ctx.workerFuel receipt.memory world receipt.work receipt.completion checked.1
  obtain ⟨context,hashed,mention⟩ := batch_mention (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) world
    receipt.work batchOrigin.prepared domain earlyFramed
  have afterAt := (NativeGoldBatchPcsProgram.accepted_flags (receipt.call.context ctx.tables ctx.fieldFuel receipt.before)
    choose ctx.workerFuel receipt.memory world receipt.work receipt.completion checked.1 receipt.after checked.2).2.2
  have origin := NativeGoldNttRelationProgram.program_origin ctx choose memory world work (.done progress) executed
  have traced := NativeGoldNttRelationOpenings.loop_trace ctx.tables work.obligations.queries ctx.fieldFuel choose ctx.workerFuel 0
    (NativeGoldNttRelationProgram.items ctx work) ⟨work.compression.parent,memory,[]⟩ world
  have small : ∀ item ∈ NativeGoldNttRelationProgram.items ctx work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    simp only [NativeGoldNttRelationProgram.items,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact co
    · exact ev
  have bounded := (NativeGoldNttCheckedFrames.query_count ctx choose memory world work (.done progress) executed).le.trans
    (width.trans (by decide +kernel : 4 ≤ 2^21))
  have tail := openings_after traced bounded small progress origin.opened receipt member (by simp)
  rw [afterAt] at tail
  have framedAfter : Framed receipt.work.sample.transcript :=
    NativeTranscriptFraming.of_extension earlyFramed
      (NativeGoldBatchTranscriptExtension.prepared (receipt.call.context ctx.tables ctx.fieldFuel receipt.before) world
        receipt.work batchOrigin.prepared domain)
  exact ⟨context,hashed,(NativeRootExtensionMentions.direct framedAfter tail).subset mention⟩

/-- The coefficient batch of every new NTT link is mentioned by the final loop parent. -/
theorem ntt_mention {Memory : Type} {tables : NativeGoldBlockCode.Tables} {shape : NativeGoldNttRelationWire.Shape} {fieldFuel : ℕ}
    {choose : NativeGoldBatchPcsProgram.Scheduler Memory} {workerFuel : ℕ} {world : World}
    {index : ℕ} {items : List NativeGoldPbsNttLoop.Item} {before : NativeGoldPbsNttLoop.Progress Memory}
    {result : NativeGoldPbsNttLoop.Result Memory} {log : List NativeTranscript.Observation}
    (trace : NativeGoldPbsNttLoop.Trace tables shape fieldFuel choose workerFuel world index items before result log)
    (width : shape.width.val ≤ 4) (polynomial : shape.polynomialSize.val ≤ 1024)
    (small : ∀ item ∈ items,
      (item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21) ∧
      (item.1.2.parameters.width.val ≤ 4 ∧ item.1.2.parameters.numVariables.val ≤ 21))
    (framed : Framed before.parent) :
    ∀ after, result = .done after → ∀ child ∈ after.receipts, child ∉ before.receipts →
      ∀ receipt ∈ child.completion.receipts, receipt.call.index = 0 →
        NativeGoldNttRelationOpenings.Checked tables fieldFuel choose workerFuel world receipt →
        ∃ context, (run (NativeBrakedownContext.context description.row receipt.call.source.parameters) world).run.1 = some context ∧
          (context,receipt.call.source.root) ∈ NativeParentLedger.direct after.parent.input := by
  induction trace with
  | done index before =>
    intro after same child member fresh
    cases same
    exact (fresh member).elim
  | stopped => intro after impossible; cases impossible
  | passed index item rest before middle outcome log result later executed advanced tail ih =>
    intro final same child member fresh receipt inner first checked
    obtain ⟨work,completion,sameOutcome,middleAt⟩ := NativeGoldPbsNttLoop.advance_spec before _ outcome middle advanced
    have completed := (congrArg Prod.fst executed).trans sameOutcome
    have bounds := small item (by simp)
    have smallRest : ∀ value ∈ rest,
        (value.1.1.parameters.width.val ≤ 4 ∧ value.1.1.parameters.numVariables.val ≤ 21) ∧
        (value.1.2.parameters.width.val ≤ 4 ∧ value.1.2.parameters.numVariables.val ≤ 21) :=
      fun value member => small value (List.mem_cons_of_mem item member)
    have extension := NativeGoldNttFullExtension.program
      ((⟨index,item.1.1,item.1.2,item.2⟩ : NativeGoldPbsNttLoop.Call).context tables shape fieldFuel workerFuel before.parent)
      choose before.memory world work completion completed width polynomial bounds.1 bounds.2
    have middleFramed : Framed middle.parent := by
      rw [middleAt]
      exact NativeTranscriptFraming.of_extension framed extension
    have following := NativeGoldNttFullExtension.trace tail width polynomial smallRest final same
    by_cases retained : child ∈ middle.receipts
    · rw [middleAt,List.mem_append] at retained
      rcases retained with old | current
      · exact (fresh old).elim
      · cases List.mem_singleton.mp current
        obtain ⟨context,hashed,mention⟩ := child_mention
          ((⟨index,item.1.1,item.1.2,item.2⟩ : NativeGoldPbsNttLoop.Call).context tables shape fieldFuel workerFuel before.parent)
          choose before.memory world work completion completed width polynomial bounds.1 bounds.2 framed receipt inner first checked
        refine ⟨context,hashed,(NativeRootExtensionMentions.direct middleFramed following).subset ?_⟩
        rw [middleAt]
        exact mention
    · exact ih smallRest middleFramed final same child member retained receipt inner first checked

/-- The coefficient key of every NTT link of an accepted final key switch is a
direct mention of the parent entering the extraction. -/
theorem program_mention {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : Reached Memory) (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (bits : ctx.front.input.key.config.bits.val ≤ 20) (framed : Framed ctx.front.parent)
    (child : NativeGoldPbsNttLoop.Receipt Memory) (childMember : child ∈ reached.product.ntt.receipts)
    (receipt : NativeGoldNttRelationOpenings.Receipt Memory) (member : receipt ∈ child.completion.receipts)
    (first : receipt.call.index = 0)
    (checked : NativeGoldNttRelationOpenings.Checked ctx.front.tables ctx.front.fieldFuel batch ctx.front.workerFuel world receipt) :
    ∃ context, (run (NativeBrakedownContext.context description.row receipt.call.source.parameters) world).run.1 = some context ∧
      (context,receipt.call.source.root) ∈ NativeParentLedger.direct reached.completed.batches.parent.input := by
  have actual := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  have original := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world reached.product.front
    reached.product.ntt reached.product.context _ actual.front
  have facts := NativeGoldKeySwitchBindingTail.sizes ctx.front single batch memory world reached.product actual.front accumulator small
  have bound := NativeGoldKeySwitchBindingFrames.binding ctx.front.parent ctx.front.input world reached.product.front.bound
    original.bound accumulator output
  have input := NativeGoldKeySwitchInputFrames.program
    (NativeGoldKeySwitchPrefix.inputContext ctx.front reached.product.front.bound reached.product.front.table)
    single memory world reached.product.front.work reached.product.front.input original.input facts.table (small 3)
  have inputFramed : Framed reached.product.front.input.parent := NativeTranscriptFraming.of_extension framed (bound.trans input)
  have traced := NativeGoldPbsNttLoop.loop_trace ctx.front.tables reached.product.front.shape ctx.front.fieldFuel batch
    ctx.front.workerFuel 0 (NativeGoldKeySwitchWire.nttItems ctx.front.input)
    ⟨reached.product.front.input.parent,reached.product.front.input.memory,[]⟩ world
  obtain ⟨context,hashed,mention⟩ := ntt_mention traced facts.width facts.polynomial facts.items inputFramed reached.product.ntt
    original.transformed child childMember (by simp) receipt member first checked
  have nttFramed : Framed reached.product.ntt.parent := NativeTranscriptFraming.of_extension inputFramed
    (NativeGoldNttFullExtension.trace traced facts.width facts.polynomial facts.items reached.product.ntt original.transformed)
  have verified := NativeGoldRelationTranscriptExtension.program reached.product.context single reached.product.ntt.memory world
    reached.product.prepared reached.product.machine reached.product.claim reached.product.query reached.product.parent
    reached.product.progress original.verified facts.shape facts.factors facts.sources
  rw [facts.parent] at verified
  have lookup := NativeGoldKeySwitchLookupFrames.completed ctx single batch memory world reached result computed bits (small 3) (small 5)
  exact ⟨context,hashed,(NativeRootExtensionMentions.direct nttFramed (verified.trans lookup)).subset mention⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchCoefficientMention
