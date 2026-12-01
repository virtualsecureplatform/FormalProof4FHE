module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputOpening
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchNttHistory
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchLookupFrames
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchProductFrames
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptFrames
public import FormalProof4FHE.HasteBoots.NativeFinalColumnOverlapLifetime
public import FormalProof4FHE.HasteBoots.SingleOpeningChallengeHistory
import all Init.Data.String.Defs
@[expose] public section

/-! In the actual final key switch, the reconstruction column key contains
the complete earlier known-input column draw. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputRadixQuote
open NativeGoldPcsExecution (Context)
open NativeGoldPcsWorkers (Prepared)
open NativeTranscript (Transcript)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

def columnParent (ctx : Context) (world : World) {work : Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample) : Transcript :=
  NativeGoldPcsWire.bindResponses (receipt.parent world) ctx.opening.test ctx.opening.evaluation

def columnKey (ctx : Context) (world : World) {work : Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample) : Transcript :=
  NativeTranscript.absorb (NativeIndexRequest.prepare (columnParent ctx world receipt) ctx.parameters.code.blocks) 2
    NativeGoldPcsColumns.label (TranscriptFrame.littleEndian 8 (ctx.parameters.queries.val * 8))

theorem column_parent {ctx : Context} {world : World} {work : Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (domain : NativeGoldPcsTranscriptExtension.Domain ctx) :
    Extends ctx.transcript (columnParent ctx world receipt) := by
  have bound := NativeGoldPcsTranscriptExtension.binding ctx world receipt.bound receipt.binding domain
  have field := NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus ctx.fieldFuel receipt.bound .vector
    NativeGoldPcsPrelude.randomLabel work.geometry.randomCount world (by decide +kernel) receipt.state receipt.next receipt.field
  rw [receipt.finished_parent] at field
  exact bound.trans (field.trans (NativeGoldPcsTranscriptExtension.bind_responses _ ctx.opening domain.2))

theorem column_key {ctx : Context} {world : World} {work : Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (domain : NativeGoldPcsTranscriptExtension.Domain ctx) :
    Extends ctx.transcript (columnKey ctx world receipt) :=
  (column_parent receipt domain).trans
    ((NativePrimeIndexExtension.index_prepare _ ctx.parameters.code.blocks).trans
      (NativeTranscriptExtension.absorb _ 2 _ _
        ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel,
          by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩))

def RawQuote (world : World) (earlier later : InputIndexedOracle.Input) : Prop :=
  NativeIndexQuoteView.response earlier later =
    some ⟨3, NativeGoldPcsColumns.label, InputIndexedOracle.bytes world earlier 0 1024⟩

/-- Both receipts, both completed native samples, and the exact quote of the
earlier sample are derived from the original final-key-switch execution. -/
theorem original_quote {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (domainSize : (ctx.front.input.parameters 3).code.blocks.val = 32)
    (queries : (ctx.front.input.parameters 3).queries.val = 128) :
    ∃ known reconstruction : NativeGoldRelationOpenings.Receipt Memory,
      known ∈ reached.product.front.input.receipts ∧ reconstruction ∈ reached.radix.linear.receipts ∧
      known.call.index = 0 ∧ reconstruction.call.index = 0 ∧ known.call.source = reconstruction.call.source ∧
      known.call.source = ⟨ctx.front.input.parameters 3, ctx.front.input.proof.input⟩ ∧
      let left := known.call.context ctx.front.tables ctx.front.fieldFuel known.before
      let right := reconstruction.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel reconstruction.before
      ∃ (first second : NativeIndexRequest.Result)
        (a : SingleOpeningSamplingReceipt.Receipt left world known.work first)
        (b : SingleOpeningSamplingReceipt.Receipt right world reconstruction.work second),
        Extends first.transcript (columnKey right world b) ∧
        ∃ firstDraw secondDraw : Fin 128 → Fin 32,
          NativeGoldPcsDraws.typed 5 128 first.draws = some firstDraw ∧
          NativeGoldPcsDraws.typed 5 128 second.draws = some secondDraw ∧
          NativeIndexQuoteView.draw 5 128 (SingleOpeningColumnLaw.input a world) (SingleOpeningColumnLaw.input b world) = some firstDraw ∧
          SingleOpeningColumnLaw.input a world ≠ SingleOpeningColumnLaw.input b world ∧
          SingleOpeningAvailability.Framed left ∧ SingleOpeningAvailability.Framed right ∧
          RawQuote world (SingleOpeningColumnLaw.input a world) (SingleOpeningColumnLaw.input b world) := by
  obtain ⟨known, reconstruction, knownMember, laterMember, knownIndex, laterIndex, shared, source, _, _, _, _, _, checked, laterChecked⟩ :=
    NativeGoldKeySwitchLookupFrames.known_input_radix_receipts ctx single batch memory world reached result computed
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  let front := reached.product.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
  have frontOrigin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
    reached.product.context _ native.front
  have inputOrigin := NativeGoldKeySwitchInput.program_origin input single memory world front.work (.done front.input) frontOrigin.input
  have receiptParents := NativeGoldKeySwitchInputOpening.receipt_parent input single memory world front.work front.input
    inputOrigin.2.2.2 known knownMember
  have product := NativeGoldKeySwitchProductFrames.program_lineage ctx.front single batch memory world reached.product native.front
    accumulator output small
  have radix := NativeGoldKeySwitchProgram.radixContext_spec ctx reached.product reached.context native.context
  have radixFramed : NativeTranscriptFraming.Framed reached.context.parent := by
    rw [radix.2.2.2.2.2.2.1]
    exact NativeTranscriptFraming.of_extension framed product.2.1
  have sourceSmall : reached.context.input.source.parameters.width.val ≤ 4 ∧
      reached.context.input.source.parameters.numVariables.val ≤ 21 := by
    rw [radix.2.1]
    exact small 3
  have radixLineage := NativeGoldLinearReceiptFrames.radix_lineage reached.context single batch reached.product.progress.memory
    world reached.radix reached.lookup native.radix radixFramed sourceSmall
  have laterParent := radixLineage.2 reconstruction laterMember
  rw [radix.2.2.2.2.2.2.1] at laterParent
  let left := known.call.context ctx.front.tables ctx.front.fieldFuel known.before
  let right := reconstruction.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel reconstruction.before
  have leftPrepared := (NativeGoldPcsProgram.completed_origin left single ctx.front.workerFuel known.memory world known.work
    known.completion checked.1).prepared
  have rightPrepared := (NativeGoldPcsProgram.completed_origin right single reached.context.runtime.workerFuel reconstruction.memory
    world reconstruction.work reconstruction.completion laterChecked.1).prepared
  obtain ⟨first, ⟨a⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation left world known.work leftPrepared
  obtain ⟨second, ⟨b⟩⟩ := SingleOpeningSamplingReceipt.ofPreparation right world reconstruction.work rightPrepared
  have parameters : left.parameters = ctx.front.input.parameters 3 := congrArg (fun key => key.parameters) source
  have laterParameters : right.parameters = left.parameters := congrArg (fun key => key.parameters) shared.symm
  have domain := NativeGoldPcsCheckedFrames.prepared_domain left world known.work leftPrepared
    (by rw [parameters]; exact (small 3).1) (by rw [parameters]; exact (small 3).2)
  have laterDomain := NativeGoldPcsCheckedFrames.prepared_domain right world reconstruction.work rightPrepared
    (by rw [laterParameters, parameters]; exact (small 3).1) (by rw [laterParameters, parameters]; exact (small 3).2)
  have firstAfter := (NativeGoldPcsProgram.accepted_flags left single ctx.front.workerFuel known.memory world known.work known.completion
    checked.1 known.after checked.2).2.2.trans a.transcript
  have ancestry : Extends first.transcript (columnKey right world b) := by
    rw [←firstAfter, receiptParents.2.2]
    exact product.1.trans (laterParent.trans (column_key b laterDomain))
  have binding := NativeGoldKeySwitchBindingFrames.binding ctx.front.parent ctx.front.input world front.bound frontOrigin.bound accumulator output
  have shape := NativeGoldKeySwitchTables.input_spec ctx.front.input front.table frontOrigin.table
  have accumulatorLength := shape.1
  have values := shape.2.1
  have size : front.table.values.length ≤ 2048 := by
    rw [values, List.length_append, List.length_map, List.length_take]
    omega
  have inputBinding := NativeGoldKeySwitchInputFrames.binding input world front.work.bound inputOrigin.1 size
  have sampled := NativeGoldKeySwitchInputFrames.compression (ctx.front.input.parameters 3).width ctx.front.fieldFuel
    (ctx.front.input.parameters 3).numVariables.val ⟨front.work.bound.parent, []⟩ world front.work.sampled inputOrigin.2.1
  have framedLeft : NativeTranscriptFraming.Framed left.transcript := by
    change NativeTranscriptFraming.Framed known.before
    rw [receiptParents.1]
    exact NativeTranscriptFraming.of_extension framed (binding.trans (inputBinding.trans sampled))
  have power : left.parameters.code.blocks.val = 2^5 := by rw [parameters]; exact domainSize
  have countEq : left.parameters.queries.val = 128 := by rw [parameters]; exact queries
  have quote := NativeIndexQuoteView.draw_quote (columnParent left world a) (columnKey right world b)
    NativeGoldPcsColumns.label left.parameters.code.blocks left.parameters.queries world first 5
    a.column_request power (by decide +kernel)
    (NativeTranscriptFraming.of_extension framedLeft (column_parent a domain)) ancestry
  change NativeIndexQuoteView.draw 5 left.parameters.queries.val (SingleOpeningColumnLaw.input a world)
    (SingleOpeningColumnLaw.input b world) = _ at quote
  rw [countEq] at quote
  have rawQuote := NativeIndexQuoteView.raw_quote (columnParent left world a) (columnKey right world b)
    NativeGoldPcsColumns.label left.parameters.code.blocks left.parameters.queries world first a.column_request
    (by decide +kernel) (NativeTranscriptFraming.of_extension framedLeft (column_parent a domain)) ancestry
  have raw : RawQuote world (SingleOpeningColumnLaw.input a world) (SingleOpeningColumnLaw.input b world) := by
    change NativeIndexQuoteView.response (SingleOpeningColumnLaw.input a world) (SingleOpeningColumnLaw.input b world) =
      some ⟨3, NativeGoldPcsColumns.label,
        InputIndexedOracle.bytes world (SingleOpeningColumnLaw.input a world) 0 (left.parameters.queries.val * 8)⟩ at rawQuote
    rw [countEq] at rawQuote
    exact rawQuote
  have firstShape := NativeIndexRequest.accepted_shape _ _ _ _ world first a.column_request
  have secondShape := NativeIndexRequest.accepted_shape _ _ _ _ world second b.column_request
  have laterPower : right.parameters.code.blocks.val = 2^5 := by rw [laterParameters]; exact power
  have laterCount : right.parameters.queries.val = 128 := by rw [laterParameters]; exact countEq
  obtain ⟨firstDraw, firstTyped⟩ := NativeGoldPcsDraws.typed_complete 5 128 first.draws
    (firstShape.1.trans countEq) (by rw [←power]; exact firstShape.2.2.2.2.1)
  obtain ⟨secondDraw, secondTyped⟩ := NativeGoldPcsDraws.typed_complete 5 128 second.draws
    (secondShape.1.trans laterCount) (by rw [←laterPower]; exact secondShape.2.2.2.2.1)
  have named := quote.trans firstTyped
  have framedRight : NativeTranscriptFraming.Framed right.transcript :=
    NativeTranscriptFraming.of_extension framed (product.2.1.trans laterParent)
  obtain ⟨leftFrames, leftBytes, leftValid⟩ := framedLeft
  obtain ⟨rightFrames, rightBytes, rightValid⟩ := framedRight
  exact ⟨known, reconstruction, knownMember, laterMember, knownIndex, laterIndex, shared, source, first, second, a, b, ancestry,
    firstDraw, secondDraw, firstTyped, secondTyped, named, NativeIndexQuoteView.keys_ne_of_draw named,
    ⟨leftFrames, leftBytes, leftValid, domain.1⟩, ⟨rightFrames, rightBytes, rightValid, laterDomain.1⟩, raw⟩

/-- Retrieve the reconstruction call's own execution and observations
from the retained linear loop in the original key switch. -/
theorem reconstruction_log {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (receipt : NativeGoldRelationOpenings.Receipt Memory) (member : receipt ∈ reached.radix.linear.receipts) :
    let runtime := reached.context.runtime
    NativeGoldRelationOpenings.Checked runtime.tables runtime.fieldFuel single runtime.workerFuel world receipt ∧
      (run (NativeGoldPcsProgram.program (receipt.call.context runtime.tables runtime.fieldFuel receipt.before) single
        runtime.workerFuel receipt.memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2 := by
  let linear := NativeGoldRadixProgram.linearContext reached.context reached.radix.assembly reached.radix.relations
  let runtime := reached.context.runtime
  let schedulerMemory := reached.product.progress.memory
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  have radix := NativeGoldRadixProgram.program_origin reached.context single batch schedulerMemory world
    reached.radix reached.lookup native.radix
  have linearAt := radix.2.2.2.1
  have origin := NativeGoldLinearProgram.program_origin linear single schedulerMemory world reached.radix.linearWork (.done reached.radix.linear) linearAt
  have trace := NativeGoldRelationOpenings.loop_trace runtime.tables reached.radix.linearWork.query runtime.fieldFuel
    single runtime.workerFuel 0 (NativeGoldLinearProgram.items linear)
    ⟨reached.radix.linearWork.compression.parent, schedulerMemory, []⟩ world
  have included := (trace.receipts reached.radix.linear origin.2.2.2.2.2 receipt member).resolve_left List.not_mem_nil
  have openings := NativeGoldLinearReceipts.openings_log linear single schedulerMemory world reached.radix.linearWork reached.radix.linear linearAt
  have linearLog := NativeGoldLinearReceipts.radix_log reached.context single batch schedulerMemory world reached.radix reached.lookup native.radix
  refine ⟨included.1, included.2.trans (openings.trans (linearLog.trans ?_))⟩
  rw [NativeGoldKeySwitchProgram.program_observations ctx single batch memory world reached result computed]
  exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)

/-- An earlier positive prequery of the reconstruction key is the cut.
The accepted call supplies a later logged read of the same native key. -/
theorem column_first {A Memory : Type} (program : OracleProgram.Program A)
    (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory) (fuel : ℕ) (memory : Memory) (world : World)
    (work : Prepared) (completion : NativeGoldPcsAcceptance.Completion Memory work.jobs.length)
    (executed : (run (NativeGoldPcsProgram.program ctx single fuel memory) world).run.1 = .completed work completion)
    (observed : (run (NativeGoldPcsProgram.program ctx single fuel memory) world).run.2.Sublist (run program world).run.2)
    (sample : NativeIndexRequest.Result) (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (positive : ctx.parameters.queries.val ≠ 0) :
    Nonempty (ProgramFirstStreamRead.First program world (SingleOpeningColumnLaw.input receipt world)) := by
  have original := NativeGoldPcsProgram.completed_origin ctx single fuel memory world work completion executed
  have read := SingleOpeningChallengeHistory.prepared_column_read receipt
  have included : (run ctx.prefix world).run.2.Sublist (run program world).run.2 := by
    apply List.Sublist.trans _ observed
    rw [original.log]
    exact List.sublist_append_left _ _
  apply ProgramFirstStreamRead.of_output program world _ 0 _ _ (included.subset read)
  intro empty
  have size := congrArg List.length empty
  simp only [InputIndexedOracle.bytes_length, List.length_nil] at size
  omega


theorem known_input_log {A Memory : Type} (program : OracleProgram.Program A)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (known : NativeGoldRelationOpenings.Receipt Memory) (member : known ∈ reached.product.front.input.receipts) :
    NativeGoldRelationOpenings.Checked ctx.front.tables ctx.front.fieldFuel single ctx.front.workerFuel world known ∧
    (run (NativeGoldPcsProgram.program (known.call.context ctx.front.tables ctx.front.fieldFuel known.before) single
      ctx.front.workerFuel known.memory) world).run.2.Sublist (run program world).run.2 := by
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  let front := reached.product.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
  have origin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
    reached.product.context _ native.front
  have inputAt := NativeGoldKeySwitchInput.program_origin input single memory world front.work (.done front.input) origin.input
  have trace := NativeGoldRelationOpenings.loop_trace input.tables front.work.query input.fieldFuel single input.workerFuel 0
    (NativeGoldKeySwitchInput.items input front.work) ⟨front.work.sampled.parent, memory, []⟩ world
  have included := (trace.receipts front.input inputAt.2.2.2 known member).resolve_left List.not_mem_nil
  have openings : (run (NativeGoldKeySwitchInput.openings input front.work single memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchInput.program input single memory) world).run.2 := by
    simp only [NativeGoldKeySwitchInput.program, OracleProgram.run_bind, ObservationReplay.run_bind, inputAt.1,
      inputAt.2.1, NativeGoldKeySwitchInput.afterSampling, inputAt.2.2.1, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    exact (List.sublist_append_right _ _).trans (List.sublist_append_right _ _)
  have payload : (run (NativeGoldKeySwitchInput.program input single memory) world).run.2.Sublist
      (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2 := by
    rw [NativeGoldKeySwitchProgram.program_observations ctx single batch memory world reached result computed,
      NativeGoldKeySwitchNttHistory.observations _ single batch memory world front reached.product.ntt reached.product.context _ native.front]
    exact (((List.sublist_append_left _ _).trans (List.sublist_append_right _ _)).trans (List.sublist_append_left _ _))
  exact ⟨included.1, included.2.trans (openings.trans (payload.trans observed))⟩

theorem known_input_column_first {A Memory : Type} (program : OracleProgram.Program A)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (known : NativeGoldRelationOpenings.Receipt Memory) (member : known ∈ reached.product.front.input.receipts)
    (sample : NativeIndexRequest.Result)
    (receipt : SingleOpeningSamplingReceipt.Receipt
      (known.call.context ctx.front.tables ctx.front.fieldFuel known.before) world known.work sample)
    (positive : (known.call.context ctx.front.tables ctx.front.fieldFuel known.before).parameters.queries.val ≠ 0) :
    Nonempty (ProgramFirstStreamRead.First program world (SingleOpeningColumnLaw.input receipt world)) := by
  have actual := known_input_log program ctx single batch memory world reached result computed observed known member
  exact column_first program _ single ctx.front.workerFuel known.memory world known.work known.completion
    actual.1.1 actual.2 sample receipt positive

theorem raw_draw_of_receipt (ctx : Context) (world : World) {work : Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (domainSize : ctx.parameters.code.blocks.val = 32) (queries : ctx.parameters.queries.val = 128)
    (draw : NativeFinalColumnOverlap.Draw) (typed : NativeGoldPcsDraws.typed 5 128 sample.draws = some draw) :
    NativeFinalColumnOverlapLifetime.nativeDraw (SingleOpeningColumnLaw.input receipt world) world = draw := by
  have domainAt : ctx.parameters.code.blocks = NativeFinalColumnOverlap.domain := Fin.ext domainSize
  have countAt : ctx.parameters.queries = NativeFinalColumnOverlap.count := Fin.ext queries
  let parent := columnParent ctx world receipt
  have key : SingleOpeningColumnLaw.input receipt world =
      NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count := by
    change NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label ctx.parameters.code.blocks ctx.parameters.queries = _
    rw [domainAt, countAt]
  have executed : (run (NativeIndexRequest.request parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain
      NativeFinalColumnOverlap.count) world).run.1 = some sample := by
    rw [← domainAt, ← countAt]
    exact receipt.column_request
  have draws : NativeIndexFirstReadLaw.values 5 parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count world = some draw := by
    simp only [NativeIndexFirstReadLaw.values, executed, Option.bind_some]
    exact typed
  rw [key]
  exact Option.some.inj ((NativeFinalColumnOverlapLifetime.nativeDraw_value parent NativeGoldPcsColumns.label world).symm.trans draws)


structure Cut {A : Type} (program : OracleProgram.Program A) (world : World) where
  earlier : InputIndexedOracle.Input
  parent : Transcript
  firstDraw : NativeFinalColumnOverlap.Draw
  laterDraw : NativeFinalColumnOverlap.Draw
  first : ProgramFirstStreamRead.First program world
    (NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)
  quoted : NativeIndexQuoteView.draw 5 128 earlier
    (NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) =
    some firstDraw
  draws : NativeIndexFirstReadLaw.values 5 parent NativeGoldPcsColumns.label
    NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count world = some laterDraw
  distinct : earlier ≠ NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label
    NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count
  rawQuoted : RawQuote world earlier (NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label
    NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count)

/-- Lift an actual reconstruction sample to the enclosing program's
first positive read, retaining the exact earlier and later keys. -/
theorem cut_of_quote {A Memory : Type} (program : OracleProgram.Program A)
    (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (domainSize : (ctx.front.input.parameters 3).code.blocks.val = 32)
    (queries : (ctx.front.input.parameters 3).queries.val = 128)
    (later : NativeGoldRelationOpenings.Receipt Memory) (laterMember : later ∈ reached.radix.linear.receipts)
    (source : later.call.source = ⟨ctx.front.input.parameters 3, ctx.front.input.proof.input⟩)
    (secondResult : NativeIndexRequest.Result)
    (b : SingleOpeningSamplingReceipt.Receipt
      (later.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel later.before) world later.work secondResult)
    (earlier : InputIndexedOracle.Input) (firstDraw laterDraw : Fin 128 → Fin 32)
    (laterTyped : NativeGoldPcsDraws.typed 5 128 secondResult.draws = some laterDraw)
    (named : NativeIndexQuoteView.draw 5 128 earlier (SingleOpeningColumnLaw.input b world) = some firstDraw)
    (distinct : earlier ≠ SingleOpeningColumnLaw.input b world)
    (raw : RawQuote world earlier (SingleOpeningColumnLaw.input b world)) :
    ∃ cut : Cut program world, cut.earlier = earlier ∧
      NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
        NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count = SingleOpeningColumnLaw.input b world ∧
      cut.firstDraw = firstDraw ∧ cut.laterDraw = laterDraw := by
  let runtime := reached.context.runtime
  let pcs := later.call.context runtime.tables runtime.fieldFuel later.before
  have parameters : pcs.parameters = ctx.front.input.parameters 3 :=
    congrArg (fun key => key.parameters) source
  have domainEq : pcs.parameters.code.blocks = NativeFinalColumnOverlap.domain :=
    Fin.ext (by rw [parameters]; exact domainSize)
  have countEq : pcs.parameters.queries = NativeFinalColumnOverlap.count :=
    Fin.ext (by rw [parameters]; exact queries)
  have checked := reconstruction_log ctx single batch memory world reached result computed later laterMember
  obtain ⟨first⟩ := column_first program pcs single runtime.workerFuel later.memory world later.work later.completion
    checked.1.1 (checked.2.trans observed) secondResult b (by rw [parameters, queries]; decide)
  let parent := columnParent pcs world b
  have keyEq : SingleOpeningColumnLaw.input b world =
      NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count := by
    change NativePrequeryIndexLaw.requestInput parent NativeGoldPcsColumns.label pcs.parameters.code.blocks pcs.parameters.queries = _
    rw [domainEq, countEq]
  have executed : (run (NativeIndexRequest.request parent NativeGoldPcsColumns.label NativeFinalColumnOverlap.domain
      NativeFinalColumnOverlap.count) world).run.1 = some secondResult := by
    rw [←domainEq, ←countEq]
    exact b.column_request
  let cut : Cut program world :=
    ⟨earlier, parent, firstDraw, laterDraw, keyEq ▸ first,
      by rw [←keyEq]; exact named,
      by simp only [NativeIndexFirstReadLaw.values, executed, Option.bind_some]; exact laterTyped,
      by rw [←keyEq]; exact distinct,
      by rw [←keyEq]; exact raw⟩
  exact ⟨cut, rfl, keyEq.symm, rfl, rfl⟩

/-- The exact paired receipt draw and its earliest adaptive cut are available
in any program containing the original key-switch observations. -/
theorem original_cut {A Memory : Type} (program : OracleProgram.Program A) (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (observed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (small : ∀ index, (ctx.front.input.parameters index).width.val ≤ 4 ∧ (ctx.front.input.parameters index).numVariables.val ≤ 21)
    (domainSize : (ctx.front.input.parameters 3).code.blocks.val = 32)
    (queries : (ctx.front.input.parameters 3).queries.val = 128) :
    Nonempty (Cut program world) := by
  obtain ⟨_, later, _, laterMember, _, _, shared, source, _, secondResult, a, b, _, firstDraw,
    laterDraw, _, laterTyped, named, distinct, _, _, raw⟩ :=
    original_quote ctx single batch memory world reached result computed framed accumulator output small domainSize queries
  obtain ⟨cut, _, _, _, _⟩ := cut_of_quote program ctx single batch memory world reached result computed observed
    domainSize queries later laterMember (shared.symm.trans source) secondResult b (SingleOpeningColumnLaw.input a world)
    firstDraw laterDraw laterTyped named distinct raw
  exact ⟨cut⟩

theorem Cut.fewShared_iff {A : Type} {program : OracleProgram.Program A} {world : World} (cut : Cut program world) :
    NativeFinalColumnOverlap.fewShared cut.earlier cut.parent NativeGoldPcsColumns.label world ↔
      (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8 := by
  simp only [NativeFinalColumnOverlap.fewShared, cut.quoted, cut.draws, Option.elim_some]

open MeasureTheory ProbabilityTheory in
theorem Cut.large_support {A : Type} {program : OracleProgram.Program A} {world : World}
    (cut : Cut program world) (enough : 25 ≤ (Finset.univ.image cut.firstDraw).card) :
    let past := fun other => OracleProgram.runPrefix cut.first.position program other
    (InputIndexedOracle.law[|{other | (past other).run = (past world).run}])
      {other | NativeFinalColumnOverlap.fewShared cut.earlier cut.parent NativeGoldPcsColumns.label other} ≤
      (1 : ENNReal)/2^133 :=
  NativeFinalColumnOverlap.conditional_large_support (OracleProgram.prefix_replay cut.first.position program)
    OracleProgramMachine.step world cut.earlier cut.parent NativeGoldPcsColumns.label cut.first.selected cut.firstDraw cut.quoted enough


/-- An ancestor selector that identifies the original known-input key
charges the actual subsequent reconstruction overlap at the observed cut. -/
theorem Cut.covered_large_support {A : Type} {program : OracleProgram.Program A} {world : World}
    (cut : Cut program world) (ancestor : InputIndexedOracle.Input → Option InputIndexedOracle.Input)
    (chosen : ancestor (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier)
    (enough : 25 ≤ (Finset.univ.image cut.firstDraw).card)
    (few : (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8) :
    NativeFinalColumnOverlapLifetime.event ancestor (OracleProgram.runPrefix cut.first.position program world).run world := by
  have selection : NativeFinalColumnOverlapLifetime.select ancestor (OracleProgram.runPrefix cut.first.position program world).run =
    some (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
      NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count, cut.firstDraw) := by
    simp only [NativeFinalColumnOverlapLifetime.select, cut.first.selected, Option.bind_eq_bind, Option.bind_some,
      chosen, cut.quoted, ite_eq_left enough]
  have actual := NativeFinalColumnOverlapLifetime.nativeDraw_value cut.parent NativeGoldPcsColumns.label world
  have same := Option.some.inj (actual.symm.trans cut.draws)
  simp only [NativeFinalColumnOverlapLifetime.event, selection, Option.elim_some, same]
  exact few


end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputRadixQuote
