module
public import FormalProof4FHE.HasteBoots.NativeFirstIndexSelector
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroMarkerExtension
public import FormalProof4FHE.HasteBoots.NativeGoldProfileFrames
public import FormalProof4FHE.HasteBoots.NativeGoldInnerBindingFrames
public import FormalProof4FHE.HasteBoots.NativeGoldRadixFullExtension
public import FormalProof4FHE.HasteBoots.NativeGoldPbsRadixLoop
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputRadixQuote
import all Init.Data.String.Defs
@[expose] public section

/-! Select the actual known-input request relative to the framed entry
transcript of the final key switch. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputAncestor
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript utf8)
open NativeFirstIndexSelector (NoIndex)
open NativeTranscriptExtension (Extends)
open OracleProgram (run)
noncomputable section

def marker : TranscriptFrame.Frame :=
  ⟨1, utf8 "canonical shared-comparison final key switch v1", []⟩

theorem marker_valid : TranscriptFrame.Valid marker := by
  unfold marker TranscriptFrame.Valid
  decide +kernel

theorem marker_pcs : NativeGoldPcsTranscriptExtension.Marker marker := by
  refine ⟨rfl, ?_⟩
  intro label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem marker_batch : NativeGoldBatchTranscriptExtension.Marker marker := by
  refine ⟨rfl, ?_⟩
  intro label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem marker_ntt : NativeGoldNttTranscriptExtension.Marker marker := by
  refine ⟨rfl, ?_⟩
  intro label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl <;> decide +kernel

theorem marker_zero : NativeGoldSingleZeroMarkerExtension.Marker marker := by
  refine ⟨rfl, ?_⟩
  intro label member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem marker_lookup : NativeGoldLookupParentExtension.Marker marker :=
  ⟨rfl, ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    by decide +kernel, by decide +kernel, marker_pcs, by decide +kernel, by decide +kernel, marker_batch⟩

theorem radix_marker_absent {Memory : Type} (ctx : NativeGoldRadixProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldRadixProgram.Reached Memory)
    (result : NativeGoldLookupVerification.Outcome Memory) (after : NativeGoldRadixProgram.Completed Memory)
    (executed : (run (NativeGoldRadixProgram.program ctx single batch memory) world).run.1 = .lookup reached result)
    (finished : NativeGoldRadixProgram.completion result = some after) (bits : ctx.input.config.bits.val ≤ 20)
    (source : ctx.input.source.parameters.width.val ≤ 4 ∧ ctx.input.source.parameters.numVariables.val ≤ 21)
    (helper : ctx.input.helper.width.val ≤ 4 ∧ ctx.input.helper.numVariables.val ≤ 21)
    (before : NativeTranscriptFraming.Avoids marker ctx.parent) :
    NativeTranscriptFraming.Avoids marker after.batches.parent :=
  before.of_extension (NativeGoldRadixFullExtension.completed_avoiding ctx single batch memory world
    reached result after executed finished bits source helper marker
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) marker_lookup)

private theorem radix_trace_marker_absent {Memory : Type} {input : NativeGoldPbsRadixLoop.Input}
    {single : NativeGoldPcsProgram.Scheduler Memory} {batch : NativeGoldBatchPcsProgram.Scheduler Memory}
    {world : World} {half count : ℕ} {before : NativeGoldPbsRadixLoop.Progress Memory}
    {result : NativeGoldPbsRadixLoop.Result Memory} {log : List NativeTranscript.Observation}
    (trace : NativeGoldPbsRadixLoop.Trace input single batch world half count before result log)
    (bits : input.setup.config.brBits.val ≤ 20)
    (sources : (input.parameters 3).width.val ≤ 4 ∧ (input.parameters 3).numVariables.val ≤ 21)
    (helpers : (input.parameters 5).width.val ≤ 4 ∧ (input.parameters 5).numVariables.val ≤ 21) :
    ∀ after, result = .done after → NativeTranscriptFraming.Avoids marker before.parent →
      NativeTranscriptFraming.Avoids marker after.parent := by
  induction trace with
  | done half before =>
    intro after same valid
    cases same
    exact valid
  | unavailable => intro after impossible; cases impossible
  | stopped => intro after impossible; cases impossible
  | passed half count before next call outcome observed result later prepared executed advanced tail ih =>
    intro after done valid
    obtain ⟨reached, lookup, completed, sameOutcome, finished, nextAt⟩ :=
      NativeGoldPbsRadixLoop.advance_spec before call outcome next advanced
    obtain ⟨_, _, _, _, _, _, _, _, _, _, callAt⟩ := NativeGoldPbsRadixLoop.prepare_spec input half call prepared
    have original := (congrArg Prod.fst executed).trans sameOutcome
    have new : NativeTranscriptFraming.Avoids marker next.parent := by
      rw [nextAt]
      exact radix_marker_absent (call.context input.runtime before.parent) single batch before.memory world reached lookup
        completed original finished (by rw [callAt]; exact bits) (by rw [callAt]; exact sources)
        (by rw [callAt]; exact helpers) valid
    exact ih after done new

theorem radix_loop_marker_absent {Memory : Type} (input : NativeGoldPbsRadixLoop.Input)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (half count : ℕ) (before after : NativeGoldPbsRadixLoop.Progress Memory) (world : World)
    (executed : (run (NativeGoldPbsRadixLoop.loop input single batch half count before) world).run.1 = .done after)
    (bits : input.setup.config.brBits.val ≤ 20)
    (sources : (input.parameters 3).width.val ≤ 4 ∧ (input.parameters 3).numVariables.val ≤ 21)
    (helpers : (input.parameters 5).width.val ≤ 4 ∧ (input.parameters 5).numVariables.val ≤ 21)
    (valid : NativeTranscriptFraming.Avoids marker before.parent) :
    NativeTranscriptFraming.Avoids marker after.parent :=
  radix_trace_marker_absent (NativeGoldPbsRadixLoop.loop_trace input single batch half count before world)
    bits sources helpers after executed valid

/-- Establish marker absence on the actual schedule-five v12 setup parent. -/
theorem initialized_marker_absent (specification : ClassicalGoldDescriptor.Specification)
    (profile : NativeGoldProfileWire.Profile) (world : World) (parent : Transcript)
    (built : NativeGoldProfileConstruction.build specification = .ok profile)
    (started : (run (NativeGoldProfileParent.start profile) world).run.1 = some parent)
    (pp : NativeGoldPbsParameters.Roles) (setup : NativeGoldPbsSetupWire.Setup)
    (statement : NativeGoldPbsSetupWire.Statement) (sources : NativeGoldPbsSetupWire.Sources)
    (output : NativeGoldPbsInnerBinding.Output)
    (bound : (run (NativeGoldPbsInnerBinding.start pp setup statement sources parent) world).run.1 = some output)
    (inputs : NativeGoldPbsPublicInputs.Output)
    (formed : NativeGoldPbsPublicInputs.build setup.config statement = some inputs)
    (n : setup.config.n.val = 1024) (lwe : setup.config.lwe.val = 728)
    (binary : setup.br.roots.val.length ≤ 128) (switching : setup.ks.roots.val.length ≤ 64) :
    NativeTranscriptFraming.Avoids marker output.parent := by
  have initial := NativeGoldProfileFrames.started_avoiding specification profile built world parent started marker
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact initial.of_extension (NativeGoldInnerBindingFrames.binding_avoiding pp setup statement sources parent world output
    bound inputs formed n lwe binary switching marker (by decide +kernel))

private theorem extends_of_noIndex {before after : Transcript} (clean : NoIndex before after) :
    Extends before after := by
  obtain ⟨frames, valid, input, profile⟩ := clean
  exact ⟨frames, fun frame member => (valid frame member).1, input, profile⟩

theorem binding_after_marker (parent : Transcript) (input : NativeGoldKeySwitchWire.Input) (world : World)
    (bound : NativeGoldKeySwitchBinding.Bound)
    (computed : (run (NativeGoldKeySwitchBinding.binding parent input) world).run.1 = some bound)
    (accumulator : input.accumulator.val.length ≤ 2048) (output : input.outputA.val.length ≤ 728) :
    NoIndex (NativeGoldKeySwitchBinding.shared parent) bound.parent := by
  have original := NativeGoldKeySwitchBinding.binding_origin parent input world bound computed
  have counts := NativeGoldKeySwitchBindingFrames.checked_counts parent input world bound computed
  have size := NativeGoldKeySwitchBindingFrames.payload_length input bound.contexts
  rw [original.2.2.2.2]
  apply NoIndex.absorb _ ⟨1, utf8 "packed canonical backend original key switch v1",
    NativeGoldKeySwitchBinding.payload input bound.contexts⟩
  · constructor
    · change (utf8 "packed canonical backend original key switch v1").length < TranscriptFrame.lengthLimit
      decide +kernel
    · exact lt_of_le_of_lt (show (NativeGoldKeySwitchBinding.payload input bound.contexts).length ≤ 38020 by omega)
        (by decide +kernel : 38020 < TranscriptFrame.lengthLimit)
  · change (1 : Fin 9) ≠ 2
    decide

theorem input_binding (ctx : NativeGoldKeySwitchInput.Context) (world : World) (bound : NativeGoldKeySwitchInput.Bound)
    (computed : (run (NativeGoldKeySwitchInput.binding ctx) world).run.1 = some bound)
    (size : ctx.table.values.length ≤ 2048) : NoIndex ctx.parent bound.parent := by
  obtain ⟨valid, same, _⟩ := NativeGoldKeySwitchInputFrames.binding_attachment ctx world bound computed size
  rw [same]
  exact NoIndex.absorb ctx.parent _ valid (by change (1 : Fin 9) ≠ 2; decide)

theorem pcs_binding (ctx : NativeGoldPcsExecution.Context) (world : World) (bound : Transcript)
    (executed : (run (NativeGoldPcsBinding.protocol NativeGoldBlockCode.description.row
      ctx.parameters ctx.transcript ctx.root ctx.query ctx.claimed) world).run.1 = some bound)
    (domain : NativeGoldPcsTranscriptExtension.Domain ctx) : NoIndex ctx.transcript bound := by
  simp only [NativeGoldPcsBinding.protocol] at executed
  split at executed
  · simp only [OracleProgram.run_bind, ObservationReplay.run_bind] at executed
    cases hashed : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row ctx.parameters) world).run.1 with
    | none => simp only [hashed, run, CanonicalTranscriptSampler.run_pure] at executed; contradiction
    | some context =>
      simp only [hashed, run, CanonicalTranscriptSampler.run_pure] at executed
      cases executed
      exact (NoIndex.absorb ctx.transcript ⟨1, utf8 "mw brakedown row-code v2", List.ofFn context⟩
        ⟨by change (utf8 "mw brakedown row-code v2").length < _; decide +kernel,
          by change (List.ofFn context).length < _; simp only [List.length_ofFn]; decide +kernel⟩
        (by change (1 : Fin 9) ≠ 2; decide)).trans (NoIndex.absorb _ ⟨1, utf8 "mw commitment and query", _⟩
          ⟨by change (utf8 "mw commitment and query").length < _; decide +kernel, domain.1⟩ (by change (1 : Fin 9) ≠ 2; decide))
  · contradiction

theorem field_finished (parent : Transcript) (world : World) (fuel : ℕ)
    (label : Input) (count : NativeUsizeMessage.Usize) (state : NativeFieldVector.State) (next : Transcript)
    (labelFits : label.length < TranscriptFrame.lengthLimit)
    (computed : (run (NativePrimeRequest.request NativeFields.goldilocksModulus fuel parent .vector label count) world).run.1 =
      .finished state next) :
    NoIndex parent next := by
  obtain ⟨_, executed, finished, _⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus fuel count.val
    (NativePrimeRequest.prepare parent .vector) label world state next computed
  let pending := (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label count).pending
  have fields := NativeTranscriptExtension.execute_fields NativeFields.goldilocksModulus fuel
    (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label count) count.val) world
  have stateAt : (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label count) count.val) world).1 = state :=
    congrArg Prod.fst executed
  rw [stateAt] at fields
  have first : NoIndex parent (TypedFieldRequest.prepare parent .vector) :=
    NoIndex.absorb parent ⟨1, utf8 "typed request kind", TypedFieldRequest.kindBytes .vector⟩
      (by unfold TranscriptFrame.Valid; decide +kernel) (by decide)
  have prepared : NoIndex parent (NativePrimeRequest.prepare parent .vector) :=
    first.trans (NoIndex.absorb _ ⟨1, utf8 "field challenge kind", utf8 "prime vector"⟩
      (by unfold TranscriptFrame.Valid; decide +kernel) (by decide))
  have header : NoIndex parent pending :=
    prepared.trans (NoIndex.absorb _ ⟨4, label, TranscriptFrame.littleEndian 16 NativeFields.goldilocksModulus ++
        TranscriptFrame.littleEndian 8 count.val⟩
      ⟨labelFits, by simp only [List.length_append, TranscriptFrame.littleEndian_length]; decide +kernel⟩ (by change (4 : Fin 9) ≠ 2; decide))
  have labelEq : state.phase.label = label := fields.2
  have pendingEq : state.phase.pending = pending := fields.1
  have receipt : NoIndex state.phase.pending (NativeTranscript.finishField world state.phase).run.1 :=
    NoIndex.absorb _ ⟨5, state.phase.label, (NativeTranscript.receipt world state.phase.consumed).run.1⟩
      ⟨labelEq.symm ▸ labelFits, by
        change (NativeTranscript.receipt world state.phase.consumed).run.1.length < _
        rw [NativeTranscript.receipt_length]; decide +kernel⟩ (by change (5 : Fin 9) ≠ 2; decide)
  rw [pendingEq, ←finished] at receipt
  exact header.trans receipt

theorem column_clean {ctx : NativeGoldPcsExecution.Context} {world : World}
    {work : NativeGoldPcsWorkers.Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (domain : NativeGoldPcsTranscriptExtension.Domain ctx) :
    NoIndex ctx.transcript (NativeIndexRequest.prepare
      (NativeGoldKeySwitchInputRadixQuote.columnParent ctx world receipt) ctx.parameters.code.blocks) := by
  have bound := pcs_binding ctx world receipt.bound receipt.binding domain
  have field := field_finished receipt.bound world ctx.fieldFuel NativeGoldPcsPrelude.randomLabel
    work.geometry.randomCount receipt.state receipt.next (by decide +kernel) receipt.field
  rw [receipt.finished_parent] at field
  have responses : NoIndex (receipt.parent world) (NativeGoldKeySwitchInputRadixQuote.columnParent ctx world receipt) :=
    NoIndex.absorb _ ⟨1, utf8 "mw linear responses", _⟩
      ⟨by change (utf8 "mw linear responses").length < _; decide +kernel, domain.2⟩
      (by change (1 : Fin 9) ≠ 2; decide)
  exact bound.trans (field.trans (responses.trans
    (NoIndex.absorb _ ⟨1, utf8 "index domain", TranscriptFrame.littleEndian 8 ctx.parameters.code.blocks.val⟩
      ⟨by change (utf8 "index domain").length < _; decide +kernel,
        by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩
      (by change (1 : Fin 9) ≠ 2; decide))))

theorem index_prefix {ctx : NativeGoldPcsExecution.Context} {world : World}
    {work : NativeGoldPcsWorkers.Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample) :
    Extends (NativeGoldKeySwitchInputRadixQuote.columnKey ctx world receipt) sample.transcript := by
  let parent := NativeGoldKeySwitchInputRadixQuote.columnParent ctx world receipt
  let key := NativeGoldKeySwitchInputRadixQuote.columnKey ctx world receipt
  have executed := receipt.column_request
  change (run (NativeIndexRequest.request parent NativeGoldPcsColumns.label ctx.parameters.code.blocks
    ctx.parameters.queries) world).run.1 = some sample at executed
  have checked := NativeIndexRequest.accepted_check parent _ _ _ world sample executed
  rw [NativeIndexRequest.run_request parent _ _ _ world checked] at executed
  have shape : sample.transcript = NativeTranscript.absorb key 3 NativeGoldPcsColumns.label
      (InputIndexedOracle.bytes world key.input 0 (ctx.parameters.queries.val * 8)) := by
    rw [← Option.some.inj executed]
    rfl
  rw [shape]
  exact NativeTranscriptExtension.absorb _ 3 _ _
    ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel,
      by rw [InputIndexedOracle.bytes_length]; exact (NativeIndexRequest.check_iff _ _).mp checked |>.2⟩

theorem select_receipt {ctx : NativeGoldPcsExecution.Context} {world : World}
    {work : NativeGoldPcsWorkers.Prepared} {sample : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt ctx world work sample)
    (entry target : Transcript) (framed : NativeTranscriptFraming.Framed entry)
    (beforeOpening : NoIndex entry ctx.transcript)
    (domain : NativeGoldPcsTranscriptExtension.Domain ctx) (later : Extends sample.transcript target) :
    NativeFirstIndexSelector.select entry.input target.input = some (SingleOpeningColumnLaw.input receipt world) :=
  NativeFirstIndexSelector.select_of_lineage entry _ target
    ⟨2, NativeGoldPcsColumns.label, TranscriptFrame.littleEndian 8 (ctx.parameters.queries.val * 8)⟩
    framed (beforeOpening.trans (column_clean receipt domain)) rfl
    ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel,
      by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩
    ((index_prefix receipt).trans later)

/-- For a fixed final-key-switch entry transcript, the later key names the
known-input index request by its literal frame prefix. -/
theorem select_known_input {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (batch : NativeGoldBatchPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (reached : NativeGoldKeySwitchProgram.Reached Memory)
    (result : NativeGoldKeySwitchExtraction.Outcome Memory)
    (computed : (run (NativeGoldKeySwitchProgram.program ctx single batch memory) world).run.1 = .verification reached result)
    (framed : NativeTranscriptFraming.Framed ctx.front.parent)
    (accumulator : ctx.front.input.accumulator.val.length ≤ 2048) (output : ctx.front.input.outputA.val.length ≤ 728)
    (known : NativeGoldRelationOpenings.Receipt Memory) (member : known ∈ reached.product.front.input.receipts)
    {first : NativeIndexRequest.Result}
    (receipt : SingleOpeningSamplingReceipt.Receipt
      (known.call.context ctx.front.tables ctx.front.fieldFuel known.before) world known.work first)
    (domain : NativeGoldPcsTranscriptExtension.Domain
      (known.call.context ctx.front.tables ctx.front.fieldFuel known.before))
    (later : Transcript) (ancestry : Extends first.transcript later) :
    NativeFirstIndexSelector.select ctx.front.parent.input later.input =
      some (SingleOpeningColumnLaw.input receipt world) ∧
    Extends (NativeGoldKeySwitchBinding.shared ctx.front.parent) later := by
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  let front := reached.product.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
  have frontOrigin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
    reached.product.context _ native.front
  have inputOrigin := NativeGoldKeySwitchInput.program_origin input single memory world front.work (.done front.input) frontOrigin.input
  have parents := NativeGoldKeySwitchInputOpening.receipt_parent input single memory world front.work front.input
    inputOrigin.2.2.2 known member
  have binding := binding_after_marker ctx.front.parent ctx.front.input world front.bound frontOrigin.bound accumulator output
  have shape := NativeGoldKeySwitchTables.input_spec ctx.front.input front.table frontOrigin.table
  have accumulatorLength := shape.1
  have values := shape.2.1
  have size : front.table.values.length ≤ 2048 := by
    rw [values, List.length_append, List.length_map, List.length_take]
    omega
  have inputBinding := input_binding input world front.work.bound inputOrigin.1 size
  have sampled := NativeFirstIndexSelector.compression
    (NativeGoldKeySwitchSampling.compress_trace (ctx.front.input.parameters 3).width ctx.front.fieldFuel
      (ctx.front.input.parameters 3).numVariables.val ⟨front.work.bound.parent, []⟩ world)
    front.work.sampled inputOrigin.2.1
  have clean : NoIndex (NativeGoldKeySwitchBinding.shared ctx.front.parent)
      (known.call.context ctx.front.tables ctx.front.fieldFuel known.before).transcript := by
    change NoIndex (NativeGoldKeySwitchBinding.shared ctx.front.parent) known.before
    rw [parents.1]
    exact binding.trans (inputBinding.trans sampled)
  have header : NoIndex ctx.front.parent (NativeGoldKeySwitchBinding.shared ctx.front.parent) :=
    NoIndex.absorb _ marker marker_valid (by decide)
  refine ⟨select_receipt receipt ctx.front.parent later framed (header.trans clean) domain ancestry, ?_⟩
  exact (extends_of_noIndex (clean.trans (column_clean receipt domain))).trans
    ((NativeTranscriptExtension.absorb _ 2 _ _
      ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel,
        by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩).trans ((index_prefix receipt).trans ancestry))


theorem original_selected_quote {Memory : Type} (ctx : NativeGoldKeySwitchProgram.Context)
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
        Extends first.transcript (NativeGoldKeySwitchInputRadixQuote.columnKey right world b) ∧
        ∃ firstDraw secondDraw : Fin 128 → Fin 32,
          NativeGoldPcsDraws.typed 5 128 first.draws = some firstDraw ∧
          NativeGoldPcsDraws.typed 5 128 second.draws = some secondDraw ∧
          NativeIndexQuoteView.draw 5 128 (SingleOpeningColumnLaw.input a world) (SingleOpeningColumnLaw.input b world) = some firstDraw ∧
          SingleOpeningColumnLaw.input a world ≠ SingleOpeningColumnLaw.input b world ∧
          NativeFirstIndexSelector.select ctx.front.parent.input (SingleOpeningColumnLaw.input b world) =
            some (SingleOpeningColumnLaw.input a world) ∧
          Extends (NativeGoldKeySwitchBinding.shared ctx.front.parent)
            (NativeGoldKeySwitchInputRadixQuote.columnKey right world b) ∧
          SingleOpeningAvailability.Framed left ∧ SingleOpeningAvailability.Framed right ∧
          NativeGoldKeySwitchInputRadixQuote.RawQuote world (SingleOpeningColumnLaw.input a world) (SingleOpeningColumnLaw.input b world) := by
  obtain ⟨known, reconstruction, knownMember, laterMember, knownIndex, laterIndex, shared, source,
    first, second, a, b, ancestry, firstDraw, secondDraw, firstTyped, secondTyped, quote, distinct, framedLeft, framedRight, raw⟩ :=
    NativeGoldKeySwitchInputRadixQuote.original_quote ctx single batch memory world reached result computed
      framed accumulator output small domainSize queries
  have native := NativeGoldKeySwitchProgram.program_origin ctx single batch memory world reached result computed
  let front := reached.product.front
  let input := NativeGoldKeySwitchPrefix.inputContext ctx.front front.bound front.table
  have frontOrigin := NativeGoldKeySwitchPrefix.program_origin ctx.front single batch memory world front reached.product.ntt
    reached.product.context _ native.front
  have checked := (NativeGoldKeySwitchInput.initialized input single memory world front.work front.input
    frontOrigin.input).2.2.2.2 known knownMember
  let left := known.call.context ctx.front.tables ctx.front.fieldFuel known.before
  let right := reconstruction.call.context reached.context.runtime.tables reached.context.runtime.fieldFuel reconstruction.before
  have prepared := (NativeGoldPcsProgram.completed_origin left single ctx.front.workerFuel known.memory world
    known.work known.completion checked.1).prepared
  have parameters : left.parameters = ctx.front.input.parameters 3 := congrArg (fun key => key.parameters) source
  have domain := NativeGoldPcsCheckedFrames.prepared_domain left world known.work prepared
    (by rw [parameters]; exact (small 3).1) (by rw [parameters]; exact (small 3).2)
  have selected := select_known_input ctx single batch memory world reached result computed framed accumulator output
    known knownMember a domain (NativeGoldKeySwitchInputRadixQuote.columnKey right world b) ancestry
  exact ⟨known, reconstruction, knownMember, laterMember, knownIndex, laterIndex, shared, source,
    first, second, a, b, ancestry, firstDraw, secondDraw, firstTyped, secondTyped, quote, distinct, selected.1, selected.2, framedLeft, framedRight, raw⟩

theorem original_selected_pair {A Memory : Type} (program : OracleProgram.Program A) (ctx : NativeGoldKeySwitchProgram.Context)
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
    ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut program world,
      Nonempty (ProgramFirstStreamRead.First program world cut.earlier) ∧
      NativeFinalColumnOverlapLifetime.nativeDraw cut.earlier world = cut.firstDraw ∧
      NativeFirstIndexSelector.select ctx.front.parent.input
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      (NativeTranscriptFraming.Avoids marker ctx.front.parent →
        NativeFirstIndexSelector.selectMarked marker
          (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier) := by
  obtain ⟨known, later, knownMember, laterMember, _, _, shared, source, first, second, a, b, _, firstDraw, laterDraw,
    firstTyped, laterTyped, quoted, distinct, selected, extended, _, _, raw⟩ :=
    original_selected_quote ctx single batch memory world reached result computed framed accumulator output small domainSize queries
  obtain ⟨cut, earlierKey, laterKey, firstAt, _⟩ := NativeGoldKeySwitchInputRadixQuote.cut_of_quote
    program ctx single batch memory world reached result computed observed domainSize queries later laterMember
    (shared.symm.trans source) second b (SingleOpeningColumnLaw.input a world) firstDraw laterDraw
    laterTyped quoted distinct raw
  have params : (known.call.context ctx.front.tables ctx.front.fieldFuel known.before).parameters = ctx.front.input.parameters 3 :=
    congrArg (fun source => source.parameters) source
  have early := NativeGoldKeySwitchInputRadixQuote.known_input_column_first program ctx single batch memory world
    reached result computed observed known knownMember first a (by rw [params, queries]; decide)
  have actual := NativeGoldKeySwitchInputRadixQuote.raw_draw_of_receipt _ world a
    (by rw [params]; exact domainSize) (by rw [params]; exact queries) firstDraw firstTyped
  refine ⟨cut, ?_, ?_, by rw [earlierKey, laterKey]; exact selected, ?_⟩
  · rw [earlierKey]; exact early
  · rw [earlierKey, firstAt]; exact actual
  rintro ⟨before, input, valid, absent⟩
  rw [earlierKey, laterKey]
  apply NativeFirstIndexSelector.selectMarked_of_entry marker ctx.front.parent.input _ _ _ selected
  exact NativeFirstIndexSelector.markedEntry_of_extension marker ctx.front.parent _ marker_valid before input valid absent extended

theorem original_selected_cut {A Memory : Type} (program : OracleProgram.Program A) (ctx : NativeGoldKeySwitchProgram.Context)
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
    ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut program world,
      NativeFirstIndexSelector.select ctx.front.parent.input
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      (NativeTranscriptFraming.Avoids marker ctx.front.parent →
        NativeFirstIndexSelector.selectMarked marker
          (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
            NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier) := by
  obtain ⟨cut, _, _, selected, marked⟩ := original_selected_pair program ctx single batch memory world reached result computed
    observed framed accumulator output small domainSize queries
  exact ⟨cut, selected, marked⟩

open MeasureTheory ProbabilityTheory in
/-- Charge large-support overlap failures selected by literal oracle keys. -/
theorem selected_lifetime {A : Type} (program : OracleProgram.Program A) (ancestor : Input → Option Input) :
    InputIndexedOracle.law {world | ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut program world,
      ancestor
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      25 ≤ (Finset.univ.image cut.firstDraw).card ∧
      (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂InputIndexedOracle.law := by
  apply le_trans (measure_mono ?_) (NativeFinalColumnOverlapLifetime.lifetime program ancestor)
  intro world witness
  obtain ⟨cut, chosen, enough, few⟩ := witness
  exact ⟨cut.first.position, cut.covered_large_support _ chosen enough few⟩

open MeasureTheory ProbabilityTheory in
/-- Charge large-support overlap failures for reconstructions selected from
one fixed final-key-switch entry transcript. -/
theorem fixed_entry_lifetime {A : Type} (program : OracleProgram.Program A) (entry : Input) :
    InputIndexedOracle.law {world | ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut program world,
      NativeFirstIndexSelector.select entry
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      25 ≤ (Finset.univ.image cut.firstDraw).card ∧
      (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂InputIndexedOracle.law :=
  selected_lifetime program (NativeFirstIndexSelector.select entry)

open MeasureTheory ProbabilityTheory in
/-- Charge large-support overlap failures when the entry is recovered
from the later key. The selected entry may vary with the oracle world. -/
theorem marked_lifetime {A : Type} (program : OracleProgram.Program A) :
    InputIndexedOracle.law {world | ∃ cut : NativeGoldKeySwitchInputRadixQuote.Cut program world,
      NativeFirstIndexSelector.selectMarked marker
        (NativePrequeryIndexLaw.requestInput cut.parent NativeGoldPcsColumns.label
          NativeFinalColumnOverlap.domain NativeFinalColumnOverlap.count) = some cut.earlier ∧
      25 ≤ (Finset.univ.image cut.firstDraw).card ∧
      (Finset.univ.image cut.firstDraw ∩ Finset.univ.image cut.laterDraw).card < 8} ≤
      ∫⁻ world, ((run program world).run.2.length : ENNReal) * ((1 : ENNReal)/2^133) ∂InputIndexedOracle.law :=
  selected_lifetime program (NativeFirstIndexSelector.selectMarked marker)

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputAncestor
