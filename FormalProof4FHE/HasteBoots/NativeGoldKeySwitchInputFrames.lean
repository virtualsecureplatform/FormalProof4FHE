module
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInput
public import FormalProof4FHE.HasteBoots.NativeGoldKeySwitchReceiptSequence
public import FormalProof4FHE.HasteBoots.NativeGoldRelationTranscriptExtension
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
public import FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
public import FormalProof4FHE.HasteBoots.ProgramReceiptCollision
public import FormalProof4FHE.HasteBoots.ProgramFirstReadFiber
import all Init.Data.String.Defs
@[expose] public section

/-! The original public negative-mask table is bound before the native
public-input challenge phases and its actual single PCS call. Table length
and source bounds are later derived from original construction/allocation. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames
open NativeGoldKeySwitchInput (Context Bound Work)
open NativeGoldNttRelationSampling (Compression Result)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (run)
noncomputable section

theorem binding_attachment (ctx : Context) (world : World) (bound : Bound)
    (executed : (run (NativeGoldKeySwitchInput.binding ctx) world).run.1 = some bound)
    (size : ctx.table.values.length ≤ 2048) :
    let message := List.ofFn bound.context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode bound.words)
    let frame := NativeGoldKeySwitchReceiptSequence.bindingFrame message
    TranscriptFrame.Valid frame ∧ bound.parent = NativeTranscript.absorb ctx.parent 1 frame.label message ∧
      bound.words.val = ctx.table.values := by
  simp only [NativeGoldKeySwitchInput.binding,OracleProgram.run_bind,ObservationReplay.run_bind] at executed
  cases contextAt : (run (NativeBrakedownContext.context NativeGoldBlockCode.description.row (ctx.input.parameters 3)) world).run.1 with
  | none => simp only [contextAt,run,CanonicalTranscriptSampler.run_pure] at executed; cases executed
  | some context =>
      simp only [contextAt,run,CanonicalTranscriptSampler.run_pure] at executed
      obtain ⟨words,packed,same⟩ := Option.map_eq_some_iff.mp executed
      cases same
      have original := NativeGoldNttRelationData.vector_spec ctx.table.values words packed
      have row := CheckedPcsMetadataSize.row_length words
      rw [original] at row
      refine ⟨⟨?_, ?_⟩, rfl, original⟩
      · change (utf8 "canonical key-switch known input v1").length < TranscriptFrame.lengthLimit
        decide +kernel
      · apply lt_of_le_of_lt (show (List.ofFn context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode words)).length ≤ 18569 from ?_)
          (by decide +kernel : 18569 < TranscriptFrame.lengthLimit)
        simp only [List.length_append,List.length_ofFn]
        omega


theorem binding (ctx : Context) (world : World) (bound : Bound)
    (executed : (run (NativeGoldKeySwitchInput.binding ctx) world).run.1 = some bound)
    (size : ctx.table.values.length ≤ 2048) : Extends ctx.parent bound.parent := by
  obtain ⟨valid, same, _⟩ := binding_attachment ctx world bound executed size
  rw [same]
  exact NativeTranscriptExtension.absorb ctx.parent 1 _ _ valid

/-- Pending bytes decode to the original known-input attachment and the
number of completed draws in this compression stage. -/
theorem compression_binding_at {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (ordinal : Fin (ctx.input.parameters 3).numVariables.val) (entry : NativeGoldKeySwitchReceiptSequence.Entry)
    (found : work.sampled.entries[ordinal.val]? = some entry) :
    NativeGoldKeySwitchReceiptSequence.scan (NativeGoldKeySwitchSampling.phase entry.1.request).pending.input =
      some (NativeGoldKeySwitchReceiptSequence.bindingFrame
        (List.ofFn work.bound.context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode work.bound.words)),
        ordinal.val) := by
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  obtain ⟨valid, boundAt, _⟩ := binding_attachment ctx world work.bound origin.1 size
  let header := NativeGoldKeySwitchReceiptSequence.bindingFrame
    (List.ofFn work.bound.context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode work.bound.words))
  have bytes : work.bound.parent.input = ctx.parent.input ++ TranscriptFrame.encodeMany [header] := by
    rw [boundAt]
    simp only [NativeTranscript.absorb, TranscriptFrame.encodeMany, List.append_nil]
    rfl
  obtain ⟨frames, encoded, entriesValid⟩ := framed
  have prior : ReceiptSequence.Framed ctx.parent :=
    ⟨frames, by rw [encoded]; exact TranscriptFrame.decodeAll_encodeMany frames entriesValid⟩
  have headerValid : ∀ frame ∈ [header], TranscriptFrame.Valid frame := by
    intro frame member
    cases List.mem_singleton.mp member
    exact valid
  have boundFramed := (ReceiptSequence.append ctx.parent work.bound.parent [header] prior headerValid bytes).1
  have scanned : NativeGoldKeySwitchReceiptSequence.scan work.bound.parent.input = some (header, 0) := by
    rw [NativeGoldKeySwitchReceiptSequence.scan_append ctx.parent work.bound.parent [header] prior headerValid bytes]
    simp [header, NativeGoldKeySwitchReceiptSequence.bindingFrame, NativeGoldKeySwitchReceiptSequence.countStep]
  let initial : Compression := ⟨work.bound.parent, []⟩
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val initial world
  have atOrdinal : work.sampled.entries[initial.entries.length + ordinal.val]? = some entry := by
    simpa only [initial, List.length_nil, Nat.zero_add] using found
  simpa only [Nat.zero_add] using NativeGoldKeySwitchReceiptSequence.scan_trace trace work.sampled origin.2.1
    boundFramed header 0 scanned ordinal entry atOrdinal

/-- The selected first-read key contains a structurally decoded binding
frame which names the exact public-input PCS context and root. -/
theorem compression_source_frame {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (ordinal : Fin (ctx.input.parameters 3).numVariables.val) (entry : NativeGoldKeySwitchReceiptSequence.Entry)
    (found : work.sampled.entries[ordinal.val]? = some entry) :
    ∃ decoded header, TranscriptFrame.decodeAll (NativeGoldKeySwitchSampling.phase entry.1.request).pending.input = some decoded ∧
      header ∈ decoded ∧ header.kind = 1 ∧ header.label = utf8 "canonical key-switch known input v1" ∧
      NativeExactCodec.read NativeGoldKeySwitchReceiptSequence.bindingCodec header.message =
        some (work.bound.context, ctx.input.proof.input, work.bound.words) := by
  have scanned := compression_binding_at ctx single memory world work progress computed framed size ordinal entry found
  obtain ⟨decoded, parsed, member⟩ := NativeGoldKeySwitchReceiptSequence.scanned_member _ _ _ scanned
  exact ⟨decoded, _, parsed, member, rfl, rfl, NativeGoldKeySwitchReceiptSequence.bindingCodec_exact _ _ _⟩

/-- The shared source ledger sees the original PCS key at the selected
compression request, even if the attacker queried those bytes early. -/
theorem compression_source_direct {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (ordinal : Fin (ctx.input.parameters 3).numVariables.val) (entry : NativeGoldKeySwitchReceiptSequence.Entry)
    (found : work.sampled.entries[ordinal.val]? = some entry) :
    (work.bound.context, ctx.input.proof.input) ∈
      NativeParentLedger.direct (NativeGoldKeySwitchSampling.phase entry.1.request).pending.input := by
  let input := (NativeGoldKeySwitchSampling.phase entry.1.request).pending.input
  let header := NativeGoldKeySwitchReceiptSequence.bindingFrame
    (List.ofFn work.bound.context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode work.bound.words))
  have scanned := compression_binding_at ctx single memory world work progress computed framed size ordinal entry found
  obtain ⟨decoded, parsed, member⟩ := NativeGoldKeySwitchReceiptSequence.scanned_member input header ordinal.val scanned
  have named : NativeRootInputView.frameSources header = some [(work.bound.context, ctx.input.proof.input)] :=
    NativeRootInputView.knownInput_complete _ _ _
  change _ ∈ (NativeRootInputView.raw input).getD []
  rw [NativeRootInputView.raw, parsed, Option.map_some, Option.getD_some]
  exact (NativeRootInputView.recognized_sources decoded header member _ named).subset List.mem_cons_self

/-- Equality of native pending bytes fixes the draw ordinal and the literal
context, proof-input bytes, and reference words in the binding attachment. -/
theorem compression_binding_matches (ctx otherCtx : Context) (work otherWork : Work)
    (entry otherEntry : NativeGoldKeySwitchReceiptSequence.Entry) (ordinal otherOrdinal : ℕ)
    (left : NativeGoldKeySwitchReceiptSequence.scan (NativeGoldKeySwitchSampling.phase entry.1.request).pending.input =
      some (NativeGoldKeySwitchReceiptSequence.bindingFrame
        (List.ofFn work.bound.context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode work.bound.words)), ordinal))
    (right : NativeGoldKeySwitchReceiptSequence.scan (NativeGoldKeySwitchSampling.phase otherEntry.1.request).pending.input =
      some (NativeGoldKeySwitchReceiptSequence.bindingFrame
        (List.ofFn otherWork.bound.context ++ (List.ofFn otherCtx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode otherWork.bound.words)), otherOrdinal))
    (same : (NativeGoldKeySwitchSampling.phase entry.1.request).pending.input =
      (NativeGoldKeySwitchSampling.phase otherEntry.1.request).pending.input) :
    ordinal = otherOrdinal ∧ work.bound.context = otherWork.bound.context ∧
      ctx.input.proof.input = otherCtx.input.proof.input ∧ work.bound.words = otherWork.bound.words := by
  have matched := Option.some.inj (left.symm.trans ((congrArg NativeGoldKeySwitchReceiptSequence.scan same).trans right))
  have payload := congrArg (fun result : TranscriptFrame.Frame × ℕ => result.1.message) matched
  change List.ofFn work.bound.context ++ (List.ofFn ctx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode work.bound.words) =
    List.ofFn otherWork.bound.context ++ (List.ofFn otherCtx.input.proof.input ++ NativeLookupRequestWire.rowCodec.encode otherWork.bound.words) at payload
  have decoded := congrArg (NativeExactCodec.read NativeGoldKeySwitchReceiptSequence.bindingCodec) payload
  rw [NativeGoldKeySwitchReceiptSequence.bindingCodec_exact, NativeGoldKeySwitchReceiptSequence.bindingCodec_exact] at decoded
  have data := Option.some.inj decoded
  exact ⟨congrArg Prod.snd matched, congrArg Prod.fst data,
    congrArg (fun item => item.2.1) data, congrArg (fun item => item.2.2) data⟩

/-- The literal statement fixes the reference words across accepted native
executions with matching selected requests. -/
theorem compression_reference_matches {Memory : Type}
    (ctx otherCtx : Context) (single otherSingle : NativeGoldPcsProgram.Scheduler Memory)
    (memory otherMemory : Memory) (world other : World) (work otherWork : Work)
    (progress otherProgress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (otherComputed : (run (NativeGoldKeySwitchInput.program otherCtx otherSingle otherMemory) other).run.1 =
      .verification otherWork (.done otherProgress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (otherFramed : NativeTranscriptFraming.Framed otherCtx.parent)
    (size : ctx.table.values.length ≤ 2048) (otherSize : otherCtx.table.values.length ≤ 2048)
    (j : Fin (ctx.input.parameters 3).numVariables.val) (otherJ : Fin (otherCtx.input.parameters 3).numVariables.val)
    (selected otherSelected : NativeGoldKeySwitchReceiptSequence.Entry)
    (selectedAt : work.sampled.entries[j.val]? = some selected)
    (otherSelectedAt : otherWork.sampled.entries[otherJ.val]? = some otherSelected)
    (same : (NativeGoldKeySwitchSampling.phase selected.1.request).pending.input =
      (NativeGoldKeySwitchSampling.phase otherSelected.1.request).pending.input) :
    j.val = otherJ.val ∧ work.bound.context = otherWork.bound.context ∧
      ctx.input.proof.input = otherCtx.input.proof.input ∧ ctx.table.values = otherCtx.table.values := by
  have left := compression_binding_at ctx single memory world work progress computed framed size j selected selectedAt
  have right := compression_binding_at otherCtx otherSingle otherMemory other otherWork otherProgress otherComputed
    otherFramed otherSize otherJ otherSelected otherSelectedAt
  obtain ⟨ordinal, context, root, words⟩ := compression_binding_matches ctx otherCtx work otherWork
    selected otherSelected j.val otherJ.val left right same
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have otherOrigin := NativeGoldKeySwitchInput.program_origin otherCtx otherSingle otherMemory other otherWork
    (.done otherProgress) otherComputed
  have leftValues := (binding_attachment ctx world work.bound origin.1 size).2.2
  have rightValues := (binding_attachment otherCtx other otherWork.bound otherOrigin.1 otherSize).2.2
  exact ⟨ordinal, context, root, leftValues.symm.trans ((congrArg Subtype.val words).trans rightValues)⟩

theorem compression_trace {width : NativeUsizeMessage.Usize} {fuel : ℕ} {world : World} {count : ℕ}
    {before : Compression} {result : Result} {log : List NativeTranscript.Observation}
    (trace : NativeGoldKeySwitchSampling.Trace width fuel world count before result log) :
    ∀ after, result = .done after → Extends before.parent after.parent := by
  induction trace with
  | done before => intro after same; cases same; exact Extends.refl _
  | stopped remaining before status log executed result stopped =>
      intro after done
      cases computed : NativeGoldNttRelationSampling.step before (NativeGoldKeySwitchSampling.request width before.parent) status <;> simp_all
  | passed remaining before next status log later result executed advanced tail ih =>
      intro after done
      obtain ⟨state,parent,pair,statusAt,_,same⟩ := NativeGoldNttRelationSampling.step_spec before next _ status advanced
      have collected := (congrArg Prod.fst executed).trans statusAt
      have extended := NativePrimeIndexExtension.prime_finished NativeFields.goldilocksModulus fuel before.parent .vector
        (utf8 "canonical key-switch public input challenges") width world (by decide +kernel) state parent collected
      have first : Extends before.parent next.parent := by rw [same]; exact extended
      exact first.trans (ih after done)

theorem compression (width : NativeUsizeMessage.Usize) (fuel count : ℕ) (before : Compression) (world : World) (after : Compression)
    (executed : (run (NativeGoldKeySwitchSampling.compress width fuel count before) world).run.1 = .done after) :
    Extends before.parent after.parent :=
  compression_trace (NativeGoldKeySwitchSampling.compress_trace width fuel count before world) after executed

/-- The original known-input statement and each earlier completed draw
extend the framed parent of the selected native compression request. -/
theorem compression_request_framed {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (ordinal : ℕ) (entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair)
    (found : work.sampled.entries[ordinal]? = some entry) :
    NativeTranscriptFraming.Framed entry.1.request.before := by
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent, []⟩ world
  obtain ⟨prior, _, _, requested, extension⟩ :=
    trace.entry_parent work.sampled origin.2.1 ordinal entry (Nat.zero_le _) found
  have bound := binding ctx world work.bound origin.1 size
  rw [requested]
  exact NativeTranscriptFraming.of_extension framed (bound.trans extension)

/-- Exact receipt order at a retained original known-input draw. -/
theorem compression_receipt_sequence {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (ordinal : Fin (ctx.input.parameters 3).numVariables.val)
    (entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair)
    (found : work.sampled.entries[ordinal.val]? = some entry) :
    ordinal.val ≤ work.sampled.entries.length ∧
      ReceiptFrameView.frames (NativeGoldKeySwitchSampling.phase entry.1.request).pending.input =
        ReceiptFrameView.frames work.bound.parent.input ++
          (work.sampled.entries.take ordinal.val).map (NativeGoldKeySwitchReceiptSequence.frame world) := by
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  let initial : Compression := ⟨work.bound.parent, []⟩
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val initial world
  have bound := NativeTranscriptFraming.of_extension framed (binding ctx world work.bound origin.1 size)
  obtain ⟨frames, encoded, valid⟩ := bound
  have decoded : ReceiptSequence.Framed initial.parent :=
    ⟨frames, by change TranscriptFrame.decodeAll work.bound.parent.input = some frames; rw [encoded]; exact TranscriptFrame.decodeAll_encodeMany frames valid⟩
  have atOrdinal : work.sampled.entries[initial.entries.length + ordinal.val]? = some entry := by
    simpa only [initial, List.length_nil, Nat.zero_add] using found
  have ordered := NativeGoldKeySwitchReceiptSequence.ordered trace work.sampled origin.2.1 decoded ordinal entry atOrdinal
  simpa only [initial, List.length_nil, List.drop_zero] using ordered

/-- The pending input of a later draw quotes each earlier collector receipt. -/
theorem earlier_receipt_quoted {Memory : Type} (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    {i j : ℕ} (earlier : i < j)
    (left right : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair)
    (leftAt : work.sampled.entries[i]? = some left) (rightAt : work.sampled.entries[j]? = some right) :
    ReceiptFrameView.frame world left.1.state.phase ∈
      ReceiptFrameView.frames (NativeGoldKeySwitchSampling.phase right.1.request).pending.input := by
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent, []⟩ world
  have member : left ∈ work.sampled.entries :=
    List.mem_of_getElem? leftAt
  have checked := ((trace.completed work.sampled origin.2.1).2 left member).resolve_left (by simp)
  have leftLabel := ((trace.requests work.sampled origin.2.1 left member).resolve_left (by simp)).1
  obtain ⟨prior, _, _, rightRequest, _⟩ := trace.entry_parent work.sampled origin.2.1 j right (Nat.zero_le _) rightAt
  obtain ⟨_, executed, finished, _⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus ctx.fieldFuel
    left.1.request.count.val (NativePrimeRequest.prepare left.1.request.before .vector)
    left.1.request.label world left.1.state left.1.after checked.1
  have fields := NativeTranscriptExtension.execute_fields NativeFields.goldilocksModulus ctx.fieldFuel
    (NativeFieldVector.initial (NativeGoldKeySwitchSampling.phase left.1.request) left.1.request.count.val) world
  unfold NativeGoldKeySwitchSampling.phase NativePrimeRequest.phase at fields
  rw [executed] at fields
  have leftPending : Extends left.1.request.before (NativeGoldKeySwitchSampling.phase left.1.request).pending := by
    rw [NativeGoldKeySwitchSampling.phase, leftLabel]
    exact (NativePrimeIndexExtension.prime_prepare _ .vector).trans
      (NativeTranscriptExtension.beginField _ _ _ _ (by decide +kernel))
  obtain ⟨frames, bytes, valid⟩ := NativeTranscriptFraming.of_extension
    (compression_request_framed ctx single memory world work progress computed framed size i left leftAt) leftPending
  have decoded : TranscriptFrame.decodeAll left.1.state.phase.pending.input = some frames := by
    rw [fields.1]
    change TranscriptFrame.decodeAll (NativeGoldKeySwitchSampling.phase left.1.request).pending.input = some frames
    rw [bytes]
    exact TranscriptFrame.decodeAll_encodeMany frames valid
  have labelFits : left.1.state.phase.label.length < TranscriptFrame.lengthLimit := by
    rw [fields.2]
    change left.1.request.label.length < TranscriptFrame.lengthLimit
    rw [leftLabel]
    decide +kernel
  have ancestry := trace.ordered_receipts work.sampled origin.2.1 i j (Nat.zero_le _) earlier left right leftAt rightAt
  have rightPending : Extends right.1.request.before (NativeGoldKeySwitchSampling.phase right.1.request).pending := by
    rw [rightRequest]
    change Extends prior.parent (NativePrimeRequest.phase NativeFields.goldilocksModulus prior.parent .vector
      (utf8 "canonical key-switch public input challenges") (ctx.input.parameters 3).width).pending
    exact (NativePrimeIndexExtension.prime_prepare prior.parent .vector).trans
      (NativeTranscriptExtension.beginField _ _ _ _ (by decide +kernel))
  rw [finished] at ancestry
  exact ReceiptFrameView.member world left.1.state.phase _ frames decoded labelFits (ancestry.trans rightPending)

/-- An earlier draw's consumed bytes are named before the first read of
the selected draw, outside the whole-program receipt coverage event. -/
theorem earlier_receipt_named {A Memory : Type} (program : OracleProgram.Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    {i j : ℕ} (earlier : i < j)
    (left right : NativeGoldKeySwitchReceiptSequence.Entry)
    (leftAt : work.sampled.entries[i]? = some left) (rightAt : work.sampled.entries[j]? = some right)
    (first : ProgramFirstStreamRead.First program world (NativeGoldKeySwitchSampling.phase right.1.request).pending.input)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    left.1.state.phase.consumed ∈ ReceiptPayloadView.payloads (OracleProgram.runPrefix first.position program world).run.2 := by
  have origin := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent, []⟩ world
  have member : left ∈ work.sampled.entries := List.mem_of_getElem? leftAt
  have checked := ((trace.completed work.sampled origin.2.1).2 left member).resolve_left (by simp)
  have log := (trace.completed_observed work.sampled origin.2.1 left member).resolve_left (by simp)
  have samplingLog : (run (NativeGoldKeySwitchInput.sampling ctx work.bound) world).run.2.Sublist
      (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2 := by
    simp only [NativeGoldKeySwitchInput.program, OracleProgram.run_bind, ObservationReplay.run_bind, origin.1,
      origin.2.1, NativeGoldKeySwitchInput.afterSampling, origin.2.2.1, run, CanonicalTranscriptSampler.run_pure, List.append_nil]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  obtain ⟨_, _, _, receiptLog⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus ctx.fieldFuel
    left.1.request.count.val (NativePrimeRequest.prepare left.1.request.before .vector)
    left.1.request.label world left.1.state left.1.after checked.1
  apply QuotedReceiptFirstRead.named program world _ _ first
    (earlier_receipt_quoted ctx single memory world work progress computed framed size earlier left right leftAt rightAt) _ safe
  apply (log.trans (samplingLog.trans observed)).subset
  change _ ∈ (run (NativeFieldVector.request NativeFields.goldilocksModulus ctx.fieldFuel
    (NativePrimeRequest.prepare left.1.request.before .vector) left.1.request.label left.1.request.count.val) world).run.2
  rw [receiptLog]
  apply List.mem_append_right
  change _ ∈ (NativeTranscript.receipt world left.1.state.phase.consumed).run.2
  rw [NativeTranscript.receipt_observations]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- Matching a selected native request and its ordinal fixes the complete raw
matrix prefix on its receipt-completed first-read fiber. -/
theorem compression_pair_prefix_on_fiber {A Memory : Type} (program : OracleProgram.Program A)
    (ctx otherCtx : Context) (single otherSingle : NativeGoldPcsProgram.Scheduler Memory)
    (memory otherMemory : Memory) (world other : World) (work otherWork : Work)
    (progress otherProgress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (otherComputed : (run (NativeGoldKeySwitchInput.program otherCtx otherSingle otherMemory) other).run.1 =
      .verification otherWork (.done otherProgress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (otherObserved : (run (NativeGoldKeySwitchInput.program otherCtx otherSingle otherMemory) other).run.2.Sublist (run program other).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (otherFramed : NativeTranscriptFraming.Framed otherCtx.parent)
    (size : ctx.table.values.length ≤ 2048) (otherSize : otherCtx.table.values.length ≤ 2048)
    (j : Fin (ctx.input.parameters 3).numVariables.val) (otherJ : Fin (otherCtx.input.parameters 3).numVariables.val)
    (selected otherSelected : NativeGoldKeySwitchReceiptSequence.Entry)
    (selectedAt : work.sampled.entries[j.val]? = some selected)
    (otherSelectedAt : otherWork.sampled.entries[otherJ.val]? = some otherSelected)
    (same : (NativeGoldKeySwitchSampling.phase selected.1.request).pending.input =
      (NativeGoldKeySwitchSampling.phase otherSelected.1.request).pending.input)
    (first : ProgramFirstStreamRead.First program world (NativeGoldKeySwitchSampling.phase selected.1.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) (otherSafe : ¬ ProgramReceiptCoverage.Bad program other)
    (collisionSafe : ¬ ProgramReceiptCollision.Bad program world) :
    work.sampled.pairs.take j.val = otherWork.sampled.pairs.take otherJ.val := by
  have leftBinding := compression_binding_at ctx single memory world work progress computed framed size j selected selectedAt
  have rightBinding := compression_binding_at otherCtx otherSingle otherMemory other otherWork otherProgress otherComputed
    otherFramed otherSize otherJ otherSelected otherSelectedAt
  have ordinal := (compression_binding_matches ctx otherCtx work otherWork selected otherSelected j.val otherJ.val
    leftBinding rightBinding same).1
  have left := compression_receipt_sequence ctx single memory world work progress computed framed size j selected selectedAt
  have right := compression_receipt_sequence otherCtx otherSingle otherMemory other otherWork otherProgress otherComputed
    otherFramed otherSize otherJ otherSelected otherSelectedAt
  have matched := NativeGoldKeySwitchReceiptSequence.matching work.bound.parent otherWork.bound.parent world other
    work.sampled.entries otherWork.sampled.entries j.val _ _ left.1 (by simpa only [ordinal] using right.1)
    left.2 (by simpa only [ordinal] using right.2) same
  have original := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) computed
  have otherOriginal := NativeGoldKeySwitchInput.program_origin otherCtx otherSingle otherMemory other otherWork (.done otherProgress) otherComputed
  have trace := NativeGoldKeySwitchSampling.compress_trace (ctx.input.parameters 3).width ctx.fieldFuel
    (ctx.input.parameters 3).numVariables.val ⟨work.bound.parent, []⟩ world
  have otherTrace := NativeGoldKeySwitchSampling.compress_trace (otherCtx.input.parameters 3).width otherCtx.fieldFuel
    (otherCtx.input.parameters 3).numVariables.val ⟨otherWork.bound.parent, []⟩ other
  have old := ReceiptCandidateCompletion.old_packet (fun candidate => OracleProgram.runPrefix first.position program candidate) world other fiber
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_take, NativeGoldNttRelationSampling.Compression.pairs, List.getElem?_map, ←ordinal]
  by_cases earlier : i < j.val
  · have h : i < work.sampled.entries.length := by omega
    have otherH : i < otherWork.sampled.entries.length := by omega
    let leftEntry := work.sampled.entries[i]
    let rightEntry := otherWork.sampled.entries[i]
    have leftAt : work.sampled.entries[i]? = some leftEntry := List.getElem?_eq_getElem h
    have rightAt : otherWork.sampled.entries[i]? = some rightEntry := List.getElem?_eq_getElem otherH
    have frame := NativeGoldKeySwitchReceiptSequence.earlier_frame matched earlier leftAt rightAt
    have checked := ((trace.completed work.sampled original.2.1).2 leftEntry (List.mem_of_getElem? leftAt)).resolve_left List.not_mem_nil
    have otherChecked := ((otherTrace.completed otherWork.sampled otherOriginal.2.1).2 rightEntry (List.mem_of_getElem? rightAt)).resolve_left List.not_mem_nil
    have leftNamed := earlier_receipt_named program ctx single memory world work progress computed observed framed size
      earlier leftEntry selected leftAt selectedAt first safe
    have rightNaming : ∀ input (witness : ProgramFirstStreamRead.First program other input),
        input = (NativeGoldKeySwitchSampling.phase otherSelected.1.request).pending.input →
        rightEntry.1.state.phase.consumed ∈ ReceiptPayloadView.payloads (OracleProgram.runPrefix witness.position program other).run.2 := by
      intro input witness equal
      cases equal
      exact earlier_receipt_named program otherCtx otherSingle otherMemory other otherWork otherProgress
        otherComputed otherObserved otherFramed otherSize (by omega) rightEntry otherSelected rightAt otherSelectedAt witness otherSafe
    have rightNamed := rightNaming _ (ProgramFirstReadFiber.transport first other old) same
    simp only [ProgramFirstReadFiber.position] at rightNamed
    have agreement := NativeGoldKeySwitchReceiptSequence.pair_on_fiber (OracleProgram.prefix_replay first.position program)
      world other checked otherChecked leftNamed rightNamed fiber frame
    have equal := agreement.resolve_right (fun bad => collisionSafe (ProgramReceiptCollision.prefix_covers program world first.position bad))
    simp only [earlier, ite_true, leftAt, rightAt, Option.map_some, equal]
  · simp only [earlier, ite_false]

/-- A source recognized by the shared ledger at this cut has the same
immutable owner log in both complete histories on the fiber. -/
theorem compression_source_owner_on_fiber {A : Type} (program : OracleProgram.Program A)
    (dummy : NativeRootMessage.Digest) (world other : World) (input : InputIndexedOracle.Input)
    (key : NativeCanonicalLookupWire.Source) (first : ProgramFirstStreamRead.First program world input)
    (direct : key ∈ NativeParentLedger.direct input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run) :
    SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
    SourceHistoryOwnerLog.selected (run program other).run.2 key.1 key.2 := by
  let history (candidate : World) := (OracleProgram.runPrefix first.position program candidate).run.2
  have old := ReceiptCandidateCompletion.old_packet
    (fun candidate => OracleProgram.runPrefix first.position program candidate) world other fiber
  have historyEq : history other = history world := congrArg Prod.snd old
  let otherFirst := ProgramFirstReadFiber.transport first other old
  have left := ProgramSourceReadCut.resolved dummy first key (List.mem_append_left _ direct)
  have right := ProgramSourceReadCut.resolved dummy otherFirst key (List.mem_append_left _ direct)
  have position : otherFirst.position = first.position := ProgramFirstReadFiber.position first other old
  rw [position] at right
  rw [left, right]
  exact congrArg (fun log => SourceHistoryOwnerLog.selected log key.1 key.2) historyEq.symm

/-- The original known-input owner log is determined by the common
receipt-completed first-read history and the original source attachment. -/
theorem compression_bound_owner_on_fiber {A Memory : Type} (program : OracleProgram.Program A)
    (dummy : NativeRootMessage.Digest) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world other : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (ordinal : Fin (ctx.input.parameters 3).numVariables.val) (entry : NativeGoldKeySwitchReceiptSequence.Entry)
    (found : work.sampled.entries[ordinal.val]? = some entry)
    (first : ProgramFirstStreamRead.First program world (NativeGoldKeySwitchSampling.phase entry.1.request).pending.input)
    (fiber : (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) other).run =
      (ReceiptCandidateCompletion.extend (fun candidate => OracleProgram.runPrefix first.position program candidate) world).run) :
    SourceHistoryOwnerLog.selected (run program world).run.2 work.bound.context ctx.input.proof.input =
    SourceHistoryOwnerLog.selected (run program other).run.2 work.bound.context ctx.input.proof.input :=
  compression_source_owner_on_fiber program dummy world other _ (work.bound.context, ctx.input.proof.input) first
    (compression_source_direct ctx single memory world work progress computed framed size ordinal entry found) fiber

/-- Fixing the initial difference and every preceding raw matrix fixes the
full dependent table passed to the selected compression round. -/
theorem compression_incoming_congr {width n : ℕ}
    {left right : Compression} {i j : ℕ}
    {difference otherDifference : MatrixFold.Cube n → Fin width → NativeFields.Goldilocks}
    (equalPairs : left.pairs.take i = right.pairs.take j) (same : difference = otherDifference) :
    ((left.pairs.take i).map (NativeGoldPackedMeaning.pairValue width)).foldl
        PackedSumcheckSubclaim.Query.partialFoldStep ⟨n, difference⟩ =
      ((right.pairs.take j).map (NativeGoldPackedMeaning.pairValue width)).foldl
        PackedSumcheckSubclaim.Query.partialFoldStep ⟨n, otherDifference⟩ := by
  rw [equalPairs, same]

open MeasureTheory ProbabilityTheory in
/-- An original four-lane known-input request has the conditional
erasure bound on its framed, receipt-completed first-read history. -/
theorem compression_conditional_erasure {A Memory : Type} (program : OracleProgram.Program A) (ctx : Context)
    (single : NativeGoldPcsProgram.Scheduler Memory) (memory : Memory) (world : World)
    (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (computed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (observed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.2.Sublist (run program world).run.2)
    (framed : NativeTranscriptFraming.Framed ctx.parent) (size : ctx.table.values.length ≤ 2048)
    (width : (ctx.input.parameters 3).width.val = 4)
    (ordinal : ℕ) (entry : NativeGoldNttRelationSampling.Draw × NativeGoldCoefficientsQuery.Pair)
    (found : work.sampled.entries[ordinal]? = some entry) :
    let request := entry.1.request
    ∃ (small : 2 * request.count.val ≤ NativeFields.goldilocksModulus)
      (first : ProgramFirstStreamRead.First program world (NativeGoldKeySwitchSampling.phase request).pending.input),
      ∀ {n : ℕ} (table : MatrixFold.Cube (n+1) → Fin request.count.val → NativeFields.Goldilocks), table ≠ 0 →
        let past := ReceiptCandidateCompletion.extend (fun other => OracleProgram.runPrefix first.position program other)
        (InputIndexedOracle.law[|{other | (past other).run = (past world).run}])
          {other | NativeGoldKeySwitchSampling.erases request small table other} ≤ (1 : ENNReal) / 2^244 := by
  dsimp only
  have positive : (ctx.input.parameters 3).width.val ≠ 0 := by rw [width]; decide
  obtain ⟨_, count, _, ⟨first⟩⟩ := NativeGoldKeySwitchInput.compression_first_read program ctx single memory world
    work progress computed observed positive entry (List.mem_of_getElem? found)
  obtain ⟨frames, encoded, _⟩ := compression_request_framed ctx single memory world work progress
    computed framed size ordinal entry found
  have countFour : entry.1.request.count.val = 4 := (congrArg (fun count : NativeUsizeMessage.Usize => count.val) count).trans width
  have small : 2 * entry.1.request.count.val ≤ NativeFields.goldilocksModulus := by
    rw [countFour]
    decide +kernel
  refine ⟨small, first, fun {n} table nonzero => ?_⟩
  apply (NativeGoldKeySwitchSampling.conditional_erases program world entry.1.request first frames encoded
    NativeGoldColumnAuthentication.encoding (fun _ => 0) NativeMerkleShapeFamily.shape small table nonzero).trans
  rw [countFour]
  exact NativeGoldKeySwitchSampling.width_four_erasure_rate

theorem program {Memory : Type} (ctx : Context) (single : NativeGoldPcsProgram.Scheduler Memory)
    (memory : Memory) (world : World) (work : Work) (progress : NativeGoldRelationOpenings.Progress Memory)
    (executed : (run (NativeGoldKeySwitchInput.program ctx single memory) world).run.1 = .verification work (.done progress))
    (size : ctx.table.values.length ≤ 2048)
    (small : (ctx.input.parameters 3).width.val ≤ 4 ∧ (ctx.input.parameters 3).numVariables.val ≤ 21) :
    Extends ctx.parent progress.parent := by
  have original := NativeGoldKeySwitchInput.program_origin ctx single memory world work (.done progress) executed
  have bound := binding ctx world work.bound original.1 size
  have sampled := compression (ctx.input.parameters 3).width ctx.fieldFuel (ctx.input.parameters 3).numVariables.val
    ⟨work.bound.parent,[]⟩ world work.sampled original.2.1
  have trace := NativeGoldRelationOpenings.loop_trace ctx.tables work.query ctx.fieldFuel single ctx.workerFuel 0
    (NativeGoldKeySwitchInput.items ctx work) ⟨work.sampled.parent,memory,[]⟩ world
  have calls : ∀ item ∈ NativeGoldKeySwitchInput.items ctx work,
      item.1.1.parameters.width.val ≤ 4 ∧ item.1.1.parameters.numVariables.val ≤ 21 := by
    intro item member
    have same := List.mem_singleton.mp member
    subst item
    exact small
  have opened := NativeGoldRelationTranscriptExtension.openings_trace trace calls progress original.2.2.2
  exact bound.trans (sampled.trans opened)

end
end FormalProof4FHE.HasteBoots.NativeGoldKeySwitchInputFrames
