module

public import FormalProof4FHE.HasteBoots.ClosedByteMachineBabyBearFieldWork
public import FormalProof4FHE.HasteBoots.FactorPosteriorMismatch
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearSingleIndexCut

open MeasureTheory ProbabilityTheory
open InputIndexedOracle (Input World law)
open NativeRootMessage (Digest)
open NativeTranscript (Transcript Observation utf8)
open NativeBabyBearSingleOpening (verifyFromParameters verifyResponses accepted_origin bindQuery bindResponses
  queryBytes responsesCodec random)
open NativeBabyBearColumnChecks (BatchParameters RawQuery QueryPair prepareResponses structuredWeights)
open NativeBabyBearColumnAuthentication (Column Row)
open NativeBrakedownParameters (Geometry)
open NativeUsizeMessage (Usize)
open OracleProgram (Program run)
open NativePrimeIndexExtension (prime_finished index_prepare)
open ClosedByteMachineBabyBearFieldWork (single_queryBytes_wire)

theorem response_index_first_read {A : Type}
    (g : Geometry) (width coefficientBlocks left : ℕ)
    (query : List (QueryPair width)) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (weights : List NativeFieldRepresentation.BabyWord) (parent : Transcript)
    (domain count : Usize) (root : Digest) (columns : List Column)
    (program : Program A) (world : World) (positive : 0 < count.val)
    (accepted : (run (verifyResponses g width coefficientBlocks left query claim raw weights parent count domain root columns)
      world).run.1 = true)
    (included : (run (verifyResponses g width coefficientBlocks left query claim raw weights parent count domain root columns)
      world).run.2.Sublist (run program world).run.2) :
    Nonempty (ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (bindResponses parent raw) NativeGoldPcsColumns.label domain count)) := by
  obtain ⟨responses, _, prepared, _, _, _, valid⟩ := NativeBabyBearSingleOpening.verifyResponses_accepted g
    width coefficientBlocks left query claim raw weights parent count domain root columns world accepted
  let key := NativePrequeryIndexLaw.requestInput (bindResponses parent raw) NativeGoldPcsColumns.label domain count
  let bytes := List.ofFn (InputIndexedOracle.block world key 0 (count.val * 8))
  have observed : Observation.output key 0 bytes ∈
      (run (NativeIndexRequest.request (bindResponses parent raw) NativeGoldPcsColumns.label domain count) world).run.2 := by
    rw [NativePrequeryIndexLaw.request_run _ _ _ _ _ valid]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  have size : bytes.length = count.val * 8 := List.length_ofFn
  have nonempty : bytes ≠ [] := by
    intro empty
    rw [empty, List.length_nil] at size
    omega
  apply ProgramFirstStreamRead.of_output program world key 0 bytes nonempty
  apply included.subset
  simp only [verifyResponses, prepared, OracleProgram.run_bind, ObservationReplay.run_bind]
  exact List.mem_append_left _ observed

/-- Recover the first read of the actual index key from an accepted
parameterized single call in a larger trace. -/
theorem first_index_of_accepted {A : Type}
    (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses) (parent : Transcript)
    (root : Digest) (columns : List Column) (program : Program A) (world : World)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true)
    (included : (run (verifyFromParameters parameters fuel query claim raw parent root columns)
      world).run.2.Sublist (run program world).run.2) :
    ∃ g state next, NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
      (run (random g fuel (bindQuery parent context root query claim)) world).run.1 = .finished state next ∧
      Nonempty (ProgramFirstStreamRead.First program world (NativePrequeryIndexLaw.requestInput
        (bindResponses next raw) NativeGoldPcsColumns.label parameters.code.blocks parameters.queries)) := by
  obtain ⟨g, checked, state, next, built, _, completed, verified, logs⟩ :=
    accepted_origin parameters fuel query claim raw parent root columns world accepted
  refine ⟨g, state, next, built, completed, ?_⟩
  have positive := Nat.pos_of_ne_zero (NativeBrakedownParameters.build_spec NativeGoldBlockCode.description parameters g built).basic.2.2.2
  apply response_index_first_read g _ _ _ checked claim raw _ next parameters.code.blocks parameters.queries root columns
    program world positive verified
  rw [logs] at included
  exact (List.sublist_append_right _ _).trans ((List.sublist_cons_self _ _).trans included)

/-- The exact index key following a finished BabyBear single request
carries the original root through its adjacent context and query frames. -/
theorem index_mentions_root (g : Geometry) (fuel : ℕ)
    (parent : Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (beforeValid : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (context root : Digest) (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (domain count : Usize) (world : World) (state : NativeFieldVector.State) (next : Transcript)
    (completed : (run (random g fuel (bindQuery parent context root query claim)) world).run.1 = .finished state next) :
    (context, root) ∈ NativeParentLedger.direct
      (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count) := by
  let bound := bindQuery parent context root query claim
  let responded := bindResponses next raw
  let prepared := NativeIndexRequest.prepare responded domain
  let indexBytes := TranscriptFrame.littleEndian 8 (count.val * 8)
  let requested := NativeTranscript.absorb prepared 2 NativeGoldPcsColumns.label indexBytes
  have collected := prime_finished NativeFields.babyBearModulus fuel bound .vector NativeBabyBearSingleFieldInput.label
    g.randomCount world (by decide +kernel) state next completed
  have response := NativeBabyBearSingleOpening.bindResponses_extends next raw responseFits
  have preparation := index_prepare responded domain
  have index : NativeTranscriptExtension.Extends prepared requested :=
    NativeTranscriptExtension.absorb prepared 2 NativeGoldPcsColumns.label indexBytes
      ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel,
        by change (TranscriptFrame.littleEndian 8 (count.val * 8)).length < _
           rw [TranscriptFrame.littleEndian_length]
           decide +kernel⟩
  obtain ⟨after, afterValid, spelling, _⟩ := collected.trans (response.trans (preparation.trans index))
  let wireQuery := NativeBabyBearBatchRoot.wireQuery query
  let wireClaim := NativeBabyBearBatchRoot.wireRow claim
  let contextFrame := SingleOpeningExposure.contextFrame context
  let openingFrame := SingleOpeningExposure.openingFrame root wireQuery wireClaim
  have keyEq : requested.input = SingleOpeningExposure.input before after context root wireQuery wireClaim := by
    rw [spelling]
    change (bindQuery parent context root query claim).input ++ _ = _
    unfold bindQuery SingleOpeningExposure.input SingleOpeningExposure.frames
    rw [single_queryBytes_wire, SingleOpeningExposure.encodeMany_append]
    change ((parent.input ++ TranscriptFrame.encode contextFrame) ++ TranscriptFrame.encode openingFrame) ++ _ = _
    rw [encoded]
    simp only [TranscriptFrame.encodeMany, List.append_assoc]
    rfl
  have valid : ∀ entry ∈ SingleOpeningExposure.frames before after context root wireQuery wireClaim,
      TranscriptFrame.Valid entry := by
    intro entry member
    change entry ∈ before ++ contextFrame :: openingFrame :: after at member
    rcases List.mem_append.mp member with old | later
    · exact beforeValid entry old
    rcases List.mem_cons.mp later with rfl | later
    · exact ⟨by change (utf8 "mw brakedown row-code v2").length < _; decide +kernel,
        by change (List.ofFn context).length < _; rw [List.length_ofFn]; decide +kernel⟩
    rcases List.mem_cons.mp later with rfl | tail
    · refine ⟨by change (utf8 "mw commitment and query").length < _; decide +kernel, ?_⟩
      rw [single_queryBytes_wire] at queryFits
      exact queryFits
    · exact afterValid entry tail
  change (context, root) ∈ NativeParentLedger.direct requested.input
  rw [keyEq]
  exact SingleOpeningExposure.mentioned before after context root wireQuery wireClaim valid

/-- An early quote for an unread single-opening challenge incurs the retained
prefix-guess charge and one fresh digest charge across all completion fuels. -/
theorem conditional_early_receipt_bound {P : Type} {past : World → NativeTranscript.Execution P}
    (replay : ObservationReplay.Replayable past) (world : World)
    (g : Geometry) (parent : Transcript) (frames : List TranscriptFrame.Frame)
    (encoded : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = TranscriptFrame.encodeMany frames)
    (valid : ∀ entry ∈ frames, TranscriptFrame.Valid entry)
    (enough : 9 ≤ g.randomCount.val)
    (unseen : CausalStreamExposure.seen (past world).run.2
      (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
        NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = false)
    (quote : Input) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next,
        (run (random g fuel parent) other).run.1 = .finished state next ∧
        (NativeTranscript.receipt other state.phase.consumed).run.1 = quote} ≤
      ((NativeReceiptPrefixView.guesses 36 (past world).run.2).card : ENNReal) / (256 : ENNReal)^36 +
      1 / (2 : ENNReal)^512 :=
  NativeBabyBearBatchRoot.conditional_finished_receipt_bound_at_label replay world g parent
    NativeBabyBearSingleFieldInput.label frames encoded valid enough unseen quote

def indexSuffix (receipt : Input) (raw : NativeBabyBearSingleOpening.Responses)
    (domain count : Usize) : List TranscriptFrame.Frame :=
  [⟨5, NativeBabyBearSingleFieldInput.label, receipt⟩,
   ⟨1, utf8 "mw linear responses", responsesCodec.encode raw⟩,
   ⟨1, utf8 "index domain", TranscriptFrame.littleEndian 8 domain.val⟩,
   ⟨2, NativeGoldPcsColumns.label, TranscriptFrame.littleEndian 8 (count.val * 8)⟩]

/-- The single-opening index key appends the digest of the actual consumed
bytes to the pending field request, including rejected field candidates. -/
theorem index_spelling (g : Geometry) (fuel : ℕ) (parent : Transcript)
    (frames : List TranscriptFrame.Frame)
    (encoded : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = TranscriptFrame.encodeMany frames)
    (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (random g fuel parent) world).run.1 = .finished state next) :
    NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count =
      TranscriptFrame.encodeMany
        (frames ++ indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1 raw domain count) := by
  let phase := NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
    NativeBabyBearSingleFieldInput.label g.randomCount
  let initial := NativeFieldVector.initial phase g.randomCount.val
  obtain ⟨log, collected, completed, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
    g.randomCount.val (NativePrimeRequest.prepare parent .vector) NativeBabyBearSingleFieldInput.label
    world state next finished
  have header := NativeFieldVector.header_preserved NativeFields.babyBearModulus fuel initial world
  change NativeFieldVector.execute NativeFields.babyBearModulus fuel initial world = (state, log) at collected
  rw [collected] at header
  have pending : state.phase.pending.input = TranscriptFrame.encodeMany frames :=
    (congrArg NativeTranscript.Transcript.input header.1).trans encoded
  have label : state.phase.label = NativeBabyBearSingleFieldInput.label := header.2
  have nextInput : next.input = TranscriptFrame.encodeMany frames ++
      TranscriptFrame.encode ⟨5, NativeBabyBearSingleFieldInput.label,
        (NativeTranscript.receipt world state.phase.consumed).run.1⟩ := by
    rw [completed]
    change state.phase.pending.input ++ TranscriptFrame.encode
      ⟨5, state.phase.label, (NativeTranscript.receipt world state.phase.consumed).run.1⟩ = _
    rw [pending, label]
  unfold NativePrequeryIndexLaw.requestInput NativeIndexRequest.prepare
    bindResponses NativeTranscript.appendBytes NativeTranscript.absorb
  rw [nextInput]
  simp only [SingleOpeningExposure.encodeMany_append, indexSuffix, TranscriptFrame.encodeMany,
    List.append_nil, List.append_assoc]

/-- Recover the field key and quoted digest from a framed single index key. -/
def fieldReceiptQuote (input : Input) : Option (Input × Input) := do
  let frames ← TranscriptFrame.decodeAll input
  match frames.reverse with
  | index :: domain :: response :: receipt :: field :: rest =>
    if index.kind = 2 ∧ index.label = NativeGoldPcsColumns.label ∧
       domain.kind = 1 ∧ domain.label = utf8 "index domain" ∧
       response.kind = 1 ∧ response.label = utf8 "mw linear responses" ∧
       receipt.kind = 5 ∧ receipt.label = NativeBabyBearSingleFieldInput.label ∧
       field.kind = 4 ∧ field.label = receipt.label then
      some (TranscriptFrame.encodeMany ((field :: rest).reverse), receipt.message)
    else none
  | _ => none

theorem fieldReceiptQuote_native (before : List TranscriptFrame.Frame) (samples : Usize)
    (receipt : Input) (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize)
    (valid : ∀ entry ∈ (before ++ [NativeBabyBearSingleFieldInput.fieldFrame samples]) ++
      indexSuffix receipt raw domain count, TranscriptFrame.Valid entry) :
    let frames := before ++ [NativeBabyBearSingleFieldInput.fieldFrame samples]
    fieldReceiptQuote (TranscriptFrame.encodeMany (frames ++ indexSuffix receipt raw domain count)) =
      some (TranscriptFrame.encodeMany frames, receipt) := by
  intro frames
  unfold fieldReceiptQuote
  rw [TranscriptFrame.decodeAll_encodeMany _ valid]
  simp only [Option.bind_eq_bind, Option.bind_some, frames, indexSuffix, NativeBabyBearSingleFieldInput.fieldFrame,
    List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.append_assoc, true_and, ite_true, List.reverse_reverse]

theorem fieldReceiptQuote_actual (g : Geometry) (fuel : ℕ) (parent : Transcript)
    (before : List TranscriptFrame.Frame)
    (encoded : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input =
        TranscriptFrame.encodeMany (before ++ [NativeBabyBearSingleFieldInput.fieldFrame g.randomCount]))
    (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (random g fuel parent) world).run.1 = .finished state next)
    (valid : ∀ entry ∈ (before ++ [NativeBabyBearSingleFieldInput.fieldFrame g.randomCount]) ++
      indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1 raw domain count,
        TranscriptFrame.Valid entry) :
    fieldReceiptQuote (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count) =
      some ((NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
        NativeBabyBearSingleFieldInput.label g.randomCount).pending.input,
        (NativeTranscript.receipt world state.phase.consumed).run.1) := by
  rw [index_spelling g fuel parent _ encoded raw domain count world state next finished, encoded]
  exact fieldReceiptQuote_native before g.randomCount _ raw domain count valid

def randomFrames (count : Usize) : List TranscriptFrame.Frame :=
  [SingleOpeningFieldInputView.typedFrame, SingleOpeningFieldInputView.primeFrame,
    NativeBabyBearSingleFieldInput.fieldFrame count]

theorem random_input (parent : Transcript) (count : Usize) :
    (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label count).pending.input =
        parent.input ++ TranscriptFrame.encodeMany (randomFrames count) := by
  change (NativeTranscript.absorb (NativePrimeRequest.prepare parent .vector) 4
    NativeBabyBearSingleFieldInput.label _).input = _
  unfold NativeTranscript.absorb
  rw [NativePrimeRequest.prepare_input]
  simp [randomFrames, SingleOpeningFieldInputView.typedFrame, SingleOpeningFieldInputView.primeFrame,
    NativeBabyBearSingleFieldInput.fieldFrame, TranscriptFrame.encodeMany, List.append_assoc]

/-- Infer the field sample count from the index quote and check the exact
reconstructed request under the trusted transcript profile. -/
noncomputable def decodeReceiptQuote (profile : Digest) (input : Input) :
    Option NativeBabyBearBatchRoot.ReceiptQuote := by
  classical
  exact do
    let (fieldKey, quote) ← fieldReceiptQuote input
    let frames ← TranscriptFrame.decodeAll fieldKey
    let field ← frames.reverse.head?
    let count ← NativeIndexInputView.readU64 (field.message.drop 16)
    let parent : Transcript := ⟨TranscriptFrame.encodeMany (frames.reverse.drop 3).reverse, profile⟩
    if checked : 9 ≤ count.val ∧
        (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
          NativeBabyBearSingleFieldInput.label count).pending.input = TranscriptFrame.encodeMany frames ∧
        (∀ entry ∈ frames, TranscriptFrame.Valid entry) then
      some ⟨NativeBabyBearBatchRoot.receiptGeometry count, parent, frames, NativeBabyBearSingleFieldInput.label,
        checked.2.1, checked.2.2, checked.1, quote⟩
    else none

theorem decodeReceiptQuote_native (parent : Transcript) (count : Usize) (enough : 9 ≤ count.val)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (receipt input : Input)
    (parsed : fieldReceiptQuote input = some (TranscriptFrame.encodeMany (before ++ randomFrames count), receipt))
    (valid : ∀ entry ∈ before ++ randomFrames count, TranscriptFrame.Valid entry) :
    decodeReceiptQuote parent.profile input =
      some ⟨NativeBabyBearBatchRoot.receiptGeometry count, parent, before ++ randomFrames count,
        NativeBabyBearSingleFieldInput.label, by
          change (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
            NativeBabyBearSingleFieldInput.label count).pending.input = _
          rw [random_input, encoded, SingleOpeningExposure.encodeMany_append],
        valid, enough, receipt⟩ := by
  have strip : (((before ++ randomFrames count).reverse).drop 3).reverse = before := by
    simp [randomFrames, List.reverse_append]
  have head : (before ++ randomFrames count).reverse.head? =
      some (NativeBabyBearSingleFieldInput.fieldFrame count) := by
    simp [randomFrames, List.reverse_append]
  have tail : (NativeBabyBearSingleFieldInput.fieldFrame count).message.drop 16 =
      TranscriptFrame.littleEndian 8 count.val := by
    change (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
      TranscriptFrame.littleEndian 8 count.val).drop 16 = _
    simpa only [TranscriptFrame.littleEndian_length] using
      (List.drop_left (l₁ := TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus)
        (l₂ := TranscriptFrame.littleEndian 8 count.val))
  have restored : (⟨TranscriptFrame.encodeMany before, parent.profile⟩ : Transcript) = parent := by
    cases parent
    simp_all
  have exactKey : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label count).pending.input =
        TranscriptFrame.encodeMany (before ++ randomFrames count) := by
    rw [random_input, encoded, SingleOpeningExposure.encodeMany_append]
  simp only [decodeReceiptQuote, parsed, Option.bind_eq_bind, Option.bind_some,
    TranscriptFrame.decodeAll_encodeMany _ valid, head, tail, NativeIndexInputView.readU64_encode, strip, restored]
  split
  · rfl
  · rename_i rejected
    exact False.elim (rejected ⟨enough, by simpa only [strip, restored] using exactKey, valid⟩)

noncomputable def selectReceiptQuote {S A : Type} (step : S → OracleMachine.Command S A)
    (profile : Digest) (packet : (S ⊕ A) × List Observation) : Option NativeBabyBearBatchRoot.ReceiptQuote :=
  NativeBabyBearBatchRoot.selectReceiptQuote step
    (fun old => (CausalStreamExposure.firstRead step old).bind (decodeReceiptQuote profile))
    packet fieldReceiptQuote

/-- The closed byte machine pays for early single-opening receipt quotes
over all first-read instructions, decoded sample counts and completion fuels. -/
theorem receipt_lifetime_le_work (code : List ClosedByteMachine.Instruction) (publicData : Input)
    (privateData : ClosedByteMachine.Tape → Input) (profile : Digest) :
    law {world | ∃ fuel, NativeBabyBearBatchRoot.receiptQuoteEvent
      (selectReceiptQuote (ClosedByteMachineRequest.command code publicData) profile)
      (ClosedByteMachineGoldRisk.history code publicData privateData fuel world).run world} ≤
        (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData :=
  ClosedByteMachineBabyBearReceiptWork.lifetime_le_work code publicData privateData
    (fun old => (CausalStreamExposure.firstRead (ClosedByteMachineRequest.command code publicData) old).bind
      (decodeReceiptQuote profile)) fieldReceiptQuote

theorem receipt_event_of_finished {S A : Type} (step : S → OracleMachine.Command S A)
    (packet : (S ⊕ A) × List Observation) (g : Geometry) (fuel : ℕ) (parent : Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (enough : 9 ≤ g.randomCount.val)
    (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (random g fuel parent) world).run.1 = .finished state next)
    (first : CausalStreamExposure.firstRead step packet =
      some (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count))
    (unseen : CausalStreamExposure.seen packet.2
      (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
        NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = false)
    (valid : ∀ entry ∈ (before ++ randomFrames g.randomCount) ++
      indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1 raw domain count,
        TranscriptFrame.Valid entry) :
    NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote step parent.profile) packet world := by
  let frames := before ++ randomFrames g.randomCount
  have key : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = TranscriptFrame.encodeMany frames := by
    rw [random_input, encoded, SingleOpeningExposure.encodeMany_append]
  have keyShape : frames = (before ++ [SingleOpeningFieldInputView.typedFrame,
      SingleOpeningFieldInputView.primeFrame]) ++ [NativeBabyBearSingleFieldInput.fieldFrame g.randomCount] := by
    simp [frames, randomFrames, List.append_assoc]
  have parsed := fieldReceiptQuote_actual g fuel parent _ (key.trans (congrArg TranscriptFrame.encodeMany keyShape))
    raw domain count world state next finished (by rw [← keyShape]; exact valid)
  rw [key] at parsed
  have decoded := decodeReceiptQuote_native parent g.randomCount enough before encoded _ _ parsed
    (fun entry member => valid entry (List.mem_append_left _ member))
  simp only [NativeBabyBearBatchRoot.receiptQuoteEvent, selectReceiptQuote, NativeBabyBearBatchRoot.selectReceiptQuote,
    first, Option.bind_eq_bind, Option.bind_some, parsed, decoded, NativeBabyBearBatchRoot.receiptGeometry, key, ite_true]
  exact ⟨unseen, fuel, state, next, finished, rfl⟩

open ClosedByteMachine (Instruction State Tape initialise take)
open ClosedByteMachineGoldRisk (history)

/-- Charge an early quote in the composed trace to the attacker instruction
that first read the same index key before verifier handoff. -/
theorem handoff_receipt_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (verify : State → Program A) (profile : Digest) :
    law {world | ∃ fuel input,
      let composed := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
      ∃ first : ProgramFirstStreamRead.First composed world input,
      CausalStreamExposure.seen (history code publicData privateData fuel world).run.2 input = true ∧
      NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step profile)
        (OracleProgram.runPrefix first.position composed world).run world} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  refine (measure_mono ?_).trans (receipt_lifetime_le_work code publicData privateData profile)
  rintro world ⟨fuel, input, first, touched, receipt⟩
  obtain ⟨index, _, selected, sameLog⟩ := ClosedByteMachineBabyBearReceiptWork.firstRead_at_attacker_prefix
    code publicData privateData fuel verify world input first touched
  refine ⟨index, ?_⟩
  have original := first.selected
  simp only [NativeBabyBearBatchRoot.receiptQuoteEvent, selectReceiptQuote, NativeBabyBearBatchRoot.selectReceiptQuote,
    selected, original, Option.bind_eq_bind, Option.bind_some, sameLog] at receipt ⊢
  exact receipt

theorem receiptFrames_valid (parent : Transcript) (before : List TranscriptFrame.Frame)
    (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (context root : Digest) (query : RawQuery) (claim : Row)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (raw : NativeBabyBearSingleOpening.Responses)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (samples domain count : Usize) (world : World) (consumed : Input) :
    ∃ boundFrames,
      (bindQuery parent context root query claim).input = TranscriptFrame.encodeMany boundFrames ∧
      ∀ entry ∈ (boundFrames ++ randomFrames samples) ++
        indexSuffix (NativeTranscript.receipt world consumed).run.1 raw domain count, TranscriptFrame.Valid entry := by
  let contextFrame : TranscriptFrame.Frame := ⟨1, utf8 "mw brakedown row-code v2", List.ofFn context⟩
  let queryFrame : TranscriptFrame.Frame := ⟨1, utf8 "mw commitment and query", queryBytes root query claim⟩
  refine ⟨before ++ [contextFrame, queryFrame], ?_, ?_⟩
  · unfold bindQuery NativeTranscript.appendBytes NativeTranscript.absorb
    rw [encoded, SingleOpeningExposure.encodeMany_append]
    simp [TranscriptFrame.encodeMany, List.append_assoc, contextFrame, queryFrame]
  · intro entry member
    rcases List.mem_append.mp member with field | suffix
    · rcases List.mem_append.mp field with bound | field
      · rcases List.mem_append.mp bound with prior | adjacent
        · exact validBefore entry prior
        simp only [List.mem_cons, List.not_mem_nil, or_false] at adjacent
        rcases adjacent with rfl | rfl
        · exact ⟨by change (utf8 "mw brakedown row-code v2").length < _; decide +kernel,
            by change (List.ofFn context).length < _; rw [List.length_ofFn]; decide +kernel⟩
        · exact ⟨by change (utf8 "mw commitment and query").length < _; decide +kernel, queryFits⟩
      · simp only [randomFrames, List.mem_cons, List.not_mem_nil, or_false] at field
        rcases field with rfl | rfl | rfl
        · unfold TranscriptFrame.Valid; decide +kernel
        · unfold TranscriptFrame.Valid; decide +kernel
        · refine ⟨by change NativeBabyBearSingleFieldInput.label.length < _; decide +kernel, ?_⟩
          change (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
            TranscriptFrame.littleEndian 8 samples.val).length < _
          rw [List.length_append, TranscriptFrame.littleEndian_length, TranscriptFrame.littleEndian_length]
          decide +kernel
    · simp only [indexSuffix, List.mem_cons, List.not_mem_nil, or_false] at suffix
      rcases suffix with rfl | rfl | rfl | rfl
      · refine ⟨by change NativeBabyBearSingleFieldInput.label.length < _; decide +kernel, ?_⟩
        change (NativeTranscript.receipt world consumed).run.1.length < _
        rw [NativeTranscript.receipt_length]
        decide +kernel
      · exact ⟨by change (utf8 "mw linear responses").length < _; decide +kernel, responseFits⟩
      · refine ⟨by change (utf8 "index domain").length < _; decide +kernel, ?_⟩
        change (TranscriptFrame.littleEndian 8 domain.val).length < _
        rw [TranscriptFrame.littleEndian_length]
        decide +kernel
      · refine ⟨by change NativeGoldPcsColumns.label.length < _; decide +kernel, ?_⟩
        change (TranscriptFrame.littleEndian 8 (count.val * 8)).length < _
        rw [TranscriptFrame.littleEndian_length]
        decide +kernel

/-- A direct accepted single opening with an early index read, allowing
the opening arguments and collector fuel to depend on the attacker result. -/
def acceptedEarly {A : Type} (attacker : Program A) (verify : A → Program Bool)
    (profile : Digest) (world : World) : Prop :=
  (run (OracleProgram.bind attacker verify) world).run.1 = true ∧
  ∃ (parameters : BatchParameters) (fuel : ℕ) (role : NativeBrakedownCalibration.Role)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (root : Digest) (columns : List Column) (before : List TranscriptFrame.Frame),
    parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role ∧
    parent.profile = profile ∧ parent.input = TranscriptFrame.encodeMany before ∧
    (∀ entry ∈ before, TranscriptFrame.Valid entry) ∧
    (queryBytes root query claim).length < TranscriptFrame.lengthLimit ∧
    (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit ∧
    verify (run attacker world).run.1 =
      verifyFromParameters parameters fuel query claim raw parent root columns ∧
    ∃ g state next,
      NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
      let bound := bindQuery parent context root query claim
      (run (random g fuel bound) world).run.1 = .finished state next ∧
      ∃ first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world
        (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
          parameters.code.blocks parameters.queries),
        CausalStreamExposure.seen (OracleProgram.runPrefix first.position (OracleProgram.bind attacker verify) world).run.2
          (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
            NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = false

theorem acceptedEarly_attacker_read {A : Type} (attacker : Program A) (verify : A → Program Bool)
    (profile : Digest) (world : World) (early : acceptedEarly attacker verify profile world) :
    ∃ input, ∃ first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world input,
      CausalStreamExposure.seen (run attacker world).run.2 input = true ∧
      NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step profile)
        (OracleProgram.runPrefix first.position (OracleProgram.bind attacker verify) world).run world := by
  rcases early with ⟨accepted, parameters, fuel, role, query, claim, raw, parent, root, columns, before,
    width, profileEq, encoded, validBefore, queryFits, responseFits, actual, g, state, next, built, finished, first, unseen⟩
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  let bound := bindQuery parent context root query claim
  let fieldKey := (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
    NativeBabyBearSingleFieldInput.label g.randomCount).pending.input
  let indexKey := NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
    parameters.code.blocks parameters.queries
  have callAccepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true := by
    rwa [OracleProgram.run_bind, ObservationReplay.run_bind, actual] at accepted
  obtain ⟨found, checked, foundState, foundNext, foundBuilt, _, foundFinished, _, log⟩ :=
    accepted_origin parameters fuel query claim raw parent root columns world callAccepted
  have sameGeometry := Option.some.inj (foundBuilt.symm.trans built)
  subst found
  have same := NativeFieldVector.Status.finished.inj (foundFinished.symm.trans finished)
  obtain ⟨sameState, sameNext⟩ := same
  subst foundState
  subst foundNext
  have enough := NativeBabyBearBatchRandomLaw.role_receipt_samples NativeGoldBlockCode.description parameters g built role width
  obtain ⟨later, collectorLog⟩ := NativeBabyBearBatchRoot.finished_random_first_output_at_label g fuel bound
    NativeBabyBearSingleFieldInput.label world state next (by omega) finished
  change (run (random g fuel bound) world).run.2 = _ at collectorLog
  change _ = .hash _ _ :: ((run (random g fuel bound) world).run.2 ++ _) at log
  rw [collectorLog] at log
  obtain ⟨boundFrames, boundEncoded, valid⟩ := receiptFrames_valid parent before encoded validBefore context root query claim
    queryFits raw responseFits g.randomCount parameters.code.blocks parameters.queries world state.phase.consumed
  have key : fieldKey = TranscriptFrame.encodeMany (boundFrames ++ randomFrames g.randomCount) := by
    change (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = _
    rw [random_input, boundEncoded, SingleOpeningExposure.encodeMany_append]
  have spelling : indexKey = _ := index_spelling g fuel bound _ key raw parameters.code.blocks parameters.queries
    world state next finished
  have apart : indexKey ≠ fieldKey := by
    rw [spelling, key, SingleOpeningExposure.encodeMany_append]
    intro equal
    have lengths := congrArg List.length equal
    rw [List.length_append] at lengths
    have nonempty : 0 < (TranscriptFrame.encodeMany
        (indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1 raw
          parameters.code.blocks parameters.queries)).length := by
      simp [indexSuffix, TranscriptFrame.encodeMany, TranscriptFrame.encode]
    omega
  refine ⟨indexKey, first, ?_, ?_⟩
  · exact NativeBabyBearBatchRoot.early_index_in_attacker_log attacker verify world indexKey fieldKey _ _ apart _
      (actual ▸ log) first unseen
  · rw [← profileEq]
    exact receipt_event_of_finished OracleProgramMachine.step _ g fuel bound boundFrames boundEncoded enough
      raw parameters.code.blocks parameters.queries world state next finished first.selected unseen valid

/-- The early-index case of a direct accepted single opening is paid by
expected closed attacker work over unrestricted handoff and collector fuels. -/
theorem accepted_early_lifetime_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (verify : State → Program Bool) (profile : Digest) :
    law {world | ∃ fuel, acceptedEarly (take code publicData fuel (initialise code privateData)) verify profile world} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  refine (measure_mono ?_).trans (handoff_receipt_le_work code publicData privateData verify profile)
  rintro world ⟨fuel, early⟩
  obtain ⟨input, first, touched, receipt⟩ := acceptedEarly_attacker_read _ verify profile world early
  exact ⟨fuel, input, first, by rwa [ClosedByteMachineGoldRisk.history_run], receipt⟩

/-- The pending single-opening field key names its original root. -/
theorem field_mentions_root (g : Geometry) (parent : Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (context root : Digest) (query : RawQuery) (claim : Row)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit) :
    (context, root) ∈ NativeParentLedger.direct
      (NativePrimeRequest.phase NativeFields.babyBearModulus (bindQuery parent context root query claim) .vector
        NativeBabyBearSingleFieldInput.label g.randomCount).pending.input := by
  let wireQuery := NativeBabyBearBatchRoot.wireQuery query
  let wireClaim := NativeBabyBearBatchRoot.wireRow claim
  let after := randomFrames g.randomCount
  let contextFrame := SingleOpeningExposure.contextFrame context
  let openingFrame := SingleOpeningExposure.openingFrame root wireQuery wireClaim
  have keyEq : (bindQuery parent context root query claim).input ++ TranscriptFrame.encodeMany after =
      SingleOpeningExposure.input before after context root wireQuery wireClaim := by
    unfold bindQuery SingleOpeningExposure.input SingleOpeningExposure.frames
    rw [single_queryBytes_wire, SingleOpeningExposure.encodeMany_append]
    change ((parent.input ++ TranscriptFrame.encode contextFrame) ++ TranscriptFrame.encode openingFrame) ++ _ = _
    rw [encoded]
    simp only [TranscriptFrame.encodeMany, List.append_assoc]
    rfl
  have valid : ∀ entry ∈ SingleOpeningExposure.frames before after context root wireQuery wireClaim,
      TranscriptFrame.Valid entry := by
    intro entry member
    change entry ∈ before ++ contextFrame :: openingFrame :: after at member
    rcases List.mem_append.mp member with old | later
    · exact validBefore entry old
    rcases List.mem_cons.mp later with rfl | later
    · exact ⟨by change (utf8 "mw brakedown row-code v2").length < _; decide +kernel,
        by change (List.ofFn context).length < _; rw [List.length_ofFn]; decide +kernel⟩
    rcases List.mem_cons.mp later with rfl | tail
    · refine ⟨by change (utf8 "mw commitment and query").length < _; decide +kernel, ?_⟩
      rw [single_queryBytes_wire] at queryFits
      exact queryFits
    · simp only [after, randomFrames, List.mem_cons, List.not_mem_nil, or_false] at tail
      rcases tail with rfl | rfl | rfl
      · unfold TranscriptFrame.Valid; decide +kernel
      · unfold TranscriptFrame.Valid; decide +kernel
      · refine ⟨by change NativeBabyBearSingleFieldInput.label.length < _; decide +kernel, ?_⟩
        change (TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
          TranscriptFrame.littleEndian 8 g.randomCount.val).length < _
        rw [List.length_append, TranscriptFrame.littleEndian_length, TranscriptFrame.littleEndian_length]
        decide +kernel
  rw [random_input, keyEq]
  exact SingleOpeningExposure.mentioned before after context root wireQuery wireClaim valid

/-- At the earlier field first read, the retained root checkpoint supplies
the single-opening source for the calibrated far-source proximity bound. -/
theorem earlier_field_proximity_probability {A : Type} (program : Program A) (world : World)
    (g : NativeBrakedownParameters.Geometry) [NeZero g.blockWidth]
    (role : NativeBrakedownCalibration.Role)
    (height : g.height = NativeBrakedownCalibration.height .babyBear role)
    (supported : g.height ≤ 26)
    (dummy context root : Digest) (query : RawQuery) (claim : Row) (parent : Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (indexKey : Input) (index : ProgramFirstStreamRead.First program world indexKey)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix index.position program world).run.2
      (NativePrimeRequest.phase NativeFields.babyBearModulus (bindQuery parent context root query claim)
        .vector NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = true) :
    let bound := bindQuery parent context root query claim
    let phase := NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
      NativeBabyBearSingleFieldInput.label g.randomCount
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let coefficientBlocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)
    let code := BlockCode.code domain coefficientBlocks g.blockWidth
    ∃ field : ProgramFirstStreamRead.First program world phase.pending.input, field.position < index.position ∧
      ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
        (∀ shapeHeight : NativeMerkleShapeFamily.Height,
          ⟨(context, shapeHeight), ⟨root, log⟩⟩ ∈
            (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
              (OracleProgram.runPrefix index.position program world).run.2).2.checkpoints.checkpoints) ∧
        let word := NativeBabyBearColumnChecks.snapshotWord g dummy root log
        (¬ ∃ source, CommonSource.RowsIn code source ∧ hammingDist word source ≤ radius) →
        (law[|{other | (OracleProgram.runPrefix field.position program other).run = (OracleProgram.runPrefix field.position program world).run}])
          {other | ∃ fuel, (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel width g.rows phase other).elim False
            (fun matrix => ∀ lane, Code.distFromCode (StructuredOpening.combine (matrix lane) word)
              (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → NativeFields.BabyBear)) ≤ radius)} ≤
          1 / (2 : ENNReal)^137 := by
  intro bound phase
  have mentioned : (context, root) ∈ NativeParentLedger.direct phase.pending.input :=
    field_mentions_root g parent before encoded validBefore context root query claim queryFits
  exact NativeBabyBearBatchRoot.earlier_field_proximity_probability_at_phase program world g role height supported
    dummy context root phase mentioned indexKey index seen

/-- A checkpoint present at the index cut remains present in every complete
trace that shares its first-read packet. -/
theorem checkpoint_retained_at_index {A : Type} (program : Program A) (world : World)
    (indexKey : Input) (first : ProgramFirstStreamRead.First program world indexKey)
    (dummy context root : Digest) (height : NativeMerkleShapeFamily.Height)
    (log : MerkleTreeExtractor.QueryLog Input Digest)
    (present : ⟨(context, height), ⟨root, log⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (OracleProgram.runPrefix first.position program world).run.2).2.checkpoints.checkpoints)
    (other : World)
    (same : (OracleProgram.runPrefix first.position program other).run =
      (OracleProgram.runPrefix first.position program world).run) :
    ⟨(context, height), ⟨root, log⟩⟩ ∈
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (run program other).run.2).2.checkpoints.checkpoints := by
  have selected : CausalStreamExposure.firstRead OracleProgramMachine.step
      (OracleProgram.runPrefix first.position program other).run = some indexKey := by
    rw [same]
    exact first.selected
  obtain ⟨read, position⟩ := ProgramStreamReadCoverage.first program other first.position indexKey selected
  have split := List.take_append_drop first.position (run program other).run.2
  have initial : (OracleProgram.runPrefix first.position program world).run.2 =
      (run program other).run.2.take first.position := by
    rw [← same, ← position, read.history]
  rw [← initial] at split
  rw [← split]
  simpa only [NativeRootFamilyHistory.reconstruct, List.foldl_append] using
    NativeRootFamilyHistory.fold_retains NativeBabyBearColumnAuthentication.encoding dummy
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
        (OracleProgram.runPrefix first.position program world).run.2)
      ((run program other).run.2.drop first.position) (context, height) ⟨root, log⟩ present

local instance : DecidableEq Digest := NativeGoldColumnAuthentication.digestDecidableEq

/-- In the earlier-field case, use one checkpoint for the field proximity
estimate and the column bound outside the proximity event. -/
theorem earlier_field_and_column_rates {A : Type} (program : Program A) (world : World)
    (g : Geometry) [NeZero g.blockWidth] (role : NativeBrakedownCalibration.Role)
    (heightEq : g.height = NativeBrakedownCalibration.height .babyBear role)
    (supported : g.height ≤ 26)
    (enough : NativeBrakedownCalibration.message .babyBear role ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (matrixSize : g.randomCount.val = NativeBrakedownCalibration.testWidth .babyBear role * g.rows)
    (dummy context root : Digest) (query : RawQuery) (claim : Row) (parent : Transcript)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (left fuel : ℕ) (raw : NativeBabyBearSingleOpening.Responses)
    (checked : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear role)))
    (responses : NativeBabyBearColumnChecks.Responses)
    (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (random g fuel (bindQuery parent context root query claim)) world).run.1 =
      .finished state next)
    (prepared : prepareResponses g.height g.columns (NativeBrakedownCalibration.message .babyBear role)
      g.blockWidth (NativeBrakedownCalibration.testWidth .babyBear role)
      (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
      raw.1.val [(structuredWeights (checked.take left), raw.2.val)] = some responses)
    (domain count : Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height) (quota : 544 ≤ count.val)
    (index : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count))
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix index.position program world).run.2
      (NativePrimeRequest.phase NativeFields.babyBearModulus (bindQuery parent context root query claim) .vector
        NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = true)
    (columns : World → List Column) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let coefficientBlocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let phase := NativePrimeRequest.phase NativeFields.babyBearModulus (bindQuery parent context root query claim)
      .vector NativeBabyBearSingleFieldInput.label g.randomCount
    let code := BlockCode.code (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)) coefficientBlocks g.blockWidth
    let test := fun log steps other =>
      (NativeFieldMatrixLaw.values NativeFields.babyBearModulus steps width g.rows phase other).elim False
        (fun matrix => ∀ lane, Code.distFromCode
          (StructuredOpening.combine (matrix lane) (NativeBabyBearColumnChecks.snapshotWord g dummy root log))
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → NativeFields.BabyBear)) ≤ radius)
    let single := fun other => run (verifyResponses g width coefficientBlocks left checked claim raw
      (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
      next count domain root (columns other)) other
    ∃ field : ProgramFirstStreamRead.First program world phase.pending.input, field.position < index.position ∧
      ∃ log : MerkleTreeExtractor.QueryLog Input Digest,
        ((¬ ∃ source, CommonSource.RowsIn code source ∧
            hammingDist (NativeBabyBearColumnChecks.snapshotWord g dummy root log) source ≤ radius) →
          (law[|{other | (OracleProgram.runPrefix field.position program other).run =
            (OracleProgram.runPrefix field.position program world).run}])
            {other | ∃ steps, test log steps other} ≤ 1 / (2 : ENNReal)^137) ∧
        (¬test log fuel world →
          (law[|{other | (OracleProgram.runPrefix index.position program other).run =
            (OracleProgram.runPrefix index.position program world).run}])
            {other | (single other).run.2.Sublist (run program other).run.2 ∧ (single other).run.1 = true ∧
              ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
                NativeMerkleShapeFamily.shape
                (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
                  (run program other).run.2).2} ≤ 1 / (2 : ENNReal)^141) := by
  intro width coefficientBlocks radius phase code test single
  obtain ⟨field, earlier, log, present, proximity⟩ := earlier_field_proximity_probability program world
    g role heightEq supported dummy context root query claim parent before encoded validBefore queryFits _ index seen
  refine ⟨field, earlier, log, proximity, ?_⟩
  intro outside
  have heightFits : g.height < 64 := by omega
  have fixed := checkpoint_retained_at_index program world _ index dummy context root ⟨g.height, heightFits⟩
    log (present ⟨g.height, heightFits⟩)
  refine (NativeBabyBearBatchRoot.conditional_single_at_first_read_at_checkpoint program world g heightFits
    width coefficientBlocks left checked claim _ raw responses prepared dummy context root next domain count
    valid power index log fixed columns).trans ?_
  exact NativeBabyBearBatchRoot.single_completed_far_column_rate g role heightEq width fuel coefficientBlocks
    radius rfl supported enough stride matrixSize _ world state next finished raw _ responses prepared
    dummy root log count.val quota outside

open OracleSpec OracleComp
open NativeIndexFirstReadLaw (values conditional_uniform_unseen)

/-- An auxiliary field collector can fix the matching set even when its
reads occur after the index cut. Its observations leave the separate
index stream unread, so the uniform law holds in every refined packet. -/
theorem conditional_with_field_collector {A : Type}
    {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past) (world : World)
    (bits : ℕ) (transcript : Transcript) (label : Input) (domain count : Usize)
    (valid : NativeIndexRequest.check domain count = true) (power : domain.val = 2^bits)
    (prime fuel : ℕ) (initial : NativeFieldVector.State)
    (apart : initial.phase.pending.input ≠ NativePrequeryIndexLaw.requestInput transcript label domain count)
    (unseen : CausalStreamExposure.seen (past world).run.2
      (NativePrequeryIndexLaw.requestInput transcript label domain count) = false)
    (event : NativeFieldVector.State → (Fin count.val → Fin (2^bits)) → Prop)
    (rate : ENNReal)
    (bounded : ∀ state, Pr{let draw ← $ᵗ (Fin count.val → Fin (2^bits))}[event state draw] ≤ rate) :
    (law[|{other | (past other).run = (past world).run}])
      {other | (values bits transcript label domain count other).elim False
        (event (run (NativeFieldVector.collect prime fuel initial) other).run.1)} ≤ rate := by
  let extended := OracleProgramHistory.extend past (fun _ => NativeFieldVector.collect prime fuel initial)
  let outcomes (state : NativeFieldVector.State) (other : World) :=
    (values bits transcript label domain count other).elim False (event state)
  let selected : Set World := {other |
    (past other).run = (past world).run ∧ outcomes (extended other).run.1.2 other}
  have refined : ObservationReplay.Replayable extended := OracleProgramHistory.replay replay _
  have measurable : MeasurableSet selected := by
    apply OracleProgramHistory.event_measurable refined
      (fun packet other => packet.1.1 = (past world).run ∧ outcomes packet.1.2 other)
    intro packet
    by_cases same : packet.1.1 = (past world).run
    · simp only [same, true_and, outcomes, values]
      exact OracleExecutionLaw.event_measurable
        (OracleProgram.run_replay (NativeIndexRequest.request transcript label domain count))
        (fun result => (result.1.bind (fun sample => NativeGoldPcsDraws.typed bits count.val sample.draws)).elim
          False (event packet.1.2))
    · simp [same]
  change (law[|{other | (past other).run = (past world).run}])
    {other | outcomes (extended other).run.1.2 other} ≤ rate
  rw [NativeShakeProjection.conditional_event_congr replay world _ (fun other => other ∈ selected)
    (fun other same => ⟨fun member => ⟨same, member⟩, And.right⟩)]
  change (law[|{other | (past other).run = (past world).run}]) selected ≤ rate
  rw [OracleHistoryComposition.refinement_event replay refined (fun packet => packet.1.1) (fun _ => rfl)
    world selected measurable]
  have retained (current : World) :
      (law[|{other | (extended other).run = (extended current).run}]) selected ≤ rate := by
    change (law[|{other | (extended other).run = (extended current).run}])
      {other | (extended other).run.1.1 = (past world).run ∧ outcomes (extended other).run.1.2 other} ≤ rate
    rw [NativeShakeProjection.conditional_event_congr refined current _
      (fun other => (past current).run = (past world).run ∧ outcomes (extended current).run.1.2 other)]
    · by_cases same : (past current).run = (past world).run
      · have fresh : CausalStreamExposure.seen (extended current).run.2
            (NativePrequeryIndexLaw.requestInput transcript label domain count) = false := by
          unfold extended
          rw [OracleProgramHistory.run_extend, NativeFieldVector.run_collect]
          apply NativeFieldObservationScope.unseen_after_collect prime fuel initial current _ _
          · simpa only [same] using unseen
          · exact apart
        simp only [same, true_and, outcomes]
        rw [conditional_uniform_unseen refined current bits transcript label domain count valid power fresh]
        exact bounded _
      · simp [same]
    · intro other equal
      have packet := congrArg Prod.fst equal
      change ((extended other).run.1.1 = (past world).run ∧ outcomes (extended other).run.1.2 other) ↔
        ((extended current).run.1.1 = (past world).run ∧ outcomes (extended current).run.1.2 other)
      rw [packet]
  have positive : law {other | (past other).run = (past world).run} ≠ 0 := by
    rw [ObservationReplay.fiber_eq_assignment replay world]
    exact OraclePosterior.assignment_ne_zero _ _
  let := cond_isProbabilityMeasure (μ := law) positive
  exact (lintegral_mono retained).trans (by simp)

/-- After completion the collector state is constant. A single column
charge therefore covers every completion fuel of the auxiliary program. -/
theorem conditional_with_completed_field_collector {A : Type}
    {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past) (world : World)
    (bits : ℕ) (transcript : Transcript) (label : Input) (domain count : Usize)
    (valid : NativeIndexRequest.check domain count = true) (power : domain.val = 2^bits)
    (prime : ℕ) (initial : NativeFieldVector.State)
    (apart : initial.phase.pending.input ≠ NativePrequeryIndexLaw.requestInput transcript label domain count)
    (unseen : CausalStreamExposure.seen (past world).run.2
      (NativePrequeryIndexLaw.requestInput transcript label domain count) = false)
    (event : NativeFieldVector.State → (Fin count.val → Fin (2^bits)) → Prop)
    (rate : ENNReal)
    (bounded : ∀ state, state.remaining = 0 →
      Pr{let draw ← $ᵗ (Fin count.val → Fin (2^bits))}[event state draw] ≤ rate) :
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel,
        let state := (run (NativeFieldVector.collect prime fuel initial) other).run.1
        (values bits transcript label domain count other).elim False
          (fun draw => state.remaining = 0 ∧ event state draw)} ≤ rate := by
  let occurs (fuel : ℕ) : Set World := {other |
    let state := (run (NativeFieldVector.collect prime fuel initial) other).run.1
    (values bits transcript label domain count other).elim False
      (fun draw => state.remaining = 0 ∧ event state draw)}
  have growing : Monotone occurs := by
    intro first second ordered other member
    obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le ordered
    change other ∈ occurs first at member
    simp only [occurs, Set.mem_ofPred_eq, NativeFieldVector.run_collect] at member ⊢
    cases drawn : values bits transcript label domain count other with
    | none => simp only [drawn, Option.elim_none] at member
    | some draw =>
      simp only [drawn, Option.elim_some] at member ⊢
      rw [NativeFieldVector.execute_add]
      dsimp only
      rw [NativeFieldVector.execute_complete prime extra _ other member.1]
      exact member
  have union : {other | ∃ fuel,
      let state := (run (NativeFieldVector.collect prime fuel initial) other).run.1
      (values bits transcript label domain count other).elim False
        (fun draw => state.remaining = 0 ∧ event state draw)} = ⋃ fuel, occurs fuel := by
    ext other
    simp [occurs]
  rw [union, growing.measure_iUnion]
  apply iSup_le
  intro fuel
  refine conditional_with_field_collector replay world bits transcript label domain count valid power
    prime fuel initial apart unseen (fun state draw => state.remaining = 0 ∧ event state draw) rate ?_
  intro state
  by_cases complete : state.remaining = 0
  · simpa only [complete, true_and] using bounded state complete
  · simp [complete]

/-- At a fixed index cut, a single column charge covers native response
acceptance outside field proximity, including collectors that finish after
the cut. The quoted response and index transcript are fixed at the cut. -/
theorem conditional_native_columns_outside_proximity {A : Type} (program : Program A) (world : World)
    (g : Geometry) [NeZero g.blockWidth] (role : NativeBrakedownCalibration.Role)
    (heightEq : g.height = NativeBrakedownCalibration.height .babyBear role)
    (supported : g.height ≤ 26)
    (enough : NativeBrakedownCalibration.message .babyBear role ≤ 2 ^ g.height)
    (stride : g.stride = 2 ^ g.height * g.blockWidth)
    (matrixSize : g.randomCount.val = NativeBrakedownCalibration.testWidth .babyBear role * g.rows)
    (raw : NativeBabyBearSingleOpening.Responses)
    (parent indexParent : Transcript) (dummy context root : Digest)
    (heightFits : g.height < 64) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (domain count : Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height) (quota : 544 ≤ count.val)
    (apart : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input ≠
        NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count))
    (fixed : ∀ other, (OracleProgram.runPrefix first.position program other).run =
        (OracleProgram.runPrefix first.position program world).run →
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program other).run.2).2.checkpoints.checkpoints) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let coefficientBlocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let phase := NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount
    let code := BlockCode.code (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported)) coefficientBlocks g.blockWidth
    let outside := fun fuel other =>
      ¬ (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel width g.rows phase other).elim False
        (fun matrix => ∀ lane, Code.distFromCode
          (StructuredOpening.combine (matrix lane) (NativeBabyBearColumnChecks.snapshotWord g dummy root log))
          (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → NativeFields.BabyBear)) ≤ radius)
    let weights := fun (state : NativeFieldVector.State) =>
      state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let single := fun (left : ℕ) (query : List (QueryPair width)) (claim : Row)
      (columns : List Column) state next other => run (verifyResponses g width coefficientBlocks left query claim raw
      (weights state) next count domain root columns) other
    let past := fun other => OracleProgram.runPrefix first.position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next left query claim columns,
        (run (random g fuel parent) other).run.1 = .finished state next ∧ bindResponses next raw = indexParent ∧
        outside fuel other ∧ (single left query claim columns state next other).run.2.Sublist (run program other).run.2 ∧
        (single left query claim columns state next other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
          NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
            (run program other).run.2).2} ≤ 1 / (2 : ENNReal)^141 := by
  intro width coefficientBlocks radius phase code outside weights single past
  let initial := NativeFieldVector.initial phase g.randomCount.val
  let testResponse := fun state : NativeFieldVector.State =>
    (⟨weights state, NativeBabyBearColumnChecks.encodeResponses g.height g.columns coefficientBlocks
      g.blockWidth width raw.1.val, []⟩ : NativeBabyBearColumnChecks.Responses)
  let eligible := fun (state : NativeFieldVector.State) => ∃ (other : World) (fuel : ℕ) (next : Transcript),
    (run (random g fuel parent) other).run.1 = .finished state next ∧ outside fuel other
  let holds := fun state (draw : Fin count.val → Fin (2 ^ g.height)) => eligible state ∧
    ∀ i, draw i ∈ NativeBabyBearColumnChecks.matchingPositions g width (testResponse state) dummy root log
  have bound := conditional_with_completed_field_collector
    (OracleProgram.prefix_replay first.position program) world g.height indexParent NativeGoldPcsColumns.label
    domain count valid power NativeFields.babyBearModulus initial apart first.fresh holds (1 / (2 : ENNReal)^141)
  rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay first.position program) world _
    (fun other => (past other).run = (past world).run ∧ _)
    (fun _ same => ⟨fun member => ⟨same, member⟩, And.right⟩)]
  refine (measure_mono ?_).trans (bound ?_)
  · intro other successful
    obtain ⟨same, fuel, state, next, left, query, claim, columns, finished, parentEq, far, visible, accepted, safe⟩ := successful
    obtain ⟨responses, draw, prepared, drawn, checked, logged, _⟩ :=
      NativeBabyBearSingleOpening.verifyResponses_accepted g width coefficientBlocks left query claim raw (weights state) next
        count domain root columns other accepted
    obtain ⟨trace, collected, _, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
      g.randomCount.val (NativePrimeRequest.prepare parent .vector) NativeBabyBearSingleFieldInput.label
      other state next finished
    have collector : (run (NativeFieldVector.collect NativeFields.babyBearModulus fuel initial) other).run.1 = state := by
      rw [NativeFieldVector.run_collect]
      exact congrArg Prod.fst collected
    have complete := NativeFieldVector.request_status NativeFields.babyBearModulus fuel
      (NativePrimeRequest.prepare parent .vector) NativeBabyBearSingleFieldInput.label g.randomCount.val other
    change NativeFieldVector.StatusValid (run (random g fuel parent) other).run.1 at complete
    rw [finished] at complete
    rw [parentEq] at drawn
    refine ⟨fuel, ?_⟩
    dsimp only
    rw [collector, drawn]
    change state.remaining = 0 ∧ holds state draw
    refine ⟨complete, ⟨other, fuel, next, finished, far⟩, ?_⟩
    intro i
    obtain ⟨column, _, checkedColumn, logColumn⟩ :=
      NativeBabyBearColumnChecks.verifyDraws_covers g width responses root draw columns other checked i
    rw [NativeBabyBearColumnChecks.verify_run] at checkedColumn logColumn
    simp only [Bool.and_eq_true] at checkedColumn
    have recovered : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height (draw i)) = some column.values :=
      NativeBabyBearColumnAuthentication.accepted_payload_at_recorded_checkpoint dummy context root
        ⟨g.height, heightFits⟩ (draw i) column other (run program other).run.2
        ((OracleProgram.run_replay program).truthful other) (logColumn.trans (logged.trans visible))
        checkedColumn.1 log (fixed other same) safe
    simp only [NativeBabyBearColumnChecks.matchingPositions, Finset.mem_filter, Finset.mem_univ, true_and,
      recovered, Option.elim_some]
    have responseEq := (NativeBabyBearColumnChecks.prepareResponses_spec _ _ _ _ _ _ _ _ _ prepared).2.2.2.2.2
    have randomEq := congrArg NativeBabyBearColumnChecks.Responses.random responseEq
    have testEq := congrArg NativeBabyBearColumnChecks.Responses.test responseEq
    change responses.random = (testResponse state).random at randomEq
    change responses.test = (testResponse state).test at testEq
    obtain ⟨shape, tests⟩ := (NativeBabyBearColumnChecks.check_iff _ _ _ _ _).mp checkedColumn.2
    apply (NativeBabyBearColumnChecks.check_iff _ _ _ _ _).mpr
    refine ⟨?_, fun lane laneLt coordinate coordinateLt => ?_⟩
    · unfold NativeBabyBearColumnChecks.shape at shape ⊢
      rw [← randomEq, ← testEq]
      simp only [testResponse, List.all_nil, Bool.and_true]
      simp only [Bool.and_eq_true] at shape
      exact shape.1
    · refine ⟨?_, ?_⟩
      · rw [← randomEq, ← testEq]
        exact (tests lane laneLt coordinate coordinateLt).1
      · simp [testResponse]
  · intro state _complete
    by_cases qualified : eligible state
    · obtain ⟨other, fuel, next, finished, far⟩ := qualified
      have sparse := NativeBabyBearBatchRandomLaw.finished_outside_proximity_matching_bound_at_label
        g width fuel g.columns coefficientBlocks radius supported enough stride matrixSize parent
        NativeBabyBearSingleFieldInput.label other state next finished (testResponse state) raw.1.val
        rfl rfl dummy root log far
      have rate := NativeBabyBearBatchRandomLaw.calibrated_matching_draw_rate role g.height
        (NativeBabyBearColumnChecks.matchingPositions g width (testResponse state) dummy root log).card
        count.val heightEq quota (Or.inr sparse)
      simp only [holds, show eligible state from ⟨other, fuel, next, finished, far⟩, true_and]
      rw [ColumnOpening.probability_all_draws_in]
      simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using rate
    · simp [holds, qualified]


/-- Once a query, response and checkpoint are supplied by the first-read
packet, the nearby false-claim matching cap gives the same column rate,
even when the separate field collector completes later. -/
theorem conditional_native_sparse_columns_of_rate {A : Type} (program : Program A) (world : World)
    (g : Geometry) (role : NativeBrakedownCalibration.Role)
    (bound : ENNReal)
    (left : ℕ) (query : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear role)))
    (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent indexParent : Transcript) (dummy context root : Digest)
    (heightFits : g.height < 64) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (domain count : Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height) (rateBound : ∀ m : ℕ, m ≤ NativeBrakedownCalibration.radius .babyBear role +
      (NativeBrakedownCalibration.message .babyBear role - 1) →
      ((m : ENNReal) / (2 : ENNReal)^g.height)^count.val ≤ bound)
    (apart : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input ≠
        NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count))
    (fixed : ∀ other, (OracleProgram.runPrefix first.position program other).run =
        (OracleProgram.runPrefix first.position program world).run →
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program other).run.2).2.checkpoints.checkpoints) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let weights := fun (state : NativeFieldVector.State) =>
      state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let response := fun state =>
      (⟨weights state,
        NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width raw.1.val,
        [(structuredWeights (query.take left),
          NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width raw.2.val)]⟩ :
          NativeBabyBearColumnChecks.Responses)
    let past := fun other => OracleProgram.runPrefix first.position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next columns,
        (run (random g fuel parent) other).run.1 = .finished state next ∧ bindResponses next raw = indexParent ∧
        (NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy root log).card ≤ radius + (blocks - 1) ∧
        (run (verifyResponses g width blocks left query claim raw (weights state) next count domain root columns) other).run.2.Sublist
          (run program other).run.2 ∧
        (run (verifyResponses g width blocks left query claim raw (weights state) next count domain root columns) other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2} ≤
      bound := by
  intro width blocks radius weights response past
  let phase := NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
    NativeBabyBearSingleFieldInput.label g.randomCount
  let initial := NativeFieldVector.initial phase g.randomCount.val
  let matching := fun state => NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy root log
  let holds := fun state (draw : Fin count.val → Fin (2 ^ g.height)) =>
    (matching state).card ≤ radius + (blocks - 1) ∧ ∀ i, draw i ∈ matching state
  have bound := conditional_with_completed_field_collector
    (OracleProgram.prefix_replay first.position program) world g.height indexParent NativeGoldPcsColumns.label
    domain count valid power NativeFields.babyBearModulus initial apart first.fresh holds bound
  refine le_trans ?_ (bound ?_)
  · apply FactorPosteriorMismatch.conditional_mono (OracleProgram.prefix_replay first.position program) world
    rintro other same ⟨fuel, state, next, columns, finished, parentEq, sparse, visible, accepted, safe⟩
    obtain ⟨responses, draw, prepared, drawn, checked, logged, _⟩ :=
      NativeBabyBearSingleOpening.verifyResponses_accepted g width blocks left query claim raw (weights state) next
        count domain root columns other accepted
    have responseEq : responses = response state :=
      (NativeBabyBearColumnChecks.prepareResponses_spec _ _ _ _ _ _ _ _ _ prepared).2.2.2.2.2
    obtain ⟨_, collected, _, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
      g.randomCount.val (NativePrimeRequest.prepare parent .vector) NativeBabyBearSingleFieldInput.label
      other state next finished
    have collector : (run (NativeFieldVector.collect NativeFields.babyBearModulus fuel initial) other).run.1 = state := by
      rw [NativeFieldVector.run_collect]
      exact congrArg Prod.fst collected
    have complete := NativeFieldVector.request_status NativeFields.babyBearModulus fuel
      (NativePrimeRequest.prepare parent .vector) NativeBabyBearSingleFieldInput.label g.randomCount.val other
    change NativeFieldVector.StatusValid (run (random g fuel parent) other).run.1 at complete
    rw [finished] at complete
    rw [parentEq] at drawn
    refine ⟨fuel, ?_⟩
    dsimp only
    rw [collector, drawn]
    change state.remaining = 0 ∧ holds state draw
    refine ⟨complete, sparse, fun i => ?_⟩
    obtain ⟨column, _, checkedColumn, logColumn⟩ :=
      NativeBabyBearColumnChecks.verifyDraws_covers g width responses root draw columns other checked i
    rw [NativeBabyBearColumnChecks.verify_run] at checkedColumn logColumn
    simp only [Bool.and_eq_true] at checkedColumn
    have recovered : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height (draw i)) = some column.values :=
      NativeBabyBearColumnAuthentication.accepted_payload_at_recorded_checkpoint dummy context root
        ⟨g.height, heightFits⟩ (draw i) column other (run program other).run.2
        ((OracleProgram.run_replay program).truthful other) (logColumn.trans (logged.trans visible))
        checkedColumn.1 log (fixed other same) safe
    simpa only [matching, NativeBabyBearColumnChecks.matchingPositions, Finset.mem_filter, Finset.mem_univ,
      true_and, recovered, Option.elim_some, ← responseEq] using checkedColumn.2
  · intro state _complete
    by_cases sparse : (matching state).card ≤ radius + (blocks - 1)
    · have rate := rateBound (matching state).card sparse
      simp only [holds, sparse, true_and]
      rw [ColumnOpening.probability_all_draws_in]
      simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using rate
    · simp [holds, sparse]

theorem conditional_native_sparse_columns {A : Type} (program : Program A) (world : World)
    (g : Geometry) (role : NativeBrakedownCalibration.Role)
    (heightEq : g.height = NativeBrakedownCalibration.height .babyBear role)
    (left : ℕ) (query : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear role)))
    (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent indexParent : Transcript) (dummy context root : Digest)
    (heightFits : g.height < 64) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (domain count : Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height) (quota : 544 ≤ count.val)
    (apart : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input ≠
        NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count))
    (fixed : ∀ other, (OracleProgram.runPrefix first.position program other).run =
        (OracleProgram.runPrefix first.position program world).run →
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program other).run.2).2.checkpoints.checkpoints) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let weights := fun (state : NativeFieldVector.State) =>
      state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let response := fun state =>
      (⟨weights state,
        NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width raw.1.val,
        [(structuredWeights (query.take left),
          NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width raw.2.val)]⟩ :
          NativeBabyBearColumnChecks.Responses)
    let past := fun other => OracleProgram.runPrefix first.position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next columns,
        (run (random g fuel parent) other).run.1 = .finished state next ∧ bindResponses next raw = indexParent ∧
        (NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy root log).card ≤ radius + (blocks - 1) ∧
        (run (verifyResponses g width blocks left query claim raw (weights state) next count domain root columns) other).run.2.Sublist
          (run program other).run.2 ∧
        (run (verifyResponses g width blocks left query claim raw (weights state) next count domain root columns) other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2} ≤
      1 / (2 : ENNReal)^141 := by
  apply conditional_native_sparse_columns_of_rate program world g role _ left query claim raw parent
    indexParent dummy context root heightFits log domain count valid power _ apart first fixed
  intro m sparse
  exact NativeBabyBearBatchRandomLaw.calibrated_matching_draw_rate role g.height m count.val heightEq quota
    (Or.inl sparse)

/-- Rounded-down security exponents for the nearby matching cap at 128 ordered draws. -/
def nearbyColumnBits : NativeBrakedownCalibration.Role → ℕ
  | .source => 77
  | .helper => 75
  | .finalSource => 197
  | .finalHelper => 139

/-- Conditional probability for the accepted nearby single-opening event at the native quota. -/
theorem conditional_native_sparse_columns_128 {A : Type} (program : Program A) (world : World)
    (g : Geometry) (role : NativeBrakedownCalibration.Role)
    (heightEq : g.height = NativeBrakedownCalibration.height .babyBear role)
    (left : ℕ) (query : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear role)))
    (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent indexParent : Transcript) (dummy context root : Digest)
    (heightFits : g.height < 64) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (domain count : Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height) (quota : count.val = 128)
    (apart : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input ≠
        NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count))
    (fixed : ∀ other, (OracleProgram.runPrefix first.position program other).run =
        (OracleProgram.runPrefix first.position program world).run →
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program other).run.2).2.checkpoints.checkpoints) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let weights := fun (state : NativeFieldVector.State) =>
      state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let response := fun state =>
      (⟨weights state,
        NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width raw.1.val,
        [(structuredWeights (query.take left),
          NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width raw.2.val)]⟩ :
          NativeBabyBearColumnChecks.Responses)
    let past := fun other => OracleProgram.runPrefix first.position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next columns,
        (run (random g fuel parent) other).run.1 = .finished state next ∧ bindResponses next raw = indexParent ∧
        (NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy root log).card ≤ radius + (blocks - 1) ∧
        (run (verifyResponses g width blocks left query claim raw (weights state) next count domain root columns) other).run.2.Sublist
          (run program other).run.2 ∧
        (run (verifyResponses g width blocks left query claim raw (weights state) next count domain root columns) other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2} ≤
      1 / (2 : ENNReal)^nearbyColumnBits role := by
  apply conditional_native_sparse_columns_of_rate program world g role _ left query claim raw parent
    indexParent dummy context root heightFits log domain count valid power _ apart first fixed
  intro m sparse
  rw [quota, heightEq]
  apply (pow_le_pow_left' (ENNReal.div_le_div_right (Nat.cast_le.mpr sparse) _) 128).trans
  have numeric : (((NativeBrakedownCalibration.radius .babyBear role +
      (NativeBrakedownCalibration.message .babyBear role - 1) : ℕ) : NNReal) /
      (2 : NNReal)^NativeBrakedownCalibration.height .babyBear role)^128 ≤
      1 / (2 : NNReal)^nearbyColumnBits role := by
    cases role <;> rw [← NNReal.coe_le_coe] <;>
      norm_num [NativeBrakedownCalibration.radius, NativeBrakedownCalibration.height_eq,
        NativeBrakedownCalibration.message_eq, NativeBrakedownCalibration.dimensions,
        PCSParameters.distance, nearbyColumnBits]
  simpa only [ENNReal.coe_pow, ENNReal.coe_natCast, ENNReal.coe_ofNat, ENNReal.coe_one,
    ENNReal.coe_div (by positivity : (2 : NNReal)^NativeBrakedownCalibration.height .babyBear role ≠ 0),
    ENNReal.coe_div (by positivity : (2 : NNReal)^nearbyColumnBits role ≠ 0)] using ENNReal.coe_le_coe.mpr numeric

/-- With the batch response groups and source snapshot fixed at the first
index read, one sparse matching set charges the entire accepted batch.
The disjoint field collector may complete after that read. -/
theorem conditional_batch_sparse_columns {A : Type} (program : Program A) (world : World)
    (g : Geometry) (role : NativeBrakedownCalibration.Role)
    (heightEq : g.height = NativeBrakedownCalibration.height .babyBear role)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses)
    (groups : List (List NativeFieldRepresentation.BabyWord × List NativeFieldRepresentation.BabyWord))
    (parent indexParent : Transcript) (dummy context root : Digest)
    (heightFits : g.height < 64) (log : MerkleTreeExtractor.QueryLog Input Digest)
    (domain count : Usize) (valid : NativeIndexRequest.check domain count = true)
    (power : domain.val = 2 ^ g.height) (quota : 544 ≤ count.val)
    (apart : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      (utf8 "mw batch random linear test") g.randomCount).pending.input ≠
        NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput indexParent NativeGoldPcsColumns.label domain count))
    (fixed : ∀ other, (OracleProgram.runPrefix first.position program other).run =
        (OracleProgram.runPrefix first.position program world).run →
      ⟨(context, ⟨g.height, heightFits⟩), ⟨root, log⟩⟩ ∈
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
          (run program other).run.2).2.checkpoints.checkpoints) :
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let weights := fun (state : NativeFieldVector.State) =>
      state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let response := fun (state : NativeFieldVector.State) =>
      (⟨weights state,
        NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width raw.1.val,
        groups.map fun group => (group.1,
          NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width group.2)⟩ :
          NativeBabyBearColumnChecks.Responses)
    let past := fun other => OracleProgram.runPrefix first.position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | ∃ fuel state next columns draw,
        (run (NativeBabyBearColumnChecks.batchRandom g fuel parent) other).run.1 = .finished state next ∧
        NativeBabyBearColumnChecks.bindBatchResponses next raw = indexParent ∧
        NativeIndexFirstReadLaw.values g.height (NativeBabyBearColumnChecks.bindBatchResponses next raw)
          NativeGoldPcsColumns.label domain count other = some draw ∧
        ((NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy root log).card ≤
            radius + (blocks - 1) ∨
          (NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy root log).card ≤
            2 ^ g.height - (radius + 1)) ∧
        (run (NativeBabyBearColumnChecks.verifyDraws g width (response state) root draw columns) other).run.2.Sublist
          (run program other).run.2 ∧
        (run (NativeBabyBearColumnChecks.verifyDraws g width (response state) root draw columns) other).run.1 = true ∧
        ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
          (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2} ≤
      1 / (2 : ENNReal)^141 := by
  intro width blocks radius weights response past
  let phase := NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
    (utf8 "mw batch random linear test") g.randomCount
  let initial := NativeFieldVector.initial phase g.randomCount.val
  let matching := fun state => NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy root log
  let sparse := fun state => (matching state).card ≤ radius + (blocks - 1) ∨
    (matching state).card ≤ 2 ^ g.height - (radius + 1)
  let holds := fun state (draw : Fin count.val → Fin (2 ^ g.height)) =>
    sparse state ∧ ∀ i, draw i ∈ matching state
  have bound := conditional_with_completed_field_collector
    (OracleProgram.prefix_replay first.position program) world g.height indexParent NativeGoldPcsColumns.label
    domain count valid power NativeFields.babyBearModulus initial apart first.fresh holds (1 / (2 : ENNReal)^141)
  refine le_trans ?_ (bound ?_)
  · apply FactorPosteriorMismatch.conditional_mono (OracleProgram.prefix_replay first.position program) world
    rintro other same ⟨fuel, state, next, columns, draw, finished, parentEq, drawn, cap, visible, checked, safe⟩
    obtain ⟨_, collected, _, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
      g.randomCount.val (NativePrimeRequest.prepare parent .vector) (utf8 "mw batch random linear test")
      other state next finished
    have collector : (run (NativeFieldVector.collect NativeFields.babyBearModulus fuel initial) other).run.1 = state := by
      rw [NativeFieldVector.run_collect]
      exact congrArg Prod.fst collected
    have complete := NativeFieldVector.request_status NativeFields.babyBearModulus fuel
      (NativePrimeRequest.prepare parent .vector) (utf8 "mw batch random linear test") g.randomCount.val other
    change NativeFieldVector.StatusValid (run (NativeBabyBearColumnChecks.batchRandom g fuel parent) other).run.1 at complete
    rw [finished] at complete
    rw [parentEq] at drawn
    refine ⟨fuel, ?_⟩
    dsimp only
    rw [collector, drawn]
    change state.remaining = 0 ∧ holds state draw
    refine ⟨complete, cap, fun i => ?_⟩
    obtain ⟨column, _, checkedColumn, logColumn⟩ :=
      NativeBabyBearColumnChecks.verifyDraws_covers g width (response state) root draw columns other checked i
    rw [NativeBabyBearColumnChecks.verify_run] at checkedColumn logColumn
    simp only [Bool.and_eq_true] at checkedColumn
    have recovered : MerkleAvailability.payloadAt NativeBabyBearColumnAuthentication.encoding dummy log root
        (BinaryTree.SkeletonLeafIndex.perfectEquiv g.height (draw i)) = some column.values :=
      NativeBabyBearColumnAuthentication.accepted_payload_at_recorded_checkpoint dummy context root
        ⟨g.height, heightFits⟩ (draw i) column other (run program other).run.2
        ((OracleProgram.run_replay program).truthful other) (logColumn.trans visible)
        checkedColumn.1 log (fixed other same) safe
    simpa only [matching, NativeBabyBearColumnChecks.matchingPositions, Finset.mem_filter, Finset.mem_univ,
      true_and, recovered, Option.elim_some] using checkedColumn.2
  · intro state _complete
    by_cases cap : sparse state
    · have rate := NativeBabyBearBatchRandomLaw.calibrated_matching_draw_rate role g.height
        (matching state).card count.val heightEq quota cap
      simp only [holds, cap, true_and]
      rw [ColumnOpening.probability_all_draws_in]
      simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using rate
    · simp [holds, cap]

/-- The index query fixes the field request, the quoted receipt and the
canonical pair of BabyBear response rows before any index bytes are read. -/
structure ColumnQuote where
  index : NativeIndexInputView.View
  field : NativeBabyBearSingleFieldInput.View
  raw : NativeBabyBearSingleOpening.Responses
  receipt : Input

/-- Re-decode the field-independent opening bytes as native BabyBear
matrices and claim words, then perform the same matrix shape checks. -/
def ColumnQuote.checkedOpening (quote : ColumnQuote) (width : ℕ) : Option (List (QueryPair width) × Row) := do
  let matrix := NativeBabyBearColumnChecks.rawMatrixCodec
  let codec := NativePrefixCodec.vector (NativePrefixCodec.product matrix matrix)
  let (query, queryTail) ← codec.read (NativeGoldPcsWire.queryCodec.encode quote.field.data.query)
  let (claim, claimTail) ← NativeBabyBearColumnAuthentication.rowCodec.read
    (NativeLookupRequestWire.rowCodec.encode quote.field.data.claimed)
  if queryTail = [] ∧ claimTail = [] then
    let pairs ← query.val.mapM (NativeBabyBearColumnChecks.interpretPair width)
    some (pairs, claim)
  else none

theorem ColumnQuote.checkedOpening_native (quote : ColumnQuote) (width : ℕ)
    (query : RawQuery) (claim : Row) (pairs : List (QueryPair width))
    (sameQuery : quote.field.data.query = NativeBabyBearBatchRoot.wireQuery query)
    (sameClaim : quote.field.data.claimed = NativeBabyBearBatchRoot.wireRow claim)
    (interpreted : query.val.mapM (NativeBabyBearColumnChecks.interpretPair width) = some pairs) :
    quote.checkedOpening width = some (pairs, claim) := by
  unfold ColumnQuote.checkedOpening
  rw [sameQuery, sameClaim, NativeBabyBearBatchRoot.wireQuery_encode, NativeBabyBearBatchRoot.wireRow_encode]
  have readQuery := (NativePrefixCodec.vector (NativePrefixCodec.product NativeBabyBearColumnChecks.rawMatrixCodec
      NativeBabyBearColumnChecks.rawMatrixCodec)).read_encode query []
  have readClaim := NativeBabyBearColumnAuthentication.rowCodec.read_encode claim []
  rw [List.append_nil] at readQuery readClaim
  simp only [readQuery, readClaim, Option.bind_eq_bind, Option.bind_some, and_self, ite_true, interpreted]

def readColumnQuote (index : NativeIndexInputView.View) : Option ColumnQuote := do
  if index.label ≠ NativeGoldPcsColumns.label then none else
    match index.before.reverse with
    | response :: receipt :: fieldFrames => do
      if response.kind = 1 ∧ response.label = utf8 "mw linear responses" ∧
          receipt.kind = 5 ∧ receipt.label = NativeBabyBearSingleFieldInput.label then
        let (raw, tail) ← responsesCodec.read response.message
        if tail = [] ∧ responsesCodec.encode raw = response.message then
          let field ← NativeBabyBearSingleFieldInput.parse (TranscriptFrame.encodeMany fieldFrames.reverse)
          some ⟨index, field, raw, receipt.message⟩
        else none
      else none
    | _ => none

def parseColumnQuote (input : Input) : Option ColumnQuote :=
  (NativeIndexInputView.parse input).bind readColumnQuote

theorem readColumnQuote_native (field : NativeBabyBearSingleFieldInput.View) (profile : Digest)
    (positive : 0 < field.count.val) (valid : ∀ frame ∈ field.frames, TranscriptFrame.Valid frame)
    (receipt : Input) (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize) :
    let before := field.frames ++
      [⟨5, NativeBabyBearSingleFieldInput.label, receipt⟩,
       ⟨1, utf8 "mw linear responses", responsesCodec.encode raw⟩]
    let index : NativeIndexInputView.View := ⟨before, NativeGoldPcsColumns.label, domain, count⟩
    readColumnQuote index = some ⟨index, field, raw, receipt⟩ := by
  intro before index
  have parsed := NativeBabyBearSingleFieldInput.parse_native field profile positive valid
  rw [NativeBabyBearSingleFieldInput.phase_input] at parsed
  have response : responsesCodec.read (responsesCodec.encode raw) = some (raw, []) := by
    simpa only [List.append_nil] using responsesCodec.read_encode raw []
  simp only [readColumnQuote, index, before, ne_eq, not_true_eq_false, ite_false, List.reverse_append,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, List.reverse_reverse, true_and,
    ite_true, response, Option.bind_eq_bind, Option.bind_some, parsed]

theorem parseColumnQuote_native (field : NativeBabyBearSingleFieldInput.View) (profile : Digest)
    (positive : 0 < field.count.val)
    (receipt : Input) (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize)
    (valid : NativeIndexRequest.check domain count = true)
    (framed : ∀ frame ∈ field.frames ++ indexSuffix receipt raw domain count, TranscriptFrame.Valid frame) :
    let before := field.frames ++
      [⟨5, NativeBabyBearSingleFieldInput.label, receipt⟩,
       ⟨1, utf8 "mw linear responses", responsesCodec.encode raw⟩]
    let index : NativeIndexInputView.View := ⟨before, NativeGoldPcsColumns.label, domain, count⟩
    parseColumnQuote (TranscriptFrame.encodeMany (field.frames ++ indexSuffix receipt raw domain count)) =
      some ⟨index, field, raw, receipt⟩ := by
  intro before index
  have shape : index.frames = field.frames ++ indexSuffix receipt raw domain count := by
    simp [index, before, NativeIndexInputView.View.frames, indexSuffix, List.append_assoc]
  have indexFramed : ∀ frame ∈ index.frames, TranscriptFrame.Valid frame := by rwa [shape]
  have recovered : NativeIndexInputView.parse (TranscriptFrame.encodeMany index.frames) = some index := by
    unfold NativeIndexInputView.parse
    rw [TranscriptFrame.decodeAll_encodeMany _ indexFramed, Option.bind_some]
    exact NativeIndexInputView.readFrames_native before NativeGoldPcsColumns.label domain count valid
  rw [parseColumnQuote, ← shape, recovered, Option.bind_some]
  exact readColumnQuote_native field profile positive
    (fun frame member => framed frame (List.mem_append_left _ member)) receipt raw domain count

theorem readColumnQuote_sound {index : NativeIndexInputView.View} {quote : ColumnQuote}
    (read : readColumnQuote index = some quote)
    (validBefore : ∀ frame ∈ index.before, TranscriptFrame.Valid frame) :
    quote.index = index ∧ index.label = NativeGoldPcsColumns.label ∧
      NativeBabyBearSingleFieldInput.parse (TranscriptFrame.encodeMany quote.field.frames) = some quote.field ∧
      index.before = quote.field.frames ++
        [⟨5, NativeBabyBearSingleFieldInput.label, quote.receipt⟩,
         ⟨1, utf8 "mw linear responses", responsesCodec.encode quote.raw⟩] := by
  unfold readColumnQuote at read
  split at read
  · contradiction
  · rename_i label
    split at read
    · rename_i response receipt fieldFrames spelling
      split at read
      · rename_i kinds
        obtain ⟨pair, _, read⟩ := Option.bind_eq_some_iff.mp read
        rcases pair with ⟨raw, tail⟩
        dsimp only at read
        split at read
        · rename_i canonical
          obtain ⟨field, fieldParsed, found⟩ := Option.bind_eq_some_iff.mp read
          cases Option.some.inj found
          obtain ⟨decoded, decodedFrames, found⟩ := Option.bind_eq_some_iff.mp fieldParsed
          obtain ⟨fieldRev, _⟩ := NativeBabyBearSingleFieldInput.readFrames_sound decoded.reverse field found
          have decodedEq : decoded = fieldFrames.reverse := by
            have fullValid : ∀ frame ∈ fieldFrames.reverse, TranscriptFrame.Valid frame := by
              intro frame member
              apply validBefore
              rw [← List.mem_reverse, spelling]
              exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_reverse.mp member))
            rw [TranscriptFrame.decodeAll_encodeMany _ fullValid] at decodedFrames
            exact (Option.some.inj decodedFrames).symm
          have fieldEq : fieldFrames.reverse = field.frames := decodedEq.symm.trans
            (by simpa using congrArg List.reverse fieldRev)
          refine ⟨rfl, not_ne_iff.mp label, by rwa [← fieldEq], ?_⟩
          have beforeEq := congrArg List.reverse spelling
          simp only [List.reverse_reverse, List.reverse_cons, List.append_assoc] at beforeEq
          rw [beforeEq, fieldEq]
          have receiptEq : receipt = ⟨5, NativeBabyBearSingleFieldInput.label, receipt.message⟩ := by
            cases receipt
            simp only [TranscriptFrame.Frame.mk.injEq, and_true]
            exact kinds.2.2
          have responseEq : response = ⟨1, utf8 "mw linear responses", responsesCodec.encode raw⟩ := by
            cases response
            simp only [TranscriptFrame.Frame.mk.injEq]
            exact ⟨kinds.1, kinds.2.1, canonical.2.symm⟩
          rw [receiptEq, responseEq]
          rfl
        · contradiction
      · contradiction
    · contradiction

/-- A selected quote reconstructs the exact native index key and the
canonical response and receipt frames that precede its index request. -/
theorem parseColumnQuote_sound {input : Input} {quote : ColumnQuote}
    (parsed : parseColumnQuote input = some quote) (profile : Digest) :
    NativePrequeryIndexLaw.requestInput (quote.index.request profile).transcript
      quote.index.label quote.index.domain quote.index.count = input ∧
      NativeIndexRequest.check quote.index.domain quote.index.count = true ∧
      quote.index.label = NativeGoldPcsColumns.label ∧
      NativeBabyBearSingleFieldInput.parse (TranscriptFrame.encodeMany quote.field.frames) = some quote.field ∧
      quote.index.before = quote.field.frames ++
        [⟨5, NativeBabyBearSingleFieldInput.label, quote.receipt⟩,
         ⟨1, utf8 "mw linear responses", responsesCodec.encode quote.raw⟩] := by
  obtain ⟨index, indexParsed, read⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨frames, decoded, readIndex⟩ := Option.bind_eq_some_iff.mp indexParsed
  have reversed := (NativeIndexInputView.readFrames_sound frames.reverse index readIndex).1
  have frameEq : frames = index.frames := by
    simpa only [List.reverse_reverse] using congrArg List.reverse reversed
  have validBefore : ∀ frame ∈ index.before, TranscriptFrame.Valid frame := by
    have valid := (TranscriptFrame.decodeAll_sound input frames decoded).1
    rw [frameEq] at valid
    exact fun frame member => valid frame (List.mem_append_left _ member)
  obtain ⟨same, label, fieldParsed, shape⟩ := readColumnQuote_sound read validBefore
  rw [same]
  exact ⟨(NativeIndexInputView.parse_sound input index indexParsed profile).1,
    (NativeIndexInputView.parse_sound input index indexParsed profile).2, label, fieldParsed, shape⟩

theorem parseColumnQuote_index {input : Input} {quote : ColumnQuote}
    (parsed : parseColumnQuote input = some quote) (profile : Digest) :
    NativePrequeryIndexLaw.requestInput (quote.index.request profile).transcript
      quote.index.label quote.index.domain quote.index.count = input ∧
      NativeIndexRequest.check quote.index.domain quote.index.count = true :=
  ⟨(parseColumnQuote_sound parsed profile).1, (parseColumnQuote_sound parsed profile).2.1⟩

def selectColumnQuote {S A : Type} (step : S → OracleMachine.Command S A)
    (packet : (S ⊕ A) × List Observation) : Option ColumnQuote :=
  (CausalStreamExposure.firstRead step packet).bind parseColumnQuote

/-- Recover the canonical response pair from the actual first read of a
native single opening's index key. -/
theorem selectColumnQuote_actual {S A : Type} (step : S → OracleMachine.Command S A)
    (packet : (S ⊕ A) × List Observation)
    (g : Geometry) (fuel : ℕ) (parent : Transcript) (field : NativeBabyBearSingleFieldInput.View)
    (encoded : (NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input = TranscriptFrame.encodeMany field.frames)
    (positive : 0 < field.count.val)
    (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (finished : (run (random g fuel parent) world).run.1 = .finished state next)
    (first : CausalStreamExposure.firstRead step packet =
      some (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count))
    (valid : NativeIndexRequest.check domain count = true)
    (framed : ∀ frame ∈ field.frames ++ indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1
      raw domain count, TranscriptFrame.Valid frame) :
    let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
    let before := field.frames ++
      [⟨5, NativeBabyBearSingleFieldInput.label, receipt⟩,
       ⟨1, utf8 "mw linear responses", responsesCodec.encode raw⟩]
    let index : NativeIndexInputView.View := ⟨before, NativeGoldPcsColumns.label, domain, count⟩
    selectColumnQuote step packet = some ⟨index, field, raw, receipt⟩ := by
  intro receipt before index
  rw [selectColumnQuote, first, Option.bind_some, index_spelling g fuel parent _ encoded raw domain count
    world state next finished]
  exact parseColumnQuote_native field parent.profile positive receipt raw domain count valid framed

/-- The checked quote fixes distinct index and field keys and names the
root that must be recovered from the earlier field-read history. -/
theorem parseColumnQuote_field {input : Input} {quote : ColumnQuote}
    (parsed : parseColumnQuote input = some quote) (profile : Digest) :
    let key := (quote.field.phase profile).pending.input
    key ≠ input ∧ (quote.field.data.context, quote.field.data.root) ∈ NativeParentLedger.direct key := by
  intro key
  obtain ⟨reconstructed, _, label, fieldParsed, shape⟩ := parseColumnQuote_sound parsed profile
  have spelling : input = TranscriptFrame.encodeMany
      (quote.field.frames ++ indexSuffix quote.receipt quote.raw quote.index.domain quote.index.count) := by
    rw [← reconstructed, NativePrequeryIndexLaw.requestInput, NativeIndexInputView.View.request,
      NativeIndexRequest.prepare, NativeTranscript.appendBytes, NativeTranscript.absorb, label, shape,
      SingleOpeningExposure.encodeMany_append]
    simp [NativeTranscript.absorb, SingleOpeningExposure.encodeMany_append, indexSuffix,
      TranscriptFrame.encodeMany, List.append_assoc]
  have fieldKey : key = TranscriptFrame.encodeMany quote.field.frames :=
    NativeBabyBearSingleFieldInput.phase_input quote.field profile
  refine ⟨?_, ?_⟩
  · rw [fieldKey, spelling, SingleOpeningExposure.encodeMany_append]
    intro equal
    have lengths := congrArg List.length equal
    rw [List.length_append] at lengths
    have positive : 0 < (TranscriptFrame.encodeMany
        (indexSuffix quote.receipt quote.raw quote.index.domain quote.index.count)).length := by
      simp [indexSuffix, TranscriptFrame.encodeMany, TranscriptFrame.encode]
    omega
  · rw [fieldKey]
    exact NativeBabyBearSingleFieldInput.parse_mentions _ quote.field fieldParsed profile

/-- Recover the checkpoint solely from the decoded quote and the
observation history before the index read. -/
noncomputable def columnCheckpoint (profile dummy : Digest) (quote : ColumnQuote)
    (history : List Observation) : MerkleTreeExtractor.QueryLog Input Digest := by
  classical
  let key := (quote.field.phase profile).pending.input
  exact if mentioned : (quote.field.data.context, quote.field.data.root) ∈ NativeParentLedger.direct key then
    match CausalFirstStreamPrefix.recover key history with
    | some prior => NativeBabyBearBatchRoot.fieldReadLog dummy quote.field.data.context quote.field.data.root
      prior key mentioned
    | none => []
  else []

/-- The decoded index packet on the earlier-field branch supplies the
checkpoint required by the collector-aware native column bound. -/
theorem selectedColumnQuote_checkpoint {A : Type} (program : Program A) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : ColumnQuote)
    (selected : selectColumnQuote OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2
      (quote.field.phase profile).pending.input = true) :
    let request := quote.index.request profile
    let key := NativePrequeryIndexLaw.requestInput request.transcript NativeGoldPcsColumns.label
      request.domain request.count
    ∃ first : ProgramFirstStreamRead.First program world key, first.position = position ∧
      NativeIndexRequest.check request.domain request.count = true ∧
      (quote.field.phase profile).pending.input ≠ key ∧
      let log := columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2
      ∀ other, (OracleProgram.runPrefix position program other).run =
          (OracleProgram.runPrefix position program world).run →
          ∀ height : NativeMerkleShapeFamily.Height,
            ⟨(quote.field.data.context, height), ⟨quote.field.data.root, log⟩⟩ ∈
              (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
                (run program other).run.2).2.checkpoints.checkpoints := by
  intro request key
  obtain ⟨input, firstRead, parsed⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨rebuilt, valid, label, _, _⟩ := parseColumnQuote_sound parsed profile
  obtain ⟨apart, mentioned⟩ := parseColumnQuote_field parsed profile
  have keyEq : key = input := by
    change NativePrequeryIndexLaw.requestInput (quote.index.request profile).transcript NativeGoldPcsColumns.label
      quote.index.domain quote.index.count = input
    rw [← label]
    exact rebuilt
  rw [← keyEq] at firstRead
  obtain ⟨first, same⟩ := ProgramStreamReadCoverage.first program world position key firstRead
  refine ⟨first, same, valid, fun equal => apart (equal.trans keyEq), ?_⟩
  let history := (OracleProgram.runPrefix position program world).run.2
  let fieldKey := (quote.field.phase profile).pending.input
  have found : CausalFirstStreamPrefix.recover fieldKey history ≠ none := by
    intro absent
    have notSeen := (CausalFirstStreamPrefix.recover_none fieldKey history).mp absent
    rw [seen] at notSeen
    contradiction
  obtain ⟨prior, recovered⟩ : ∃ prior, CausalFirstStreamPrefix.recover fieldKey history = some prior := by
    cases recovered : CausalFirstStreamPrefix.recover fieldKey history with
    | none => exact False.elim (found recovered)
    | some prior => exact ⟨prior, rfl⟩
  obtain ⟨_, offset, bytes, after, positive, historyEq⟩ :=
    CausalFirstStreamPrefix.recover_sound fieldKey history prior recovered
  have logEq : columnCheckpoint profile dummy quote history =
      NativeBabyBearBatchRoot.fieldReadLog dummy quote.field.data.context quote.field.data.root prior fieldKey mentioned := by
    classical
    unfold columnCheckpoint
    rw [dite_eq_left mentioned]
    change (match CausalFirstStreamPrefix.recover fieldKey history with
      | some initial => NativeBabyBearBatchRoot.fieldReadLog dummy quote.field.data.context quote.field.data.root
        initial fieldKey mentioned
      | none => []) = _
    rw [recovered]
  intro _log other equal height
  have recorded := NativeBabyBearBatchRoot.fieldReadLog_recorded dummy quote.field.data.context quote.field.data.root
    prior fieldKey mentioned offset bytes positive after height
  rw [← historyEq, ← logEq] at recorded
  exact checkpoint_retained_at_index program world key first dummy quote.field.data.context quote.field.data.root
    height _ (by simpa only [same] using recorded) other (by rwa [same])

/-- Native acceptance outside field proximity for the quote and checkpoint
fixed by an index-read packet. All accepting-call arguments may vary. -/
def columnEvent {A : Type} (program : Program A) (profile dummy : Digest)
    (history : List Observation) (quote : ColumnQuote) (role : NativeBrakedownCalibration.Role)
    (other : World) : Prop :=
  let supported := ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let phase := quote.field.phase profile
  let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, profile⟩
    quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed
  let indexParent := (quote.index.request profile).transcript
  let count := quote.index.count
  let domain := quote.index.domain
  let root := quote.field.data.root
  let raw := quote.raw
  let width := NativeBrakedownCalibration.testWidth .babyBear role
  let coefficientBlocks := NativeBrakedownCalibration.message .babyBear role
  let radius := NativeBrakedownCalibration.radius .babyBear role
  let code := BlockCode.code (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height supported)) coefficientBlocks g.blockWidth
  let log := columnCheckpoint profile dummy quote history
  let outside := fun fuel other =>
    ¬ (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel width g.rows phase other).elim False
      (fun matrix => ∀ lane, Code.distFromCode
        (StructuredOpening.combine (matrix lane) (NativeBabyBearColumnChecks.snapshotWord g dummy root log))
        (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → NativeFields.BabyBear)) ≤ radius)
  let weights := fun (state : NativeFieldVector.State) =>
    state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
  let single := fun (left : ℕ) (query : List (QueryPair width)) (claim : Row)
    (columns : List Column) state next other => run (verifyResponses g width coefficientBlocks left query claim raw
    (weights state) next count domain root columns) other
  ∃ fuel state next left query claim columns,
  (run (random g fuel parent) other).run.1 = .finished state next ∧ bindResponses next raw = indexParent ∧
  outside fuel other ∧ (single left query claim columns state next other).run.2.Sublist (run program other).run.2 ∧
  (single left query claim columns state next other).run.1 = true ∧
  ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
    NativeMerkleShapeFamily.shape
    (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy
      (run program other).run.2).2

/-- Apply the native column estimate to the dimensions and response
decoded at the selected earlier-field index packet. -/
theorem selected_columns_outside_proximity {A : Type} (program : Program A) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : ColumnQuote)
    (role : NativeBrakedownCalibration.Role)
    (sampleCount : quote.field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount)
    (power : quote.index.domain.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ quote.index.count.val)
    (selected : selectColumnQuote OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2
      (quote.field.phase profile).pending.input = true) :
    let past := fun other => OracleProgram.runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | columnEvent program profile dummy (past world).run.2 quote role other} ≤
        1 / (2 : ENNReal)^141 := by
  dsimp only [columnEvent]
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let phase := quote.field.phase profile
  let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, profile⟩
    quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed
  let indexParent := (quote.index.request profile).transcript
  let supported := ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role
  let _ := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock role
  have phaseEq : phase = NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount := by
    change NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label quote.field.count = _
    rw [sampleCount]
  have heightEq := ClosedByteMachineBabyBearFieldWork.roleGeometry_height role
  have heightFits : g.height < 64 := by
    have small : g.height ≤ 26 := supported
    omega
  have enough : NativeBrakedownCalibration.message .babyBear role ≤ 2 ^ g.height := by
    cases role <;> decide +kernel
  have stride : g.stride = 2 ^ g.height * g.blockWidth := by
    cases role <;> decide +kernel
  have matrixSize : g.randomCount.val = NativeBrakedownCalibration.testWidth .babyBear role * g.rows := by
    cases role <;> decide +kernel
  obtain ⟨first, positionEq, valid, apart, fixed⟩ :=
    selectedColumnQuote_checkpoint program world position profile dummy quote selected seen
  have retained := fun other (same : (OracleProgram.runPrefix first.position program other).run =
      (OracleProgram.runPrefix first.position program world).run) =>
    fixed other (by simpa only [positionEq] using same) ⟨g.height, heightFits⟩
  have probability := conditional_native_columns_outside_proximity program world g role heightEq supported
    enough stride matrixSize quote.raw parent indexParent dummy quote.field.data.context quote.field.data.root heightFits
    (columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2)
    quote.index.domain quote.index.count valid power quota (by
      rw [← phaseEq]
      exact apart) first retained
  simpa only [show quote.field.phase profile = _ from phaseEq, positionEq] using probability

/-- Sparse accepted responses for the exact opening decoded from the
selected index key and the checkpoint retained by the earlier field read. -/
def sparseColumnEvent {A : Type} (program : Program A) (profile dummy : Digest)
    (history : List Observation) (quote : ColumnQuote) (role : NativeBrakedownCalibration.Role)
    (other : World) : Prop :=
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, profile⟩
    quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed
  let indexParent := (quote.index.request profile).transcript
  let width := NativeBrakedownCalibration.testWidth .babyBear role
  let blocks := NativeBrakedownCalibration.message .babyBear role
  let radius := NativeBrakedownCalibration.radius .babyBear role
  let left := NativeBrakedownCalibration.left .babyBear role
  let weights := fun (state : NativeFieldVector.State) =>
    state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
  let log := columnCheckpoint profile dummy quote history
  (quote.checkedOpening width).elim False fun (query, claim) =>
    let response := fun state =>
      (⟨weights state,
        NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width quote.raw.1.val,
        [(structuredWeights (query.take left),
          NativeBabyBearColumnChecks.encodeResponses g.height g.columns blocks g.blockWidth width quote.raw.2.val)]⟩ :
          NativeBabyBearColumnChecks.Responses)
    let check := fun state next columns => run (verifyResponses g width blocks left query claim quote.raw (weights state) next
      quote.index.count quote.index.domain quote.field.data.root columns) other
    ∃ fuel state next columns,
      (run (random g fuel parent) other).run.1 = .finished state next ∧ bindResponses next quote.raw = indexParent ∧
      (NativeBabyBearColumnChecks.matchingPositions g width (response state) dummy quote.field.data.root log).card ≤
        radius + (blocks - 1) ∧
      (check state next columns).run.2.Sublist (run program other).run.2 ∧ (check state next columns).run.1 = true ∧
      ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
        (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program other).run.2).2

private theorem selected_sparse_columns_of_quota {A : Type} (program : Program A) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : ColumnQuote)
    (role : NativeBrakedownCalibration.Role)
    (sampleCount : quote.field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount)
    (power : quote.index.domain.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (bound : ENNReal)
    (quota : (544 ≤ quote.index.count.val ∧ 1 / (2 : ENNReal)^141 ≤ bound) ∨
      (quote.index.count.val = 128 ∧ 1 / (2 : ENNReal)^nearbyColumnBits role ≤ bound))
    (selected : selectColumnQuote OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2
      (quote.field.phase profile).pending.input = true) :
    let past := fun other => OracleProgram.runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | sparseColumnEvent program profile dummy (past world).run.2 quote role other} ≤
        bound := by
  dsimp only [sparseColumnEvent]
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, profile⟩
    quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed
  let indexParent := (quote.index.request profile).transcript
  have phaseEq : quote.field.phase profile = NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount := by
    change NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label quote.field.count = _
    rw [sampleCount]
  have heightFits : g.height < 64 :=
    (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role).trans_lt (by decide)
  obtain ⟨first, positionEq, valid, apart, fixed⟩ :=
    selectedColumnQuote_checkpoint program world position profile dummy quote selected seen
  have retained := fun other (same : (OracleProgram.runPrefix first.position program other).run =
      (OracleProgram.runPrefix first.position program world).run) =>
    fixed other (by simpa only [positionEq] using same) ⟨g.height, heightFits⟩
  cases quote.checkedOpening (NativeBrakedownCalibration.testWidth .babyBear role) with
  | none => simp only [Option.elim_none, Set.ofPred_false, measure_empty, zero_le]
  | some packet =>
    obtain ⟨query, claim⟩ := packet
    rcases quota with ⟨quota, le_bound⟩ | ⟨quota, le_bound⟩
    · have probability := conditional_native_sparse_columns program world g role
        (ClosedByteMachineBabyBearFieldWork.roleGeometry_height role) (NativeBrakedownCalibration.left .babyBear role)
        query claim quote.raw parent indexParent dummy quote.field.data.context quote.field.data.root heightFits
        (columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2)
        quote.index.domain quote.index.count valid power quota (phaseEq ▸ apart) first retained
      simpa only [positionEq, Option.elim_some] using probability.trans le_bound
    · have probability := conditional_native_sparse_columns_128 program world g role
        (ClosedByteMachineBabyBearFieldWork.roleGeometry_height role) (NativeBrakedownCalibration.left .babyBear role)
        query claim quote.raw parent indexParent dummy quote.field.data.context quote.field.data.root heightFits
        (columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2)
        quote.index.domain quote.index.count valid power quota (phaseEq ▸ apart) first retained
      simpa only [positionEq, Option.elim_some] using probability.trans le_bound

theorem selected_sparse_columns {A : Type} (program : Program A) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : ColumnQuote)
    (role : NativeBrakedownCalibration.Role)
    (sampleCount : quote.field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount)
    (power : quote.index.domain.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ quote.index.count.val)
    (selected : selectColumnQuote OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2
      (quote.field.phase profile).pending.input = true) :
    let past := fun other => OracleProgram.runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | sparseColumnEvent program profile dummy (past world).run.2 quote role other} ≤
        1 / (2 : ENNReal)^141 :=
  selected_sparse_columns_of_quota program world position profile dummy quote role sampleCount power _
    (Or.inl ⟨quota, le_rfl⟩) selected seen

theorem selected_sparse_columns_128 {A : Type} (program : Program A) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : ColumnQuote)
    (role : NativeBrakedownCalibration.Role)
    (sampleCount : quote.field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount)
    (power : quote.index.domain.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : quote.index.count.val = 128)
    (selected : selectColumnQuote OracleProgramMachine.step
      (OracleProgram.runPrefix position program world).run = some quote)
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix position program world).run.2
      (quote.field.phase profile).pending.input = true) :
    let past := fun other => OracleProgram.runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | sparseColumnEvent program profile dummy (past world).run.2 quote role other} ≤
        1 / (2 : ENNReal)^nearbyColumnBits role :=
  selected_sparse_columns_of_quota program world position profile dummy quote role sampleCount power _
    (Or.inr ⟨quota, le_rfl⟩) selected seen

def selectCalibratedColumn {S A : Type} (step : S → OracleMachine.Command S A)
    (profile : Digest) (packet : (S ⊕ A) × List Observation) :
    Option (ColumnQuote × NativeBrakedownCalibration.Role) := do
  let quote ← selectColumnQuote step packet
  let role ← ClosedByteMachineBabyBearFieldWork.roleForCount quote.field.count
  let geometry := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  if quote.field.count = geometry.randomCount ∧
      quote.index.domain.val = 2 ^ geometry.height ∧ 544 ≤ quote.index.count.val ∧
      CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true then
    some (quote, role)
  else none

theorem selectCalibratedColumn_sound {S A : Type} (step : S → OracleMachine.Command S A)
    (profile : Digest) (packet : (S ⊕ A) × List Observation)
    (quote : ColumnQuote) (role : NativeBrakedownCalibration.Role)
    (selected : selectCalibratedColumn step profile packet = some (quote, role)) :
    selectColumnQuote step packet = some quote ∧
      quote.field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount ∧
      quote.index.domain.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height ∧
      544 ≤ quote.index.count.val ∧
      CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true := by
  obtain ⟨found, decoded, selected⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨foundRole, _, selected⟩ := Option.bind_eq_some_iff.mp selected
  dsimp only at selected
  split at selected
  · rename_i valid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj selected)
    exact ⟨decoded, valid⟩
  · contradiction

/-- Recover both the selected quote and its index parent from the actual
single-opening collector, with no independently supplied response binding. -/
theorem column_quote_of_call {A : Type} (program : Program A) (world : World)
    (role : NativeBrakedownCalibration.Role) (fuel : ℕ)
    (field : NativeBabyBearSingleFieldInput.View) (profile : Digest)
    (sampleCount : field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount)
    (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize)
    (valid : NativeIndexRequest.check domain count = true)
    (state : NativeFieldVector.State) (next : Transcript)
    (finished :
      let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany field.before, profile⟩
        field.data.context field.data.root field.data.query field.data.claimed
      (run (random (ClosedByteMachineBabyBearFieldWork.roleGeometry role) fuel parent) world).run.1 =
        .finished state next)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count))
    (framed : ∀ entry ∈ field.frames ++ indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1
      raw domain count, TranscriptFrame.Valid entry) :
    ∃ quote : ColumnQuote,
      quote.field = field ∧ quote.raw = raw ∧ quote.index.domain = domain ∧ quote.index.count = count ∧
      (quote.index.request profile).transcript = bindResponses next raw ∧
      selectColumnQuote OracleProgramMachine.step
        (OracleProgram.runPrefix first.position program world).run = some quote := by
  let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany field.before, profile⟩
    field.data.context field.data.root field.data.query field.data.claimed
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  let phase := NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
    NativeBabyBearSingleFieldInput.label g.randomCount
  have phaseEq : phase = field.phase profile := by
    change NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector
      NativeBabyBearSingleFieldInput.label g.randomCount =
      NativePrimeRequest.phase NativeFields.babyBearModulus parent .vector NativeBabyBearSingleFieldInput.label field.count
    rw [sampleCount]
  have actualEncoding : phase.pending.input = TranscriptFrame.encodeMany field.frames := by
    rw [phaseEq, NativeBabyBearSingleFieldInput.phase_input]
  have positive : 0 < field.count.val := by
    rw [sampleCount]
    cases role <;> decide +kernel
  let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
  let quote : ColumnQuote := ⟨⟨field.frames ++
    [⟨5, NativeBabyBearSingleFieldInput.label, receipt⟩, ⟨1, utf8 "mw linear responses", responsesCodec.encode raw⟩],
    NativeGoldPcsColumns.label, domain, count⟩, field, raw, receipt⟩
  have chosen : selectColumnQuote OracleProgramMachine.step (OracleProgram.runPrefix first.position program world).run =
      some quote :=
    selectColumnQuote_actual OracleProgramMachine.step _ g fuel parent field actualEncoding positive raw domain count
      world state next finished first.selected valid framed
  refine ⟨quote, rfl, rfl, rfl, rfl, ?_, chosen⟩
  · have parsed : parseColumnQuote (NativePrequeryIndexLaw.requestInput (bindResponses next raw)
        NativeGoldPcsColumns.label domain count) = some quote := by
      simpa only [selectColumnQuote, first.selected, Option.bind_some] using chosen
    have exactKey := (parseColumnQuote_index parsed profile).1
    have sameInput := List.append_cancel_right (show
      (quote.index.request profile).transcript.input ++
        (NativePrequeryIndexLaw.requestInput (⟨[], profile⟩ : Transcript) NativeGoldPcsColumns.label domain count) =
      (bindResponses next raw).input ++
        (NativePrequeryIndexLaw.requestInput (⟨[], profile⟩ : Transcript) NativeGoldPcsColumns.label domain count) from by
      simpa only [NativePrequeryIndexLaw.requestInput, NativeIndexRequest.prepare, NativeTranscript.appendBytes,
        NativeTranscript.absorb, List.append_assoc, List.nil_append] using exactKey)
    obtain ⟨_, _, complete, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
      g.randomCount.val (NativePrimeRequest.prepare parent .vector) NativeBabyBearSingleFieldInput.label
      world state next finished
    have profileEq : next.profile = profile := by
      obtain ⟨log, collected, _, _⟩ := NativeFieldReceipt.finished_origin NativeFields.babyBearModulus fuel
        g.randomCount.val (NativePrimeRequest.prepare parent .vector) NativeBabyBearSingleFieldInput.label
        world state next finished
      have header := NativeFieldVector.header_preserved NativeFields.babyBearModulus fuel
        (NativeFieldVector.initial phase g.randomCount.val) world
      change NativeFieldVector.execute NativeFields.babyBearModulus fuel
        (NativeFieldVector.initial phase g.randomCount.val) world = (state, log) at collected
      rw [collected] at header
      rw [complete]
      change state.phase.pending.profile = profile
      rw [header.1]
      rfl
    cases left : (quote.index.request profile).transcript with
    | mk leftInput leftProfile =>
      cases right : bindResponses next raw with
      | mk rightInput rightProfile =>
        rw [left, right] at sameInput
        have profiles : leftProfile = rightProfile := by
          have leftProfileEq := congrArg Transcript.profile left
          have rightProfileEq := congrArg Transcript.profile right
          exact leftProfileEq.symm.trans (profileEq.symm.trans rightProfileEq)
        cases sameInput
        cases profiles
        rfl

theorem calibrated_quote_of_call {A : Type} (program : Program A) (world : World)
    (role : NativeBrakedownCalibration.Role) (fuel : ℕ)
    (field : NativeBabyBearSingleFieldInput.View) (profile : Digest)
    (sampleCount : field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount)
    (raw : NativeBabyBearSingleOpening.Responses) (domain count : Usize)
    (power : domain.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ count.val) (valid : NativeIndexRequest.check domain count = true)
    (state : NativeFieldVector.State) (next : Transcript)
    (finished :
      let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany field.before, profile⟩
        field.data.context field.data.root field.data.query field.data.claimed
      (run (random (ClosedByteMachineBabyBearFieldWork.roleGeometry role) fuel parent) world).run.1 =
        .finished state next)
    (first : ProgramFirstStreamRead.First program world
      (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label domain count))
    (seen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
      (field.phase profile).pending.input = true)
    (framed : ∀ entry ∈ field.frames ++ indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1
      raw domain count, TranscriptFrame.Valid entry) :
    ∃ quote : ColumnQuote,
      quote.field = field ∧ quote.raw = raw ∧ quote.index.domain = domain ∧ quote.index.count = count ∧
      (quote.index.request profile).transcript = bindResponses next raw ∧
      selectCalibratedColumn OracleProgramMachine.step profile
        (OracleProgram.runPrefix first.position program world).run = some (quote, role) := by
  obtain ⟨quote, fieldEq, rawEq, domainEq, countEq, indexEq, chosen⟩ :=
    column_quote_of_call program world role fuel field profile sampleCount raw domain count valid state next
      finished first framed
  refine ⟨quote, fieldEq, rawEq, domainEq, countEq, indexEq, ?_⟩
  simp only [selectCalibratedColumn, Option.bind_eq_bind, chosen, Option.bind_some]
  have roleEq : ClosedByteMachineBabyBearFieldWork.roleForCount quote.field.count = some role :=
      by rw [fieldEq, sampleCount]; exact ClosedByteMachineBabyBearFieldWork.roleForCount_geometry role
  rw [roleEq, Option.bind_some]
  apply ite_eq_left
  simpa only [fieldEq, domainEq, countEq] using And.intro sampleCount ⟨power, quota, seen⟩

/-- A calibrated accepted call supplies the exact bound field parent,
decoded opening, and first index cut in any enclosing execution. -/
theorem accepted_column_quote {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (root : Digest) (columns : List Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (leftEq : parameters.leftVariables.val = NativeBrakedownCalibration.left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = NativeBrakedownCalibration.message .babyBear role)
    (positive : 0 < parameters.queries.val)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true)
    (included : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2.Sublist
      (run program world).run.2) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let bound := bindQuery parent context root query claim
    let field := ClosedByteMachineBabyBearFieldWork.singleWireView role context root query claim before
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let left := NativeBrakedownCalibration.left .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    ∃ (checked : List (QueryPair width)) (state : NativeFieldVector.State) (next : Transcript)
      (first : ProgramFirstStreamRead.First program world
        (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
          parameters.code.blocks parameters.queries)),
      query.val.mapM (NativeBabyBearColumnChecks.interpretPair width) = some checked ∧
      (run (random g fuel bound) world).run.1 = .finished state next ∧
      let call := run (verifyResponses g width blocks left checked claim raw
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
        next parameters.queries parameters.code.blocks root columns) world
      call.run.1 = true ∧ call.run.2.Sublist (run program world).run.2 ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (field.phase parent.profile).pending.input = false →
        ∃ quote : ColumnQuote,
          parseColumnQuote (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
            parameters.code.blocks parameters.queries) = some quote ∧ quote.field = field ∧
          NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step parent.profile)
            (OracleProgram.runPrefix first.position program world).run world) ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (field.phase parent.profile).pending.input = true →
        ∃ quote : ColumnQuote,
          quote.field = field ∧ quote.raw = raw ∧ quote.index.domain = parameters.code.blocks ∧
          quote.index.count = parameters.queries ∧ (quote.index.request parent.profile).transcript = bindResponses next raw ∧
          quote.checkedOpening width = some (checked, claim) ∧
          selectColumnQuote OracleProgramMachine.step
            (OracleProgram.runPrefix first.position program world).run = some quote) := by
  intro g context bound field width left blocks
  obtain ⟨actualGeometry, checked, state, next, actualBuilt, interpreted, finished, verified, log⟩ :=
    accepted_origin parameters fuel query claim raw parent root columns world accepted
  have geometryEq : actualGeometry = g := Option.some.inj (actualBuilt.symm.trans built)
  subst actualGeometry
  generalize hw : parameters.width.val = w at checked interpreted verified log
  rw [widthEq] at hw
  subst w
  rw [leftEq, blocksEq] at verified log
  have visible := included
  rw [log] at visible
  have callLog := (List.sublist_append_right _ _).trans ((List.sublist_cons_self _ _).trans visible)
  obtain ⟨first⟩ := response_index_first_read g width blocks left checked claim raw _ next
    parameters.code.blocks parameters.queries root columns program world (by omega) verified callLog
  obtain ⟨_, _, _, _, _, _, valid⟩ := NativeBabyBearSingleOpening.verifyResponses_accepted g width blocks left
    checked claim raw _ next parameters.queries parameters.code.blocks root columns world verified
  have parentEq : (⟨TranscriptFrame.encodeMany before, parent.profile⟩ : Transcript) = parent := by
    cases parent
    simp_all
  have boundEq : NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany field.before, parent.profile⟩
      field.data.context field.data.root field.data.query field.data.claimed = bound := by
    change NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany before, parent.profile⟩ context root
      (NativeBabyBearBatchRoot.wireQuery query) (NativeBabyBearBatchRoot.wireRow claim) = bound
    rw [parentEq]
    simp only [NativeGoldPcsBinding.appendBound, ← single_queryBytes_wire, bindQuery, bound]
  have fieldFrames := ClosedByteMachineBabyBearFieldWork.singleWireView_frames_valid role context root
    query claim before validBefore queryFits
  obtain ⟨boundFrames, boundEncoded, suffixFrames⟩ := receiptFrames_valid parent before encoded validBefore context root
    query claim queryFits raw responseFits g.randomCount parameters.code.blocks parameters.queries world state.phase.consumed
  have framed : ∀ entry ∈ field.frames ++ indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1
      raw parameters.code.blocks parameters.queries, TranscriptFrame.Valid entry := by
    intro entry member
    rcases List.mem_append.mp member with old | added
    · exact fieldFrames entry old
    · exact suffixFrames entry (List.mem_append_right _ added)
  refine ⟨checked, state, next, first, interpreted, finished, verified, callLog, ?_, ?_⟩
  · intro unseen
    have phaseEq : (field.phase parent.profile).pending.input =
        (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
          NativeBabyBearSingleFieldInput.label g.randomCount).pending.input := by
      change (NativePrimeRequest.phase _ (NativeGoldPcsBinding.appendBound
        ⟨TranscriptFrame.encodeMany field.before, parent.profile⟩
        field.data.context field.data.root field.data.query field.data.claimed) .vector _ g.randomCount).pending.input = _
      rw [boundEq]
    have spelling := phaseEq.symm.trans (NativeBabyBearSingleFieldInput.phase_input field parent.profile)
    have enough := NativeBabyBearBatchRandomLaw.role_receipt_samples NativeGoldBlockCode.description
      parameters g built role widthEq
    have positive : 0 < field.count.val := by
      change 0 < g.randomCount.val
      omega
    have selected := selectColumnQuote_actual OracleProgramMachine.step
      (OracleProgram.runPrefix first.position program world).run g fuel bound field spelling positive
      raw parameters.code.blocks parameters.queries world state next finished first.selected valid framed
    rw [selectColumnQuote, first.selected, Option.bind_some] at selected
    refine ⟨_, selected, rfl, ?_⟩
    have event := receipt_event_of_finished OracleProgramMachine.step
      (OracleProgram.runPrefix first.position program world).run g fuel bound boundFrames boundEncoded enough
      raw parameters.code.blocks parameters.queries world state next finished first.selected
      (by rwa [← phaseEq]) suffixFrames
    exact event
  · intro _
    obtain ⟨quote, fieldEq, rawEq, domainEq, countEq, indexEq, selected⟩ :=
      column_quote_of_call program world role fuel field parent.profile rfl raw parameters.code.blocks
        parameters.queries valid state next (by rw [boundEq]; exact finished) first framed
    have decoded := quote.checkedOpening_native width query claim checked
      (by rw [fieldEq]; rfl) (by rw [fieldEq]; rfl) interpreted
    exact ⟨quote, fieldEq, rawEq, domainEq, countEq, indexEq, decoded, selected⟩

theorem accepted_calibrated_quote {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (root : Digest) (columns : List Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (leftEq : parameters.leftVariables.val = NativeBrakedownCalibration.left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = NativeBrakedownCalibration.message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : 544 ≤ parameters.queries.val)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true)
    (included : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2.Sublist
      (run program world).run.2) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let bound := bindQuery parent context root query claim
    let field := ClosedByteMachineBabyBearFieldWork.singleWireView role context root query claim before
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let left := NativeBrakedownCalibration.left .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    ∃ (checked : List (QueryPair width)) (state : NativeFieldVector.State) (next : Transcript)
      (first : ProgramFirstStreamRead.First program world
        (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
          parameters.code.blocks parameters.queries)),
      query.val.mapM (NativeBabyBearColumnChecks.interpretPair width) = some checked ∧
      (run (random g fuel bound) world).run.1 = .finished state next ∧
      let call := run (verifyResponses g width blocks left checked claim raw
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
        next parameters.queries parameters.code.blocks root columns) world
      call.run.1 = true ∧ call.run.2.Sublist (run program world).run.2 ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (field.phase parent.profile).pending.input = false →
        ∃ quote : ColumnQuote,
          parseColumnQuote (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
            parameters.code.blocks parameters.queries) = some quote ∧ quote.field = field ∧
          NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step parent.profile)
            (OracleProgram.runPrefix first.position program world).run world) ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (field.phase parent.profile).pending.input = true →
        ∃ quote : ColumnQuote,
          quote.field = field ∧ quote.raw = raw ∧ quote.index.domain = parameters.code.blocks ∧
          quote.index.count = parameters.queries ∧ (quote.index.request parent.profile).transcript = bindResponses next raw ∧
          quote.checkedOpening width = some (checked, claim) ∧
          selectCalibratedColumn OracleProgramMachine.step parent.profile
            (OracleProgram.runPrefix first.position program world).run = some (quote, role)) := by
  obtain ⟨checked, state, next, first, interpreted, finished, verified, visible, early, late⟩ :=
    accepted_column_quote program world parameters role fuel query claim raw parent root columns built widthEq
      leftEq blocksEq (by omega) before encoded validBefore queryFits responseFits accepted included
  refine ⟨checked, state, next, first, interpreted, finished, verified, visible, early, ?_⟩
  intro seen
  obtain ⟨quote, fieldEq, rawEq, domainEq, countEq, indexEq, decoded, chosen⟩ := late seen
  refine ⟨quote, fieldEq, rawEq, domainEq, countEq, indexEq, decoded, ?_⟩
  simp only [selectCalibratedColumn, Option.bind_eq_bind, chosen, Option.bind_some]
  rw [fieldEq, ClosedByteMachineBabyBearFieldWork.singleWireView, ClosedByteMachineBabyBearFieldWork.roleForCount_geometry,
    Option.bind_some]
  apply ite_eq_left
  exact ⟨rfl, domainEq ▸ power, countEq ▸ quota, seen⟩

def columnEventAt {A : Type} (program : Program A) (profile dummy : Digest) (position : ℕ) (world : World) : Prop :=
  let packet := (OracleProgram.runPrefix position program world).run
  (selectCalibratedColumn OracleProgramMachine.step profile packet).elim False
    (fun (quote, role) => columnEvent program profile dummy packet.2 quote role world)

noncomputable def columnCharge {S A : Type} (step : S → OracleMachine.Command S A)
    (profile : Digest) (packet : (S ⊕ A) × List Observation) : ENNReal :=
  (selectCalibratedColumn step profile packet).elim 0 (fun _ => 1 / (2 : ENNReal)^141)

theorem conditional_columnEventAt {A : Type} (program : Program A) (profile dummy : Digest)
    (position : ℕ) (world : World) :
    let past := fun other => OracleProgram.runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | columnEventAt program profile dummy position other} ≤
      columnCharge OracleProgramMachine.step profile (past world).run := by
  intro past
  let packet := (past world).run
  rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world _
    (fun other => (selectCalibratedColumn OracleProgramMachine.step profile packet).elim False
      (fun (quote, role) => columnEvent program profile dummy packet.2 quote role other))
    (fun other same => by
      unfold columnEventAt
      change (selectCalibratedColumn OracleProgramMachine.step profile (past other).run).elim False _ ↔ _
      rw [same])]
  cases chosen : selectCalibratedColumn OracleProgramMachine.step profile packet with
  | none => simp [chosen, columnCharge, packet]
  | some pair =>
    rcases pair with ⟨quote, role⟩
    obtain ⟨decoded, count, domain, quota, seen⟩ :=
      selectCalibratedColumn_sound OracleProgramMachine.step profile packet quote role chosen
    simpa only [columnCharge, show selectCalibratedColumn OracleProgramMachine.step profile (past world).run =
      some (quote, role) from chosen, Option.elim_some] using
      selected_columns_outside_proximity program world position profile dummy quote role count domain quota decoded seen

def sparseColumnEventAt {A : Type} (program : Program A) (profile dummy : Digest) (position : ℕ) (world : World) : Prop :=
  let packet := (OracleProgram.runPrefix position program world).run
  (selectCalibratedColumn OracleProgramMachine.step profile packet).elim False
    (fun (quote, role) => sparseColumnEvent program profile dummy packet.2 quote role world)

/-- An accepted check with the matching cap at the selected checkpoint
belongs to the sparse event charged by the lifetime theorem. -/
theorem sparseColumnEvent_of_call {A : Type} (program : Program A) (world : World)
    (profile dummy : Digest) (position : ℕ) (quote : ColumnQuote) (role : NativeBrakedownCalibration.Role)
    (query : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear role))) (claim : Row)
    (decoded : quote.checkedOpening (NativeBrakedownCalibration.testWidth .babyBear role) = some (query, claim))
    (fuel : ℕ) (state : NativeFieldVector.State) (next : Transcript) (columns : List Column) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let left := NativeBrakedownCalibration.left .babyBear role
    let weights := state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, profile⟩
      quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed
    let actual := run (verifyResponses g width blocks left query claim quote.raw weights next
      quote.index.count quote.index.domain quote.field.data.root columns) world
    (run (random g fuel parent) world).run.1 = .finished state next →
    bindResponses next quote.raw = (quote.index.request profile).transcript →
    actual.run.1 = true → actual.run.2.Sublist (run program world).run.2 →
    ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    (∃ responses,
      prepareResponses g.height g.columns blocks g.blockWidth width weights quote.raw.1.val
        [(structuredWeights (query.take left), quote.raw.2.val)] = some responses ∧
      (NativeBabyBearColumnChecks.matchingPositions g width responses dummy quote.field.data.root
        (columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2)).card ≤
        radius + (blocks - 1)) →
    sparseColumnEvent program profile dummy (OracleProgram.runPrefix position program world).run.2 quote role world := by
  intro g width blocks radius left weights parent actual finished bound accepted visible safe sparse
  obtain ⟨responses, prepared, cap⟩ := sparse
  have responseEq := (NativeBabyBearColumnChecks.prepareResponses_spec _ _ _ _ _ _ _ _ _ prepared).2.2.2.2.2
  rw [responseEq] at cap
  simp only [sparseColumnEvent, decoded]
  exact ⟨fuel, state, next, columns, finished, bound, cap, visible, accepted, safe⟩

theorem sparseColumnEventAt_of_call {A : Type} (program : Program A) (world : World)
    (profile dummy : Digest) (position : ℕ) (quote : ColumnQuote) (role : NativeBrakedownCalibration.Role)
    (selected : selectCalibratedColumn OracleProgramMachine.step profile
      (OracleProgram.runPrefix position program world).run = some (quote, role))
    (query : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear role))) (claim : Row)
    (decoded : quote.checkedOpening (NativeBrakedownCalibration.testWidth .babyBear role) = some (query, claim))
    (fuel : ℕ) (state : NativeFieldVector.State) (next : Transcript) (columns : List Column) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let left := NativeBrakedownCalibration.left .babyBear role
    let weights := state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, profile⟩
      quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed
    let actual := run (verifyResponses g width blocks left query claim quote.raw weights next
      quote.index.count quote.index.domain quote.field.data.root columns) world
    (run (random g fuel parent) world).run.1 = .finished state next →
    bindResponses next quote.raw = (quote.index.request profile).transcript →
    actual.run.1 = true → actual.run.2.Sublist (run program world).run.2 →
    ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    (∃ responses,
      prepareResponses g.height g.columns blocks g.blockWidth width weights quote.raw.1.val
        [(structuredWeights (query.take left), quote.raw.2.val)] = some responses ∧
      (NativeBabyBearColumnChecks.matchingPositions g width responses dummy quote.field.data.root
        (columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2)).card ≤
        radius + (blocks - 1)) →
    sparseColumnEventAt program profile dummy position world := by
  simpa only [sparseColumnEventAt, selected, Option.elim_some] using
    sparseColumnEvent_of_call program world profile dummy position quote role query claim decoded fuel state next columns

/-- The completed collector and accepted response check witness the
column event when a sampled lane is outside the decoding radius. -/
theorem columnEventAt_of_call {A : Type} (program : Program A) (world : World)
    (profile dummy : Digest) (position : ℕ) (quote : ColumnQuote) (role : NativeBrakedownCalibration.Role)
    (selected : selectCalibratedColumn OracleProgramMachine.step profile
      (OracleProgram.runPrefix position program world).run = some (quote, role))
    (query : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear role))) (claim : Row)
    (fuel : ℕ) (state : NativeFieldVector.State) (next : Transcript) (columns : List Column) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let left := NativeBrakedownCalibration.left .babyBear role
    let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, profile⟩
      quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed
    let actual := run (verifyResponses g width blocks left query claim quote.raw
      (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
      next quote.index.count quote.index.domain quote.field.data.root columns) world
    (run (random g fuel parent) world).run.1 = .finished state next →
    bindResponses next quote.raw = (quote.index.request profile).transcript →
    actual.run.1 = true → actual.run.2.Sublist (run program world).run.2 →
    ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    let log := columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2
    let code := BlockCode.code (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (ClosedByteMachineBabyBearFieldWork.roleGeometry_supported role)))
      blocks g.blockWidth
    (¬ (NativeFieldMatrixLaw.values NativeFields.babyBearModulus fuel width g.rows (quote.field.phase profile) world).elim False
      (fun matrix => ∀ lane, Code.distFromCode
        (StructuredOpening.combine (matrix lane) (NativeBabyBearColumnChecks.snapshotWord g dummy quote.field.data.root log))
        (code : Set (Fin (2 ^ g.height) → Fin g.blockWidth → NativeFields.BabyBear)) ≤ radius)) →
    columnEventAt program profile dummy position world := by
  intro g width blocks radius left parent actual finished bound accepted visible safe log code outside
  simp only [columnEventAt, selected, Option.elim_some, columnEvent]
  exact ⟨fuel, state, next, left, query, claim, columns, finished, bound, outside, visible, accepted, safe⟩

theorem conditional_sparseColumnEventAt {A : Type} (program : Program A) (profile dummy : Digest)
    (position : ℕ) (world : World) :
    let past := fun other => OracleProgram.runPrefix position program other
    (law[|{other | (past other).run = (past world).run}])
      {other | sparseColumnEventAt program profile dummy position other} ≤
      columnCharge OracleProgramMachine.step profile (past world).run := by
  intro past
  let packet := (past world).run
  rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world _
    (fun other => (selectCalibratedColumn OracleProgramMachine.step profile packet).elim False
      (fun (quote, role) => sparseColumnEvent program profile dummy packet.2 quote role other))
    (fun other same => by
      unfold sparseColumnEventAt
      change (selectCalibratedColumn OracleProgramMachine.step profile (past other).run).elim False _ ↔ _
      rw [same])]
  cases chosen : selectCalibratedColumn OracleProgramMachine.step profile packet with
  | none => simp [chosen, columnCharge, packet]
  | some pair =>
    rcases pair with ⟨quote, role⟩
    obtain ⟨decoded, count, domain, quota, seen⟩ :=
      selectCalibratedColumn_sound OracleProgramMachine.step profile packet quote role chosen
    simpa only [columnCharge, show selectCalibratedColumn OracleProgramMachine.step profile (past world).run =
      some (quote, role) from chosen, Option.elim_some] using
      selected_sparse_columns program world position profile dummy quote role count domain quota decoded seen

/-- Sum only the selected first-read charges across an unbounded native trace. -/
private theorem selected_column_lifetime_le_charge {A : Type} (program : Program A)
    (charge : (Program A ⊕ A) × List Observation → ENNReal)
    (event : ℕ → World → Prop)
    (conditional : ∀ position world,
      let past := fun other => OracleProgram.runPrefix position program other
      (law[|{other | (past other).run = (past world).run}]) {other | event position other} ≤
        charge (past world).run) :
    law {world | ∃ position, event position world} ≤
      ∫⁻ world, (∑' position, charge
        (OracleProgram.runPrefix position program world).run) ∂law := by
  have union : {world | ∃ position, event position world} =
      ⋃ position, {world | event position world} := by
    ext world
    simp
  rw [union]
  calc
    _ ≤ ∑' position, law {world | event position world} := measure_iUnion_le _
    _ ≤ ∑' position, ∫⁻ world, charge
        (OracleProgram.runPrefix position program world).run ∂law := by
      apply ENNReal.tsum_le_tsum
      intro position
      exact OracleHistoryComposition.event_le_packetCharge (OracleProgram.prefix_replay position program)
        law _ _ (conditional position)
    _ = _ := (lintegral_tsum fun position =>
      (OracleExecutionLaw.score_measurable (OracleProgram.prefix_replay position program) _).aemeasurable).symm

theorem column_lifetime_le_charge {A : Type} (program : Program A) (profile dummy : Digest) :
    law {world | ∃ position, columnEventAt program profile dummy position world} ≤
      ∫⁻ world, (∑' position, columnCharge OracleProgramMachine.step profile
        (OracleProgram.runPrefix position program world).run) ∂law :=
  selected_column_lifetime_le_charge program (columnCharge OracleProgramMachine.step profile) _ (conditional_columnEventAt program profile dummy)

theorem sparse_column_lifetime_le_charge {A : Type} (program : Program A) (profile dummy : Digest) :
    law {world | ∃ position, sparseColumnEventAt program profile dummy position world} ≤
      ∫⁻ world, (∑' position, columnCharge OracleProgramMachine.step profile
        (OracleProgram.runPrefix position program world).run) ∂law :=
  selected_column_lifetime_le_charge program (columnCharge OracleProgramMachine.step profile) _ (conditional_sparseColumnEventAt program profile dummy)

/-- Attacker observations and a finite cover of the verifier's decoded
index keys pay for all charged positions in the composed trace. -/
theorem selected_index_charge_le_attacker_log_and_keys {A B Q : Type} (attacker : Program A)
    (verify : A → Program B) (decode : Input → Option Q)
    (choose : (Program B ⊕ B) × List Observation → Option Q)
    (selectedRead : ∀ packet quote, choose packet = some quote →
      ∃ input, CausalStreamExposure.firstRead OracleProgramMachine.step packet = some input ∧
        decode input = some quote) (world : World) (keys : Finset Input)
    (covered : ∀ input quote offset bytes,
      decode input = some quote → bytes ≠ [] →
      Observation.output input offset bytes ∈ (run (verify (run attacker world).run.1) world).run.2 →
      input ∈ keys) (bits : ℕ := 141) :
    (∑' position, (choose (OracleProgram.runPrefix position (OracleProgram.bind attacker verify) world).run).elim 0
      (fun _ => 1 / (2 : ENNReal)^bits)) ≤
      (1 / (2 : ENNReal)^bits) * (((run attacker world).run.2.length : ENNReal) + keys.card) := by
  classical
  let composed := OracleProgram.bind attacker verify
  let attackLog := (run attacker world).run.2
  let verifierLog := (run (verify (run attacker world).run.1) world).run.2
  let log := (run composed world).run.2
  have splitLog : log = attackLog ++ verifierLog := by
    simp only [log, composed, OracleProgram.run_bind, ObservationReplay.run_bind, attackLog, verifierLog]
  let select position := choose
    (OracleProgram.runPrefix position composed world).run
  let positions := (Finset.range log.length).filter (fun position => (select position).isSome)
  let early := positions.filter (fun position => position < attackLog.length)
  let late := positions.filter (fun position => ¬position < attackLog.length)
  let key position := (CausalStreamExposure.firstRead OracleProgramMachine.step
    (OracleProgram.runPrefix position composed world).run).getD []
  have bounded (position : ℕ) (chosen : (select position).isSome = true) : position < log.length := by
    cases selected : select position with
    | none => simp [selected] at chosen
    | some quote =>
      obtain ⟨input, fresh, _⟩ := selectedRead _ quote selected
      obtain ⟨first, atPosition⟩ := ProgramStreamReadCoverage.first composed world position input fresh
      rw [← atPosition]
      exact (List.getElem?_eq_some_iff.mp first.outputAt).1
  have lateRead (position : ℕ) (member : position ∈ late) :
      ∃ input, key position = input ∧ ∃ first : ProgramFirstStreamRead.First composed world input,
        first.position = position ∧ input ∈ keys := by
    obtain ⟨inside, after⟩ := Finset.mem_filter.mp member
    have chosen := (Finset.mem_filter.mp inside).2
    cases selected : select position with
    | none => simp [selected] at chosen
    | some quote =>
      obtain ⟨input, fresh, parsed⟩ := selectedRead _ quote selected
      obtain ⟨first, atPosition⟩ := ProgramStreamReadCoverage.first composed world position input fresh
      refine ⟨input, by simp only [key, fresh, Option.getD_some], first, atPosition, ?_⟩
      let bytes := InputIndexedOracle.bytes world input first.offset first.count
      have output : log[position]? = some (.output input first.offset bytes) := atPosition ▸ first.outputAt
      rw [splitLog, List.getElem?_append_right (Nat.le_of_not_gt after)] at output
      exact covered input quote first.offset bytes parsed
        (List.ne_nil_of_length_pos (by simpa only [bytes, InputIndexedOracle.bytes_length] using first.positive))
        (List.mem_of_getElem? output)
  have lateCount : late.card ≤ keys.card := by
    apply Finset.card_le_card_of_injOn key
    · intro position member
      obtain ⟨input, equal, first, _, inKeys⟩ := lateRead position member
      rwa [equal]
    · intro left leftMem right rightMem equal
      obtain ⟨input, leftKey, first, firstAt, _⟩ := lateRead left leftMem
      obtain ⟨other, rightKey, second, secondAt, _⟩ := lateRead right rightMem
      rw [leftKey, rightKey] at equal
      subst other
      exact firstAt.symm.trans ((first.position_unique second).trans secondAt)
  have earlyCount : early.card ≤ attackLog.length := by
    rw [← Finset.card_range attackLog.length]
    apply Finset.card_le_card
    intro position member
    exact Finset.mem_range.mpr (Finset.mem_filter.mp member).2
  have count : positions.card ≤ attackLog.length + keys.card := by
    have split := Finset.card_filter_add_card_filter_not (s := positions) (fun position => position < attackLog.length)
    change early.card + late.card = positions.card at split
    omega
  have charge (position : ℕ) :
      (choose (OracleProgram.runPrefix position composed world).run).elim 0 (fun _ => 1 / (2 : ENNReal)^bits) =
        if position ∈ positions then 1 / (2 : ENNReal)^bits else 0 := by
    change (select position).elim 0 (fun _ => 1 / (2 : ENNReal)^bits) = _
    cases selected : select position with
    | none => simp [positions, selected]
    | some pair =>
      have inside := bounded position (by simp [selected])
      simp [positions, selected, inside]
  rw [tsum_congr charge]
  rw [tsum_eq_sum (s := positions) (by intro position outside; simp [outside])]
  calc
    _ = ∑ _position ∈ positions, (1 / (2 : ENNReal)^bits) := by
      apply Finset.sum_congr rfl
      intro position member
      rw [ite_eq_left member]
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul' le_rfl (by exact_mod_cast count)

/-- At a closed byte-machine handoff, the column event costs expected
attacker instruction work plus the supplied distinct verifier-key budget. -/
theorem selected_index_charge_le_work_add_budget {B Q : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (decode : Input → Option Q)
    (choose : (Program B ⊕ B) × List Observation → Option Q)
    (selectedRead : ∀ packet quote, choose packet = some quote →
      ∃ input, CausalStreamExposure.firstRead OracleProgramMachine.step packet = some input ∧
        decode input = some quote) (budget : ℕ) (keys : World → Finset Input)
    (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input quote offset bytes,
      decode input = some quote → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world) (bits : ℕ := 141) :
    (∫⁻ world, (∑' position, (choose (OracleProgram.runPrefix position (OracleProgram.bind
        (take code publicData fuel (initialise code privateData)) verify) world).run).elim 0
          (fun _ => 1 / (2 : ENNReal)^bits)) ∂law) ≤
      (1 / (2 : ENNReal)^bits) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  let attacker := take code publicData fuel (initialise code privateData)
  let work := ClosedByteMachineWork.lifetimeWork code publicData privateData
  have workMeasurable : Measurable work := ClosedByteMachineWork.lifetimeWork_measurable code publicData privateData
  have bound (world : World) :
      (∑' position, (choose (OracleProgram.runPrefix position (OracleProgram.bind attacker verify) world).run).elim 0
        (fun _ => 1 / (2 : ENNReal)^bits)) ≤
      (1 / (2 : ENNReal)^bits) * (work world + budget) := by
    refine (selected_index_charge_le_attacker_log_and_keys attacker verify decode choose selectedRead world (keys world) (covered world) bits).trans ?_
    apply mul_le_mul' le_rfl
    apply add_le_add
    · have logCost := ClosedByteMachineLogWork.log_le_work code publicData fuel (initialise code privateData) world
      exact (Nat.cast_le.mpr logCost).trans
        (le_iSup (fun steps => ClosedByteMachineWork.prefixWork code publicData privateData steps world) fuel)
    · exact Nat.cast_le.mpr (card world)
  refine (lintegral_mono bound).trans ?_
  have measurable : Measurable (fun world => work world + (budget : ENNReal)) :=
    workMeasurable.add measurable_const
  rw [lintegral_const_mul _ measurable, lintegral_add_left workMeasurable (fun _ => (budget : ENNReal)),
    lintegral_const]
  simp [work, ClosedByteMachineWork.expectedWork]

open NativeFields (BabyBear babyBearModulus)
open NativeBabyBearColumnChecks (snapshotWord matchingPositions encodeResponses)

/-- Evidence fixed by the prefix before sampling a low-rank BabyBear checkpoint.
The response and the restriction that passes are chosen after the draw. -/
structure LowRankFieldTest (P I : Type) [Fintype P] where
  g : Geometry
  blockPositive : NeZero g.blockWidth
  role : NativeBrakedownCalibration.Role
  message : ℕ
  blocks : ℕ
  supported : g.height ≤ 26
  enough : blocks ≤ 2 ^ g.height
  stride : g.stride = 2 ^ g.height * g.blockWidth
  parent : Transcript
  label : Input
  dummy : Digest
  root : Digest
  log : MerkleTreeExtractor.QueryLog Input Digest
  positions : I → P ↪ Fin (2 ^ g.height)
  patterns : ℕ
  amplitude : Fin patterns → Fin g.rows → BabyBear
  source : I → P → Fin g.rows → Fin g.blockWidth → BabyBear
  errors : I → Fin patterns → P → Fin g.blockWidth → BabyBear
  count : g.randomCount.val = NativeBrakedownCalibration.testWidth .babyBear role * g.rows
  coded : ∀ i, CommonSource.RowsIn (BlockCode.code ((positions i).trans
    (NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height supported))) blocks g.blockWidth) (source i)
  decomp : ∀ i p r, snapshotWord g dummy root log (positions i p) r =
    source i p r + ∑ j, amplitude j r • errors i j p
  small : Module.finrank BabyBear (LinearMap.range (LinearMap.pi
    (fun j => Fintype.linearCombination BabyBear (amplitude j)))) ≤ NativeBrakedownCalibration.testWidth .babyBear role - 4

def LowRankFieldTest.key {P I : Type} [Fintype P] (test : LowRankFieldTest P I) : Input :=
  (NativePrimeRequest.phase babyBearModulus test.parent .vector test.label test.g.randomCount).pending.input

def LowRankFieldTest.passes {P I : Type} [Fintype P] (test : LowRankFieldTest P I) (world : World) : Prop :=
  let g := test.g
  let width := NativeBrakedownCalibration.testWidth .babyBear test.role
  let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height test.supported)
  ∃ fuel state next, ∃ responses : NativeBabyBearColumnChecks.Responses, ∃ raw i,
    (run (NativePrimeRequest.request babyBearModulus fuel test.parent .vector test.label g.randomCount) world).run.1 =
      .finished state next ∧
    responses.random = state.values.map (fun n : ℕ => NativeFieldRepresentation.babyOfValue (n : BabyBear)) ∧
    responses.test = encodeResponses g.height test.message test.blocks g.blockWidth width raw ∧
    RectangularBaseProximity.consistentWeights (BlockCode.code ((test.positions i).trans domain) test.blocks g.blockWidth)
      (fun p => snapshotWord g test.dummy test.root test.log (test.positions i p)) ≠ ⊤ ∧
    ∀ p, test.positions i p ∈ matchingPositions g width responses test.dummy test.root test.log

/-- Across an adaptive run, count each eligible verifier field input once,
and charge the remaining fresh requests to attacker work. -/
private theorem selected_test_lifetime_le_work {B T : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (bits : ℕ) (key : T → Input) (passes : T → World → Prop)
    (choose : (Program B ⊕ B) × List Observation → Option T)
    (eligible : Input → Bool) (selected : ∀ packet test, choose packet = some test →
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some (key test) ∧ eligible (key test) = true)
    (budget : ℕ) (keys : World → Finset Input) (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input offset bytes, eligible input = true → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world)
    (single : ∀ position world test,
      let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
      let past := OracleProgram.runPrefix position program
      choose (past world).run = some test →
      (law[|{other | (past other).run = (past world).run}]) {other | passes test other} ≤ 1 / (2 : ENNReal)^bits) :
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (choose (OracleProgram.runPrefix position program world).run).elim False
      (fun test => passes test world)} ≤
      (1 / (2 : ENNReal)^bits) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  intro program
  let charge := fun packet => (choose packet).elim 0 (fun _ => 1 / (2 : ENNReal)^bits)
  apply (selected_column_lifetime_le_charge program charge _ ?_).trans
  · have cost := selected_index_charge_le_work_add_budget code publicData privateData fuel verify
      (fun input => if eligible input then some input else none) (fun packet => (choose packet).map key)
      (by
        intro packet input picked
        obtain ⟨test, chosen, rfl⟩ := Option.map_eq_some_iff.mp picked
        obtain ⟨fresh, valid⟩ := selected packet test chosen
        exact ⟨_, fresh, by simp [valid]⟩) budget keys card
      (by
        intro world input quote offset bytes decoded
        apply covered world input offset bytes
        split at decoded
        · assumption
        · contradiction) bits
    simpa only [charge, Option.elim_map, Function.comp_def] using cost
  · intro position world past
    let packet := (past world).run
    rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world _
      (fun other => (choose packet).elim False (fun test => passes test other))
      (fun other same => by
        change (choose (past other).run).elim False _ ↔ _
        rw [same])]
    change _ ≤ (choose packet).elim 0 _
    cases chosen : choose packet with
    | none => simp
    | some test =>
      exact single position world test chosen

/-- Across an adaptive run, count each eligible verifier field input once,
and charge the remaining fresh requests to attacker work. -/
theorem low_rank_field_lifetime_le_work {B P I : Type} [Fintype P] (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (choose : (Program B ⊕ B) × List Observation → Option (LowRankFieldTest P I))
    (eligible : Input → Bool) (selected : ∀ packet test, choose packet = some test →
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some test.key ∧ eligible test.key = true)
    (budget : ℕ) (keys : World → Finset Input) (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input offset bytes, eligible input = true → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world) :
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (choose (OracleProgram.runPrefix position program world).run).elim False
      (fun test => test.passes world)} ≤
      (1 / (2 : ENNReal)^154) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  apply selected_test_lifetime_le_work code publicData privateData fuel verify 154 LowRankFieldTest.key LowRankFieldTest.passes choose eligible selected budget keys card covered
  intro position world test program past chosen
  let : NeZero test.g.blockWidth := test.blockPositive
  exact NativeBabyBearBatchRandomLaw.eventual_low_rank_matching_probability OracleProgramMachine.step
    (OracleProgram.prefix_replay position program) world test.g test.role test.message test.blocks
    test.supported test.enough test.stride test.parent test.label test.dummy test.root test.log
    test.positions test.patterns test.amplitude test.source test.errors test.count (selected _ test chosen).1
    test.coded test.decomp test.small

structure FinalFieldTest where
  g : Geometry
  blockPositive : NeZero g.blockWidth
  role : NativeBrakedownCalibration.Role
  message : ℕ
  blocks : ℕ
  supported : g.height ≤ 26
  enough : blocks ≤ 2 ^ g.height
  stride : g.stride = 2 ^ g.height * g.blockWidth
  parent : Transcript
  label : Input
  dummy : Digest
  root : Digest
  log : MerkleTreeExtractor.QueryLog Input Digest
  finalHeight : g.height = 5
  count : g.randomCount.val = NativeBrakedownCalibration.testWidth .babyBear role * g.rows

def FinalFieldTest.key (test : FinalFieldTest) : Input :=
  (NativePrimeRequest.phase babyBearModulus test.parent .vector test.label test.g.randomCount).pending.input

def FinalFieldTest.passes (test : FinalFieldTest) (world : World) : Prop :=
  let g := test.g
  let width := NativeBrakedownCalibration.testWidth .babyBear test.role
  let domain := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
    (NativeNTTRoots.babyBearRoot_primitive g.height test.supported)
  let positions := fun i : Finset (Fin (2 ^ g.height)) => Function.Embedding.subtype (fun p => p ∈ i)
  ∃ fuel state next, ∃ responses : NativeBabyBearColumnChecks.Responses, ∃ raw i,
    (run (NativePrimeRequest.request babyBearModulus fuel test.parent .vector test.label g.randomCount) world).run.1 =
      .finished state next ∧
    responses.random = state.values.map (fun n : ℕ => NativeFieldRepresentation.babyOfValue (n : BabyBear)) ∧
    responses.test = encodeResponses g.height test.message test.blocks g.blockWidth width raw ∧
    ¬CommonSource.RowsIn (BlockCode.code ((positions i).trans domain) test.blocks g.blockWidth)
      (fun p => snapshotWord g test.dummy test.root test.log (positions i p)) ∧
    ∀ p, positions i p ∈ matchingPositions g width responses test.dummy test.root test.log

/-- Across an adaptive run, count each eligible verifier field input once,
and charge the remaining fresh requests to attacker work. -/
theorem final_field_lifetime_le_work {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (choose : (Program B ⊕ B) × List Observation → Option FinalFieldTest)
    (eligible : Input → Bool) (selected : ∀ packet test, choose packet = some test →
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some test.key ∧ eligible test.key = true)
    (budget : ℕ) (keys : World → Finset Input) (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input offset bytes, eligible input = true → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world) :
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (choose (OracleProgram.runPrefix position program world).run).elim False
      (fun test => test.passes world)} ≤
      (1 / (2 : ENNReal)^153) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  apply selected_test_lifetime_le_work code publicData privateData fuel verify 153 FinalFieldTest.key FinalFieldTest.passes choose eligible selected budget keys card covered
  intro position world test program past chosen
  let : NeZero test.g.blockWidth := test.blockPositive
  exact NativeBabyBearBatchRandomLaw.eventual_final_inconsistent_matching_probability OracleProgramMachine.step
    (OracleProgram.prefix_replay position program) world test.g test.role test.message test.blocks
    test.supported test.enough test.stride test.parent test.label test.dummy test.root test.log
    test.finalHeight test.count (selected _ test chosen).1

open scoped Classical in
/-- A checkpoint, reference and index request fixed before the first read. -/
structure FinalAlternativeTest (bits : ℕ) where
  rows : ℕ
  blocks : ℕ
  blockWidth : ℕ
  agreement : ℕ
  parent : Transcript
  label : Input
  domain : Usize
  count : Usize
  valid : NativeIndexRequest.check domain count = true
  power : domain.val = 32
  quota : count.val = 128
  nodes : Fin 32 ↪ BabyBear
  raw : Fin 32 → Fin rows → Fin blockWidth → BabyBear
  reference : Fin rows → Fin blocks → Fin blockWidth → BabyBear
  configuration : (blocks = 2 ∧ agreement = 22 ∧ bits = 195) ∨ (blocks = 8 ∧ agreement = 24 ∧ bits = 139)
  close : agreement ≤ (Finset.univ.filter (fun p => ∀ r, BlockEncoder.encode nodes (reference r) p = raw p r)).card

open scoped Classical in
/-- Decoding within radius eight on 32 columns provides the 24 agreements
required for the final-helper alternative-table estimate. -/
theorem helper_reference_agreement {rows width : ℕ} [NeZero width]
    (nodes : Fin 32 ↪ BabyBear) (raw : Fin 32 → Fin rows → Fin width → BabyBear)
    (near : ∃ source, CommonSource.RowsIn (BlockCode.code nodes 8 width) source ∧ hammingDist raw source ≤ 8) :
    let source := CommonSource.decode (BlockCode.code nodes 8 width : Set _) 8 raw
    let reference := fun r => ResponseCoefficients.decode (m := 8) nodes (fun p => source p r)
    24 ≤ (Finset.univ.filter (fun p => ∀ r, BlockEncoder.encode nodes (reference r) p = raw p r)).card := by
  classical
  intro source reference
  obtain ⟨coded, distance⟩ := CommonSource.decode_nearby _ _ raw near
  change hammingDist raw source ≤ 8 at distance
  have partition := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 32)))
    (p := fun p => raw p = source p)
  simp only [Finset.card_univ, Fintype.card_fin] at partition
  change (Finset.univ.filter (fun p => raw p = source p)).card + hammingDist raw source = 32 at partition
  apply Nat.le_trans (by omega : 24 ≤ (Finset.univ.filter (fun p => raw p = source p)).card)
  apply Finset.card_le_card
  intro p hp
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, fun r => ?_⟩
  exact (congrFun (ResponseCoefficients.encode_decode nodes _ (coded r)) p).trans
    (congrFun (Finset.mem_filter.mp hp).2 r).symm

/-- Recover the final-helper test from the earlier field checkpoint in the
index prefix and the decoded request. Proximity determines its reference. -/
noncomputable def prepareFinalHelperAlternative {B : Type} (profile dummy : Digest)
    (packet : (Program B ⊕ B) × List Observation) (quote : ColumnQuote) : Option (FinalAlternativeTest 139) := by
  classical
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper
  letI : NeZero g.blockWidth := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock _
  let size : 32 = 2 ^ g.height := by decide +kernel
  let nodes := NTTButterfly.domain 5 (NativeNTTRoots.babyBearRoot 5)
    (NativeNTTRoots.babyBearRoot_primitive 5 (by decide))
  let log := columnCheckpoint profile dummy quote packet.2
  let raw := fun p : Fin 32 => snapshotWord g dummy quote.field.data.root log (Fin.cast size p)
  let code := BlockCode.code nodes 8 g.blockWidth
  exact if valid : NativeIndexRequest.check quote.index.domain quote.index.count = true then
    if power : quote.index.domain.val = 32 then
      if quota : quote.index.count.val = 128 then
        if near : ∃ source, CommonSource.RowsIn code source ∧ hammingDist raw source ≤ 8 then
          let source := CommonSource.decode (code : Set _) 8 raw
          some ⟨g.rows, 8, g.blockWidth, 24, (quote.index.request profile).transcript, quote.index.label,
            quote.index.domain, quote.index.count, valid, power, quota, nodes, raw,
            (fun r => ResponseCoefficients.decode nodes (fun p => source p r)), Or.inr ⟨rfl, rfl, rfl⟩,
            by
              apply (helper_reference_agreement nodes raw near).trans_eq
              apply congrArg Finset.card
              ext p
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, source, code]
              rfl⟩
        else none
      else none
    else none
  else none

def FinalAlternativeTest.key {bits : ℕ} (test : FinalAlternativeTest bits) : Input :=
  NativePrequeryIndexLaw.requestInput test.parent test.label test.domain test.count

theorem prepareFinalHelperAlternative_of_near {B : Type} (profile dummy : Digest)
    (packet : (Program B ⊕ B) × List Observation) (quote : ColumnQuote)
    (valid : NativeIndexRequest.check quote.index.domain quote.index.count = true)
    (power : quote.index.domain.val = 32) (quota : quote.index.count.val = 128) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper
    let nodes := NTTButterfly.domain 5 (NativeNTTRoots.babyBearRoot 5)
      (NativeNTTRoots.babyBearRoot_primitive 5 (by decide))
    let raw := fun p : Fin 32 => snapshotWord g dummy quote.field.data.root
      (columnCheckpoint profile dummy quote packet.2) (Fin.cast (by decide +kernel) p)
    (∃ source, CommonSource.RowsIn (BlockCode.code nodes 8 g.blockWidth) source ∧ hammingDist raw source ≤ 8) →
    ∃ test, prepareFinalHelperAlternative profile dummy packet quote = some test ∧
      test.key = NativePrequeryIndexLaw.requestInput (quote.index.request profile).transcript
        quote.index.label quote.index.domain quote.index.count := by
  classical
  intro g nodes raw near
  unfold prepareFinalHelperAlternative
  dsimp only
  rw [dite_eq_left valid, dite_eq_left power, dite_eq_left quota, dite_eq_left near]
  exact ⟨_, rfl, rfl⟩

def FinalAlternativeTest.passes {bits : ℕ} (test : FinalAlternativeTest bits) (world : World) : Prop :=
  (NativeIndexFirstReadLaw.values 5 test.parent test.label test.domain test.count world).elim False
    (fun draw => ∃ t : Fin test.rows → Fin test.blocks → Fin test.blockWidth → BabyBear, t ≠ test.reference ∧
      ∀ j r, BlockEncoder.encode test.nodes (t r) (draw j) = test.raw (draw j) r)

/-- Sum the final source or helper alternative-table probability across selected fresh index requests. -/
theorem final_alternative_lifetime_le_work {B : Type} (bits : ℕ) (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (choose : (Program B ⊕ B) × List Observation → Option (FinalAlternativeTest bits))
    (eligible : Input → Bool) (selected : ∀ packet test, choose packet = some test →
      CausalStreamExposure.firstRead OracleProgramMachine.step packet = some test.key ∧ eligible test.key = true)
    (budget : ℕ) (keys : World → Finset Input) (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input offset bytes, eligible input = true → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world) :
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (choose (OracleProgram.runPrefix position program world).run).elim False
      (fun test => test.passes world)} ≤
      (1 / (2 : ENNReal)^bits) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  apply selected_test_lifetime_le_work code publicData privateData fuel verify bits FinalAlternativeTest.key FinalAlternativeTest.passes choose eligible selected budget keys card covered
  intro position world test program past chosen
  apply NativeBabyBearBatchRandomLaw.final_alternative_at_first_index OracleProgramMachine.step
    (OracleProgram.prefix_replay position program) world test.parent test.label test.domain test.count
    test.valid test.power test.quota (selected _ test chosen).1 test.nodes test.raw test.reference
    test.agreement bits test.configuration
  apply test.close.trans_eq
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- Eligibility for one BabyBear role at the native ordered column quota. -/
def selectRoleColumn128 {A : Type} (profile : Digest) (role : NativeBrakedownCalibration.Role)
    (packet : (Program A ⊕ A) × List Observation) : Option ColumnQuote := do
  let quote ← selectColumnQuote OracleProgramMachine.step packet
  let geometry := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  if quote.field.count = geometry.randomCount ∧ quote.index.domain.val = 2^geometry.height ∧
      quote.index.count.val = 128 ∧ CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true
    then some quote else none

theorem accepted_column_quote_128 {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (root : Digest) (columns : List Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (widthEq : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (leftEq : parameters.leftVariables.val = NativeBrakedownCalibration.left .babyBear role)
    (blocksEq : parameters.code.messageBlocks.val = NativeBrakedownCalibration.message .babyBear role)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry role).height)
    (quota : parameters.queries.val = 128)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true)
    (included : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2.Sublist
      (run program world).run.2) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
    let bound := bindQuery parent context root query claim
    let field := ClosedByteMachineBabyBearFieldWork.singleWireView role context root query claim before
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let left := NativeBrakedownCalibration.left .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    ∃ (checked : List (QueryPair width)) (state : NativeFieldVector.State) (next : Transcript)
      (first : ProgramFirstStreamRead.First program world
        (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
          parameters.code.blocks parameters.queries)),
      query.val.mapM (NativeBabyBearColumnChecks.interpretPair width) = some checked ∧
      (run (random g fuel bound) world).run.1 = .finished state next ∧
      let call := run (verifyResponses g width blocks left checked claim raw
        (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
        next parameters.queries parameters.code.blocks root columns) world
      call.run.1 = true ∧ call.run.2.Sublist (run program world).run.2 ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (field.phase parent.profile).pending.input = false →
        ∃ quote : ColumnQuote,
          parseColumnQuote (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
            parameters.code.blocks parameters.queries) = some quote ∧ quote.field = field ∧
          NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step parent.profile)
            (OracleProgram.runPrefix first.position program world).run world) ∧
      (CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
        (field.phase parent.profile).pending.input = true →
        ∃ quote : ColumnQuote,
          quote.field = field ∧ quote.raw = raw ∧ quote.index.domain = parameters.code.blocks ∧
          quote.index.count = parameters.queries ∧ (quote.index.request parent.profile).transcript = bindResponses next raw ∧
          quote.checkedOpening width = some (checked, claim) ∧
          selectRoleColumn128 parent.profile role
            (OracleProgram.runPrefix first.position program world).run = some quote) := by
  obtain ⟨checked, state, next, first, interpreted, finished, verified, visible, early, late⟩ :=
    accepted_column_quote program world parameters role fuel query claim raw parent root columns built widthEq
      leftEq blocksEq (by omega) before encoded validBefore queryFits responseFits accepted included
  refine ⟨checked, state, next, first, interpreted, finished, verified, visible, early, ?_⟩
  intro seen
  obtain ⟨quote, fieldEq, rawEq, domainEq, countEq, indexEq, decoded, chosen⟩ := late seen
  refine ⟨quote, fieldEq, rawEq, domainEq, countEq, indexEq, decoded, ?_⟩
  simp only [selectRoleColumn128, Option.bind_eq_bind, chosen, Option.bind_some]
  apply ite_eq_left
  rw [fieldEq, domainEq, countEq]
  exact ⟨rfl, power, quota, seen⟩

private theorem selectRoleColumn128_sound {A : Type} {profile : Digest} {role : NativeBrakedownCalibration.Role}
    {packet : (Program A ⊕ A) × List Observation} {quote : ColumnQuote}
    (chosen : selectRoleColumn128 profile role packet = some quote) :
    selectColumnQuote OracleProgramMachine.step packet = some quote ∧
      quote.field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry role).randomCount ∧
      quote.index.domain.val = 2^(ClosedByteMachineBabyBearFieldWork.roleGeometry role).height ∧
      quote.index.count.val = 128 ∧ CausalStreamExposure.seen packet.2 (quote.field.phase profile).pending.input = true := by
  obtain ⟨found, decoded, test⟩ := Option.bind_eq_some_iff.mp chosen
  dsimp only at test
  split at test
  · rename_i eligible
    cases Option.some.inj test
    exact ⟨decoded, eligible⟩
  · contradiction

def sparseRoleEvent128 {A : Type} (program : Program A) (profile dummy : Digest)
    (role : NativeBrakedownCalibration.Role) (position : ℕ) (world : World) : Prop :=
  let packet := (OracleProgram.runPrefix position program world).run
  (selectRoleColumn128 profile role packet).elim False
    (fun quote => sparseColumnEvent program profile dummy packet.2 quote role world)

theorem sparseRoleEvent128_of_call {A : Type} (program : Program A) (world : World)
    (profile dummy : Digest) (position : ℕ) (quote : ColumnQuote) (role : NativeBrakedownCalibration.Role)
    (selected : selectRoleColumn128 profile role
      (OracleProgram.runPrefix position program world).run = some quote)
    (query : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear role))) (claim : Row)
    (decoded : quote.checkedOpening (NativeBrakedownCalibration.testWidth .babyBear role) = some (query, claim))
    (fuel : ℕ) (state : NativeFieldVector.State) (next : Transcript) (columns : List Column) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
    let width := NativeBrakedownCalibration.testWidth .babyBear role
    let blocks := NativeBrakedownCalibration.message .babyBear role
    let radius := NativeBrakedownCalibration.radius .babyBear role
    let left := NativeBrakedownCalibration.left .babyBear role
    let weights := state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear)
    let parent := NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany quote.field.before, profile⟩
      quote.field.data.context quote.field.data.root quote.field.data.query quote.field.data.claimed
    let actual := run (verifyResponses g width blocks left query claim quote.raw weights next
      quote.index.count quote.index.domain quote.field.data.root columns) world
    (run (random g fuel parent) world).run.1 = .finished state next →
    bindResponses next quote.raw = (quote.index.request profile).transcript →
    actual.run.1 = true → actual.run.2.Sublist (run program world).run.2 →
    ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy NativeMerkleShapeFamily.shape
      (NativeRootFamilyHistory.reconstruct NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    (∃ responses,
      prepareResponses g.height g.columns blocks g.blockWidth width weights quote.raw.1.val
        [(structuredWeights (query.take left), quote.raw.2.val)] = some responses ∧
      (NativeBabyBearColumnChecks.matchingPositions g width responses dummy quote.field.data.root
        (columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2)).card ≤
        radius + (blocks - 1)) →
    sparseRoleEvent128 program profile dummy role position world := by
  simpa only [sparseRoleEvent128, selected, Option.elim_some] using
    sparseColumnEvent_of_call program world profile dummy position quote role query claim decoded fuel state next columns

theorem sparse_role_lifetime_128_le_work {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile dummy : Digest) (role : NativeBrakedownCalibration.Role) (budget : ℕ) (keys : World → Finset Input)
    (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input quote offset bytes,
      parseColumnQuote input = some quote → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world) :
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, sparseRoleEvent128 program profile dummy role position world} ≤
      (1 / (2 : ENNReal)^nearbyColumnBits role) *
        (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  intro program
  let charge := fun packet => (selectRoleColumn128 (A := B) profile role packet).elim 0
    (fun _ => 1 / (2 : ENNReal)^nearbyColumnBits role)
  apply (selected_column_lifetime_le_charge program charge _ ?_).trans
  · apply selected_index_charge_le_work_add_budget code publicData privateData fuel verify parseColumnQuote
      (selectRoleColumn128 profile role) _ budget keys card covered (nearbyColumnBits role)
    intro packet quote chosen
    exact Option.bind_eq_some_iff.mp (selectRoleColumn128_sound chosen).1
  · intro position world past
    let packet := (past world).run
    rw [NativeShakeProjection.conditional_event_congr (OracleProgram.prefix_replay position program) world _
      (fun other => (selectRoleColumn128 profile role packet).elim False
        (fun quote => sparseColumnEvent program profile dummy packet.2 quote role other))
      (fun other same => by
        unfold sparseRoleEvent128
        change (selectRoleColumn128 profile role (past other).run).elim False _ ↔ _
        rw [same])]
    change _ ≤ (selectRoleColumn128 profile role packet).elim 0 _
    cases chosen : selectRoleColumn128 profile role packet with
    | none => simp
    | some quote =>
      obtain ⟨selected, count, power, quota, seen⟩ := selectRoleColumn128_sound chosen
      exact selected_sparse_columns_128 program world position profile dummy quote role count power quota selected seen

private theorem single_selected_read {B : Type} (profile : Digest)
    (packet : (Program B ⊕ B) × List Observation) (quote : ColumnQuote)
    (chosen : (selectCalibratedColumn OracleProgramMachine.step profile packet).map Prod.fst = some quote) :
    ∃ input, CausalStreamExposure.firstRead OracleProgramMachine.step packet = some input ∧
      parseColumnQuote input = some quote := by
  cases selected : selectCalibratedColumn OracleProgramMachine.step profile packet with
  | none => simp [selected] at chosen
  | some pair =>
    rcases pair with ⟨decoded, role⟩
    simp only [selected, Option.map_some, Option.some.injEq] at chosen
    subst decoded
    exact Option.bind_eq_some_iff.mp
      (selectCalibratedColumn_sound OracleProgramMachine.step profile packet quote role selected).1

theorem column_charge_le_attacker_log_and_keys {A B : Type} (attacker : Program A)
    (verify : A → Program B) (profile : Digest) (world : World) (keys : Finset Input)
    (covered : ∀ input quote offset bytes,
      parseColumnQuote input = some quote → bytes ≠ [] →
      Observation.output input offset bytes ∈ (run (verify (run attacker world).run.1) world).run.2 →
      input ∈ keys) :
    (∑' position, columnCharge OracleProgramMachine.step profile
      (OracleProgram.runPrefix position (OracleProgram.bind attacker verify) world).run) ≤
      (1 / (2 : ENNReal)^141) * (((run attacker world).run.2.length : ENNReal) + keys.card) := by
  have bound := selected_index_charge_le_attacker_log_and_keys attacker verify parseColumnQuote
    (fun packet => (selectCalibratedColumn OracleProgramMachine.step profile packet).map Prod.fst)
    (single_selected_read profile) world keys covered

  simpa [columnCharge, Option.elim_map, Function.comp_def] using bound

/-- At a closed byte-machine handoff, the column event costs expected
attacker instruction work plus the supplied distinct verifier-key budget. -/
private theorem column_charge_le_work_add_budget {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile : Digest) (budget : ℕ) (keys : World → Finset Input)
    (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input quote offset bytes,
      parseColumnQuote input = some quote → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world) :
    (∫⁻ world, (∑' position, columnCharge OracleProgramMachine.step profile
      (OracleProgram.runPrefix position (OracleProgram.bind
        (take code publicData fuel (initialise code privateData)) verify) world).run) ∂law) ≤
      (1 / (2 : ENNReal)^141) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  have bound := selected_index_charge_le_work_add_budget code publicData privateData fuel verify parseColumnQuote
    (fun packet => (selectCalibratedColumn OracleProgramMachine.step profile packet).map Prod.fst)
    (single_selected_read profile) budget keys card covered

  simpa [columnCharge, Option.elim_map, Function.comp_def] using bound

theorem column_lifetime_le_work_add_budget {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile dummy : Digest) (budget : ℕ) (keys : World → Finset Input)
    (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input quote offset bytes,
      parseColumnQuote input = some quote → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world) :
    law {world | ∃ position, columnEventAt
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify)
      profile dummy position world} ≤
      (1 / (2 : ENNReal)^141) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) :=
  (column_lifetime_le_charge _ profile dummy).trans
    (column_charge_le_work_add_budget code publicData privateData fuel verify profile budget keys card covered)

theorem sparse_column_lifetime_le_work_add_budget {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile dummy : Digest) (budget : ℕ) (keys : World → Finset Input)
    (card : ∀ world, (keys world).card ≤ budget)
    (covered : ∀ world input quote offset bytes,
      parseColumnQuote input = some quote → bytes ≠ [] →
      Observation.output input offset bytes ∈
        (run (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world).run.2 →
      input ∈ keys world) :
    law {world | ∃ position, sparseColumnEventAt
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify)
      profile dummy position world} ≤
      (1 / (2 : ENNReal)^141) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) :=
  (sparse_column_lifetime_le_charge _ profile dummy).trans
    (column_charge_le_work_add_budget code publicData privateData fuel verify profile budget keys card covered)

/-- A cover of the distinct decoded index keys in one verifier run. -/
def ColumnKeyBudget {A : Type} (program : Program A) (world : World) (budget : ℕ) : Prop :=
  ∃ keys : Finset Input, keys.card ≤ budget ∧
    ∀ input quote offset bytes, parseColumnQuote input = some quote →
      bytes ≠ [] → Observation.output input offset bytes ∈ (run program world).run.2 → input ∈ keys

/-- Only a decoded native column request can select a final alternative test.
The prefix supplies its checkpoint and reference; the guard ties the test
to the actual fresh index input. -/
def selectFinalAlternative {B : Type} {bits : ℕ}
    (profile : Digest) (role : NativeBrakedownCalibration.Role)
    (prepare : (Program B ⊕ B) × List Observation → ColumnQuote → Option (FinalAlternativeTest bits))
    (packet : (Program B ⊕ B) × List Observation) : Option (FinalAlternativeTest bits) := do
  let quote ← selectRoleColumn128 profile role packet
  let test ← prepare packet quote
  if CausalStreamExposure.firstRead OracleProgramMachine.step packet = some test.key then some test else none

theorem selectFinalAlternative_of_quote {B : Type} {bits : ℕ} (profile : Digest)
    (role : NativeBrakedownCalibration.Role)
    (prepare : (Program B ⊕ B) × List Observation → ColumnQuote → Option (FinalAlternativeTest bits))
    (packet : (Program B ⊕ B) × List Observation) (quote : ColumnQuote) (test : FinalAlternativeTest bits)
    (decoded : selectRoleColumn128 profile role packet = some quote)
    (prepared : prepare packet quote = some test)
    (fresh : CausalStreamExposure.firstRead OracleProgramMachine.step packet = some test.key) :
    selectFinalAlternative profile role prepare packet = some test := by
  simp [selectFinalAlternative, decoded, prepared, fresh]

/-- At a decoded final-helper read, the charged event is precisely agreement
of a distinct coefficient table with the actual draws at the recovered checkpoint. -/
theorem selected_final_helper_iff {B : Type} (profile dummy : Digest)
    (packet : (Program B ⊕ B) × List Observation) (quote : ColumnQuote) (world : World)
    (selected : selectRoleColumn128 profile .finalHelper packet = some quote) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper
    let nodes := NTTButterfly.domain 5 (NativeNTTRoots.babyBearRoot 5)
      (NativeNTTRoots.babyBearRoot_primitive 5 (by decide))
    let raw := fun p : Fin 32 => snapshotWord g dummy quote.field.data.root
      (columnCheckpoint profile dummy quote packet.2) (Fin.cast (by decide +kernel) p)
    let code := BlockCode.code nodes 8 g.blockWidth
    let source := CommonSource.decode (code : Set _) 8 raw
    let reference := fun r => ResponseCoefficients.decode (m := 8) nodes (fun p => source p r)
    (∃ s, CommonSource.RowsIn code s ∧ hammingDist raw s ≤ 8) →
    ((selectFinalAlternative profile .finalHelper (prepareFinalHelperAlternative profile dummy) packet).elim False
      (fun test => test.passes world) ↔
      (NativeIndexFirstReadLaw.values 5 (quote.index.request profile).transcript quote.index.label
        quote.index.domain quote.index.count world).elim False (fun draw =>
        ∃ t, t ≠ reference ∧ ∀ j r, BlockEncoder.encode nodes (t r) (draw j) = raw (draw j) r)) := by
  classical
  intro g nodes raw code source reference near
  obtain ⟨decoded, _, power, quota, _⟩ := selectRoleColumn128_sound selected
  obtain ⟨input, fresh, parsed⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨rebuilt, valid, _⟩ := parseColumnQuote_sound parsed profile
  have size : quote.index.domain.val = 32 := power.trans (by decide +kernel)
  unfold selectFinalAlternative
  simp only [selected, Option.bind_eq_bind, Option.bind_some]
  unfold prepareFinalHelperAlternative
  dsimp only
  rw [dite_eq_left valid, dite_eq_left size, dite_eq_left quota, dite_eq_left near]
  simp only [Option.bind_some, FinalAlternativeTest.key, rebuilt, fresh, ite_true, Option.elim_some]
  rfl

private theorem final_helper_transport {rows width q : ℕ} (h : ℕ) (height : h = 5) (supported : h ≤ 26)
    (raw : Fin (2 ^ h) → Fin rows → Fin width → BabyBear) (draw : Fin q → Fin 32) :
    let size : 32 = 2 ^ h := by rw [height]; decide
    let nodes := NTTButterfly.domain h (NativeNTTRoots.babyBearRoot h)
      (NativeNTTRoots.babyBearRoot_primitive h supported)
    let finalNodes := NTTButterfly.domain 5 (NativeNTTRoots.babyBearRoot 5)
      (NativeNTTRoots.babyBearRoot_primitive 5 (by decide))
    let word := fun p => raw (Fin.cast size p)
    let near := fun {n : ℕ} (d : Fin n ↪ BabyBear) (w : Fin n → Fin rows → Fin width → BabyBear) =>
      ∃ s, CommonSource.RowsIn (BlockCode.code d 8 width) s ∧ hammingDist w s ≤ 8
    let alt := fun {n : ℕ} (d : Fin n ↪ BabyBear) (w : Fin n → Fin rows → Fin width → BabyBear) (v : Fin q → Fin n) =>
      let s := CommonSource.decode (BlockCode.code d 8 width : Set _) 8 w
      ∃ t : Fin rows → Fin 8 → Fin width → BabyBear, t ≠ (fun r => ResponseCoefficients.decode d (fun p => s p r)) ∧
        ∀ i r, BlockEncoder.encode d (t r) (v i) = w (v i) r
    near nodes raw → alt nodes raw (fun i => Fin.cast size (draw i)) → near finalNodes word ∧ alt finalNodes word draw := by
  subst h
  exact fun near alt => ⟨near, alt⟩

open NativeBabyBearColumnChecks in
/-- A checked false structured claim with an accepted column verification enters the
concrete final-helper selector event when its matching rows are locally coded. -/
theorem selected_final_helper_of_accepted_columns {B : Type} (program : Program B) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : ColumnQuote)
    (selected : selectRoleColumn128 profile .finalHelper
      (OracleProgram.runPrefix position program world).run = some quote)
    {width : ℕ} (left : ℕ) (query : List (QueryPair width))
    (weights response claim : List NativeFieldRepresentation.BabyWord)
    (finished : Fin width → BabyBear) (computed : finishResponse left query response = some finished)
    (checked : List.ofFn finished = claim.map NativeFieldRepresentation.babyValue)
    (responses : Responses) (columns : List Column) (draw : Fin quote.index.count.val → Fin 32)
    (drawn : NativeIndexFirstReadLaw.values 5 (quote.index.request profile).transcript quote.index.label
      quote.index.domain quote.index.count world = some draw) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper
    let packet := (OracleProgram.runPrefix position program world).run
    let log := columnCheckpoint profile dummy quote packet.2
    let root := quote.field.data.root
    let suffix := (query.drop left).map queryPairValue
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (by decide +kernel))
    let actual := fun i => Fin.cast (by decide +kernel : 32 = 2 ^ g.height) (draw i)
    let raw := snapshotWord g dummy root log
    let code := BlockCode.code nodes 8 g.blockWidth
    let source := CommonSource.decode (code : Set _) 8 raw
    let lanes := fun (lane : Fin width) =>
      StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    let fitting := matchingPositions g width responses dummy root log
    let select := Function.Embedding.subtype (fun p => p ∈ fitting)
    ∀ capacity : 2 ^ suffix.length ≤ 8 * g.blockWidth,
    (weights, encodeResponses g.height (2 ^ suffix.length) 8 g.blockWidth width response) ∈ responses.groups →
    (∃ s, CommonSource.RowsIn (code : Set _) s ∧ hammingDist raw s ≤ 8) →
    List.ofFn (finishEncodedResponse nodes capacity (FlatMatrixFold.weights suffix) lanes) ≠
      claim.map NativeFieldRepresentation.babyValue →
    (8 ≤ fitting.card → CommonSource.RowsIn (BlockCode.code (select.trans nodes) 8 g.blockWidth)
      (fun p => raw (select p))) →
    (run (verifyDraws g width responses root actual columns) world).run.1 = true →
    (run (verifyDraws g width responses root actual columns) world).run.2.Sublist (run program world).run.2 →
    ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeRootFamilyHistory.reconstruct
        NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    (selectFinalAlternative profile .finalHelper (prepareFinalHelperAlternative profile dummy) packet).elim False
      (fun test => test.passes world) := by
  intro g packet log root suffix nodes actual raw code source lanes fitting select capacity group near wrong localCode accepted visible safe
  let : NeZero g.blockWidth := ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock _
  let : Nonempty (Fin g.rows) := ⟨⟨0, by decide +kernel⟩⟩
  obtain ⟨decoded, _, _, _, seen⟩ := selectRoleColumn128_sound selected
  obtain ⟨_, _, _, _, recorded⟩ := selectedColumnQuote_checkpoint program world position profile dummy quote decoded seen
  have alternative := alternative_table_on_accepted_draws g left 8 (by decide +kernel) (by decide) (by decide +kernel)
    (by decide +kernel) responses dummy root log weights response claim query finished computed checked capacity 8
    quote.field.data.context (by decide +kernel) actual columns world (run program world).run.2
    ((OracleProgram.run_replay program).truthful world) visible accepted (recorded world rfl _) safe
    group near wrong localCode

  obtain ⟨nearFinal, altFinal⟩ := final_helper_transport g.height (by decide +kernel)
    (by decide +kernel) raw draw near alternative
  apply (selected_final_helper_iff profile dummy packet quote world selected nearFinal).mpr
  rw [drawn, Option.elim_some]
  exact altFinal

private theorem final_helper_draw_transport (h : ℕ) (height : h = 5) (parent : Transcript) (label : Input)
    (domain count : Usize) (world : World) (native : Fin count.val → Fin (2 ^ h))
    (sampled : NativeIndexFirstReadLaw.values h parent label domain count world = some native) :
    ∃ draw : Fin count.val → Fin 32, NativeIndexFirstReadLaw.values 5 parent label domain count world = some draw ∧
      (fun i => Fin.cast (by rw [height]; decide : 32 = 2 ^ h) (draw i)) = native := by
  subst h
  exact ⟨native, sampled, rfl⟩

/-- The field test for the checkpoint used by a native final-helper opening. -/
def finalHelperFieldTest (parent : Transcript) (dummy root : Digest) (log : MerkleTreeExtractor.QueryLog Input Digest) :
    FinalFieldTest :=
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper
  ⟨g, ClosedByteMachineBabyBearFieldWork.roleGeometry_positiveBlock _, .finalHelper, g.columns, 8,
    ClosedByteMachineBabyBearFieldWork.roleGeometry_supported _, by decide +kernel, by decide +kernel,
    parent, NativeBabyBearSingleFieldInput.label, dummy, root, log, by decide +kernel, by decide +kernel⟩

def finalHelperFieldParent (profile : Digest) (field : NativeBabyBearSingleFieldInput.View) : Transcript :=
  NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany field.before, profile⟩
    field.data.context field.data.root field.data.query field.data.claimed

noncomputable def selectFinalHelperField {B : Type} (profile dummy : Digest)
    (packet : (Program B ⊕ B) × List Observation) : Option FinalFieldTest := by
  classical
  exact do
    let input ← CausalStreamExposure.firstRead OracleProgramMachine.step packet
    let field ← NativeBabyBearSingleFieldInput.parse input
    if field.count = (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper).randomCount then
      if mentioned : (field.data.context, field.data.root) ∈ NativeParentLedger.direct input then
        let log := NativeBabyBearBatchRoot.fieldReadLog dummy field.data.context field.data.root packet.2 input mentioned
        some (finalHelperFieldTest (finalHelperFieldParent profile field) dummy field.data.root log)
      else none
    else none

open ClosedByteMachineBabyBearFieldWork in
/-- The concrete final-helper field selector costs one eligible verifier key in a native single opening. -/
theorem final_helper_adaptive_field_lifetime (code : List Instruction) (publicData : Input) (privateData : Tape → Input)
    (fuel : ℕ) (parameters : BatchParameters) (verifyFuel : ℕ) (query : State → RawQuery) (claim : State → Row)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : State → Transcript) (profile : Digest) (dummy : Digest) (root : State → Digest)
    (columns : State → List Column) (framed : ∀ s, NativeTranscriptFraming.Framed (parent s))
    (queryFits : ∀ s, (queryBytes (root s) (query s) (claim s)).length < TranscriptFrame.lengthLimit)
    (responsesFit : ∀ s, (responsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit) :
    let verify := fun s => verifyFromParameters parameters verifyFuel (query s) (claim s) (raw s) (parent s) (root s) (columns s)
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (selectFinalHelperField profile dummy
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)} ≤
      (1 / (2 : ENNReal)^153) * (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  classical
  intro verify program
  let s := fun world => (run (take code publicData fuel (initialise code privateData)) world).run.1
  choose key covers using fun world => single_call_field_key parameters verifyFuel (query (s world)) (claim (s world)) (raw (s world))
    (parent (s world)) (root (s world)) profile (columns (s world)) (framed _) (queryFits _) (responsesFit _) world
  let eligible := fun input => decide (∃ req : Request, req.key = input ∧ decodeOpeningFieldRequest profile req.key = some req)
  have bound := final_field_lifetime_le_work code publicData privateData fuel verify
    (selectFinalHelperField profile dummy) eligible
  apply (bound ?_ 1 (fun world => {key world}) (by simp) ?_).trans_eq
  · rw [Nat.cast_one]
  · intro packet test chosen
    obtain ⟨input, first, tail⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨field, parsed, testEq⟩ := Option.bind_eq_some_iff.mp tail
    split at testEq
    next count =>
      split at testEq
      next mentioned =>
        cases Option.some.inj testEq
        obtain ⟨spelling, positive, valid⟩ := NativeBabyBearSingleFieldInput.parse_sound input field parsed profile
        let req := singleRequest profile field .finalHelper
        have same : req.key = input := by
          change (NativePrimeRequest.phase _ _ _ _ (roleGeometry .finalHelper).randomCount).pending.input = input
          rw [← count]
          exact spelling
        have decoded := decodeOpeningFieldRequest_single profile field .finalHelper count positive valid
        refine ⟨first.trans (congrArg some same.symm), ?_⟩
        exact decide_eq_true ⟨req, rfl, decoded⟩
      next => contradiction
    next => contradiction
  · intro world input offset bytes valid _ observed
    obtain ⟨req, rfl, decoded⟩ := of_decide_eq_true valid
    exact Finset.mem_singleton.mpr (covers world req offset bytes decoded observed)

theorem final_helper_single_field_lifetime (code : List Instruction) (publicData : Input) (privateData : Tape → Input)
    (fuel : ℕ) (parameters : BatchParameters) (verifyFuel : ℕ) (query : RawQuery) (claim : Row)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : Transcript) (dummy root : Digest)
    (columns : State → List Column) (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responsesFit : ∀ s, (responsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit) :
    let verify := fun s => verifyFromParameters parameters verifyFuel query claim (raw s) parent root (columns s)
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (selectFinalHelperField parent.profile dummy
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)} ≤
      (1 / (2 : ENNReal)^153) * (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  exact final_helper_adaptive_field_lifetime code publicData privateData fuel parameters verifyFuel (fun _ => query)
    (fun _ => claim) raw (fun _ => parent) parent.profile dummy (fun _ => root) columns (fun _ => framed)
    (fun _ => queryFits) responsesFit

/-- Recover the same final-helper field test at the earlier fresh read and the later index prefix. -/
theorem final_helper_field_selected_before_index {B : Type} (program : Program B) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : ColumnQuote)
    (selected : selectRoleColumn128 profile .finalHelper (OracleProgram.runPrefix position program world).run = some quote) :
    let key := (quote.field.phase profile).pending.input
    let log := columnCheckpoint profile dummy quote (OracleProgram.runPrefix position program world).run.2
    ∃ first : ProgramFirstStreamRead.First program world key, first.position < position ∧
      selectFinalHelperField profile dummy (OracleProgram.runPrefix first.position program world).run =
        some (finalHelperFieldTest (finalHelperFieldParent profile quote.field) dummy quote.field.data.root log) := by
  classical
  intro key log
  obtain ⟨decoded, count, _, _, seen⟩ := selectRoleColumn128_sound selected
  obtain ⟨input, picked, parsed⟩ := Option.bind_eq_some_iff.mp decoded
  obtain ⟨index, place⟩ := ProgramStreamReadCoverage.first program world position input picked
  have mentioned := (parseColumnQuote_field parsed profile).2
  have fieldParsed := (parseColumnQuote_sound parsed profile).2.2.2.1
  rw [← NativeBabyBearSingleFieldInput.phase_input quote.field profile] at fieldParsed
  let past := (OracleProgram.runPrefix position program world).run.2
  let full := (run program world).run.2
  have prefixEq : past = full.take position := by simpa only [place] using index.history
  obtain ⟨prior, recovered⟩ : ∃ prior, CausalFirstStreamPrefix.recover key past = some prior := by
    cases h : CausalFirstStreamPrefix.recover key past with
    | none => exact False.elim (Bool.noConfusion (seen.symm.trans ((CausalFirstStreamPrefix.recover_none _ _).mp h)))
    | some prior => exact ⟨prior, rfl⟩
  obtain ⟨_, off, bytes, after, positive, split⟩ := CausalFirstStreamPrefix.recover_sound key past prior recovered
  have member : Observation.output key off bytes ∈ full := by
    apply (List.take_sublist position full).subset
    rw [← prefixEq, split]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨first⟩ := ProgramFirstStreamRead.of_output program world key off bytes positive member
  have found := CausalFirstStreamPrefix.recover_append key past (full.drop position) prior recovered
  rw [prefixEq, List.take_append_drop] at found
  have inside := (List.getElem?_eq_some_iff.mp first.outputAt).1
  have atPosition := (List.getElem?_eq_some_iff.mp first.outputAt).2
  have parts := List.take_append_drop first.position full
  rw [List.drop_eq_getElem_cons inside, atPosition, ← first.history] at parts
  have hit : CausalStreamExposure.touches key
      (.output key first.offset (InputIndexedOracle.bytes world key first.offset first.count)) = true := by
    simpa only [CausalStreamExposure.touches, decide_eq_true_eq, true_and, InputIndexedOracle.bytes_length] using first.positive
  have old := CausalFirstStreamPrefix.recover_at key _ (full.drop (first.position + 1)) _ first.fresh hit
  rw [parts] at old
  have same := Option.some.inj (found.symm.trans old)
  have priorLen : prior.length = first.position := by
    rw [same, first.history, List.length_take, Nat.min_eq_left (by omega)]
  have earlier : first.position < position := by
    have shorter : prior.length < past.length := by simp [split]
    have limit : past.length ≤ position := by simp [prefixEq]
    omega
  refine ⟨first, earlier, ?_⟩
  have logEq : log = NativeBabyBearBatchRoot.fieldReadLog dummy quote.field.data.context quote.field.data.root
      prior key mentioned := by
    change columnCheckpoint profile dummy quote past = _
    unfold columnCheckpoint
    rw [dite_eq_left mentioned]
    change (match CausalFirstStreamPrefix.recover key past with
      | some initial => NativeBabyBearBatchRoot.fieldReadLog dummy quote.field.data.context quote.field.data.root initial key mentioned
      | none => []) = _
    rw [recovered]
  change NativeBabyBearSingleFieldInput.parse key = some quote.field at fieldParsed
  change (quote.field.data.context, quote.field.data.root) ∈ NativeParentLedger.direct key at mentioned
  simp only [selectFinalHelperField, first.selected, Option.bind_eq_bind, Option.bind_some, fieldParsed,
    ite_eq_left count, dite_eq_left mentioned, logEq, same]

open NativeBabyBearColumnChecks in
/-- A false nearby response accepted by the native verifier either enters the
final-helper index event or supplies an inconsistent restriction of its prepared response. -/
theorem final_helper_accepted_response_cases {B : Type} (program : Program B) (world : World)
    (position : ℕ) (profile dummy : Digest) (quote : ColumnQuote)
    (selected : selectRoleColumn128 profile .finalHelper (OracleProgram.runPrefix position program world).run = some quote)
    (left : ℕ) (query : List (QueryPair (NativeBrakedownCalibration.testWidth .babyBear .finalHelper))) (claim : Row)
    (fieldParent parent : Transcript) (fuel : ℕ) (state : NativeFieldVector.State) (columns : List Column)
    (sample : (run (random (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper) fuel fieldParent) world).run.1 =
      .finished state parent)
    (parentEq : bindResponses parent quote.raw = (quote.index.request profile).transcript) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper
    let width := NativeBrakedownCalibration.testWidth .babyBear .finalHelper
    let randomValues := state.values.map fun n : ℕ => NativeFieldRepresentation.babyOfValue (n : BabyBear)
    let packet := (OracleProgram.runPrefix position program world).run
    let root := quote.field.data.root
    let log := columnCheckpoint profile dummy quote packet.2
    let weights := structuredWeights (query.take left)
    let suffix := (query.drop left).map queryPairValue
    let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
      (NativeNTTRoots.babyBearRoot_primitive g.height (by decide +kernel))
    let raw := snapshotWord g dummy root log
    let code := BlockCode.code nodes 8 g.blockWidth
    let source := CommonSource.decode (code : Set _) 8 raw
    let lanes := fun (lane : Fin width) =>
      StructuredOpening.combine (fun row : Fin g.rows => view weights (lane.val * g.rows + row.val)) source
    let call := verifyResponses g width 8 left query claim quote.raw randomValues parent quote.index.count
      quote.index.domain root columns
    g.columns = 2 ^ suffix.length →
    ∀ capacity : 2 ^ suffix.length ≤ 8 * g.blockWidth,
    (∃ s, CommonSource.RowsIn (code : Set _) s ∧ hammingDist raw s ≤ 8) →
    List.ofFn (finishEncodedResponse nodes capacity (FlatMatrixFold.weights suffix) lanes) ≠
      claim.val.map NativeFieldRepresentation.babyValue →
    (run call world).run.1 = true → (run call world).run.2.Sublist (run program world).run.2 →
    ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
      NativeMerkleShapeFamily.shape (NativeRootFamilyHistory.reconstruct
        NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
    (selectFinalAlternative profile .finalHelper (prepareFinalHelperAlternative profile dummy) packet).elim False
      (fun test => test.passes world) ∨
    ((finalHelperFieldTest fieldParent dummy root log).passes world ∧
      (fieldParent = finalHelperFieldParent profile quote.field →
        ∃ earlier < position, (selectFinalHelperField profile dummy
          (OracleProgram.runPrefix earlier program world).run).elim False (fun test => test.passes world))) := by
  classical
  intro g width randomValues packet root log weights suffix nodes raw code source lanes call size capacity near wrong accepted visible safe
  obtain ⟨responses, native, prepared, sampled, passed, logged, _⟩ :=
    NativeBabyBearSingleOpening.verifyResponses_accepted _ _ _ _ _ _ _ _ _ _ _ _ _ _ accepted
  obtain ⟨finished, computed, checked⟩ := NativeBabyBearSingleOpening.verifyResponses_claim
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ accepted
  let fitting := matchingPositions g width responses dummy root log
  let select := Function.Embedding.subtype (fun p => p ∈ fitting)
  by_cases localCode : 8 ≤ fitting.card → CommonSource.RowsIn (BlockCode.code (select.trans nodes) 8 g.blockWidth)
      (fun p => raw (select p))
  · left
    have shape := (prepareResponses_spec _ _ _ _ _ _ _ _ _ prepared).2.2.2.2.2
    have group : (weights, encodeResponses g.height (2 ^ suffix.length) 8 g.blockWidth width quote.raw.2.val) ∈
        responses.groups := by rw [shape, ← size]; simp [weights]
    obtain ⟨input, _, parsed⟩ := Option.bind_eq_some_iff.mp (selectRoleColumn128_sound selected).1
    have label := (parseColumnQuote_sound parsed profile).2.2.1
    rw [parentEq, ← label] at sampled
    obtain ⟨draw, drawn, equal⟩ := final_helper_draw_transport g.height (by decide +kernel) _ _ _ _ world native sampled
    exact selected_final_helper_of_accepted_columns program world position profile dummy quote selected left query
      weights quote.raw.2.val claim.val finished computed checked responses columns draw drawn capacity group near wrong
      localCode (equal.symm ▸ passed) (equal.symm ▸ logged.trans visible) safe
  · right
    push Not at localCode
    have shape := (prepareResponses_spec _ _ _ _ _ _ _ _ _ prepared).2.2.2.2.2
    have witness : (finalHelperFieldTest fieldParent dummy root log).passes world := by
      refine ⟨fuel, state, parent, responses, quote.raw.1.val, fitting, sample, ?_, ?_, localCode.2, fun p => p.property⟩
      · change responses.random = randomValues
        rw [shape]
      · change responses.test = encodeResponses g.height g.columns 8 g.blockWidth width quote.raw.1.val
        rw [shape]
    refine ⟨witness, fun equal => ?_⟩
    obtain ⟨first, earlier, same⟩ := final_helper_field_selected_before_index program world position profile dummy quote selected
    exact ⟨first.position, earlier, by simpa only [same, Option.elim_some, ← equal] using witness⟩

/-- Cover a parameterized final-helper opening using its actual decoded parent, query and response. -/
theorem final_helper_parameterized_cases {A : Type} (program : Program A) (world : World)
    (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (dummy root : Digest) (columns : List Column)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper))
    (widthEq : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear .finalHelper)
    (leftEq : parameters.leftVariables.val = NativeBrakedownCalibration.left .babyBear .finalHelper)
    (blocksEq : parameters.code.messageBlocks.val = NativeBrakedownCalibration.message .babyBear .finalHelper)
    (power : parameters.code.blocks.val = 2 ^ (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper).height)
    (quota : parameters.queries.val = 128)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true)
    (included : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2.Sublist
      (run program world).run.2) :
    let g := ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper
    let width := NativeBrakedownCalibration.testWidth .babyBear .finalHelper
    let left := NativeBrakedownCalibration.left .babyBear .finalHelper
    ∃ (checked : List (QueryPair width)) (position : ℕ),
      query.val.mapM (NativeBabyBearColumnChecks.interpretPair width) = some checked ∧
      let packet := (OracleProgram.runPrefix position program world).run
      (∃ input quote, ∃ first : ProgramFirstStreamRead.First program world input,
        first.position = position ∧ parseColumnQuote input = some quote ∧
        CausalStreamExposure.seen packet.2 (quote.field.phase parent.profile).pending.input = false ∧
        NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step parent.profile) packet world) ∨
      ∃ quote : ColumnQuote, selectRoleColumn128 parent.profile .finalHelper packet = some quote ∧
        quote.raw = raw ∧ quote.field.data.root = root ∧
        let log := columnCheckpoint parent.profile dummy quote packet.2
        let word := snapshotWord g dummy root log
        let nodes := NTTButterfly.domain g.height (NativeNTTRoots.babyBearRoot g.height)
          (NativeNTTRoots.babyBearRoot_primitive g.height (by decide +kernel))
        let code := BlockCode.code nodes 8 g.blockWidth
        let source := CommonSource.decode (code : Set _) 8 word
        let weights := structuredWeights (checked.take left)
        let lanes := fun (lane : Fin width) => StructuredOpening.combine
          (fun row : Fin g.rows => NativeBabyBearColumnChecks.view weights (lane.val * g.rows + row.val)) source
        let suffix := (checked.drop left).map NativeBabyBearColumnChecks.queryPairValue
        ∃ capacity : 2 ^ suffix.length ≤ 8 * g.blockWidth,
          (∃ nearby, CommonSource.RowsIn (code : Set _) nearby ∧ hammingDist word nearby ≤ 8) →
          List.ofFn (NativeBabyBearColumnChecks.finishEncodedResponse nodes capacity (FlatMatrixFold.weights suffix) lanes) ≠
            claim.val.map NativeFieldRepresentation.babyValue →
          ¬CheckpointAvailability.Disagreement NativeBabyBearColumnAuthentication.encoding dummy
            NativeMerkleShapeFamily.shape (NativeRootFamilyHistory.reconstruct
              NativeBabyBearColumnAuthentication.encoding dummy (run program world).run.2).2 →
          (selectFinalAlternative parent.profile .finalHelper (prepareFinalHelperAlternative parent.profile dummy) packet).elim
            False (fun test => test.passes world) ∨
          ∃ earlier < position, (selectFinalHelperField parent.profile dummy
            (OracleProgram.runPrefix earlier program world).run).elim False (fun test => test.passes world) := by
  intro g width left
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  let bound := bindQuery parent context root query claim
  let field := ClosedByteMachineBabyBearFieldWork.singleWireView .finalHelper context root query claim before
  obtain ⟨checked, state, next, first, interpreted, finished, verified, visible, early, late⟩ :=
    accepted_column_quote_128 program world parameters .finalHelper fuel query claim raw parent root columns built widthEq
      leftEq blocksEq power quota before encoded validBefore queryFits responseFits accepted included
  refine ⟨checked, first.position, interpreted, ?_⟩
  intro packet
  cases seen : CausalStreamExposure.seen packet.2 (field.phase parent.profile).pending.input with
  | false =>
    obtain ⟨quote, parsed, fieldEq, receipt⟩ := early seen
    exact Or.inl ⟨_, quote, first, rfl, parsed, fieldEq.symm ▸ seen, receipt⟩
  | true =>
    obtain ⟨quote, fieldEq, rawEq, domainEq, countEq, requestEq, _, selected⟩ := late seen
    have rootEq : quote.field.data.root = root := by rw [fieldEq]; rfl
    have transcriptEq : (⟨TranscriptFrame.encodeMany before, parent.profile⟩ : Transcript) = parent := by
      cases parent
      simp_all
    have boundEq : bound = finalHelperFieldParent parent.profile quote.field := by
      rw [fieldEq]
      change bound = NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany before, parent.profile⟩ context root
        (NativeBabyBearBatchRoot.wireQuery query) (NativeBabyBearBatchRoot.wireRow claim)
      rw [transcriptEq]
      simp only [NativeGoldPcsBinding.appendBound, ← single_queryBytes_wire, bindQuery, bound]
    refine Or.inr ⟨quote, selected, rawEq, rootEq, ?_⟩
    intro log word nodes code source weights lanes suffix
    have querySize : query.val.length = parameters.numVariables.val := by
      by_contra bad
      unfold verifyFromParameters at accepted
      split at accepted
      · rw [built] at accepted
        simp [bad, OracleProgram.run] at accepted
      · contradiction
    have len {α β : Type} (f : α → Option β) (xs : List α) (ys : List β) (found : xs.mapM f = some ys) :
        ys.length = xs.length := by
      induction xs generalizing ys with
      | nil =>
        cases Option.some.inj found
        rfl
      | cons x xs ih =>
        simp only [List.mapM_cons, Option.bind_eq_bind] at found
        obtain ⟨y, _, computed⟩ := Option.bind_eq_some_iff.mp found
        obtain ⟨tail, named, built⟩ := Option.bind_eq_some_iff.mp computed
        change some (y :: tail) = some ys at built
        cases Option.some.inj built
        simp only [List.length_cons, ih tail named]
    have size : g.columns = 2 ^ suffix.length := by
      rw [(NativeBrakedownParameters.computed_sizes NativeGoldBlockCode.description parameters g built).1]
      simp only [suffix, List.length_map, List.length_drop, len _ _ _ interpreted, querySize, leftEq, left]
    have capacity : 2 ^ suffix.length ≤ 8 * g.blockWidth := by rw [← size]; decide +kernel
    refine ⟨capacity, fun near wrong safe => ?_⟩
    have casesOf := final_helper_accepted_response_cases program world first.position parent.profile dummy quote selected left
      checked claim bound next fuel state columns finished (by rw [rawEq, requestEq])
    rw [rawEq, rootEq, countEq, domainEq] at casesOf
    rcases casesOf size capacity near wrong verified visible safe with indexEvent | ⟨_, earlier⟩
    · exact Or.inl indexEvent
    · exact Or.inr (earlier boundEq)

theorem final_alternative_lifetime_of_column_budget {B : Type} (bits : ℕ) (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile : Digest) (role : NativeBrakedownCalibration.Role)
    (prepare : (Program B ⊕ B) × List Observation → ColumnQuote → Option (FinalAlternativeTest bits))
    (budget : ℕ) (scope : ∀ state world, ColumnKeyBudget (verify state) world budget) :
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (selectFinalAlternative profile role prepare
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)} ≤
      (1 / (2 : ENNReal)^bits) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  classical
  let state := fun world => (run (take code publicData fuel (initialise code privateData)) world).run.1
  choose keys size cover using fun world => scope (state world) world
  apply final_alternative_lifetime_le_work bits code publicData privateData fuel verify _
    (fun input => (parseColumnQuote input).isSome) _ budget keys size
  · intro world input offset bytes eligible positive observed
    obtain ⟨quote, parsed⟩ := Option.isSome_iff_exists.mp eligible
    exact cover world input quote offset bytes parsed positive observed
  · intro packet test chosen
    obtain ⟨quote, picked, tail⟩ := Option.bind_eq_some_iff.mp chosen
    obtain ⟨candidate, _, guard⟩ := Option.bind_eq_some_iff.mp tail
    split at guard
    · rename_i fresh
      cases Option.some.inj guard
      obtain ⟨input, first, parsed⟩ := Option.bind_eq_some_iff.mp (selectRoleColumn128_sound picked).1
      rw [fresh] at first
      cases Option.some.inj first
      exact ⟨fresh, by simp [parsed]⟩
    · contradiction

private theorem column_pure_log {A : Type} (value : A) (world : World) :
    (run (.pure value : Program A) world).run.2 = [] := rfl

theorem ColumnKeyBudget.pure {A : Type} (value : A) (world : World) (budget : ℕ) :
    ColumnKeyBudget (.pure value : Program A) world budget := by
  refine ⟨∅, by simp, ?_⟩
  intro input quote offset bytes parsed positive observed
  simp [column_pure_log] at observed

theorem ColumnKeyBudget.bind {A B : Type} (first : Program A) (next : A → Program B) (world : World)
    (headBudget tailBudget : ℕ)
    (head : ColumnKeyBudget first world headBudget)
    (tail : ColumnKeyBudget (next (run first world).run.1) world tailBudget) :
    ColumnKeyBudget (OracleProgram.bind first next) world (headBudget + tailBudget) := by
  classical
  obtain ⟨firstKeys, firstCount, firstCover⟩ := head
  obtain ⟨lastKeys, lastCount, lastCover⟩ := tail
  refine ⟨firstKeys ∪ lastKeys, (Finset.card_union_le _ _).trans (Nat.add_le_add firstCount lastCount), ?_⟩
  intro input quote offset bytes parsed positive observed
  rw [OracleProgram.run_bind, ObservationReplay.run_bind, List.mem_append] at observed
  exact Finset.mem_union.mpr (observed.imp
    (firstCover input quote offset bytes parsed positive) (lastCover input quote offset bytes parsed positive))

/-- A decoded index key in a native single opening must come from the
actual response phase, after its field collector finished. -/
theorem single_index_output_scope (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses) (parent : Transcript)
    (root : Digest) (columns : List Column)
    (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (world : World) :
    ∃ keys : Finset Input, keys.card ≤ 1 ∧
      ∀ input index offset bytes, NativeIndexInputView.parse input = some index →
        Observation.output input offset bytes ∈
          (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2 →
        input ∈ keys ∧
          ∃ g state next,
            (run (random g fuel (bindQuery parent
              (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root query claim))
              world).run.1 = .finished state next ∧
            input = NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
              parameters.code.blocks parameters.queries := by
  classical
  have empty : ∀ program : Program Bool, (run program world).run.2 = [] →
      ∃ keys : Finset Input, keys.card ≤ 1 ∧
        ∀ input index offset bytes, NativeIndexInputView.parse input = some index →
          Observation.output input offset bytes ∈ (run program world).run.2 →
          input ∈ keys ∧
            ∃ g state next,
              (run (random g fuel (bindQuery parent
                (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root query claim))
                world).run.1 = .finished state next ∧
              input = NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
                parameters.code.blocks parameters.queries := by
    intro program noOutputs
    refine ⟨∅, by simp, ?_⟩
    intro input index offset bytes parsed observed
    rw [noOutputs] at observed
    exact False.elim (List.not_mem_nil observed)
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  let bound := bindQuery parent context root query claim
  have boundFramed := NativeTranscriptFraming.of_extension framed
    (NativeBabyBearSingleOpening.bindQuery_extends parent context root query claim queryFits)
  obtain ⟨before, encoded, valid⟩ := NativeTranscriptFraming.of_extension boundFramed
    (NativePrimeIndexExtension.prime_prepare bound .vector)
  by_cases admitted : NativeBabyBearColumnChecks.admitCode parameters.code = true
  · cases built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none =>
      simpa only [verifyFromParameters, ite_eq_left admitted, built] using empty (.pure false) rfl
    | some g =>
      let collector := random g fuel bound
      have fieldOnly (input : Input) (index : NativeIndexInputView.View) (offset : ℕ) (bytes : Input)
          (decoded : NativeIndexInputView.parse input = some index)
          (observed : Observation.output input offset bytes ∈ (run collector world).run.2) : False := by
        have location := NativeFieldObservationScope.request_output_key NativeFields.babyBearModulus fuel
          (NativePrimeRequest.prepare bound .vector) NativeBabyBearSingleFieldInput.label g.randomCount.val
          world input bytes offset observed
        rcases location with field | ⟨consumed, receipt⟩
        · have rejected := NativeIndexInputView.field_parse_none (NativePrimeRequest.prepare bound .vector)
            before encoded valid NativeBabyBearSingleFieldInput.label (by decide +kernel)
            NativeFields.babyBearModulus g.randomCount.val
          rw [field, rejected] at decoded
          contradiction
        · have rejected : NativeIndexInputView.parse (NativeReceiptPrefixView.key consumed) = none := by
            unfold NativeIndexInputView.parse
            rw [show NativeReceiptPrefixView.key consumed =
              utf8 "HasteBoots consumed field bytes v1" ++ consumed from rfl, NativeTranscript.receipt_decode_rejected]
            rfl
          rw [show input = NativeReceiptPrefixView.key consumed from receipt, rejected] at decoded
          contradiction
      by_cases sized : (NativeBabyBearSingleOpening.dimensions g parameters.width.val parameters.queries.val raw columns &&
          decide (query.val.length = parameters.numVariables.val ∧ claim.val.length = parameters.width.val)) = true
      · cases parsed : query.val.mapM (NativeBabyBearColumnChecks.interpretPair parameters.width.val) with
        | none =>
          simpa only [verifyFromParameters, ite_eq_left admitted, built, ite_eq_left sized, parsed] using
            empty (.pure false) rfl
        | some checked =>
          have logPrefix (input : Input) (offset : ℕ) (bytes : Input)
              (observed : Observation.output input offset bytes ∈
                (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2) :
              Observation.output input offset bytes ∈ (run collector world).run.2 ++
                (run (match (run collector world).run.1 with
                  | .suspended _ => .pure false
                  | .finished state next =>
                    verifyResponses g parameters.width.val parameters.code.messageBlocks.val parameters.leftVariables.val
                      checked claim raw (state.values.map fun (value : ℕ) =>
                        NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
                      next parameters.queries parameters.code.blocks root columns) world).run.2 := by
            simp only [verifyFromParameters, ite_eq_left admitted, built, ite_eq_left sized, parsed, run,
              OracleProgram.run_bind, ObservationReplay.hash, ObservationReplay.run_bind, WriterT.run_mk,
              List.singleton_append, List.mem_cons, reduceCtorEq, false_or] at observed
            change Observation.output input offset bytes ∈ (run collector world).run.2 ++
              (run (match (run collector world).run.1 with
                | .suspended _ => .pure false
                | .finished state next =>
                  verifyResponses g parameters.width.val parameters.code.messageBlocks.val parameters.leftVariables.val
                    checked claim raw (state.values.map fun (value : ℕ) =>
                      NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
                    next parameters.queries parameters.code.blocks root columns) world).run.2 at observed
            exact observed
          cases sampled : (run collector world).run.1 with
          | suspended state =>
            refine ⟨∅, by simp, ?_⟩
            intro input index offset bytes decoded observed
            exact (fieldOnly input index offset bytes decoded (by
              simpa only [sampled, column_pure_log, List.append_nil] using logPrefix input offset bytes observed)).elim
          | finished state next =>
            let key := NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
              parameters.code.blocks parameters.queries
            refine ⟨{key}, by simp, ?_⟩
            intro input index offset bytes decoded observed
            have visible := logPrefix input offset bytes observed
            rw [sampled, List.mem_append] at visible
            rcases visible with field | response
            · exact (fieldOnly input index offset bytes decoded field).elim
            · have equal := ClosedByteMachineBabyBearFieldWork.singleResponses_output_key
                g _ _ _ checked claim raw _ next parameters.queries parameters.code.blocks root columns
                world input offset bytes response
              exact ⟨Finset.mem_singleton.mpr equal, g, state, next, sampled, equal⟩
      · simpa only [verifyFromParameters, ite_eq_left admitted, built, ite_eq_right sized] using
          empty (.pure false) rfl
  · simpa only [verifyFromParameters, ite_eq_right admitted] using empty (.pure false) rfl

/-- Only the response phase can read a decoded single index key. The field
collector reads its own framed field key and an unframed receipt key. -/
theorem ColumnKeyBudget.single (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses) (parent : Transcript)
    (root : Digest) (columns : List Column)
    (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (world : World) :
    ColumnKeyBudget (verifyFromParameters parameters fuel query claim raw parent root columns) world 1 := by
  obtain ⟨keys, count, scope⟩ := single_index_output_scope parameters fuel query claim raw parent root columns
    framed queryFits world
  refine ⟨keys, count, ?_⟩
  intro input quote offset bytes decoded _ observed
  obtain ⟨index, parsed, _⟩ := Option.bind_eq_some_iff.mp decoded
  exact (scope input index offset bytes parsed observed).1

/-- A native single opening adds at most one decoded index key to the attacker's work. -/
theorem final_alternative_single_lifetime (bits : ℕ) (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (parameters : BatchParameters) (verifyFuel : ℕ) (query : RawQuery) (claim : Row)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : Transcript)
    (root : Digest) (columns : State → List Column) (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (role : NativeBrakedownCalibration.Role)
    (prepare : (Program Bool ⊕ Bool) × List Observation → ColumnQuote → Option (FinalAlternativeTest bits)) :
    let verify := fun state => verifyFromParameters parameters verifyFuel query claim (raw state) parent root (columns state)
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (selectFinalAlternative parent.profile role prepare
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)} ≤
      (1 / (2 : ENNReal)^bits) * (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  intro verify
  simpa only [Nat.cast_one] using final_alternative_lifetime_of_column_budget bits code publicData privateData fuel verify parent.profile role
    prepare 1 (fun state world => ColumnKeyBudget.single parameters verifyFuel query claim (raw state) parent root
      (columns state) framed queryFits world)

/-- Lifetime bound for the checkpoint and reference recovered by the native final-helper selector. -/
theorem final_helper_checkpoint_lifetime (dummy : Digest) (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (parameters : BatchParameters) (verifyFuel : ℕ) (query : RawQuery) (claim : Row)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : Transcript)
    (root : Digest) (columns : State → List Column) (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    :
    let verify := fun state => verifyFromParameters parameters verifyFuel query claim (raw state) parent root (columns state)
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law {world | ∃ position, (selectFinalAlternative parent.profile .finalHelper (prepareFinalHelperAlternative parent.profile dummy)
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)} ≤
      (1 / (2 : ENNReal)^139) * (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  exact final_alternative_single_lifetime 139 code publicData privateData fuel parameters verifyFuel query claim
    raw parent root columns framed queryFits .finalHelper (prepareFinalHelperAlternative parent.profile dummy)

/-- Joint contribution of the two final-helper events for one native opening. -/
theorem final_helper_field_or_index_lifetime (dummy : Digest) (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (parameters : BatchParameters) (verifyFuel : ℕ) (query : RawQuery) (claim : Row)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : Transcript)
    (root : Digest) (columns : State → List Column) (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responsesFit : ∀ s, (responsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit) :
    let verify := fun state => verifyFromParameters parameters verifyFuel query claim (raw state) parent root (columns state)
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    let fields := {world | ∃ position, (selectFinalHelperField parent.profile dummy
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)}
    let indices := {world | ∃ position, (selectFinalAlternative parent.profile .finalHelper
      (prepareFinalHelperAlternative parent.profile dummy) (OracleProgram.runPrefix position program world).run).elim False
      (fun test => test.passes world)}
    law (fields ∪ indices) ≤ (1 / (2 : ENNReal)^153 + 1 / (2 : ENNReal)^139) *
      (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  intro verify program fields indices
  rw [add_mul]
  apply (measure_union_le fields indices).trans
  exact add_le_add
    (final_helper_single_field_lifetime code publicData privateData fuel parameters verifyFuel query claim raw parent
      dummy root columns framed queryFits responsesFit)
    (final_helper_checkpoint_lifetime dummy code publicData privateData fuel parameters verifyFuel query claim raw
      parent root columns framed queryFits)

theorem ColumnKeyBudget.singleTranscript (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses) (parent : Transcript)
    (root : Digest) (columns : List Column)
    (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (world : World) :
    ColumnKeyBudget (NativeBabyBearSingleOpening.verifyFromParametersTranscript
      parameters fuel query claim raw parent root columns) world 1 := by
  obtain ⟨keys, card, covered⟩ := ColumnKeyBudget.single parameters fuel query claim raw parent root columns
    framed queryFits world
  refine ⟨keys, card, ?_⟩
  intro input quote offset bytes parsed positive observed
  apply covered input quote offset bytes parsed positive
  rw [NativeBabyBearSingleOpening.verifyFromParametersTranscript_run]
  exact observed

theorem ColumnKeyBudget.helperLoop (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (items : List NativeBabyBearSingleOpening.HelperOpening)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    ColumnKeyBudget (NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query items parent)
      world items.length := by
  induction items generalizing parent with
  | nil => exact ColumnKeyBudget.pure (some parent) world 0
  | cons item rest ih =>
    let first := NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel query item.claim
      item.responses parent item.root item.columns
    let tail : Option Transcript → Program (Option Transcript)
      | none => .pure none
      | some next => NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query rest next
    obtain ⟨queryFit, responseFit⟩ := fits item List.mem_cons_self
    have headBudget := ColumnKeyBudget.singleTranscript parameters fuel query item.claim item.responses parent
      item.root item.columns framed queryFit world
    have tailBudget : ColumnKeyBudget (tail (run first world).run.1) world rest.length := by
      cases result : (run first world).run.1 with
      | none => exact ColumnKeyBudget.pure none world _
      | some next =>
        have extended := NativeBabyBearSingleOpening.verifyFromParametersTranscript_extends parameters fuel query
          item.claim item.responses parent item.root item.columns world next queryFit responseFit result
        exact ih (fun part present => fits part (List.mem_cons_of_mem _ present)) next
          (NativeTranscriptFraming.of_extension framed extended)
    change ColumnKeyBudget (OracleProgram.bind first tail) world (rest.length + 1)
    rw [Nat.add_comm]
    exact ColumnKeyBudget.bind first tail world 1 rest.length headBudget tailBudget

theorem ColumnKeyBudget.sharedHelpers (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (NativeBabyBearSingleOpening.Responses × List Column))
    (fits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    ColumnKeyBudget (NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims openings parent)
      world repetitions.sum := by
  unfold NativeBabyBearSingleOpening.verifySharedHelpers
  split
  · exact ColumnKeyBudget.pure none world _
  next items built =>
    rw [← NativeBabyBearSingleOpening.checkedHelperItems_count repetitions roots claims openings items built]
    exact ColumnKeyBudget.helperLoop parameters fuel query items (fits items built) parent framed world

/-- A compositional verifier key cover supplies the column charge budget
at a closed-machine handoff. -/
theorem column_lifetime_le_stage_budget {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile dummy : Digest) (budget : ℕ)
    (covered : ∀ world, ColumnKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world budget) :
    law {world | ∃ position, columnEventAt
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify)
      profile dummy position world} ≤
      (1 / (2 : ENNReal)^141) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  classical
  exact column_lifetime_le_work_add_budget code publicData privateData fuel verify profile dummy budget
    (fun world => Classical.choose (covered world))
    (fun world => (Classical.choose_spec (covered world)).1)
    (fun world => (Classical.choose_spec (covered world)).2)

theorem sparse_column_lifetime_le_stage_budget {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile dummy : Digest) (budget : ℕ)
    (covered : ∀ world, ColumnKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world budget) :
    law {world | ∃ position, sparseColumnEventAt
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify)
      profile dummy position world} ≤
      (1 / (2 : ENNReal)^141) * (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  classical
  exact sparse_column_lifetime_le_work_add_budget code publicData privateData fuel verify profile dummy budget
    (fun world => Classical.choose (covered world))
    (fun world => (Classical.choose_spec (covered world)).1)
    (fun world => (Classical.choose_spec (covered world)).2)

/-- The far and nearby false-opening branches share the same verified
distinct-key budget across the complete attacker and verifier trace. -/
theorem column_or_sparse_lifetime_le_stage_budget {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile dummy : Digest) (budget : ℕ)
    (covered : ∀ world, ColumnKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world budget) :
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    law ({world | ∃ position, columnEventAt program profile dummy position world} ∪
      {world | ∃ position, sparseColumnEventAt program profile dummy position world}) ≤
      ((1 / (2 : ENNReal)^141) + (1 / (2 : ENNReal)^141)) *
        (ClosedByteMachineWork.expectedWork code publicData privateData + budget) := by
  dsimp only
  rw [add_mul]
  exact (measure_union_le _ _).trans (add_le_add
    (column_lifetime_le_stage_budget code publicData privateData fuel verify profile dummy budget covered)
    (sparse_column_lifetime_le_stage_budget code publicData privateData fuel verify profile dummy budget covered))

/-- Compose a checked shared-helper phase with any following verifier
stage on its actual successful transcript. A rejection skips that stage. -/
theorem ColumnKeyBudget.afterSharedHelpers {A : Type} (parameters : BatchParameters) (fuel : ℕ)
    (query : RawQuery) (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (NativeBabyBearSingleOpening.Responses × List Column))
    (fits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World)
    (next : Transcript → Program (Option A)) (budget : ℕ)
    (covered : ∀ transcript, NativeTranscriptFraming.Framed transcript →
      ColumnKeyBudget (next transcript) world budget) :
    ColumnKeyBudget
      (OracleProgram.bind
        (NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims openings parent)
        (fun result => result.elim (.pure none) next))
      world (repetitions.sum + budget) := by
  let first := NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims openings parent
  apply ColumnKeyBudget.bind first (fun result => result.elim (.pure none) next) world repetitions.sum budget
  · exact ColumnKeyBudget.sharedHelpers parameters fuel query repetitions roots claims openings fits parent framed world
  · cases accepted : (run first world).run.1 with
    | none =>
      exact ColumnKeyBudget.pure none world budget
    | some transcript =>
      have extension := NativeBabyBearSingleOpening.verifySharedHelpers_extends parameters fuel query repetitions
        roots claims openings parent world transcript fits accepted
      exact covered transcript (NativeTranscriptFraming.of_extension framed extension)

/-- Fifteen scheduled helper openings contribute less than one unit of
probability at the 137-bit scale. This applies to any stage cover of size
fifteen, including the two four-limb groups and one seven-limb group. -/
theorem column_lifetime_le_work_add_fifteen {B : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ) (verify : State → Program B)
    (profile dummy : Digest)
    (covered : ∀ world, ColumnKeyBudget
      (verify (run (take code publicData fuel (initialise code privateData)) world).run.1) world 15) :
    law {world | ∃ position, columnEventAt
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify)
      profile dummy position world} ≤
      (1 / (2 : ENNReal)^141) * ClosedByteMachineWork.expectedWork code publicData privateData +
        1 / (2 : ENNReal)^137 := by
  refine (column_lifetime_le_stage_budget code publicData privateData fuel verify profile dummy 15 covered).trans ?_
  rw [mul_add]
  apply add_le_add_right
  have numerical : (1 / (2 : NNReal)^141) * 15 ≤ 1 / (2 : NNReal)^137 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    norm_num
  have two : (2 : NNReal) ≠ 0 := by norm_num
  simpa only [Nat.cast_ofNat, ENNReal.coe_mul, ENNReal.coe_div (pow_ne_zero 141 two),
    ENNReal.coe_div (pow_ne_zero 137 two), ENNReal.coe_pow, ENNReal.coe_one, ENNReal.coe_ofNat] using
      (ENNReal.coe_le_coe.mpr numerical)

/-- The canonical batch index frame cannot select the single-opening
column event. Both decoders see the same validated frame boundaries. -/
theorem parseColumnQuote_batch_none (frames : List TranscriptFrame.Frame) (receipt : Input)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (domain count : Usize)
    (valid : ∀ frame ∈ frames ++ NativeBabyBearBatchRoot.indexSuffix receipt raw domain count,
      TranscriptFrame.Valid frame) :
    parseColumnQuote (TranscriptFrame.encodeMany
      (frames ++ NativeBabyBearBatchRoot.indexSuffix receipt raw domain count)) = none := by
  cases parsed : parseColumnQuote (TranscriptFrame.encodeMany
    (frames ++ NativeBabyBearBatchRoot.indexSuffix receipt raw domain count)) with
  | none => rfl
  | some quote =>
    obtain ⟨index, indexParsed, read⟩ := Option.bind_eq_some_iff.mp parsed
    unfold NativeIndexInputView.parse at indexParsed
    rw [TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some] at indexParsed
    have spelling := (NativeIndexInputView.readFrames_sound _ index indexParsed).1
    have prior := congrArg (List.drop 2) spelling
    have before : index.before.reverse =
        ⟨1, utf8 "mw batch linear responses", NativeBabyBearColumnChecks.batchResponsesCodec.encode raw⟩ ::
        ⟨5, utf8 "mw batch random linear test", receipt⟩ :: frames.reverse := by
      simpa [NativeIndexInputView.View.frames, NativeBabyBearBatchRoot.indexSuffix, List.reverse_append,
        List.append_assoc] using prior.symm
    have different : utf8 "mw batch linear responses" ≠ utf8 "mw linear responses" := by decide +kernel
    simp [readColumnQuote, before, different] at read


/-- A native BabyBear batch source verifier adds zero single-opening
column keys, including on rejection or suspension. -/
theorem batch_index_output_scope (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : NativeTranscript.Transcript)
    (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (world : World) :
    ∃ key : Input, ∀ input start values,
      Observation.output input start values ∈
        (run (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns) world).run.2 →
      (∃ g, input = (NativeBabyBearBatchRandomLaw.phase g (NativeBabyBearColumnChecks.bindBatchQueries parent
          (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims)).pending.input) ∨
        (∃ consumed, input = NativeReceiptPrefixView.key consumed) ∨
        (∃ g state next,
          (run (NativeBabyBearColumnChecks.batchRandom g fuel (NativeBabyBearColumnChecks.bindBatchQueries parent
            (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims)) world).run.1 =
            .finished state next ∧ input = key ∧
          input = NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses next raw)
            NativeGoldPcsColumns.label parameters.code.blocks parameters.queries) := by
  by_cases admitted : NativeBabyBearColumnChecks.admitCode parameters.code = true
  · cases built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters with
    | none =>
      refine ⟨[], ?_⟩
      intro input start values observed
      simp only [NativeBabyBearColumnChecks.verifyFromParameters, ite_eq_left admitted, built, column_pure_log,
        List.not_mem_nil] at observed
    | some g =>
      let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
      let bound := NativeBabyBearColumnChecks.bindBatchQueries parent context root queries claims
      let collector := NativeBabyBearColumnChecks.batchRandom g fuel bound
      let key := match (run collector world).run.1 with
        | .suspended _ => []
        | .finished _ next => NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses next raw)
          NativeGoldPcsColumns.label parameters.code.blocks parameters.queries
      refine ⟨key, ?_⟩
      intro input start values observed
      have fieldOnly (present : Observation.output input start values ∈ (run collector world).run.2) :
          (∃ geom, input = (NativeBabyBearBatchRandomLaw.phase geom bound).pending.input) ∨
          (∃ consumed, input = NativeReceiptPrefixView.key consumed) := by
        have located := NativeFieldObservationScope.request_output_key NativeFields.babyBearModulus fuel
          (NativePrimeRequest.prepare bound .vector) (utf8 "mw batch random linear test")
          g.randomCount.val world input values start present
        exact located.imp (fun field => ⟨g, field⟩) id
      have claimObserved : Observation.output input start values ∈
          (run (NativeBabyBearColumnChecks.verifyBatchClaims g parameters.width.val parameters.numVariables.val
            parameters.code.messageBlocks.val parameters.leftVariables.val fuel queries claims raw parent context root
            parameters.code.blocks parameters.queries columns) world).run.2 := by
        simpa only [NativeBabyBearColumnChecks.verifyFromParameters, ite_eq_left admitted, built, run,
          ObservationReplay.run_bind, ObservationReplay.hash, WriterT.run_mk, List.singleton_append,
          List.mem_cons, reduceCtorEq, false_or, context] using observed
      cases parsed : NativeBabyBearColumnChecks.interpretBatch parameters.width.val parameters.numVariables.val queries claims with
      | none =>
        simp only [NativeBabyBearColumnChecks.verifyBatchClaims, parsed, column_pure_log, List.not_mem_nil] at claimObserved
      | some checked =>
        by_cases bad : parameters.leftVariables.val > parameters.numVariables.val ∨
            g.randomCount.val ≠ parameters.width.val * g.rows
        · simp only [NativeBabyBearColumnChecks.verifyBatchClaims, parsed, OracleProgram.run_bind, ObservationReplay.run_bind,
            NativeBabyBearColumnChecks.verifyBoundBatch, ite_eq_left bad, column_pure_log, List.append_nil,
            List.not_mem_nil] at claimObserved
        have inner : Observation.output input start values ∈
            (run (NativeBabyBearColumnChecks.verifyBoundBatch g parameters.width.val parameters.numVariables.val
              parameters.code.messageBlocks.val parameters.leftVariables.val fuel queries claims raw parent context root
              parameters.code.blocks parameters.queries columns) world).run.2 := by
          simpa only [NativeBabyBearColumnChecks.verifyBatchClaims, parsed, OracleProgram.run_bind,
            ObservationReplay.run_bind, column_pure_log, List.append_nil] using claimObserved
        simp only [NativeBabyBearColumnChecks.verifyBoundBatch, ite_eq_right bad, parsed,
          OracleProgram.run_bind, ObservationReplay.run_bind] at inner
        change Observation.output input start values ∈ (run collector world).run.2 ++
          (run (match (run collector world).run.1 with
            | .suspended _ => .pure false
            | .finished state next =>
              NativeBabyBearColumnChecks.verifyBatch g parameters.code.messageBlocks.val parameters.leftVariables.val
                checked (state.values.map fun (value : ℕ) => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
                raw next parameters.code.blocks parameters.queries root columns) world).run.2 at inner
        cases finished : (run collector world).run.1 with
        | suspended state =>
          exact (fieldOnly (by simpa only [finished, column_pure_log, List.append_nil] using inner)).imp id Or.inl
        | finished state next =>
          rw [finished, List.mem_append] at inner
          rcases inner with sampled | checkedOutput
          · exact (fieldOnly sampled).imp id Or.inl
          · have index := ClosedByteMachineBabyBearFieldWork.batch_output_key g parameters.code.messageBlocks.val
              parameters.leftVariables.val checked _ raw next parameters.code.blocks parameters.queries root columns
              world input start values checkedOutput
            exact Or.inr (Or.inr ⟨g, state, next, finished, by simpa only [key, finished] using index, index⟩)
  · refine ⟨[], ?_⟩
    intro input start values observed
    simp only [NativeBabyBearColumnChecks.verifyFromParameters, ite_eq_right admitted, column_pure_log,
      List.not_mem_nil] at observed

theorem ColumnKeyBudget.batch (parameters : NativeBabyBearColumnChecks.BatchParameters)
    (fuel : ℕ) (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (parent : NativeTranscript.Transcript)
    (root : Digest) (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (world : World) :
    ColumnKeyBudget
      (NativeBabyBearColumnChecks.verifyFromParameters parameters fuel queries claims raw parent root columns) world 0 := by
  obtain ⟨_, scope⟩ := batch_index_output_scope parameters fuel queries claims raw parent root columns world
  refine ⟨∅, by simp, ?_⟩
  intro input quote start values decoded _ observed
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  rcases scope input start values observed with field | receipt | indexed
  · obtain ⟨g, field⟩ := field
    let fieldFrames := before ++ NativeBabyBearBatchRoot.frame context root queries claims :: NativeBabyBearBatchRoot.randomFrames g
    let last : TranscriptFrame.Frame := ⟨4, utf8 "mw batch random linear test",
      TranscriptFrame.littleEndian 16 NativeFields.babyBearModulus ++
        TranscriptFrame.littleEndian 8 g.randomCount.val⟩
    have splitField : fieldFrames =
        (before ++ [NativeBabyBearBatchRoot.frame context root queries claims,
          SingleOpeningFieldInputView.typedFrame, SingleOpeningFieldInputView.primeFrame]) ++ [last] := by
      simp [fieldFrames, last, NativeBabyBearBatchRoot.randomFrames, SingleOpeningFieldInputView.typedFrame,
        SingleOpeningFieldInputView.primeFrame, List.append_assoc]
    have allValid := NativeBabyBearBatchRoot.receiptIndexFrames_valid g context root queries claims before validBefore
      (batchFits context) raw responseFits parameters.code.blocks parameters.queries world []
    have fieldValid : ∀ entry ∈ fieldFrames, TranscriptFrame.Valid entry :=
      fun entry member => allValid entry (List.mem_append_left _ member)
    obtain ⟨view, viewParsed, _⟩ := Option.bind_eq_some_iff.mp decoded
    rw [field, NativeBabyBearBatchRoot.random_input g context root queries claims parent before encoded,
      show before ++ NativeBabyBearBatchRoot.frame context root queries claims :: NativeBabyBearBatchRoot.randomFrames g =
        fieldFrames from rfl, splitField] at viewParsed
    rw [splitField] at fieldValid
    rw [NativeIndexInputView.parse_none_of_last_kind _ last fieldValid (by change (4 : Fin 9) ≠ 2; decide)] at viewParsed
    contradiction
  · obtain ⟨consumed, rfl⟩ := receipt
    obtain ⟨view, viewParsed, _⟩ := Option.bind_eq_some_iff.mp decoded
    unfold NativeIndexInputView.parse at viewParsed
    rw [show NativeReceiptPrefixView.key consumed = utf8 "HasteBoots consumed field bytes v1" ++ consumed from rfl,
      NativeTranscript.receipt_decode_rejected] at viewParsed
    contradiction
  · obtain ⟨g, state, next, finished, _, index⟩ := indexed
    have spelling := NativeBabyBearBatchRoot.index_spelling_of_finished_random g fuel context root queries claims
      parent before encoded raw parameters.code.blocks parameters.queries world state next finished
    let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
    have valid := NativeBabyBearBatchRoot.receiptIndexFrames_valid g context root queries claims before validBefore
      (batchFits context) raw responseFits parameters.code.blocks parameters.queries world state.phase.consumed
    rw [index, spelling, parseColumnQuote_batch_none _ receipt raw _ _ valid] at decoded
    contradiction

/-- In the helper-then-source order, the native batch verifier inherits
the transcript returned by the helpers without increasing the single-key budget. -/
theorem ColumnKeyBudget.sharedHelpersThenBatch (helper source : BatchParameters) (helperFuel sourceFuel : ℕ)
    (query : RawQuery) (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (NativeBabyBearSingleOpening.Responses × List Column))
    (fits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (sourceQueries : NativeBabyBearColumnChecks.BatchQueries) (sourceClaims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses) (root : Digest) (columns : List Column)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root sourceQueries sourceClaims).message.length <
      TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (parent : Transcript) (framed : NativeTranscriptFraming.Framed parent) (world : World) :
    let tail := fun next => OracleProgram.bind
      (NativeBabyBearColumnChecks.verifyFromParameters source sourceFuel sourceQueries sourceClaims raw next root columns)
      (fun accepted => .pure (if accepted then some () else none))
    ColumnKeyBudget (OracleProgram.bind
      (NativeBabyBearSingleOpening.verifySharedHelpers helper helperFuel query repetitions roots claims openings parent)
      (fun result => result.elim (.pure none) tail)) world repetitions.sum := by
  intro tail
  have covered (next : Transcript) (nextFramed : NativeTranscriptFraming.Framed next) :
      ColumnKeyBudget (tail next) world 0 := by
    obtain ⟨before, encoded, valid⟩ := nextFramed
    exact ColumnKeyBudget.bind _ _ world 0 0
      (ColumnKeyBudget.batch source sourceFuel sourceQueries sourceClaims raw next root columns before encoded valid
        batchFits responseFits world) (ColumnKeyBudget.pure _ world 0)
  exact ColumnKeyBudget.afterSharedHelpers helper helperFuel query repetitions roots claims openings fits parent
    framed world tail 0 covered

def FieldBeforeIndex (profile : Digest) (log : List Observation) : Prop :=
  ∀ position input offset values quote,
    log[position]? = some (.output input offset values) → values ≠ [] →
    parseColumnQuote input = some quote →
    CausalStreamExposure.seen (log.take position) (quote.field.phase profile).pending.input = true

theorem FieldBeforeIndex.of_noIndex (profile : Digest) (log : List Observation)
    (quiet : ∀ input offset values quote, parseColumnQuote input = some quote → values ≠ [] →
      .output input offset values ∉ log) : FieldBeforeIndex profile log := by
  intro position input offset values quote output positive parsed
  exact False.elim (quiet input offset values quote parsed positive (List.mem_of_getElem? output))

theorem FieldBeforeIndex.append {profile : Digest} {first later : List Observation}
    (head : FieldBeforeIndex profile first) (tail : FieldBeforeIndex profile later) :
    FieldBeforeIndex profile (first ++ later) := by
  intro position input offset values quote output positive parsed
  by_cases inside : position < first.length
  · rw [List.getElem?_append_left inside] at output
    rw [List.take_append_of_le_length inside.le]
    exact head position input offset values quote output positive parsed
  · have after := Nat.le_of_not_gt inside
    rw [List.getElem?_append_right after] at output
    have seen := tail (position - first.length) input offset values quote output positive parsed
    simp only [List.take_append, List.take_of_length_le after, CausalStreamExposure.seen,
      List.any_append] at ⊢
    rw [show (later.take (position - first.length)).any (CausalStreamExposure.touches (quote.field.phase profile).pending.input) = true from seen,
      Bool.or_true]

theorem fieldBeforeIndex_of_zero_column_budget {A : Type} (profile : Digest) (program : Program A) (world : World)
    (covered : ColumnKeyBudget program world 0) : FieldBeforeIndex profile (run program world).run.2 := by
  obtain ⟨keys, size, contains⟩ := covered
  have empty : keys = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
  apply FieldBeforeIndex.of_noIndex
  intro input offset values quote parsed positive output
  have member := contains input quote offset values parsed positive output
  rw [empty] at member
  exact Finset.notMem_empty input member

theorem fieldBeforeIndex_bind {A B : Type} (profile : Digest) (first : Program A) (next : A → Program B) (world : World)
    (head : FieldBeforeIndex profile (run first world).run.2)
    (tail : FieldBeforeIndex profile (run (next (run first world).run.1) world).run.2) :
    FieldBeforeIndex profile (run (OracleProgram.bind first next) world).run.2 := by
  rw [OracleProgram.run_bind, ObservationReplay.run_bind]
  exact head.append tail

/-- If every verifier single-opening index read follows its field read, an index
first read with an unseen field key was paid for before handoff. -/
theorem early_read_attacker_owned {A B : Type} (attacker : Program A) (verify : A → Program B)
    (profile : Digest) (world : World) (input : Input) (quote : ColumnQuote) (parsed : parseColumnQuote input = some quote)
    (first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world input)
    (unseen : CausalStreamExposure.seen
      (OracleProgram.runPrefix first.position (OracleProgram.bind attacker verify) world).run.2 (quote.field.phase profile).pending.input = false)
    (verifierOrdered : FieldBeforeIndex profile (run (verify (run attacker world).run.1) world).run.2) :
    CausalStreamExposure.seen (run attacker world).run.2 input = true := by
  let before := (run attacker world).run.2
  let later := (run (verify (run attacker world).run.1) world).run.2
  let values := InputIndexedOracle.bytes world input first.offset first.count
  let entry := Observation.output input first.offset values
  have output : (before ++ later)[first.position]? = some entry := by
    simpa only [before, later, OracleProgram.run_bind, ObservationReplay.run_bind] using first.outputAt
  have positive : values ≠ [] := by
    apply List.ne_nil_of_length_pos
    simpa only [values, InputIndexedOracle.bytes_length] using first.positive
  by_cases early : first.position < before.length
  · rw [List.getElem?_append_left early] at output
    apply List.any_eq_true.mpr
    refine ⟨entry, List.mem_of_getElem? output, ?_⟩
    simpa only [entry, CausalStreamExposure.touches, decide_eq_true_eq, true_and,
      values, InputIndexedOracle.bytes_length] using first.positive
  · have late := Nat.le_of_not_gt early
    rw [List.getElem?_append_right late] at output
    have seen := verifierOrdered (first.position - before.length) input first.offset values quote output positive parsed
    rw [first.history, OracleProgram.run_bind, ObservationReplay.run_bind] at unseen
    change CausalStreamExposure.seen ((before ++ later).take first.position) (quote.field.phase profile).pending.input = false at unseen
    simp only [List.take_append, List.take_of_length_le late, CausalStreamExposure.seen, List.any_append,
      show (later.take (first.position - before.length)).any (CausalStreamExposure.touches (quote.field.phase profile).pending.input) = true from seen,
      Bool.or_true, Bool.true_eq_false] at unseen


/-- An accepted calibrated single opening emits its own positive field
output before any output recognized as its canonical column key. -/
theorem accepted_single_fieldBeforeIndex_of_build (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role)
    (fuel : ℕ) (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true) :
    FieldBeforeIndex parent.profile (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2 := by
  have queryPositive := (NativeBrakedownParameters.build_spec _ _ _ built).basic.2.2.2
  let call := verifyFromParameters parameters fuel query claim raw parent root columns
  let context := InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)
  let bound := bindQuery parent context root query claim
  let g := ClosedByteMachineBabyBearFieldWork.roleGeometry role
  obtain ⟨geometry, checked, state, next, actualBuilt, _, finished, verified, logs⟩ :=
    accepted_origin parameters fuel query claim raw parent root columns world accepted
  have geometryEq : geometry = g := Option.some.inj (actualBuilt.symm.trans built)
  subst geometry
  obtain ⟨before, encoded, validBefore⟩ := framed
  let field := ClosedByteMachineBabyBearFieldWork.singleWireView role context root query claim before
  let fieldKey := (field.phase parent.profile).pending.input
  let indexKey := NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
    parameters.code.blocks parameters.queries
  have parentEq : (⟨TranscriptFrame.encodeMany before, parent.profile⟩ : Transcript) = parent := by
    cases parent
    simp_all
  have boundEq : NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany field.before, parent.profile⟩
      field.data.context field.data.root field.data.query field.data.claimed = bound := by
    change NativeGoldPcsBinding.appendBound ⟨TranscriptFrame.encodeMany before, parent.profile⟩ context root
      (NativeBabyBearBatchRoot.wireQuery query) (NativeBabyBearBatchRoot.wireRow claim) = bound
    rw [parentEq]
    simp only [NativeGoldPcsBinding.appendBound, ← single_queryBytes_wire, bindQuery, bound]
  have phaseEq : fieldKey = (NativePrimeRequest.phase NativeFields.babyBearModulus bound .vector
      NativeBabyBearSingleFieldInput.label g.randomCount).pending.input := by
    change (NativePrimeRequest.phase _ (NativeGoldPcsBinding.appendBound
      ⟨TranscriptFrame.encodeMany field.before, parent.profile⟩
      field.data.context field.data.root field.data.query field.data.claimed) .vector _ g.randomCount).pending.input = _
    rw [boundEq]
  have spelling := phaseEq.symm.trans (NativeBabyBearSingleFieldInput.phase_input field parent.profile)
  have enough := NativeBabyBearBatchRandomLaw.role_receipt_samples NativeGoldBlockCode.description parameters g built role width
  have positive : 0 < field.count.val := by
    change 0 < g.randomCount.val
    omega
  obtain ⟨_, _, _, _, _, _, valid⟩ := NativeBabyBearSingleOpening.verifyResponses_accepted g parameters.width.val
    parameters.code.messageBlocks.val parameters.leftVariables.val checked claim raw _ next parameters.queries
    parameters.code.blocks root columns world verified
  have fieldFrames := ClosedByteMachineBabyBearFieldWork.singleWireView_frames_valid role context root
    query claim before validBefore queryFits
  obtain ⟨_, _, suffixFrames⟩ := receiptFrames_valid parent before encoded validBefore context root query claim queryFits
    raw responseFits g.randomCount parameters.code.blocks parameters.queries world state.phase.consumed
  have frames : ∀ entry ∈ field.frames ++ indexSuffix (NativeTranscript.receipt world state.phase.consumed).run.1
      raw parameters.code.blocks parameters.queries, TranscriptFrame.Valid entry := by
    intro entry member
    rcases List.mem_append.mp member with old | added
    · exact fieldFrames entry old
    · exact suffixFrames entry (List.mem_append_right _ added)
  let receipt := (NativeTranscript.receipt world state.phase.consumed).run.1
  let index : NativeIndexInputView.View := ⟨field.frames ++
    [⟨5, NativeBabyBearSingleFieldInput.label, receipt⟩, ⟨1, utf8 "mw linear responses", responsesCodec.encode raw⟩],
    NativeGoldPcsColumns.label, parameters.code.blocks, parameters.queries⟩
  let decoded : ColumnQuote := ⟨index, field, raw, receipt⟩
  have parsed : parseColumnQuote indexKey = some decoded := by
    change parseColumnQuote (NativePrequeryIndexLaw.requestInput (bindResponses next raw) NativeGoldPcsColumns.label
      parameters.code.blocks parameters.queries) = _
    rw [index_spelling g fuel bound _ spelling raw parameters.code.blocks parameters.queries world state next finished]
    exact parseColumnQuote_native field parent.profile positive receipt raw parameters.code.blocks parameters.queries valid frames
  have apart : fieldKey ≠ indexKey := (parseColumnQuote_field parsed parent.profile).1
  obtain ⟨later, collectorLog⟩ := NativeBabyBearBatchRoot.finished_random_first_output_at_label g fuel bound
    NativeBabyBearSingleFieldInput.label world state next (by omega) finished
  change (run (random g fuel bound) world).run.2 = _ at collectorLog
  change (run call world).run.2 = .hash _ _ :: ((run (random g fuel bound) world).run.2 ++ _) at logs
  have responseLog : (run (verifyResponses g parameters.width.val parameters.code.messageBlocks.val
      parameters.leftVariables.val checked claim raw
      (state.values.map fun value : ℕ => NativeFieldRepresentation.babyOfValue (value : NativeFields.BabyBear))
      next parameters.queries parameters.code.blocks root columns) world).run.2.Sublist (run call world).run.2 := by
    rw [logs]
    exact (List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)
  rw [collectorLog, ← phaseEq] at logs
  intro position input offset values quote output nonempty parsedInput
  have inputIsIndex : input = indexKey := by
    obtain ⟨keys, size, covers⟩ := ColumnKeyBudget.single parameters fuel query claim raw parent root columns
      ⟨before, encoded, validBefore⟩ queryFits world
    have inKeys := covers input quote offset values parsedInput nonempty (List.mem_of_getElem? output)
    obtain ⟨first⟩ := response_index_first_read g parameters.width.val parameters.code.messageBlocks.val
      parameters.leftVariables.val checked claim raw _ next parameters.code.blocks parameters.queries root columns
      call world (by omega) verified responseLog
    have indexIn := covers indexKey decoded first.offset (InputIndexedOracle.bytes world indexKey first.offset first.count)
      parsed (List.ne_nil_of_length_pos (by simpa only [InputIndexedOracle.bytes_length] using first.positive))
      (List.mem_of_getElem? first.outputAt)
    exact Finset.card_le_one.mp size input inKeys indexKey indexIn
  subst input
  have same := Option.some.inj (parsedInput.symm.trans parsed)
  subst quote
  change CausalStreamExposure.seen ((run call world).run.2.take position) fieldKey = true
  have afterField : 2 < position := by
    rw [logs] at output
    by_contra! early
    have options : position = 0 ∨ position = 1 ∨ position = 2 := by omega
    rcases options with rfl | rfl | rfl
    · simp at output
    · simp at output
    · exact apart (Observation.output.inj (Option.some.inj output)).1
  let entry := Observation.output fieldKey 0 (InputIndexedOracle.bytes world fieldKey 0 4)
  have inPrefix : ((run call world).run.2.take position)[2]? = some entry := by
    rw [List.getElem?_take_of_lt afterField, logs]
    rfl
  exact List.any_eq_true.mpr ⟨entry, List.mem_of_getElem? inPrefix, by
    simp [entry, CausalStreamExposure.touches, InputIndexedOracle.bytes_length]⟩

-- Retain the named quota argument used by the 544-draw API.
set_option linter.unusedVariables false in
theorem accepted_single_fieldBeforeIndex (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role)
    (fuel : ℕ) (query : RawQuery) (claim : Row) (raw : NativeBabyBearSingleOpening.Responses)
    (parent : Transcript) (root : Digest) (columns : List Column) (world : World)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (quota : 544 ≤ parameters.queries.val)
    (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (responseFits : (responsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (accepted : (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.1 = true) :
    FieldBeforeIndex parent.profile (run (verifyFromParameters parameters fuel query claim raw parent root columns) world).run.2 :=
  accepted_single_fieldBeforeIndex_of_build parameters role fuel query claim raw parent root columns world built width framed queryFits responseFits accepted

/-- Successful helper calls preserve the single-opening ordering
invariant as the loop advances its transcript. -/
theorem accepted_helperLoop_fieldBeforeIndex_of_build (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role)
    (fuel : ℕ) (query : RawQuery) (items : List NativeBabyBearSingleOpening.HelperOpening)
    (parent next : Transcript) (world : World)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query items parent) world).run.1 =
      some next) :
    FieldBeforeIndex parent.profile
      (run (NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query items parent) world).run.2 := by
  induction items generalizing parent with
  | nil => exact FieldBeforeIndex.of_noIndex parent.profile [] (by simp)
  | cons item rest ih =>
    let first := NativeBabyBearSingleOpening.verifyFromParametersTranscript parameters fuel query item.claim
      item.responses parent item.root item.columns
    let tail : Option Transcript → Program (Option Transcript) := fun result => match result with
      | none => .pure none
      | some current => NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query rest current
    change (run (OracleProgram.bind first tail) world).run.1 = some next at accepted
    rw [OracleProgram.run_bind, ObservationReplay.run_bind] at accepted
    cases result : (run first world).run.1 with
    | none => rw [result] at accepted; contradiction
    | some current =>
      rw [result] at accepted
      obtain ⟨queryFits, responseFits⟩ := fits item List.mem_cons_self
      have original := NativeBabyBearSingleOpening.verifyFromParametersTranscript_run parameters fuel query
        item.claim item.responses parent item.root item.columns world
      change _ = ((run first world).run.1.isSome, (run first world).run.2) at original
      have checked : (run (verifyFromParameters parameters fuel query item.claim item.responses parent
        item.root item.columns) world).run.1 = true := by
        rw [original, result]
        rfl
      have head := accepted_single_fieldBeforeIndex_of_build parameters role fuel query item.claim item.responses parent
        item.root item.columns world built width framed queryFits responseFits checked
      rw [original] at head
      have extended := NativeBabyBearSingleOpening.verifyFromParametersTranscript_extends parameters fuel query
        item.claim item.responses parent item.root item.columns world current queryFits responseFits result
      have orderedTail := ih current (NativeTranscriptFraming.of_extension framed extended)
        (fun found member => fits found (List.mem_cons_of_mem _ member)) accepted
      obtain ⟨_, _, _, profileEq⟩ := extended
      rw [profileEq] at orderedTail
      change FieldBeforeIndex parent.profile (run (OracleProgram.bind first tail) world).run.2
      apply fieldBeforeIndex_bind parent.profile first tail world head
      rw [result]
      exact orderedTail

-- Retain the named quota argument used by the 544-draw API.
set_option linter.unusedVariables false in
theorem accepted_helperLoop_fieldBeforeIndex (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role)
    (fuel : ℕ) (query : RawQuery) (items : List NativeBabyBearSingleOpening.HelperOpening)
    (parent next : Transcript) (world : World)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (quota : 544 ≤ parameters.queries.val) (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query items parent) world).run.1 =
      some next) :
    FieldBeforeIndex parent.profile
      (run (NativeBabyBearSingleOpening.verifyHelperLoop parameters fuel query items parent) world).run.2 :=
  accepted_helperLoop_fieldBeforeIndex_of_build parameters role fuel query items parent next world built width framed fits accepted

theorem accepted_sharedHelpers_fieldBeforeIndex_of_build (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role)
    (fuel : ℕ) (query : RawQuery) (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (NativeBabyBearSingleOpening.Responses × List Column))
    (parent next : Transcript) (world : World)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims
      openings parent) world).run.1 = some next) :
    FieldBeforeIndex parent.profile
      (run (NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims
        openings parent) world).run.2 := by
  unfold NativeBabyBearSingleOpening.verifySharedHelpers at accepted ⊢
  split at accepted
  · contradiction
  next items decoded =>
    exact accepted_helperLoop_fieldBeforeIndex_of_build parameters role fuel query items parent next world
      built width framed (fits items decoded) accepted

-- Retain the named quota argument used by the 544-draw API.
set_option linter.unusedVariables false in
theorem accepted_sharedHelpers_fieldBeforeIndex (parameters : BatchParameters) (role : NativeBrakedownCalibration.Role)
    (fuel : ℕ) (query : RawQuery) (repetitions : List ℕ) (roots : List Digest) (claims : List Row)
    (openings : List (NativeBabyBearSingleOpening.Responses × List Column))
    (parent next : Transcript) (world : World)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (quota : 544 ≤ parameters.queries.val) (framed : NativeTranscriptFraming.Framed parent)
    (fits : ∀ items, NativeBabyBearSingleOpening.checkedHelperItems repetitions roots claims openings = some items →
      ∀ item ∈ items, (queryBytes item.root query item.claim).length < TranscriptFrame.lengthLimit ∧
        (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit)
    (accepted : (run (NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims
      openings parent) world).run.1 = some next) :
    FieldBeforeIndex parent.profile
      (run (NativeBabyBearSingleOpening.verifySharedHelpers parameters fuel query repetitions roots claims
        openings parent) world).run.2 :=
  accepted_sharedHelpers_fieldBeforeIndex_of_build parameters role fuel query repetitions roots claims openings parent next world built width framed fits accepted

theorem ordered_early_receipt_le_work {A : Type} (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (verify : State → Program A) (profile : Digest) :
    law {world | ∃ fuel input quote,
      let attacker := take code publicData fuel (initialise code privateData)
      let composed := OracleProgram.bind attacker verify
      ∃ first : ProgramFirstStreamRead.First composed world input,
        parseColumnQuote input = some quote ∧
        CausalStreamExposure.seen (OracleProgram.runPrefix first.position composed world).run.2 (quote.field.phase profile).pending.input = false ∧
        FieldBeforeIndex profile (run (verify (run attacker world).run.1) world).run.2 ∧
        NativeBabyBearBatchRoot.receiptQuoteEvent
          (selectReceiptQuote OracleProgramMachine.step profile)
          (OracleProgram.runPrefix first.position composed world).run world} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  refine (measure_mono ?_).trans
    (handoff_receipt_le_work code publicData privateData verify profile)
  rintro world ⟨fuel, input, quote, first, parsed, unseen, ordered, receipt⟩
  let attacker := take code publicData fuel (initialise code privateData)
  have touched := early_read_attacker_owned attacker verify profile world input quote
    parsed first unseen ordered
  refine ⟨fuel, input, first, ?_, receipt⟩
  simpa only [ClosedByteMachineGoldRisk.history_run, ClosedByteMachineGoldRisk.packet, attacker] using touched

/-- Joint bound for the early receipt and the two later final-helper events of a single native opening. -/
theorem final_helper_adaptive_receipt_field_or_index_lifetime (dummy : Digest) (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (parameters : BatchParameters) (verifyFuel : ℕ) (query : State → RawQuery) (claim : State → Row)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : State → Transcript) (profile : Digest)
    (root : State → Digest) (columns : State → List Column) (framed : ∀ s, NativeTranscriptFraming.Framed (parent s))
    (queryFits : ∀ s, (queryBytes (root s) (query s) (claim s)).length < TranscriptFrame.lengthLimit)
    (profiles : ∀ s, (parent s).profile = profile)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear .finalHelper)
    (responsesFit : ∀ s, (responsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit) :
    let verify := fun state => verifyFromParameters parameters verifyFuel (query state) (claim state) (raw state) (parent state) (root state) (columns state)
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    let fields := {world | ∃ position, (selectFinalHelperField profile dummy
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)}
    let indices := {world | ∃ position, (selectFinalAlternative profile .finalHelper
      (prepareFinalHelperAlternative profile dummy) (OracleProgram.runPrefix position program world).run).elim False
      (fun test => test.passes world)}
    let receipts := {world | (run program world).run.1 = true ∧
      ∃ input quote, ∃ first : ProgramFirstStreamRead.First program world input,
        parseColumnQuote input = some quote ∧
        CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
          (quote.field.phase profile).pending.input = false ∧
        NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step profile)
          (OracleProgram.runPrefix first.position program world).run world}
    law (receipts ∪ (fields ∪ indices)) ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData +
      (1 / (2 : ENNReal)^153 + 1 / (2 : ENNReal)^139) *
      (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  intro verify program fields indices receipts
  apply (measure_union_le receipts (fields ∪ indices)).trans
  refine add_le_add ?_ ((measure_union_le fields indices).trans ?_)
  swap
  · rw [add_mul]
    apply add_le_add (final_helper_adaptive_field_lifetime code publicData privateData fuel parameters verifyFuel
      query claim raw parent profile dummy root columns framed queryFits responsesFit)
    simpa only [Nat.cast_one] using final_alternative_lifetime_of_column_budget 139 code publicData privateData fuel verify
      profile .finalHelper (prepareFinalHelperAlternative profile dummy) 1
      (fun s world => ColumnKeyBudget.single parameters verifyFuel (query s) (claim s) (raw s) (parent s) (root s)
        (columns s) (framed s) (queryFits s) world)
  apply (measure_mono ?_).trans (ordered_early_receipt_le_work code publicData privateData verify profile)
  rintro world ⟨accepted, input, quote, first, parsed, unseen, receipt⟩
  let state := (run (take code publicData fuel (initialise code privateData)) world).run.1
  have success : (run (verify state) world).run.1 = true := by
    simpa only [program, OracleProgram.run_bind, ObservationReplay.run_bind, state] using accepted
  have ordered := accepted_single_fieldBeforeIndex_of_build parameters .finalHelper verifyFuel (query state) (claim state) (raw state)
    (parent state) (root state) (columns state) world built width (framed state) (queryFits state) (responsesFit state) success
  rw [profiles state] at ordered
  exact ⟨fuel, input, quote, first, parsed, unseen, ordered, receipt⟩

theorem final_helper_receipt_field_or_index_lifetime (dummy : Digest) (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (fuel : ℕ)
    (parameters : BatchParameters) (verifyFuel : ℕ) (query : RawQuery) (claim : Row)
    (raw : State → NativeBabyBearSingleOpening.Responses) (parent : Transcript)
    (root : Digest) (columns : State → List Column) (framed : NativeTranscriptFraming.Framed parent)
    (queryFits : (queryBytes root query claim).length < TranscriptFrame.lengthLimit)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry .finalHelper))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear .finalHelper)
    (responsesFit : ∀ s, (responsesCodec.encode (raw s)).length < TranscriptFrame.lengthLimit) :
    let verify := fun state => verifyFromParameters parameters verifyFuel query claim (raw state) parent root (columns state)
    let program := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
    let fields := {world | ∃ position, (selectFinalHelperField parent.profile dummy
      (OracleProgram.runPrefix position program world).run).elim False (fun test => test.passes world)}
    let indices := {world | ∃ position, (selectFinalAlternative parent.profile .finalHelper
      (prepareFinalHelperAlternative parent.profile dummy) (OracleProgram.runPrefix position program world).run).elim False
      (fun test => test.passes world)}
    let receipts := {world | (run program world).run.1 = true ∧
      ∃ input quote, ∃ first : ProgramFirstStreamRead.First program world input,
        parseColumnQuote input = some quote ∧
        CausalStreamExposure.seen (OracleProgram.runPrefix first.position program world).run.2
          (quote.field.phase parent.profile).pending.input = false ∧
        NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step parent.profile)
          (OracleProgram.runPrefix first.position program world).run world}
    law (receipts ∪ (fields ∪ indices)) ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData +
      (1 / (2 : ENNReal)^153 + 1 / (2 : ENNReal)^139) *
      (ClosedByteMachineWork.expectedWork code publicData privateData + 1) := by
  exact final_helper_adaptive_receipt_field_or_index_lifetime dummy code publicData privateData fuel parameters verifyFuel
    (fun _ => query) (fun _ => claim) raw (fun _ => parent) parent.profile (fun _ => root) columns (fun _ => framed)
    (fun _ => queryFits) (fun _ => rfl) built width responsesFit

/-- An accepted helper stage pays for an index quote made before its field
input is seen, uniformly across all attacker fuels. -/
theorem sharedHelpers_early_receipt_le_work (code : List Instruction)
    (publicData : Input) (privateData : Tape → Input) (parameters : BatchParameters)
    (role : NativeBrakedownCalibration.Role) (helperFuel : ℕ) (query : State → RawQuery)
    (repetitions : State → List ℕ) (roots : State → List Digest) (claims : State → List Row)
    (openings : State → List (NativeBabyBearSingleOpening.Responses × List Column))
    (parent : State → Transcript) (profile : Digest)
    (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters =
      some (ClosedByteMachineBabyBearFieldWork.roleGeometry role))
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (framed : ∀ s, NativeTranscriptFraming.Framed (parent s))
    (profiles : ∀ s, (parent s).profile = profile)
    (fits : ∀ s items, NativeBabyBearSingleOpening.checkedHelperItems (repetitions s) (roots s) (claims s)
      (openings s) = some items → ∀ item ∈ items,
      (queryBytes item.root (query s) item.claim).length < TranscriptFrame.lengthLimit ∧
      (responsesCodec.encode item.responses).length < TranscriptFrame.lengthLimit) :
    let verify := fun s => NativeBabyBearSingleOpening.verifySharedHelpers parameters helperFuel (query s)
      (repetitions s) (roots s) (claims s) (openings s) (parent s)
    law {world | ∃ fuel input quote,
      let attacker := take code publicData fuel (initialise code privateData)
      let composed := OracleProgram.bind attacker verify
      ∃ first : ProgramFirstStreamRead.First composed world input,
        parseColumnQuote input = some quote ∧
        CausalStreamExposure.seen (OracleProgram.runPrefix first.position composed world).run.2
          (quote.field.phase profile).pending.input = false ∧
        (run (verify (run attacker world).run.1) world).run.1.isSome = true ∧
        NativeBabyBearBatchRoot.receiptQuoteEvent (selectReceiptQuote OracleProgramMachine.step profile)
          (OracleProgram.runPrefix first.position composed world).run world} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  intro verify
  refine (measure_mono ?_).trans (ordered_early_receipt_le_work code publicData privateData verify profile)
  rintro world ⟨fuel, input, quote, first, parsed, unseen, accepted, receipt⟩
  let s := (run (take code publicData fuel (initialise code privateData)) world).run.1
  obtain ⟨next, result⟩ := Option.isSome_iff_exists.mp accepted
  have ordered := accepted_sharedHelpers_fieldBeforeIndex_of_build parameters role helperFuel (query s)
    (repetitions s) (roots s) (claims s) (openings s) (parent s) next world built width (framed s) (fits s) result
  rw [profiles] at ordered
  exact ⟨fuel, input, quote, first, parsed, unseen, ordered, receipt⟩

end FormalProof4FHE.HasteBoots.NativeBabyBearSingleIndexCut
