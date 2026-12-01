module

public import FormalProof4FHE.HasteBoots.NativeBabyBearBatchRoot
public import FormalProof4FHE.HasteBoots.ClosedByteMachineLogWork
public import FormalProof4FHE.HasteBoots.ClosedByteMachineLineage

@[expose] public section

namespace FormalProof4FHE.HasteBoots.ClosedByteMachineBabyBearReceiptWork

open InputIndexedOracle (Input World law)
open ClosedByteMachine (Instruction State Tape initialise take tickCost)
open ClosedByteMachineRequest (command)
open ClosedByteMachineGoldRisk (Packet packet history history_run history_replay)
open NativeBabyBearBatchRoot (ReceiptQuote selectReceiptQuote receiptQuoteEvent)
open MeasureTheory ProbabilityTheory

/-- Early BabyBear receipt matches at first reads on closed byte-machine
prefixes are paid by the actual instruction work accumulated by the machine. -/
theorem lifetime_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (candidate : Packet → Option ReceiptQuote)
    (decode : Input → Option (Input × Input) := NativeBabyBearBatchRoot.fieldReceiptQuote) :
    law {world | ∃ fuel, receiptQuoteEvent (fun old => selectReceiptQuote (command code publicData) candidate old decode)
      (history code publicData privateData fuel world).run world} ≤
        (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  let select old := selectReceiptQuote (command code publicData) candidate old decode
  let cost := Sum.elim (tickCost code publicData) (tickCost code publicData)
  have bounded := NativeBabyBearBatchRoot.receiptQuote_lifetime_le_work
    (history code publicData privateData) (history_replay code publicData privateData) select
    (Sum.elim State.work State.work) cost (ClosedByteMachineWork.lifetimeWork code publicData privateData)
    (ClosedByteMachineWork.lifetimeWork_measurable code publicData privateData) (2^144) (by positivity)
  refine (bounded ?_ ?_ ?_ ?_).trans
    (mul_le_mul' NativeBabyBearBatchRoot.receiptQuoteRate_at_144 le_rfl)
  · intro fuel world
    rw [history_run]
    exact le_iSup (fun n => ClosedByteMachineWork.prefixWork code publicData privateData n world) fuel
  · intro fuel world
    rw [history_run]
    exact ClosedByteMachineLogWork.log_le_work code publicData fuel (initialise code privateData) world
  · rintro ⟨state | state, log⟩ view selected
    · cases stopped : state.stopped with
      | none => exact Nat.succ_le_of_lt (ClosedByteMachine.tickCost_pos code publicData state stopped)
      | some stop =>
        simp [select, selectReceiptQuote, CausalStreamExposure.firstRead, CausalSeedExposure.request,
          command, stopped] at selected
    · simp [select, selectReceiptQuote, CausalStreamExposure.firstRead, CausalSeedExposure.request] at selected
  · intro world
    simpa only [history_run, cost, packet, Sum.elim_inl] using
      ClosedByteMachineWork.stepCost_tsum_le code publicData privateData world

/-- The machine selects the quote from the first-read bytes using the
trusted batch geometry and transcript profile. -/
theorem decoded_lifetime_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (g : NativeBrakedownParameters.Geometry)
    (profile : NativeRootMessage.Digest) (enough : 9 ≤ g.randomCount.val) :
    law {world | ∃ fuel, receiptQuoteEvent
      (NativeBabyBearBatchRoot.selectDecodedReceiptQuote (command code publicData) g profile enough)
      (history code publicData privateData fuel world).run world} ≤
        (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData :=
  lifetime_le_work code publicData privateData (fun old =>
    (CausalStreamExposure.firstRead (command code publicData) old).bind
      (NativeBabyBearBatchRoot.decodeReceiptQuote g profile enough))

/-- The receipt count is recovered at the first read. The same lifetime
bound covers all BabyBear batch widths and geometries under this profile. -/
theorem all_counts_lifetime_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (profile : NativeRootMessage.Digest) :
    law {world | ∃ fuel, receiptQuoteEvent
      (NativeBabyBearBatchRoot.selectAnyReceiptQuote (command code publicData) profile)
      (history code publicData privateData fuel world).run world} ≤
        (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData :=
  lifetime_le_work code publicData privateData (fun old =>
    (CausalStreamExposure.firstRead (command code publicData) old).bind
      (NativeBabyBearBatchRoot.decodeAnyReceiptQuote profile))

/-- A first read in the closed attacker trace has the same preceding
observations in the composed oracle trace and its instruction packet. -/
theorem firstRead_at_attacker_prefix {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : State → OracleProgram.Program A)
    (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world input)
    (touched : CausalStreamExposure.seen (history code publicData privateData fuel world).run.2 input = true) :
    ∃ index < fuel,
      CausalStreamExposure.firstRead (command code publicData)
        (history code publicData privateData index world).run = some input ∧
      (history code publicData privateData index world).run.2 =
        (OracleProgram.runPrefix first.position
          (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world).run.2 := by
  let attacker := take code publicData fuel (initialise code privateData)
  let composed := OracleProgram.bind attacker verify
  let old := (OracleProgram.runPrefix first.position composed world).run
  let log := (OracleProgram.run composed world).run.2
  obtain ⟨index, bounded, selected, recovered, _⟩ :=
    ClosedByteMachineLineage.coverage code publicData privateData fuel world input touched
  have splitLog : log = (history code publicData privateData fuel world).run.2 ++
      (OracleProgram.run (verify (OracleProgram.run attacker world).run.1) world).run.2 := by
    simp only [log, composed, OracleProgram.run_bind, ObservationReplay.run_bind, history_run, packet, attacker]
  have recoveredMachine := CausalFirstStreamPrefix.recover_append input
    (history code publicData privateData fuel world).run.2
    (OracleProgram.run (verify (OracleProgram.run attacker world).run.1) world).run.2 _ recovered
  rw [← splitLog] at recoveredMachine
  have inside : first.position < log.length := (List.getElem?_eq_some_iff.mp first.outputAt).1
  have atPosition := (List.getElem?_eq_some_iff.mp first.outputAt).2
  have split := List.take_append_drop first.position log
  rw [List.drop_eq_getElem_cons inside, atPosition, ← first.history] at split
  have hit : CausalStreamExposure.touches input
      (.output input first.offset (InputIndexedOracle.bytes world input first.offset first.count)) = true := by
    simpa only [CausalStreamExposure.touches, decide_eq_true_eq, true_and, InputIndexedOracle.bytes_length] using first.positive
  have recoveredProgram : CausalFirstStreamPrefix.recover input log = some old.2 := by
    rw [← split]
    exact CausalFirstStreamPrefix.recover_at input _ _ _ first.fresh hit
  have sameLog := Option.some.inj (recoveredMachine.symm.trans recoveredProgram)
  exact ⟨index, bounded, selected, sameLog⟩

/-- Transfer an early receipt witness from a composed execution to the
instruction packet that paid for its first index read. -/
theorem receiptEvent_at_attacker_prefix {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : State → OracleProgram.Program A)
    (profile : NativeRootMessage.Digest) (world : World) (input : Input)
    (first : ProgramFirstStreamRead.First
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world input)
    (touched : CausalStreamExposure.seen (history code publicData privateData fuel world).run.2 input = true)
    (receipt : receiptQuoteEvent (NativeBabyBearBatchRoot.selectAnyReceiptQuote OracleProgramMachine.step profile)
      (OracleProgram.runPrefix first.position
        (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world).run world) :
    ∃ index < fuel, receiptQuoteEvent (NativeBabyBearBatchRoot.selectAnyReceiptQuote (command code publicData) profile)
      (history code publicData privateData index world).run world := by
  obtain ⟨index, bounded, selected, sameLog⟩ :=
    firstRead_at_attacker_prefix code publicData privateData fuel verify world input first touched
  refine ⟨index, bounded, ?_⟩
  have original := first.selected
  simp only [receiptQuoteEvent, NativeBabyBearBatchRoot.selectAnyReceiptQuote, selectReceiptQuote,
    selected, original, Option.bind_eq_bind, Option.bind_some, sameLog] at receipt ⊢
  exact receipt

/-- The early-receipt case in a composed execution is paid by the closed
attacker's expected work whenever the index key was read before handoff. -/
theorem handoff_receipt_le_work {A : Type} (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (verify : State → OracleProgram.Program A)
    (profile : NativeRootMessage.Digest) :
    law {world | ∃ fuel input,
      let composed := OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify
      ∃ first : ProgramFirstStreamRead.First composed world input,
      CausalStreamExposure.seen (history code publicData privateData fuel world).run.2 input = true ∧
      receiptQuoteEvent (NativeBabyBearBatchRoot.selectAnyReceiptQuote OracleProgramMachine.step profile)
        (OracleProgram.runPrefix first.position composed world).run world} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  refine (measure_mono ?_).trans (all_counts_lifetime_le_work code publicData privateData profile)
  rintro world ⟨fuel, input, first, touched, receipt⟩
  obtain ⟨index, _, event⟩ := receiptEvent_at_attacker_prefix code publicData privateData fuel verify
    profile world input first touched receipt
  exact ⟨index, event⟩

/-- The accepted native call supplies the early-receipt event to the priced
attacker trace. The known first-read witness identifies the same cut as
the one recovered from the accepted call. -/
theorem accepted_early_receipt_at_attacker_prefix (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (fuel : ℕ) (verify : State → OracleProgram.Program Bool) (world : World)
    (parameters : NativeBabyBearColumnChecks.BatchParameters) (collectorFuel : ℕ)
    (role : NativeBrakedownCalibration.Role)
    (width : parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role)
    (queries : NativeBabyBearColumnChecks.BatchQueries) (claims : NativeBabyBearColumnChecks.BatchClaims)
    (raw : NativeBabyBearColumnChecks.RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column)
    (before : List TranscriptFrame.Frame) (encoded : parent.input = TranscriptFrame.encodeMany before)
    (validBefore : ∀ entry ∈ before, TranscriptFrame.Valid entry)
    (batchFits : ∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length < TranscriptFrame.lengthLimit)
    (responseFits : (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit)
    (g : NativeBrakedownParameters.Geometry) (built : NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g)
    (state : NativeFieldVector.State) (next : NativeTranscript.Transcript)
    (finished : (OracleProgram.run (NativeBabyBearColumnChecks.batchRandom g collectorFuel
      (NativeBabyBearColumnChecks.bindBatchQueries parent
        (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims)) world).run.1 =
          .finished state next)
    (actual : verify (OracleProgram.run (take code publicData fuel (initialise code privateData)) world).run.1 =
      NativeBabyBearColumnChecks.verifyFromParameters parameters collectorFuel queries claims raw parent root columns)
    (accepted : (OracleProgram.run
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world).run.1 = true)
    (first : ProgramFirstStreamRead.First
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world
      (NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses next raw)
        NativeGoldPcsColumns.label parameters.code.blocks parameters.queries))
    (unseen : CausalStreamExposure.seen (OracleProgram.runPrefix first.position
      (OracleProgram.bind (take code publicData fuel (initialise code privateData)) verify) world).run.2
      (NativeBabyBearBatchRandomLaw.phase g (NativeBabyBearColumnChecks.bindBatchQueries parent
        (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims)).pending.input = false) :
    ∃ index < fuel, receiptQuoteEvent
      (NativeBabyBearBatchRoot.selectAnyReceiptQuote (command code publicData) parent.profile)
      (history code publicData privateData index world).run world := by
  obtain ⟨actualGeometry, actualState, actualNext, actualBuilt, sampled, read, casesRead⟩ :=
    NativeBabyBearBatchRoot.verifyFromParameters_early_at_handoff
      (take code publicData fuel (initialise code privateData)) verify world parameters collectorFuel role width
      queries claims raw parent root columns before encoded validBefore batchFits responseFits actual accepted
  have sameGeometry := Option.some.inj (actualBuilt.symm.trans built)
  subst actualGeometry
  have sameNext := NativeFieldVector.Status.finished.inj (sampled.symm.trans finished) |>.2
  subst actualNext
  have samePosition := first.position_unique read
  rw [samePosition] at unseen
  rcases casesRead with already | ⟨touched, receipt⟩
  · rw [unseen] at already
    contradiction
  · apply receiptEvent_at_attacker_prefix code publicData privateData fuel verify parent.profile world _ read
    · rwa [history_run]
    · exact receipt

/-- The early-index branch of a native BabyBear call at handoff. Call data
may depend on the returned attacker state. -/
def acceptedEarly {A : Type} (attacker : OracleProgram.Program A) (verify : A → OracleProgram.Program Bool)
    (profile : NativeRootMessage.Digest) (world : World) : Prop :=
  (OracleProgram.run (OracleProgram.bind attacker verify) world).run.1 = true ∧
  ∃ (parameters : NativeBabyBearColumnChecks.BatchParameters) (collectorFuel : ℕ)
    (role : NativeBrakedownCalibration.Role) (queries : NativeBabyBearColumnChecks.BatchQueries)
    (claims : NativeBabyBearColumnChecks.BatchClaims) (raw : NativeBabyBearColumnChecks.RawBatchResponses)
    (parent : NativeTranscript.Transcript) (root : NativeRootMessage.Digest)
    (columns : List NativeBabyBearColumnAuthentication.Column) (before : List TranscriptFrame.Frame),
    parameters.width.val = NativeBrakedownCalibration.testWidth .babyBear role ∧
    parent.profile = profile ∧
    parent.input = TranscriptFrame.encodeMany before ∧
    (∀ entry ∈ before, TranscriptFrame.Valid entry) ∧
    (∀ context, (NativeBabyBearBatchRoot.frame context root queries claims).message.length < TranscriptFrame.lengthLimit) ∧
    (NativeBabyBearColumnChecks.batchResponsesCodec.encode raw).length < TranscriptFrame.lengthLimit ∧
    verify (OracleProgram.run attacker world).run.1 =
      NativeBabyBearColumnChecks.verifyFromParameters parameters collectorFuel queries claims raw parent root columns ∧
    ∃ (g : NativeBrakedownParameters.Geometry) (state : NativeFieldVector.State) (next : NativeTranscript.Transcript),
      NativeBrakedownParameters.build NativeGoldBlockCode.description parameters = some g ∧
      let bound := NativeBabyBearColumnChecks.bindBatchQueries parent
        (InputIndexedOracle.sha512 world (NativeBabyBearColumnChecks.contextInput parameters)) root queries claims
      (OracleProgram.run (NativeBabyBearColumnChecks.batchRandom g collectorFuel bound) world).run.1 =
        .finished state next ∧
      ∃ first : ProgramFirstStreamRead.First (OracleProgram.bind attacker verify) world
        (NativePrequeryIndexLaw.requestInput (NativeBabyBearColumnChecks.bindBatchResponses next raw)
          NativeGoldPcsColumns.label parameters.code.blocks parameters.queries),
        CausalStreamExposure.seen
          (OracleProgram.runPrefix first.position (OracleProgram.bind attacker verify) world).run.2
          (NativeBabyBearBatchRandomLaw.phase g bound).pending.input = false

/-- The accepted early-index branch is priced by attacker work even when
the native call arguments vary and the handoff fuel is unrestricted. -/
theorem accepted_early_lifetime_le_work (code : List Instruction) (publicData : Input)
    (privateData : Tape → Input) (verify : State → OracleProgram.Program Bool) (profile : NativeRootMessage.Digest) :
    law {world | ∃ fuel, acceptedEarly (take code publicData fuel (initialise code privateData)) verify profile world} ≤
      (1 / (2 : ENNReal)^142) * ClosedByteMachineWork.expectedWork code publicData privateData := by
  refine (measure_mono ?_).trans (all_counts_lifetime_le_work code publicData privateData profile)
  rintro world ⟨fuel, accepted, parameters, collectorFuel, role, queries, claims, raw, parent, root, columns, before,
    width, profileEq, encoded, validBefore, batchFits, responseFits, actual, g, state, next, built, finished, first, unseen⟩
  obtain ⟨index, _, event⟩ := accepted_early_receipt_at_attacker_prefix code publicData privateData fuel verify world
    parameters collectorFuel role width queries claims raw parent root columns before encoded validBefore batchFits
    responseFits g built state next finished actual accepted first unseen
  exact ⟨index, profileEq ▸ event⟩

end FormalProof4FHE.HasteBoots.ClosedByteMachineBabyBearReceiptWork
