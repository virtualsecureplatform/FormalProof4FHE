module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant
public import FormalProof4FHE.HasteBoots.ReceiptSequence
import all FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
import all Init.Data.String.Defs
@[expose] public section

/-! Every actual single ZeroCheck analysis prefix preserves valid framing.
The first gate supplies the first-message domain; successful tail binding
supplies the actual rest-row domains. Partial field collection retains its
own valid pending transcript across retries and suspension. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Ready Request Draw)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeTranscript (Transcript utf8)
open NativeTranscriptExtension (Extends StateExtends StatusExtends)
open InputIndexedOracle (World)
noncomputable section

private def DrawsExtend (base : Transcript) (machine : Machine) : Prop :=
  ∀ draw ∈ machine.inner.draws, StateExtends base draw.coefficients

private def Valid (base : Transcript) (proof : Instance) (machine : Machine) : Prop :=
  Extends base machine.inner.state.transcript ∧
    (machine.tailBound = true → ∀ row ∈ proof.rest.val,
      (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit) ∧
    (match machine.inner.control with
    | .sampling _ field =>
      StateExtends base field ∧ StateExtends machine.inner.state.transcript field
    | _ => True) ∧ DrawsExtend base machine

private def PreparedValid (base current : Transcript) (proof : Instance) : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => Extends current stopped.inner.state.transcript ∧ Valid base proof stopped
  | .inr (bound,request) =>
    Extends current bound.inner.state.transcript ∧ Extends base bound.inner.state.transcript ∧
      (bound.tailBound = true → ∀ row ∈ proof.rest.val,
        (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit) ∧
      Extends base request.before ∧ request.label.length < TranscriptFrame.lengthLimit ∧
        DrawsExtend base bound ∧ request.before = bound.inner.state.transcript

private theorem fail_valid (base : Transcript) (proof : Instance) (machine : Machine)
    (previous : Valid base proof machine) (reason : NativeGoldPackedZeroVerifier.Error) :
    Valid base proof (NativeGoldSingleZeroVerifier.fail machine reason) := ⟨previous.1,previous.2.1,trivial,previous.2.2.2⟩

private theorem finish_valid (base : Transcript) (shape : Shape) (proof : Instance) (machine : Machine)
    (previous : Valid base proof machine) :
    Valid base proof {machine with inner := NativeGoldPackedZeroVerifier.finish (NativeGoldSingleZeroVerifier.statement shape) machine.inner} := by
  unfold NativeGoldPackedZeroVerifier.finish
  split
  · exact ⟨previous.1,previous.2.1,trivial,previous.2.2.2⟩
  · split <;> exact ⟨previous.1,previous.2.1,trivial,previous.2.2.2⟩

private theorem prepare_valid (base : Transcript) (shape : Shape) (proof : Instance) (phase : Ready)
    (machine : Machine) (small : Small shape) (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (previous : Valid base proof machine) :
    PreparedValid base machine.inner.state.transcript proof (NativeGoldSingleZeroVerifier.prepare phase shape proof machine) := by
  cases phase with
  | equality =>
    simp only [NativeGoldSingleZeroVerifier.prepare]
    split
    · split
      · exact ⟨Extends.refl _,previous.1,previous.2.1,previous.1,by
          change (utf8 "packed zero atomic equality v4").length < TranscriptFrame.lengthLimit
          decide +kernel,previous.2.2.2,rfl⟩
      · exact ⟨Extends.refl _, fail_valid base proof machine previous _⟩
    · exact ⟨Extends.refl _,previous.1,previous.2.1,trivial,previous.2.2.2⟩
  | first =>
    simp only [NativeGoldSingleZeroVerifier.prepare]
    split
    · have localExtension := NativeGoldSingleZeroFrameBounds.bind_first machine.inner.state.transcript shape proof small first
      have extension := previous.1.trans localExtension
      exact ⟨localExtension,extension,previous.2.1,extension,by
        change (utf8 "packed zero atomic first coins v4").length < TranscriptFrame.lengthLimit
        decide +kernel,previous.2.2.2,rfl⟩
    · exact ⟨Extends.refl _, fail_valid base proof machine previous _⟩
  | round =>
    simp only [NativeGoldSingleZeroVerifier.prepare]
    split
    · split
      · exact ⟨Extends.refl _, fail_valid base proof machine previous _⟩
      · rename_i expected found
        split
        · exact ⟨Extends.refl _, fail_valid base proof machine previous _⟩
        · rename_i bound computed
          have checked := NativeGoldSingleZeroFrameBounds.begin_tail machine.inner.state.transcript shape proof expected bound small computed
          exact ⟨checked.1,previous.1.trans checked.1,fun _ => checked.2,trivial,previous.2.2.2⟩
    · rename_i active
      have tailBound : machine.tailBound = true := by cases flag : machine.tailBound <;> simp_all
      split
      · split
        · split
          · exact ⟨Extends.refl _, fail_valid base proof machine previous _⟩
          · rename_i packet computed
            split
            · exact ⟨Extends.refl _, fail_valid base proof machine previous _⟩
            · rename_i message selected
              split
              · have fits := previous.2.1 tailBound message
                  (NativeGoldSingleZeroFrameBounds.single_packet_member proof _ packet message computed selected)
                have bound : Extends machine.inner.state.transcript (NativeGoldSingleZeroWire.bindRound machine.inner.state.transcript message) := by
                  apply NativeTranscriptExtension.absorb _ 1 (utf8 "packed round") _
                  exact ⟨by change (utf8 "packed round").length < TranscriptFrame.lengthLimit; decide +kernel,fits⟩
                exact ⟨bound,previous.1.trans bound,previous.2.1,previous.1.trans bound,by
                  change (utf8 "packed independent challenges").length < TranscriptFrame.lengthLimit
                  decide +kernel,previous.2.2.2,rfl⟩
              · exact ⟨Extends.refl _, fail_valid base proof machine previous _⟩
        · exact ⟨Extends.refl _, fail_valid base proof machine previous _⟩
      · refine ⟨?_, finish_valid base shape proof machine previous⟩
        unfold NativeGoldPackedZeroVerifier.finish
        split
        · exact Extends.refl _
        · split <;> exact Extends.refl _

private theorem prepare_receipts (base : Transcript) (shape : Shape) (proof : Instance)
    (phase : Ready) (machine : Machine) (small : Small shape)
    (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (previous : Valid base proof machine) (framed : ReceiptSequence.Framed machine.inner.state.transcript)
    (result : Machine ⊕ (Machine × Request))
    (prepared : NativeGoldSingleZeroVerifier.prepare phase shape proof machine = result) :
    let frames := ReceiptFrameView.frames machine.inner.state.transcript.input
    match result with
    | .inl stopped => ReceiptFrameView.frames stopped.inner.state.transcript.input = frames
    | .inr (bound, _) => ReceiptFrameView.frames bound.inner.state.transcript.input = frames := by
  cases phase with
  | equality =>
    simp only [NativeGoldSingleZeroVerifier.prepare] at prepared
    split at prepared
    · split at prepared <;> (cases prepared; rfl)
    · cases prepared; rfl
  | first =>
    simp only [NativeGoldSingleZeroVerifier.prepare] at prepared
    split at prepared
    · cases prepared
      exact NativeGoldSingleZeroFrameBounds.bind_first_receipts _ shape proof small first framed
    · cases prepared; rfl
  | round =>
    simp only [NativeGoldSingleZeroVerifier.prepare] at prepared
    split at prepared
    · split at prepared
      · cases prepared; rfl
      · rename_i expected _
        split at prepared
        · cases prepared; rfl
        · rename_i bound computed
          cases prepared
          exact NativeGoldSingleZeroFrameBounds.begin_tail_receipts _ shape proof expected bound small computed framed
    · rename_i active
      have tailBound : machine.tailBound = true := by cases flag : machine.tailBound <;> simp_all
      split at prepared
      · split at prepared
        · split at prepared
          · cases prepared; rfl
          · rename_i packet computed
            split at prepared
            · cases prepared; rfl
            · rename_i message selected
              split at prepared
              · have fits := previous.2.1 tailBound message
                  (NativeGoldSingleZeroFrameBounds.single_packet_member proof _ packet message computed selected)
                cases prepared
                exact NativeGoldSingleZeroFrameBounds.bind_round_receipts _ message fits framed
              · cases prepared; rfl
        · cases prepared; rfl
      · cases prepared
        change ReceiptFrameView.frames (NativeGoldPackedZeroVerifier.finish
          (NativeGoldSingleZeroVerifier.statement shape) machine.inner).state.transcript.input =
          ReceiptFrameView.frames machine.inner.state.transcript.input
        unfold NativeGoldPackedZeroVerifier.finish
        split
        · rfl
        · split <;> rfl

private theorem receipt_framed {state : Transcript}
    (h : NativeTranscriptFraming.Framed state) : ReceiptSequence.Framed state := by
  obtain ⟨frames, encoded, fits⟩ := h
  exact ⟨frames, encoded.symm ▸ TranscriptFrame.decodeAll_encodeMany frames fits⟩

private theorem ready_pending_receipts (base : Transcript) (shape : Shape) (proof : Instance)
    (phase : Ready) (machine bound : Machine) (request : Request) (small : Small shape)
    (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (previous : Valid base proof machine) (framed : NativeTranscriptFraming.Framed base)
    (prepared : NativeGoldSingleZeroVerifier.prepare phase shape proof machine = .inr (bound, request)) :
    ReceiptFrameView.frames (NativeGoldPackedZeroFieldInvariant.fieldPhase request).pending.input =
      ReceiptFrameView.frames machine.inner.state.transcript.input := by
  have preserved := prepare_receipts base shape proof phase machine small first previous
    (receipt_framed (NativeTranscriptFraming.of_extension framed previous.1)) _ prepared
  have checked := prepare_valid base shape proof phase machine small first previous
  rw [prepared] at checked
  have known := checked.2
  have header := NativeGoldSingleZeroFrameBounds.vector_pending_receipts request.before request.label
    request.count (receipt_framed (NativeTranscriptFraming.of_extension framed known.2.2.1)) known.2.2.2.1
  change ReceiptFrameView.frames bound.inner.state.transcript.input =
    ReceiptFrameView.frames machine.inner.state.transcript.input at preserved
  rw [← known.2.2.2.2.2] at preserved
  exact header.trans preserved

private theorem after_valid (base : Transcript) (proof : Instance) (machine : Machine) (request : Request)
    (status : NativeFieldVector.Status) (previous : Valid base proof machine) (valid : StatusExtends base status)
    (afterCurrent : StatusExtends machine.inner.state.transcript status) :
    Valid base proof (NativeGoldSingleZeroVerifier.afterField proof machine request status) := by
  cases status with
  | suspended field => exact ⟨previous.1,previous.2.1,⟨valid,afterCurrent⟩,previous.2.2.2⟩
  | finished field after =>
    have extended : ∀ draw ∈ machine.inner.draws ++ [⟨request, field, after⟩],
        StateExtends base draw.coefficients := by
      intro draw member
      rcases List.mem_append.mp member with earlier | latest
      · exact previous.2.2.2 draw earlier
      · cases List.mem_singleton.mp latest
        exact valid.1
    simp only [NativeGoldSingleZeroVerifier.afterField,NativeGoldPackedZeroVerifier.afterField]
    split
    · exact ⟨valid.2,previous.2.1,trivial,extended⟩
    · split
      · exact ⟨valid.2,previous.2.1,trivial,extended⟩
      · split
        · exact ⟨valid.2,previous.2.1,trivial,extended⟩
        · split <;> exact ⟨valid.2,previous.2.1,trivial,extended⟩
      · split
        · exact ⟨valid.2,previous.2.1,trivial,extended⟩
        · split <;> exact ⟨valid.2,previous.2.1,trivial,extended⟩

private theorem tick_valid (base : Transcript) (shape : Shape) (proof : Instance) (machine : Machine) (world : World)
    (small : Small shape) (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (previous : Valid base proof machine) :
    Valid base proof (NativeGoldSingleZeroVerifier.tickExecute shape proof machine world).1 := by
  cases control : machine.inner.control with
  | finished claims => simpa only [NativeGoldSingleZeroVerifier.tickExecute,control] using previous
  | failed error => simpa only [NativeGoldSingleZeroVerifier.tickExecute,control] using previous
  | ready phase =>
    have checked := prepare_valid base shape proof phase machine small first previous
    cases computed : NativeGoldSingleZeroVerifier.prepare phase shape proof machine with
    | inl stopped =>
      rw [computed] at checked
      simpa only [NativeGoldSingleZeroVerifier.tickExecute,control,computed] using checked.2
    | inr pair =>
      rcases pair with ⟨bound,request⟩
      rw [computed] at checked
      have checked := checked.2
      change Extends base bound.inner.state.transcript ∧
        (bound.tailBound = true → ∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit) ∧
        Extends base request.before ∧ request.label.length < TranscriptFrame.lengthLimit ∧
        DrawsExtend base bound ∧ request.before = bound.inner.state.transcript at checked
      have prepared := NativePrimeIndexExtension.prime_prepare request.before .vector
      have pending := NativeTranscriptExtension.beginField (NativePrimeRequest.prepare request.before .vector) request.label
        NativeFields.goldilocksModulus request.count.val checked.2.2.2.1
      simp only [NativeGoldSingleZeroVerifier.tickExecute,control,computed]
      have fromRequest := prepared.trans pending
      have relative : Extends bound.inner.state.transcript
          (NativeGoldPackedZeroFieldInvariant.fieldPhase request).pending := by
        rw [← checked.2.2.2.2.2]
        exact fromRequest
      exact ⟨checked.1, checked.2.1,
        ⟨⟨checked.2.2.1.trans fromRequest, checked.2.2.2.1⟩, ⟨relative, checked.2.2.2.1⟩⟩,
        checked.2.2.2.2.1⟩
  | sampling request field =>
    have active : StateExtends base field ∧ StateExtends machine.inner.state.transcript field := by
      simpa only [control] using previous.2.2.1
    have evolved := NativeTranscriptExtension.drive_status base NativeFields.goldilocksModulus 1 field world active.1
    have afterCurrent := NativeTranscriptExtension.drive_status machine.inner.state.transcript
      NativeFields.goldilocksModulus 1 field world active.2
    simpa only [NativeGoldSingleZeroVerifier.tickExecute,control] using after_valid base proof machine request _ previous evolved afterCurrent

private theorem tick_extension (base : Transcript) (shape : Shape) (proof : Instance)
    (machine : Machine) (world : World) (small : Small shape)
    (first : NativeGoldPackedChecks.checkFirst shape proof.first = true) (previous : Valid base proof machine) :
    Extends machine.inner.state.transcript
      (NativeGoldSingleZeroVerifier.tickExecute shape proof machine world).1.inner.state.transcript := by
  cases control : machine.inner.control with
  | finished claims => simp only [NativeGoldSingleZeroVerifier.tickExecute, control]; exact Extends.refl _
  | failed error => simp only [NativeGoldSingleZeroVerifier.tickExecute, control]; exact Extends.refl _
  | ready phase =>
    have checked := prepare_valid base shape proof phase machine small first previous
    cases computed : NativeGoldSingleZeroVerifier.prepare phase shape proof machine with
    | inl stopped =>
      rw [computed] at checked
      simpa only [NativeGoldSingleZeroVerifier.tickExecute, control, computed] using checked.1
    | inr pair =>
      rcases pair with ⟨bound, request⟩
      rw [computed] at checked
      simpa only [NativeGoldSingleZeroVerifier.tickExecute, control, computed] using checked.1
  | sampling request field =>
    have active := previous.2.2.1
    rw [control] at active
    have evolved := NativeTranscriptExtension.drive_status machine.inner.state.transcript
      NativeFields.goldilocksModulus 1 field world active.2
    simp only [NativeGoldSingleZeroVerifier.tickExecute, control]
    cases status : (NativeFieldVector.driveExecute NativeFields.goldilocksModulus 1 field world).1 with
    | suspended next =>
      exact Extends.refl _
    | finished next after =>
      rw [status] at evolved
      simp only [NativeGoldSingleZeroVerifier.afterField, NativeGoldPackedZeroVerifier.afterField]
      split
      · exact evolved.2
      · split
        · exact evolved.2
        · split
          · exact evolved.2
          · split <;> exact evolved.2
        · split
          · exact evolved.2
          · split <;> exact evolved.2

private def Receipts (base : Transcript) (world : World) (machine : Machine) : Prop :=
  ReceiptFrameView.frames machine.inner.state.transcript.input =
    ReceiptFrameView.frames base.input ++
      machine.inner.draws.map (fun draw => ReceiptFrameView.frame world draw.coefficients.phase)

private def ReceiptState (base : Transcript) (world : World) (machine : Machine) : Prop :=
  Receipts base world machine ∧
    match machine.inner.control with
    | .sampling _ field => ReceiptFrameView.frames field.phase.pending.input =
        ReceiptFrameView.frames machine.inner.state.transcript.input
    | _ => True

private theorem tick_receipt_state (base : Transcript) (shape : Shape) (proof : Instance)
    (machine : Machine) (world : World) (small : Small shape)
    (first : NativeGoldPackedChecks.checkFirst shape proof.first = true) (previous : Valid base proof machine)
    (framed : NativeTranscriptFraming.Framed base) (receipts : ReceiptState base world machine) :
    ReceiptState base world (NativeGoldSingleZeroVerifier.tickExecute shape proof machine world).1 := by
  cases control : machine.inner.control with
  | finished claims => simpa only [NativeGoldSingleZeroVerifier.tickExecute, control] using receipts
  | failed reason => simpa only [NativeGoldSingleZeroVerifier.tickExecute, control] using receipts
  | ready phase =>
    have old := receipt_framed (NativeTranscriptFraming.of_extension framed previous.1)
    cases prepared : NativeGoldSingleZeroVerifier.prepare phase shape proof machine with
    | inl stopped =>
      have frames := prepare_receipts base shape proof phase machine small first previous old _ prepared
      have unchanged := NativeGoldSingleZeroFieldInvariant.prepare_history_shape phase shape proof machine _ prepared
      simp only [NativeGoldSingleZeroVerifier.tickExecute, control, prepared]
      refine ⟨frames.trans ?_, ?_⟩
      · rw [unchanged.1]
        exact receipts.1
      · cases after : stopped.inner.control
        case sampling =>
          have impossible := unchanged.2
          rw [after] at impossible
          exact impossible.elim
        all_goals trivial
    | inr pair =>
      rcases pair with ⟨bound, request⟩
      have frames := prepare_receipts base shape proof phase machine small first previous old _ prepared
      have unchanged := NativeGoldSingleZeroFieldInvariant.prepare_history_shape phase shape proof machine _ prepared
      simp only [NativeGoldSingleZeroVerifier.tickExecute, control, prepared]
      refine ⟨frames.trans ?_, ?_⟩
      · rw [unchanged]
        exact receipts.1
      · exact (ready_pending_receipts base shape proof phase machine bound request small first previous framed prepared).trans frames.symm
  | sampling request field =>
    have active := previous.2.2.1
    rw [control] at active
    have old := receipts.2
    rw [control] at old
    let result := (NativeFieldVector.driveExecute NativeFields.goldilocksModulus 1 field world).1
    have fields := NativeTranscriptExtension.execute_fields NativeFields.goldilocksModulus 1 field world
    have state : NativeFieldVector.stateOf result =
        (NativeFieldVector.execute NativeFields.goldilocksModulus 1 field world).1 := by
      exact NativeFieldVector.finish_state world _
    simp only [NativeGoldSingleZeroVerifier.tickExecute, control]
    change ReceiptState base world (NativeGoldSingleZeroVerifier.afterField proof machine request result)
    cases status : result with
    | suspended next =>
      rw [status] at state
      exact ⟨receipts.1, (congrArg (fun s : NativeFieldVector.State =>
        ReceiptFrameView.frames s.phase.pending.input) state).trans
          ((congrArg (fun t : Transcript => ReceiptFrameView.frames t.input) fields.1).trans old)⟩
    | finished next after =>
      rw [status] at state
      have nextPending : next.phase.pending = field.phase.pending :=
        (congrArg (fun s : NativeFieldVector.State => s.phase.pending) state).trans fields.1
      have nextLabel : next.phase.label = field.phase.label :=
        (congrArg (fun s : NativeFieldVector.State => s.phase.label) state).trans fields.2
      have receipt : after = (NativeTranscript.finishField world next.phase).run.1 := by
        change (NativeFieldVector.finishExecute world
          (NativeFieldVector.execute NativeFields.goldilocksModulus 1 field world).1).1 = _ at status
        unfold NativeFieldVector.finishExecute at status
        split at status
        · cases status
          rfl
        · cases status
      have decoded := ReceiptSequence.finish next.phase world
        (receipt_framed (NativeTranscriptFraming.of_extension framed (nextPending.symm ▸ active.1.1)))
        (nextLabel.symm ▸ active.1.2)
      have completed := NativeGoldPackedZeroFieldInvariant.after_finished
        (NativeGoldSingleZeroVerifier.certificate proof) machine.inner request next after
      unfold ReceiptState Receipts
      simp only [NativeGoldSingleZeroVerifier.afterField]
      constructor
      · rw [completed.1, completed.2.2, receipt, decoded.2, nextPending, old, receipts.1,
          List.map_append, List.map_singleton, List.append_assoc]
      · cases afterControl : (NativeGoldPackedZeroVerifier.afterField
          (NativeGoldSingleZeroVerifier.certificate proof) machine.inner request (.finished next after)).control
        case sampling =>
          have impossible := completed.2.1
          rw [afterControl] at impossible
          exact impossible.elim
        all_goals trivial

private theorem execute_valid (base : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (machine : Machine) (world : World)
    (small : Small shape) (first : NativeGoldPackedChecks.checkFirst shape proof.first = true) (previous : Valid base proof machine) :
    Valid base proof (NativeGoldSingleZeroVerifier.execute shape proof fuel machine world).1 := by
  induction fuel generalizing machine with
  | zero => exact previous
  | succ fuel ih => exact ih _ (tick_valid base shape proof machine world small first previous)

private theorem execute_forward (base : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (machine : Machine) (world : World)
    (small : Small shape) (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (previous : Valid base proof machine) :
    Extends machine.inner.state.transcript
      (NativeGoldSingleZeroVerifier.execute shape proof fuel machine world).1.inner.state.transcript := by
  induction fuel generalizing machine with
  | zero => exact Extends.refl _
  | succ fuel ih =>
    exact (tick_extension base shape proof machine world small first previous).trans
      (ih _ (tick_valid base shape proof machine world small first previous))

private theorem initialized_valid (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (small : Small shape) :
    Valid parent proof (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1 := by
  cases computed : NativeGoldSingleZeroWire.begin parent shape proof with
  | error reason =>
    have terminal : ∃ error, (NativeGoldSingleZeroVerifier.initial parent shape proof).inner.control = .failed error := by
      simp only [NativeGoldSingleZeroVerifier.initial,computed]
      exact ⟨_,rfl⟩
    rw [NativeGoldSingleZeroVerifier.execute_terminal shape proof fuel _ world (Or.inr terminal)]
    simp only [NativeGoldSingleZeroVerifier.initial,computed]
    cases reason with
    | metadata => exact ⟨Extends.refl _, by simp, trivial, by simp [DrawsExtend]⟩
    | first => exact ⟨NativeGoldSingleZeroFrameBounds.bind_shape parent shape small, by simp, trivial, by simp [DrawsExtend]⟩
  | ok pair =>
    rcases pair with ⟨bound,info⟩
    have original := NativeGoldSingleZeroWire.begin_spec parent bound shape proof info computed
    have valid : Valid parent proof (NativeGoldSingleZeroVerifier.initial parent shape proof) := by
      simp only [NativeGoldSingleZeroVerifier.initial,computed]
      exact ⟨by rw [original.2.2]; exact NativeGoldSingleZeroFrameBounds.bind_shape parent shape small,by simp,trivial,by simp [DrawsExtend]⟩
    exact execute_valid parent shape proof fuel _ world small original.2.1 valid

private theorem initialized_receipt_state (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (small : Small shape) (framed : NativeTranscriptFraming.Framed parent) :
    ReceiptState parent world (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1 := by
  have bindFrames := NativeGoldSingleZeroFrameBounds.bind_shape_receipts parent shape small (receipt_framed framed)
  induction fuel with
  | zero =>
    cases computed : NativeGoldSingleZeroWire.begin parent shape proof with
    | error reason =>
      cases reason
      · simp [NativeGoldSingleZeroVerifier.execute, NativeGoldSingleZeroVerifier.initial,
          computed, ReceiptState, Receipts]
      · simpa [NativeGoldSingleZeroVerifier.execute, NativeGoldSingleZeroVerifier.initial,
          computed, ReceiptState, Receipts] using bindFrames
    | ok pair =>
      rcases pair with ⟨bound, info⟩
      have original := NativeGoldSingleZeroWire.begin_spec parent bound shape proof info computed
      simp only [NativeGoldSingleZeroVerifier.execute, NativeGoldSingleZeroVerifier.initial, computed]
      exact ⟨by rw [show bound = NativeGoldSingleZeroWire.bindShape parent shape from original.2.2]
                simpa [Receipts] using bindFrames, trivial⟩
  | succ fuel ih =>
    let initial := NativeGoldSingleZeroVerifier.initial parent shape proof
    let prior := (NativeGoldSingleZeroVerifier.execute shape proof fuel initial world).1
    change ReceiptState parent world (NativeGoldSingleZeroVerifier.execute shape proof (fuel + 1) initial world).1
    rw [NativeGoldSingleZeroVerifier.execute_add]
    change ReceiptState parent world (NativeGoldSingleZeroVerifier.tickExecute shape proof prior world).1
    cases computed : NativeGoldSingleZeroWire.begin parent shape proof with
    | error reason =>
      have terminal : ∃ error, initial.inner.control = .failed error := by
        simp only [initial, NativeGoldSingleZeroVerifier.initial, computed]
        exact ⟨_, rfl⟩
      have priorTerminal : prior.inner.control = .failed terminal.choose := by
        unfold prior
        rw [NativeGoldSingleZeroVerifier.execute_terminal shape proof fuel _ world (Or.inr terminal)]
        exact terminal.choose_spec
      simpa only [NativeGoldSingleZeroVerifier.tickExecute, priorTerminal] using ih
    | ok pair =>
      rcases pair with ⟨bound, info⟩
      have original := NativeGoldSingleZeroWire.begin_spec parent bound shape proof info computed
      exact tick_receipt_state parent shape proof prior world small original.2.1
        (initialized_valid parent shape proof fuel world small) framed ih

/-- The decoded transcript contains the parent's receipts followed by
exactly the verifier's recorded draws, in their original order. -/
theorem initialized_receipts (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (small : Small shape) (framed : NativeTranscriptFraming.Framed parent) :
    let machine := (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1
    ReceiptFrameView.frames machine.inner.state.transcript.input =
      ReceiptFrameView.frames parent.input ++
        machine.inner.draws.map (fun draw => ReceiptFrameView.frame world draw.coefficients.phase) :=
  (initialized_receipt_state parent shape proof fuel world small framed).1

/-- A draw's receipt ordinal is its log index plus the number of receipts
already present in the parent. -/
theorem draw_receipt_ordinal (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel index : ℕ) (world : World) (small : Small shape) (framed : NativeTranscriptFraming.Framed parent)
    (draw : Draw) (found : (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws[index]? = some draw) :
    (ReceiptFrameView.frames (NativeGoldPackedZeroFieldInvariant.fieldPhase draw.request).pending.input).length =
      (ReceiptFrameView.frames parent.input).length + index := by
  obtain ⟨tick, _, count, _, field, active⟩ :=
    NativeGoldSingleZeroFieldInvariant.indexed_draw_completion_tick world parent shape proof fuel index draw found
  have receipts := (initialized_receipt_state parent shape proof tick world small framed).2
  rw [active] at receipts
  have valid := (NativeGoldSingleZeroFieldInvariant.initialized world parent shape proof tick).2
  rw [active] at valid
  change NativeGoldPackedZeroFieldInvariant.FieldValid world draw.request field at valid
  change ReceiptFrameView.frames field.phase.pending.input = _ at receipts
  rw [← valid.2.2.1, receipts, initialized_receipts parent shape proof tick world small framed,
    List.length_append, List.length_map, count]

theorem execute_extension (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (small : Small shape) :
    Extends parent (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.transcript :=
  (initialized_valid parent shape proof fuel world small).1

theorem initialized_request_framing (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (small : Small shape) (phase : Ready) (bound : Machine) (request : Request)
    (prepared : NativeGoldSingleZeroVerifier.prepare phase shape proof
      (NativeGoldSingleZeroVerifier.execute shape proof fuel
        (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1 = .inr (bound, request))
    (first : NativeGoldPackedChecks.checkFirst shape proof.first = true) :
    Extends parent request.before ∧ request.label.length < TranscriptFrame.lengthLimit := by
  have valid := prepare_valid parent shape proof phase _ small first
    (initialized_valid parent shape proof fuel world small)
  rw [prepared] at valid
  exact ⟨valid.2.2.2.1, valid.2.2.2.2.1⟩

/-- Starting a request from an initialized prefix preserves the decoded
receipt list at that prefix. -/
theorem initialized_request_receipts (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (small : Small shape) (framed : NativeTranscriptFraming.Framed parent)
    (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (phase : Ready) (bound : Machine) (request : Request)
    (prepared : NativeGoldSingleZeroVerifier.prepare phase shape proof
      (NativeGoldSingleZeroVerifier.execute shape proof fuel
        (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1 = .inr (bound, request)) :
    ReceiptFrameView.frames (NativeGoldPackedZeroFieldInvariant.fieldPhase request).pending.input =
      ReceiptFrameView.frames (NativeGoldSingleZeroVerifier.execute shape proof fuel
        (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.transcript.input :=
  ready_pending_receipts parent shape proof phase _ bound request small first
    (initialized_valid parent shape proof fuel world small) framed prepared

/-- Every later prefix of the initialized run extends the exact earlier
verifier transcript, including its completed sampler receipts. -/
theorem execute_forward_extension (parent : Transcript) (shape : Shape) (proof : Instance)
    (early extra : ℕ) (world : World) (small : Small shape) :
    Extends (NativeGoldSingleZeroVerifier.execute shape proof early
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.transcript
      (NativeGoldSingleZeroVerifier.execute shape proof (early + extra)
        (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.transcript := by
  cases computed : NativeGoldSingleZeroWire.begin parent shape proof with
  | error reason =>
    have terminal : ∃ error, (NativeGoldSingleZeroVerifier.initial parent shape proof).inner.control = .failed error := by
      simp only [NativeGoldSingleZeroVerifier.initial, computed]
      exact ⟨_, rfl⟩
    rw [NativeGoldSingleZeroVerifier.execute_terminal shape proof early _ world (Or.inr terminal),
      NativeGoldSingleZeroVerifier.execute_terminal shape proof (early + extra) _ world (Or.inr terminal)]
    exact Extends.refl _
  | ok pair =>
    rcases pair with ⟨bound, info⟩
    have original := NativeGoldSingleZeroWire.begin_spec parent bound shape proof info computed
    rw [NativeGoldSingleZeroVerifier.execute_add]
    exact execute_forward parent shape proof extra _ world small original.2.1
      (initialized_valid parent shape proof early world small)

/-- An active collector extends the current verifier transcript, including
after any number of rejected candidates and suspended ticks. -/
theorem active_pending_extension (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (small : Small shape) (request : Request) (field : NativeFieldVector.State)
    (active : (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .sampling request field) :
    Extends (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.transcript field.phase.pending := by
  have valid := (initialized_valid parent shape proof fuel world small).2.2.1
  rw [active] at valid
  exact valid.2.1

/-- A later active request binds the transcript at any earlier tick. -/
theorem earlier_transcript_to_pending (parent : Transcript) (shape : Shape) (proof : Instance)
    (early extra : ℕ) (world : World) (small : Small shape) (request : Request) (field : NativeFieldVector.State)
    (active : (NativeGoldSingleZeroVerifier.execute shape proof (early + extra)
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .sampling request field) :
    Extends (NativeGoldSingleZeroVerifier.execute shape proof early
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.transcript field.phase.pending :=
  (execute_forward_extension parent shape proof early extra world small).trans
    (active_pending_extension parent shape proof (early + extra) world small request field active)

/-- A later active request binds every draw already recorded by an earlier
prefix of the initialized run. -/
theorem earlier_draw_to_pending (parent : Transcript) (shape : Shape) (proof : Instance)
    (early extra : ℕ) (world : World) (small : Small shape) (draw : Draw)
    (member : draw ∈ (NativeGoldSingleZeroVerifier.execute shape proof early
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws)
    (request : Request) (field : NativeFieldVector.State)
    (active : (NativeGoldSingleZeroVerifier.execute shape proof (early + extra)
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.control = .sampling request field) :
    Extends draw.after field.phase.pending := by
  obtain ⟨tick, before, recorded, _⟩ :=
    NativeGoldSingleZeroFieldInvariant.draw_completion_tick world parent shape proof early draw member
  have time : tick + 1 + (early + extra - (tick + 1)) = early + extra := by omega
  have bound := earlier_transcript_to_pending parent shape proof (tick + 1) (early + extra - (tick + 1))
    world small request field (time.symm ▸ active)
  rw [recorded] at bound
  exact bound

/-- In the draw log, every later original request contains the receipt
transcript of every earlier draw. -/
theorem ordered_draw_request_extension (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (small : Small shape) (leftIndex rightIndex : ℕ)
    (left right : Draw) (ordered : leftIndex < rightIndex)
    (leftAt : (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws[leftIndex]? = some left)
    (rightAt : (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws[rightIndex]? = some right) :
    Extends left.after (NativeGoldPackedZeroFieldInvariant.fieldPhase right.request).pending := by
  obtain ⟨leftTick, _, leftCount, recorded, _⟩ :=
    NativeGoldSingleZeroFieldInvariant.indexed_draw_completion_tick world parent shape proof fuel leftIndex left leftAt
  obtain ⟨rightTick, _, rightCount, _, field, active⟩ :=
    NativeGoldSingleZeroFieldInvariant.indexed_draw_completion_tick world parent shape proof fuel rightIndex right rightAt
  have times : leftTick < rightTick := by
    by_contra reversed
    have counts := NativeGoldSingleZeroFieldInvariant.draw_count_mono world parent shape proof
      (Nat.le_of_not_gt reversed)
    omega
  have time : leftTick + 1 + (rightTick - (leftTick + 1)) = rightTick := by omega
  have extension := earlier_transcript_to_pending parent shape proof (leftTick + 1) (rightTick - (leftTick + 1))
    world small right.request field (time.symm ▸ active)
  have fieldValid := (NativeGoldSingleZeroFieldInvariant.initialized world parent shape proof rightTick).2
  rw [active] at fieldValid
  change NativeGoldPackedZeroFieldInvariant.FieldValid world right.request field at fieldValid
  rw [recorded, fieldValid.2.2.1] at extension
  exact extension

/-- Every recorded sampler draw has a pending input that extends the
original single-verifier parent by valid transcript frames. -/
theorem draw_pending_extension (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (small : Small shape) (draw : Draw)
    (member : draw ∈ (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws) :
    Extends parent draw.coefficients.phase.pending :=
  ((initialized_valid parent shape proof fuel world small).2.2.2 draw member).1

/-- The original request and its completed sampler state have the same
framed stream input, even after suspension and rejection sampling. -/
theorem draw_request_pending_extension (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel : ℕ) (world : World) (small : Small shape) (draw : Draw)
    (member : draw ∈ (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws) :
    Extends parent (NativeGoldPackedZeroFieldInvariant.fieldPhase draw.request).pending := by
  have valid := (NativeGoldSingleZeroFieldInvariant.completed_draw world parent shape proof fuel draw member).1
  rw [← valid.1.2.2.1]
  exact draw_pending_extension parent shape proof fuel world small draw member

/-- A completed draw inserts its exact receipt at a known ordinal of every
later framed extension of its post-draw transcript. -/
theorem draw_receipt_at_later (world : World) (draw : Draw) (later : Transcript)
    (valid : NativeGoldPackedZeroFieldInvariant.DrawValid world draw)
    (framed : ReceiptSequence.Framed draw.coefficients.phase.pending)
    (labelFits : draw.coefficients.phase.label.length < TranscriptFrame.lengthLimit)
    (extension : Extends draw.after later) :
    (ReceiptFrameView.frames later.input)[(ReceiptFrameView.frames draw.coefficients.phase.pending.input).length]? =
      some (ReceiptFrameView.frame world draw.coefficients.phase) := by
  have finish := ReceiptSequence.finish draw.coefficients.phase world framed labelFits
  rw [← valid.2.2] at finish
  obtain ⟨suffix, suffixValid, bytes, _⟩ := extension
  have appended := ReceiptSequence.append draw.after later suffix finish.1 suffixValid bytes
  rw [appended.2, finish.2, List.append_assoc]
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- The later original request contains the exact earlier receipt at
the ordinal determined by the parent and the verifier's draw log. -/
theorem indexed_receipt_in_request (parent : Transcript) (shape : Shape) (proof : Instance)
    (fuel earlierIndex laterIndex : ℕ) (world : World) (small : Small shape)
    (framed : NativeTranscriptFraming.Framed parent) (earlier later : Draw)
    (ordered : earlierIndex < laterIndex)
    (earlierAt : (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws[earlierIndex]? = some earlier)
    (laterAt : (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws[laterIndex]? = some later) :
    (ReceiptFrameView.frames
      (NativeGoldPackedZeroFieldInvariant.fieldPhase later.request).pending.input)[(ReceiptFrameView.frames parent.input).length + earlierIndex]? =
      some (ReceiptFrameView.frame world earlier.coefficients.phase) := by
  have member := List.mem_of_getElem? earlierAt
  have valid := (NativeGoldSingleZeroFieldInvariant.completed_draw world parent shape proof fuel earlier member).1
  have state := (initialized_valid parent shape proof fuel world small).2.2.2 earlier member
  have extension := ordered_draw_request_extension parent shape proof fuel world small
    earlierIndex laterIndex earlier later ordered earlierAt laterAt
  have receipt := draw_receipt_at_later world earlier _ valid
    (receipt_framed (NativeTranscriptFraming.of_extension framed state.1)) state.2 extension
  rw [valid.1.2.2.1, draw_receipt_ordinal parent shape proof fuel earlierIndex world small framed earlier earlierAt] at receipt
  exact receipt

/-- Equal later requests bind the same completed receipt when the two
draws occupy the same receipt ordinal. -/
theorem draw_receipt_message_eq (world other : World) (left right : Draw)
    (later otherLater : Transcript)
    (leftValid : NativeGoldPackedZeroFieldInvariant.DrawValid world left)
    (rightValid : NativeGoldPackedZeroFieldInvariant.DrawValid other right)
    (leftFramed : ReceiptSequence.Framed left.coefficients.phase.pending)
    (rightFramed : ReceiptSequence.Framed right.coefficients.phase.pending)
    (leftFits : left.coefficients.phase.label.length < TranscriptFrame.lengthLimit)
    (rightFits : right.coefficients.phase.label.length < TranscriptFrame.lengthLimit)
    (leftExtension : Extends left.after later) (rightExtension : Extends right.after otherLater)
    (sameInput : later.input = otherLater.input)
    (sameOrdinal : (ReceiptFrameView.frames left.coefficients.phase.pending.input).length =
      (ReceiptFrameView.frames right.coefficients.phase.pending.input).length) :
    (NativeTranscript.receipt world left.coefficients.phase.consumed).run.1 =
      (NativeTranscript.receipt other right.coefficients.phase.consumed).run.1 := by
  have leftAt := draw_receipt_at_later world left later leftValid leftFramed leftFits leftExtension
  have rightAt := draw_receipt_at_later other right otherLater rightValid rightFramed rightFits rightExtension
  rw [sameInput, sameOrdinal] at leftAt
  exact congrArg TranscriptFrame.Frame.message (Option.some.inj (leftAt.symm.trans rightAt))

/-- Equal later request bytes match earlier receipt messages at equal
absolute ordinals in two initialized verifier runs. -/
theorem indexed_receipts_match (parent otherParent : Transcript) (shape otherShape : Shape)
    (proof otherProof : Instance) (fuel otherFuel : ℕ) (world other : World)
    (small : Small shape) (otherSmall : Small otherShape)
    (framed : NativeTranscriptFraming.Framed parent) (otherFramed : NativeTranscriptFraming.Framed otherParent)
    (i j otherI otherJ : ℕ) (left later right otherLater : Draw)
    (ordered : i < j) (otherOrdered : otherI < otherJ)
    (leftAt : (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws[i]? = some left)
    (laterAt : (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.draws[j]? = some later)
    (rightAt : (NativeGoldSingleZeroVerifier.execute otherShape otherProof otherFuel
      (NativeGoldSingleZeroVerifier.initial otherParent otherShape otherProof) other).1.inner.draws[otherI]? = some right)
    (otherLaterAt : (NativeGoldSingleZeroVerifier.execute otherShape otherProof otherFuel
      (NativeGoldSingleZeroVerifier.initial otherParent otherShape otherProof) other).1.inner.draws[otherJ]? = some otherLater)
    (ordinal : (ReceiptFrameView.frames parent.input).length + i =
      (ReceiptFrameView.frames otherParent.input).length + otherI)
    (sameInput : (NativeGoldPackedZeroFieldInvariant.fieldPhase later.request).pending.input =
      (NativeGoldPackedZeroFieldInvariant.fieldPhase otherLater.request).pending.input) :
    (NativeTranscript.receipt world left.coefficients.phase.consumed).run.1 =
      (NativeTranscript.receipt other right.coefficients.phase.consumed).run.1 := by
  have leftFrame := indexed_receipt_in_request parent shape proof fuel i j world small framed
    left later ordered leftAt laterAt
  have rightFrame := indexed_receipt_in_request otherParent otherShape otherProof otherFuel
    otherI otherJ other otherSmall otherFramed right otherLater otherOrdered rightAt otherLaterAt
  rw [sameInput, ordinal] at leftFrame
  exact congrArg TranscriptFrame.Frame.message (Option.some.inj (leftFrame.symm.trans rightFrame))

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroTranscriptExtension
