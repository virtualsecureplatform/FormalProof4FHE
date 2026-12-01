module

public import FormalProof4FHE.HasteBoots.NativeBabyBearScalarMeaning
public import FormalProof4FHE.HasteBoots.ScalarChallengeInputView
public import FormalProof4FHE.HasteBoots.ReceiptFrameView
public import FormalProof4FHE.HasteBoots.ReceiptDigestFixation
public import FormalProof4FHE.HasteBoots.QuotedReceiptFirstRead
import all Init.Data.String.Defs

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearScalarKey

open InputIndexedOracle (Input)
open NativeTranscript (Transcript utf8)
open NativeScalarBatchWire (roundLabel challengeLabel)
open NativeBabyBearScalarBatch (Message extensionCodec roundBytes)
open NativePrefixCodec (Codec Vector usize vector product)
open NativeUsizeMessage (Usize)
open NativeFields (babyBearModulus)
open TranscriptFrame (Frame Valid encodeMany littleEndian)
open ScalarChallengeInputView (typedFrame extensionFrame)

abbrev Packet := Usize × Vector Message

def packetCodec : Codec Packet := product usize (vector (vector extensionCodec))

def roundFrame (packet : Packet) : Frame := ⟨1, roundLabel, packetCodec.encode packet⟩
def basisFrame : Frame := ⟨1, utf8 "extension basis", NativeExtensionDescriptor.descriptor 6 31⟩
def fieldFrame : Frame :=
  ⟨4, challengeLabel, littleEndian 16 babyBearModulus ++ littleEndian 8 6⟩

structure View where
  before : List Frame
  packet : Packet

def View.frames (view : View) : List Frame :=
  view.before ++ [roundFrame view.packet, typedFrame, extensionFrame, basisFrame, fieldFrame]

def readFrames : List Frame → Option View
  | field :: basis :: extension :: typed :: round :: rest =>
    if field = fieldFrame ∧ basis = basisFrame ∧ extension = extensionFrame ∧ typed = typedFrame then
      (packetCodec.read round.message).bind fun (packet, suffix) =>
        if round = roundFrame packet ∧ suffix = [] then some ⟨rest.reverse, packet⟩ else none
    else none
  | _ => none

def parse (key : Input) : Option View :=
  (TranscriptFrame.decodeAll key).bind fun frames => readFrames frames.reverse

def phase (parent : Transcript) (packet : Packet) : NativeTranscript.FieldPhase :=
  TypedFieldRequest.scalarPhase babyBearModulus 6 31
    (NativeTranscript.appendBytes parent roundLabel (roundBytes packet.1 packet.2)) challengeLabel

theorem phase_input (parent : Transcript) (before : List Frame) (packet : Packet)
    (encoded : parent.input = encodeMany before) :
    (phase parent packet).pending.input = encodeMany (View.mk before packet).frames := by
  rw [View.frames, SingleOpeningExposure.encodeMany_append]
  simp only [phase, TypedFieldRequest.scalarPhase, TypedFieldRequest.prepare, NativeExtensionRequest.prepare,
    NativeTranscript.beginField, NativeTranscript.appendBytes, NativeTranscript.absorb, encodeMany,
    roundFrame, typedFrame, extensionFrame, basisFrame, fieldFrame, List.append_nil, List.append_assoc, encoded]
  rfl

theorem readFrames_sound (frames : List Frame) (view : View)
    (parsed : readFrames frames = some view) : frames = view.frames.reverse := by
  unfold readFrames at parsed
  split at parsed
  next field basis extension typed round rest =>
    split at parsed
    next kinds =>
      obtain ⟨⟨packet, suffix⟩, _, checked⟩ := Option.bind_eq_some_iff.mp parsed
      dsimp only at checked
      split at checked
      next canonical =>
        cases Option.some.inj checked
        simp only [View.frames, List.reverse_append, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append, List.reverse_reverse]
        rw [kinds.1, kinds.2.1, kinds.2.2.1, kinds.2.2.2, canonical.1]
      next => contradiction
    next => contradiction
  next => contradiction

theorem parse_sound (key : Input) (view : View) (parsed : parse key = some view) :
    key = encodeMany view.frames ∧ ∀ frame ∈ view.frames, Valid frame := by
  obtain ⟨frames, decoded, read⟩ := Option.bind_eq_some_iff.mp parsed
  have reversed := readFrames_sound frames.reverse view read
  have same : frames = view.frames := by
    simpa only [List.reverse_reverse] using congrArg List.reverse reversed
  obtain ⟨valid, encoded⟩ := TranscriptFrame.decodeAll_sound key frames decoded
  exact ⟨encoded.trans (congrArg encodeMany same), same ▸ valid⟩

/-- A framed key with a different final frame cannot select a scalar round. -/
theorem parse_none_of_last (prior : List Frame) (last : Frame)
    (valid : ∀ frame ∈ prior ++ [last], Valid frame)
    (different : last ≠ fieldFrame) :
    parse (encodeMany (prior ++ [last])) = none := by
  rw [parse, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some,
    List.reverse_append]
  change readFrames (last :: prior.reverse) = none
  cases prior.reverse with
  | nil => rfl
  | cons basis rest =>
    cases rest with
    | nil => rfl
    | cons extension rest =>
      cases rest with
      | nil => rfl
      | cons typed rest =>
        cases rest with
        | nil => rfl
        | cons round rest => simp [readFrames, different]

theorem parse_none_of_absorb (state : Transcript) (framed : NativeTranscriptFraming.Framed state)
    (last : Frame) (valid : Valid last) (different : last ≠ fieldFrame) :
    parse (NativeTranscript.absorb state last.kind last.label last.message).input = none := by
  obtain ⟨prior, encoded, priorValid⟩ := framed
  change parse (state.input ++ TranscriptFrame.encode last) = none
  rw [encoded]
  have encoding : encodeMany (prior ++ [last]) =
      encodeMany prior ++ TranscriptFrame.encode last := by
    rw [SingleOpeningExposure.encodeMany_append]
    simp [encodeMany]
  rw [← encoding]
  apply parse_none_of_last prior last _ different
  intro frame member
  rcases List.mem_append.mp member with earlier | final
  · exact priorValid frame earlier
  · rwa [List.mem_singleton.mp final]

theorem receipt_parse_none (consumed : Input) :
    parse (utf8 "HasteBoots consumed field bytes v1" ++ consumed) = none := by
  cases decoded : parse (utf8 "HasteBoots consumed field bytes v1" ++ consumed) with
  | none => rfl
  | some view =>
    exact False.elim (NativeTranscript.receipt_not_frame_stream consumed view.frames
      (parse_sound _ view decoded).1)

theorem View.frames_valid (view : View)
    (valid : ∀ frame ∈ view.before, Valid frame)
    (fits : (roundBytes view.packet.1 view.packet.2).length < TranscriptFrame.lengthLimit) :
    ∀ frame ∈ view.frames, Valid frame := by
  intro frame member
  simp only [View.frames, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with old | rfl | rfl | rfl | rfl | rfl
  · exact valid frame old
  · exact ⟨by change roundLabel.length < _; decide +kernel, fits⟩
  all_goals constructor <;> decide +kernel

/-- The actual challenge key recovers the original round index, raw BabyBear
message words, and the whole preceding transcript frame list. -/
theorem parse_native (parent : Transcript) (before : List Frame) (packet : Packet)
    (encoded : parent.input = encodeMany before)
    (valid : ∀ frame ∈ before, Valid frame)
    (fits : (roundBytes packet.1 packet.2).length < TranscriptFrame.lengthLimit) :
    parse (phase parent packet).pending.input = some ⟨before, packet⟩ := by
  have framesValid := View.frames_valid ⟨before, packet⟩ valid fits
  rw [phase_input parent before packet encoded, parse,
    TranscriptFrame.decodeAll_encodeMany _ framesValid, Option.bind_some]
  have decoded := packetCodec.read_encode packet []
  rw [List.append_nil] at decoded
  simp only [View.frames, List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append, readFrames, roundFrame, and_self, ite_eq_left,
    decoded, Option.bind_some, List.reverse_reverse]

open NativeBabyBearScalarBatch (recurrence checkRound)
open NativeExtensionFields (BabyBear6)
open NativeFieldWire (babyExtensionValue)
open NativeBabyBearScalarMeaning (Widths healingRoots)

noncomputable def messageClaim (message : Message) : BabyBear6 :=
  match message.val with
  | first :: second :: _ => babyExtensionValue first + babyExtensionValue second
  | _ => 0

noncomputable def View.claims (view : View) : List BabyBear6 := view.packet.2.val.map messageClaim

def View.degrees (view : View) : List ℕ :=
  view.packet.2.val.map fun message => message.val.length - 1

noncomputable def View.roots (view : View) (honest : List (Polynomial BabyBear6)) : Finset BabyBear6 :=
  healingRoots view.degrees view.packet.2.val view.claims honest

theorem messageClaim_eq (message : Message) (claim : BabyBear6)
    (checked : recurrence message claim = true) : messageClaim message = claim := by
  unfold recurrence at checked
  unfold messageClaim
  split at checked <;> simp_all

private theorem packetClaims_eq (messages : List Message) (claims : List BabyBear6)
    (count : messages.length = claims.length)
    (checked : (messages.zip claims).all (fun pair => recurrence pair.1 pair.2) = true) :
    messages.map messageClaim = claims := by
  induction messages generalizing claims with
  | nil => exact (List.length_eq_zero_iff.mp count.symm).symm
  | cons message prior ih =>
    cases claims with
    | nil => simp at count
    | cons claim rest =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at checked
      exact congrArg₂ List.cons (messageClaim_eq _ _ checked.1) (ih rest (Nat.succ.inj count) checked.2)

theorem View.claims_eq (view : View) (claims : List BabyBear6)
    (checked : checkRound view.packet.2 claims = true) : view.claims = claims := by
  simp only [checkRound, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact packetClaims_eq _ _ checked.1 checked.2

theorem View.degrees_eq (view : View) (degrees : List ℕ)
    (widths : Widths degrees view.packet.2.val) : view.degrees = degrees := by
  unfold View.degrees
  generalize view.packet.2.val = messages at widths ⊢
  induction widths with
  | nil => rfl
  | @cons degree message degrees messages fit tail ih =>
    simp only [List.map_cons, fit.2.2, Nat.add_sub_cancel, ih]

theorem View.roots_eq (view : View) (degrees : List ℕ) (claims : List BabyBear6)
    (honest : List (Polynomial BabyBear6)) (widths : Widths degrees view.packet.2.val)
    (checked : checkRound view.packet.2 claims = true) :
    view.roots honest = healingRoots degrees view.packet.2.val claims honest := by
  rw [View.roots, view.degrees_eq degrees widths, view.claims_eq claims checked]

open InputIndexedOracle (World)
open OracleProgram (run)
open NativeBabyBearScalarBatch (Statement Proof Terminal preflight roundStep)
open NativeBabyBearScalarMeaning (checkedRoundStep_meaning roundStep_origin roundMessages_widths HonestRound)

theorem correcting_round_key (statement : Statement) (proof : Proof) (fuel round : ℕ)
    (prior next : Terminal) (world : World)
    (prechecked : preflight statement proof = true)
    (accepted : (run (roundStep proof fuel round prior) world).run.1 = some next)
    (before : List Frame) (encoded : prior.transcript.input = encodeMany before)
    (valid : ∀ frame ∈ before, Valid frame)
    (packetFits : ∀ (index : Usize) (packet : Vector Message), index.val = round →
      NativeBabyBearScalarBatch.roundMessages index proof = some packet →
      (roundBytes index packet).length < TranscriptFrame.lengthLimit)
    (truth : List BabyBear6 → List BabyBear6) (honest : List (Polynomial BabyBear6))
    (truthful : ∀ challenge, HonestRound challenge (statement.infos.val.map fun info => info.maxMultiplicands.val)
      honest (truth prior.point) (truth (prior.point ++ [challenge])))
    (wrong : prior.expected ≠ truth prior.point) (correct : next.expected = truth next.point) :
    ∃ (view : View) (state : NativeFieldVector.State),
      view.packet.1.val = round ∧
      parse (phase prior.transcript view.packet).pending.input = some view ∧
      (NativeFieldVector.driveExecute babyBearModulus fuel
        (NativeFieldVector.initial (phase prior.transcript view.packet) 6) world).1 =
        .finished state next.transcript ∧
      TypedFieldRequest.scalarValue NativeExtensionFields.babyBearBasis state.values ∈ view.roots honest := by
  obtain ⟨index, packet, state, numbered, found, sampled, point, meaning⟩ :=
    checkedRoundStep_meaning statement proof fuel round prior next world prechecked accepted
  obtain ⟨j, actual, _, atRound, selected, checked, _, _, _⟩ :=
    roundStep_origin proof fuel round prior next world accepted
  have sameIndex : j = index := Fin.ext (atRound.trans numbered.symm)
  subst j
  cases Option.some.inj (selected.symm.trans found)
  let view : View := ⟨before, index, packet⟩
  refine ⟨view, state, numbered, parse_native _ before _ encoded valid (packetFits index packet numbered found),
    sampled, ?_⟩
  have widths := roundMessages_widths statement proof index packet prechecked found
  rw [view.roots_eq _ prior.expected honest widths checked]
  rw [point] at correct
  exact meaning.mem_healingRoots (truthful _) wrong correct

/-- Every completed scalar round appends the canonical request frames and a
receipt for the exact byte prefix consumed by its coefficient collector. -/
theorem completed_round_frames (parent : Transcript) (before : List Frame) (packet : Packet)
    (encoded : parent.input = encodeMany before) (world : World) (fuel : ℕ)
    (state : NativeFieldVector.State) (next : Transcript)
    (sampled : (NativeFieldVector.driveExecute babyBearModulus fuel
      (NativeFieldVector.initial (phase parent packet) 6) world).1 = .finished state next) :
    state.phase.pending = (phase parent packet).pending ∧ state.phase.label = challengeLabel ∧
      next.input = encodeMany ((View.mk before packet).frames ++ [ReceiptFrameView.frame world state.phase]) := by
  let initial := NativeFieldVector.initial (phase parent packet) 6
  let collected := (NativeFieldVector.execute babyBearModulus fuel initial world).1
  change (NativeFieldVector.finishExecute world collected).1 = .finished state next at sampled
  have same : collected = state := by
    have projected := congrArg NativeFieldVector.stateOf sampled
    rw [NativeFieldVector.finish_state] at projected
    exact projected
  have header := NativeFieldVector.header_preserved babyBearModulus fuel initial world
  change collected.phase.pending = (phase parent packet).pending ∧ collected.phase.label = challengeLabel at header
  rw [same] at header sampled
  refine ⟨header.1, header.2, ?_⟩
  unfold NativeFieldVector.finishExecute at sampled
  split at sampled
  · have finished : (NativeTranscript.finishField world state.phase).run.1 = next := by
      cases sampled
      rfl
    rw [← finished, SingleOpeningExposure.encodeMany_append]
    change state.phase.pending.input ++ TranscriptFrame.encode (ReceiptFrameView.frame world state.phase) = _
    rw [header.1, phase_input parent before packet encoded]
    simp only [encodeMany, List.append_nil]
  · contradiction


theorem round_receipt_logged (proof : Proof) (fuel round : ℕ) (prior next : Terminal) (world : World)
    (index : Usize) (packet : Vector Message) (state : NativeFieldVector.State)
    (numbered : index.val = round)
    (found : NativeBabyBearScalarBatch.roundMessages index proof = some packet)
    (sampled : (NativeFieldVector.driveExecute babyBearModulus fuel
      (NativeFieldVector.initial (phase prior.transcript (index, packet)) 6) world).1 = .finished state next.transcript)
    (accepted : (run (roundStep proof fuel round prior) world).run.1 = some next) :
    NativeTranscript.Observation.output (NativeReceiptPrefixView.key state.phase.consumed) 0
      (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key state.phase.consumed) 0 64) ∈
      (run (roundStep proof fuel round prior) world).run.2 := by
  obtain ⟨j, actual, _, atRound, selected, checked, _, _, _⟩ :=
    roundStep_origin proof fuel round prior next world accepted
  have sameIndex : j = index := Fin.ext (atRound.trans numbered.symm)
  subst j
  cases Option.some.inj (selected.symm.trans found)
  have fits : round < 2 ^ 64 := numbered ▸ index.isLt
  have same : (⟨round, fits⟩ : Usize) = index := Fin.ext numbered.symm
  unfold roundStep
  simp only [dite_eq_left fits, same, found, ite_eq_left checked, OracleProgram.run_bind,
    ObservationReplay.run_bind, TypedFieldRequest.run_beginScalar, NativeFieldVector.run_drive]
  let initial := NativeFieldVector.initial (phase prior.transcript (index, packet)) 6
  let collected := (NativeFieldVector.execute babyBearModulus fuel initial world).1
  change (NativeFieldVector.finishExecute world collected).1 = .finished state next.transcript at sampled
  have sameState : collected = state := by
    have projected := congrArg NativeFieldVector.stateOf sampled
    rw [NativeFieldVector.finish_state] at projected
    exact projected
  have finished : collected.remaining = 0 := by
    unfold NativeFieldVector.finishExecute at sampled
    split at sampled
    · assumption
    · contradiction
  have read : NativeTranscript.Observation.output (NativeReceiptPrefixView.key state.phase.consumed) 0
      (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key state.phase.consumed) 0 64) ∈
      (NativeFieldVector.driveExecute babyBearModulus fuel initial world).2 := by
    unfold NativeFieldVector.driveExecute
    apply List.mem_append_right
    change _ ∈ (NativeFieldVector.finishExecute world collected).2
    have finishedState : state.remaining = 0 := sameState ▸ finished
    simp only [NativeFieldVector.finishExecute, sameState, ite_eq_left finishedState]
    change _ ∈ (NativeTranscript.receipt world state.phase.consumed).run.2
    rw [NativeTranscript.receipt_observations]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact List.mem_append_right _ (List.mem_append_left _ read)

/-- The ordered prefix challenges correspond to the completed collectors
whose receipts occur at the exact boundaries of the scalar frames. -/
inductive ReceiptTrace (world : World) :
    List Frame → List Input → List Input → List BabyBear6 → List Frame → Prop
  | nil (frames : List Frame) : ReceiptTrace world frames [] [] [] frames
  | cons {frames later : List Frame} {points : List BabyBear6} {payloads messages : List Input}
      (packet : Packet) (state : NativeFieldVector.State)
      (key : state.phase.pending.input = encodeMany (View.mk frames packet).frames)
      (label : state.phase.label = challengeLabel)
      (traced : FieldConsumedReplay.Traced babyBearModulus state)
      (tail : ReceiptTrace world
        ((View.mk frames packet).frames ++ [ReceiptFrameView.frame world state.phase]) payloads messages points later) :
      ReceiptTrace world frames (state.phase.consumed :: payloads)
        ((ReceiptFrameView.frame world state.phase).message :: messages)
        (TypedFieldRequest.scalarValue NativeExtensionFields.babyBearBasis state.values :: points) later

theorem trace_receipts {statement : Statement} {proof : Proof} {fuel : ℕ} {world : World}
    {round count : ℕ} {prior terminal : Terminal}
    (trace : NativeBabyBearScalarMeaning.Trace statement proof fuel world round prior count terminal)
    (frames : List Frame) (encoded : prior.transcript.input = encodeMany frames)
    (valid : ∀ frame ∈ frames, Valid frame)
    (fits : ∀ index packet, NativeBabyBearScalarBatch.roundMessages index proof = some packet →
      (roundBytes index packet).length < TranscriptFrame.lengthLimit) :
    ∃ (payloads messages : List Input) (points : List BabyBear6) (later : List Frame),
      messages.length = count ∧ terminal.point = prior.point ++ points ∧
      terminal.transcript.input = encodeMany later ∧
      (∀ frame ∈ later, Valid frame) ∧
      ReceiptTrace world frames payloads messages points later ∧
      ∀ raw ∈ payloads, NativeTranscript.Observation.output (NativeReceiptPrefixView.key raw) 0
        (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key raw) 0 64) ∈
        (run (NativeBabyBearScalarBatch.verifyRounds proof fuel count round prior) world).run.2 := by
  induction trace generalizing frames with
  | nil =>
    exact ⟨[], [], [], frames, rfl, (List.append_nil _).symm, encoded, valid, .nil _, by simp⟩
  | @cons round count prior current terminal index messages state executed atRound packet sampled point meaning tail ih =>
    obtain ⟨header, label, nextFrames⟩ :=
      completed_round_frames prior.transcript frames (index, messages) encoded world fuel state current.transcript sampled
    have nextValid : ∀ frame ∈ (View.mk frames (index, messages)).frames ++
        [ReceiptFrameView.frame world state.phase], Valid frame := by
      intro frame member
      rcases List.mem_append.mp member with previous | receipt
      · exact View.frames_valid ⟨frames, (index, messages)⟩ valid (fits index messages packet) _ previous
      · cases List.mem_singleton.mp receipt
        exact ⟨by change state.phase.label.length < _; rw [label]; decide +kernel,
          by change (NativeTranscript.receipt world state.phase.consumed).run.1.length < _
             rw [NativeTranscript.receipt_length]
             decide +kernel⟩
    obtain ⟨payloads, receiptsBytes, points, later, length, finalPoint, finalFrames, finalValid, receipts, logged⟩ :=
      ih _ nextFrames nextValid
    have key : state.phase.pending.input = encodeMany (View.mk frames (index, messages)).frames :=
      (congrArg NativeTranscript.Transcript.input header).trans (phase_input _ _ _ encoded)
    have traced := FieldConsumedReplay.drive babyBearModulus fuel
      (TypedFieldRequest.beginExecute babyBearModulus 6 31
        (NativeTranscript.appendBytes prior.transcript roundLabel (roundBytes index messages)) challengeLabel).1
      world (FieldConsumedReplay.begin_scalar _ _ _ _ _)
    rw [sampled] at traced
    refine ⟨state.phase.consumed :: payloads, (ReceiptFrameView.frame world state.phase).message :: receiptsBytes,
      _, later, congrArg Nat.succ length, by rw [finalPoint, point, List.append_assoc]; rfl, finalFrames, finalValid,
      .cons (index, messages) state key label traced receipts, ?_⟩
    intro raw member
    simp only [NativeBabyBearScalarBatch.verifyRounds, OracleProgram.run_bind, ObservationReplay.run_bind,
      executed, Option.elim_some]
    rcases List.mem_cons.mp member with rfl | previous
    · exact List.mem_append_left _ (round_receipt_logged proof fuel round prior current world index messages
        state atRound packet sampled executed)
    · exact List.mem_append_right _ (logged raw previous)

/-- At corresponding receipt positions, equal consumed byte prefixes determine
equal challenges, independently of the worlds and collector fuel. -/
theorem ReceiptTrace.point_eq {world other : World} {left right leftEnd rightEnd : List Frame}
    {payloads otherPayloads leftMessages rightMessages : List Input} {points otherPoints : List BabyBear6}
    (trace : ReceiptTrace world left payloads leftMessages points leftEnd)
    (comparison : ReceiptTrace other right otherPayloads rightMessages otherPoints rightEnd)
    (same : payloads = otherPayloads) :
    points = otherPoints := by
  induction trace generalizing right rightEnd otherPayloads rightMessages otherPoints with
  | nil =>
    cases comparison with
    | nil => rfl
    | cons => contradiction
  | @cons frames later points payloads messages packet state key label traced tail ih =>
    cases comparison with
    | nil => contradiction
    | cons otherPacket otherState otherKey otherLabel otherTraced otherTail =>
      obtain ⟨head, rest⟩ := List.cons.inj same
      have values := FieldConsumedReplay.values_congr babyBearModulus (by decide) state otherState
        traced otherTraced head
      exact congrArg₂ List.cons (congrArg (TypedFieldRequest.scalarValue NativeExtensionFields.babyBearBasis) values)
        (ih otherTail rest)

/-- When both executions' raw receipt payloads were named in the retained
history, matching receipt messages fix the point on the completed fiber
unless that history contains a receipt digest collision. -/
theorem ReceiptTrace.point_on_fiber {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) {world other : World}
    {left right leftEnd rightEnd : List Frame}
    {payloads otherPayloads messages otherMessages : List Input} {points otherPoints : List BabyBear6}
    (trace : ReceiptTrace world left payloads messages points leftEnd)
    (comparison : ReceiptTrace other right otherPayloads otherMessages otherPoints rightEnd)
    (same : messages = otherMessages)
    (named : ∀ raw ∈ payloads, raw ∈ ReceiptPayloadView.payloads (past world).run.2)
    (otherNamed : ∀ raw ∈ otherPayloads, raw ∈ ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run =
      (ReceiptCandidateCompletion.extend past world).run) :
    otherPoints = points ∨ ReceiptDigestFixation.Collision (past world).run.2 world := by
  induction trace generalizing right rightEnd otherPayloads otherMessages otherPoints with
  | nil =>
    cases comparison with
    | nil => exact Or.inl rfl
    | cons => contradiction
  | @cons frames later points payloads messages packet state key label traced tail ih =>
    cases comparison with
    | nil => contradiction
    | cons otherPacket otherState otherKey otherLabel otherTraced otherTail =>
      obtain ⟨headMessage, tailMessages⟩ := List.cons.inj same
      have receiptMessage : (NativeTranscript.receipt other otherState.phase.consumed).run.1 =
          (NativeTranscript.receipt world state.phase.consumed).run.1 := by
        exact headMessage.symm
      have head := ReceiptDigestFixation.coefficients_on_fiber replay world other babyBearModulus (by decide)
        state otherState traced otherTraced (named _ List.mem_cons_self) (otherNamed _ List.mem_cons_self)
        fiber (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ receiptMessage.symm)
      rcases head with equal | collision
      · rcases ih otherTail tailMessages (fun x member => named x (List.mem_cons_of_mem _ member))
          (fun x member => otherNamed x (List.mem_cons_of_mem _ member)) with equalTail | collision
        · exact Or.inl (congrArg₂ List.cons
            (congrArg (TypedFieldRequest.scalarValue NativeExtensionFields.babyBearBasis) equal) equalTail)
        · exact Or.inr collision
      · exact Or.inr collision

/-- Scalar round blocks have five request frames followed by a receipt.
This reader operates on the suffix whose length is given by the round index. -/
def readReceiptMessages : List Frame → List Input
  | _ :: _ :: _ :: _ :: _ :: receipt :: rest => receipt.message :: readReceiptMessages rest
  | _ => []

def View.priorReceiptMessages (view : View) : List Input :=
  readReceiptMessages (view.before.drop (view.before.length - 6 * view.packet.1.val))

theorem ReceiptTrace.segment {world : World} {frames later : List Frame}
    {payloads messages : List Input} {points : List BabyBear6}
    (trace : ReceiptTrace world frames payloads messages points later) :
    ∃ suffix, later = frames ++ suffix ∧ suffix.length = 6 * messages.length ∧
      readReceiptMessages suffix = messages := by
  induction trace with
  | nil => exact ⟨[], by simp, by simp, rfl⟩
  | @cons frames later points payloads messages packet state key label traced tail ih =>
    obtain ⟨suffix, encoded, length, read⟩ := ih
    refine ⟨[roundFrame packet, typedFrame, extensionFrame, basisFrame, fieldFrame,
      ReceiptFrameView.frame world state.phase] ++ suffix, ?_, ?_, ?_⟩
    · simpa only [View.frames, List.append_assoc, List.cons_append, List.nil_append] using encoded
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · change _ :: readReceiptMessages suffix = _
      rw [read]

theorem ReceiptTrace.messages_from_view {world : World} {frames : List Frame}
    {payloads messages : List Input} {points : List BabyBear6} {view : View}
    (trace : ReceiptTrace world frames payloads messages points view.before)
    (numbered : messages.length = view.packet.1.val) :
    view.priorReceiptMessages = messages := by
  obtain ⟨suffix, encoded, length, read⟩ := trace.segment
  have offset : view.before.length - 6 * view.packet.1.val = frames.length := by
    rw [← numbered, ← length, encoded, List.length_append]
    omega
  rw [View.priorReceiptMessages, offset, encoded, List.drop_left]
  exact read

/-- A common parsed key aligns all earlier scalar receipt messages. Covered
payloads then fix the point on the completed history fiber up to collision. -/
theorem ReceiptTrace.point_on_key_fiber {A : Type} {past : World → NativeTranscript.Execution A}
    (replay : ObservationReplay.Replayable past) {world other : World}
    {left right : List Frame} {view : View}
    {payloads otherPayloads messages otherMessages : List Input} {points otherPoints : List BabyBear6}
    (trace : ReceiptTrace world left payloads messages points view.before)
    (comparison : ReceiptTrace other right otherPayloads otherMessages otherPoints view.before)
    (numbered : messages.length = view.packet.1.val) (otherNumbered : otherMessages.length = view.packet.1.val)
    (named : ∀ raw ∈ payloads, raw ∈ ReceiptPayloadView.payloads (past world).run.2)
    (otherNamed : ∀ raw ∈ otherPayloads, raw ∈ ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run =
      (ReceiptCandidateCompletion.extend past world).run) :
    otherPoints = points ∨ ReceiptDigestFixation.Collision (past world).run.2 world :=
  trace.point_on_fiber replay comparison
    ((trace.messages_from_view numbered).symm.trans (comparison.messages_from_view otherNumbered))
    named otherNamed fiber

theorem ReceiptTrace.quoted {world : World} {frames later : List Frame}
    {payloads messages : List Input} {points : List BabyBear6}
    (trace : ReceiptTrace world frames payloads messages points later)
    (raw : Input) (member : raw ∈ payloads) :
    ∃ phase : NativeTranscript.FieldPhase, phase.consumed = raw ∧
      ReceiptFrameView.frame world phase ∈ later := by
  induction trace with
  | nil => contradiction
  | @cons frames later points payloads messages packet state key label traced tail ih =>
    rcases List.mem_cons.mp member with rfl | previous
    · obtain ⟨suffix, grown, _, _⟩ := tail.segment
      refine ⟨state.phase, rfl, ?_⟩
      rw [grown]
      exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
    · exact ih previous

/-- A previously unlisted raw scalar payload quoted by the earliest read of
a later scalar key is covered by the shared fresh-receipt failure event. -/
theorem ReceiptTrace.named_at_first {A : Type} (program : OracleProgram.Program A)
    {world : World} {frames : List Frame} {payloads messages : List Input} {points : List BabyBear6}
    {view : View} {key : Input} (parsed : parse key = some view)
    (trace : ReceiptTrace world frames payloads messages points view.before)
    (first : ProgramFirstStreamRead.First program world key)
    (logged : ∀ raw ∈ payloads, NativeTranscript.Observation.output (NativeReceiptPrefixView.key raw) 0
      (InputIndexedOracle.bytes world (NativeReceiptPrefixView.key raw) 0 64) ∈ (run program world).run.2)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    ∀ raw ∈ payloads, raw ∈ ReceiptPayloadView.payloads (OracleProgram.runPrefix first.position program world).run.2 := by
  intro raw member
  obtain ⟨phase, rfl, quoted⟩ := trace.quoted raw member
  obtain ⟨encoded, valid⟩ := parse_sound key view parsed
  have inKey : ReceiptFrameView.frame world phase ∈ ReceiptFrameView.frames key := by
    rw [encoded]
    simp only [ReceiptFrameView.frames, TranscriptFrame.decodeAll_encodeMany _ valid, Option.getD_some,
      List.mem_filter]
    exact ⟨List.mem_append_left _ quoted, rfl⟩
  exact QuotedReceiptFirstRead.named program world key phase first inKey (logged _ member) safe

/-- An actual accepted round prefix supplies all prior scalar receipts
at the ambient program's first read of the selected round key. -/
theorem round_prefix_named_at_first {A : Type} (program : OracleProgram.Program A)
    (statement : Statement) (proof : Proof) (fuel round count : ℕ) (world : World)
    (initial before : Terminal) (frames : List Frame) (packet : Packet)
    (prechecked : preflight statement proof = true)
    (empty : initial.point = [])
    (encoded : initial.transcript.input = encodeMany frames)
    (valid : ∀ frame ∈ frames, Valid frame)
    (allFit : ∀ index messages, NativeBabyBearScalarBatch.roundMessages index proof = some messages →
      (roundBytes index messages).length < TranscriptFrame.lengthLimit)
    (fits : (roundBytes packet.1 packet.2).length < TranscriptFrame.lengthLimit)
    (numbered : packet.1.val = round) (within : round ≤ count)
    (accepted : (run (NativeBabyBearScalarBatch.verifyRounds proof fuel round 0 initial) world).run.1 = some before)
    (embedded : (run (NativeBabyBearScalarBatch.verifyRounds proof fuel count 0 initial) world).run.2.Sublist
      (run program world).run.2)
    (first : ProgramFirstStreamRead.First program world (phase before.transcript packet).pending.input)
    (safe : ¬ ProgramReceiptCoverage.Bad program world) :
    ∃ (view : View) (payloads messages : List Input),
      parse (phase before.transcript packet).pending.input = some view ∧
      view.packet = packet ∧ messages.length = view.packet.1.val ∧
      ReceiptTrace world frames payloads messages before.point view.before ∧
      ∀ raw ∈ payloads, raw ∈ ReceiptPayloadView.payloads (OracleProgram.runPrefix first.position program world).run.2 := by
  have traced := NativeBabyBearScalarMeaning.verifyRounds_trace statement proof fuel round 0 initial before
    world prechecked accepted
  obtain ⟨payloads, messages, points, later, length, point, bytes, laterValid, receipts, logged⟩ :=
    trace_receipts traced frames encoded valid allFit
  rw [empty, List.nil_append] at point
  have parsed := parse_native before.transcript later packet bytes laterValid fits
  have included := (NativeBabyBearScalarMeaning.verifyRounds_prefix_log proof fuel round count 0 initial world
    within).trans embedded
  refine ⟨⟨later, packet⟩, payloads, messages, parsed, rfl, length.trans numbered.symm, by rw [point]; exact receipts, ?_⟩
  exact receipts.named_at_first program parsed first (fun raw member => included.subset (logged raw member)) safe

/-- Remove the numbered scalar rounds and their statement frame from the
parsed prefix to recover the exact preceding lookup transcript. -/
def View.preludeFrames (view : View) : List Frame :=
  view.before.take (view.before.length - (6 * view.packet.1.val + 1))

theorem ReceiptTrace.prelude_from_view {world : World} {prelude : List Frame}
    {statementFrame : Frame} {payloads messages : List Input} {points : List BabyBear6} {view : View}
    (trace : ReceiptTrace world (prelude ++ [statementFrame]) payloads messages points view.before)
    (numbered : messages.length = view.packet.1.val) :
    view.preludeFrames = prelude := by
  obtain ⟨suffix, encoded, length, _⟩ := trace.segment
  have count : view.before.length - (6 * view.packet.1.val + 1) = prelude.length := by
    rw [← numbered, ← length, encoded]
    simp only [List.length_append, List.length_singleton]
    omega
  rw [View.preludeFrames, count, encoded, List.append_assoc, List.take_left]

end FormalProof4FHE.HasteBoots.NativeBabyBearScalarKey
