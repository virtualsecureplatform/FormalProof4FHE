module
public import FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFrameBounds
public import FormalProof4FHE.HasteBoots.ReceiptSequence
import all FormalProof4FHE.HasteBoots.NativeGoldSingleZeroFieldInvariant
import all FormalProof4FHE.HasteBoots.NativeGoldPackedZeroFieldInvariant
import all Init.Data.String.Defs
@[expose] public section

/-! The original ZeroCheck machine preserves a marker-free suffix through
round binding, rejection sampling, completion and terminal transitions. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldSingleZeroMarkerExtension
open NativeGoldSingleZeroVerifier (Machine)
open NativeGoldPackedShape (Shape)
open NativeGoldPackedZeroWire (Instance)
open NativeGoldPackedZeroVerifier (Ready Request Draw)
open NativeGoldSingleZeroFrameBounds (Small)
open NativeTranscript (Transcript utf8)
open NativeTranscriptFraming (AvoidingExtension)
open InputIndexedOracle (World)
noncomputable section

def Marker (marker : TranscriptFrame.Frame) : Prop :=
  marker.kind = 1 ∧ ∀ label ∈ [utf8 "packed zerocheck v1", utf8 "packed zero first message",
    utf8 "packed sumcheck v1", utf8 "packed claimed sum", utf8 "packed round",
    utf8 "typed request kind", utf8 "field challenge kind"], marker.label ≠ label

private theorem avoiding_refl (marker : TranscriptFrame.Frame) (state : Transcript) :
    AvoidingExtension marker state state :=
  ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩

private def StateAvoids (marker : TranscriptFrame.Frame) (base : Transcript) (field : NativeFieldVector.State) : Prop :=
  AvoidingExtension marker base field.phase.pending ∧ field.phase.label.length < TranscriptFrame.lengthLimit

private def StatusAvoids (marker : TranscriptFrame.Frame) (base : Transcript) : NativeFieldVector.Status → Prop
  | .suspended field => StateAvoids marker base field
  | .finished field next => StateAvoids marker base field ∧ AvoidingExtension marker base next

private theorem prime_prepare (marker : TranscriptFrame.Frame) (safe : Marker marker) (state : Transcript) :
    AvoidingExtension marker state (NativePrimeRequest.prepare state .vector) :=
  (AvoidingExtension.absorb marker state ⟨1, utf8 "typed request kind", TypedFieldRequest.kindBytes .vector⟩
    (by unfold TranscriptFrame.Valid; decide +kernel)
    (fun same => safe.2 _ (by simp) (congrArg (·.label) same))).trans
    (AvoidingExtension.absorb marker _ ⟨1, utf8 "field challenge kind", utf8 "prime vector"⟩
      (by unfold TranscriptFrame.Valid; decide +kernel)
      (fun same => safe.2 _ (by simp) (congrArg (·.label) same)))

private theorem drive_status (marker : TranscriptFrame.Frame) (safe : Marker marker) (base : Transcript)
    (p fuel : ℕ) (field : NativeFieldVector.State) (world : World) (before : StateAvoids marker base field) :
    StatusAvoids marker base (NativeFieldVector.driveExecute p fuel field world).1 := by
  let collected := (NativeFieldVector.execute p fuel field world).1
  have same := NativeTranscriptExtension.execute_fields p fuel field world
  have ready : StateAvoids marker base collected := ⟨by rw [same.1]; exact before.1, by rw [same.2]; exact before.2⟩
  change StatusAvoids marker base (NativeFieldVector.finishExecute world collected).1
  unfold NativeFieldVector.finishExecute
  split
  · exact ⟨ready, ready.1.trans (AvoidingExtension.finishField marker collected.phase world ready.2 (by rw [safe.1]; decide))⟩
  · exact ready

private def DrawsExtend (marker : TranscriptFrame.Frame) (base : Transcript) (machine : Machine) : Prop :=
  ∀ draw ∈ machine.inner.draws, StateAvoids marker base draw.coefficients

private def Valid (marker : TranscriptFrame.Frame) (base : Transcript) (proof : Instance) (machine : Machine) : Prop :=
  AvoidingExtension marker base machine.inner.state.transcript ∧
    (machine.tailBound = true → ∀ row ∈ proof.rest.val,
      (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit) ∧
    (match machine.inner.control with
    | .sampling _ field =>
      StateAvoids marker base field ∧ StateAvoids marker machine.inner.state.transcript field
    | _ => True) ∧ DrawsExtend marker base machine

private def PreparedValid (marker : TranscriptFrame.Frame) (base current : Transcript) (proof : Instance) : Machine ⊕ (Machine × Request) → Prop
  | .inl stopped => AvoidingExtension marker current stopped.inner.state.transcript ∧ Valid marker base proof stopped
  | .inr (bound,request) =>
    AvoidingExtension marker current bound.inner.state.transcript ∧ AvoidingExtension marker base bound.inner.state.transcript ∧
      (bound.tailBound = true → ∀ row ∈ proof.rest.val,
        (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit) ∧
      AvoidingExtension marker base request.before ∧ request.label.length < TranscriptFrame.lengthLimit ∧
        DrawsExtend marker base bound ∧ request.before = bound.inner.state.transcript

private theorem fail_valid (marker : TranscriptFrame.Frame) (base : Transcript) (proof : Instance) (machine : Machine)
    (previous : Valid marker base proof machine) (reason : NativeGoldPackedZeroVerifier.Error) :
    Valid marker base proof (NativeGoldSingleZeroVerifier.fail machine reason) := ⟨previous.1,previous.2.1,trivial,previous.2.2.2⟩

private theorem finish_valid (marker : TranscriptFrame.Frame) (base : Transcript) (shape : Shape) (proof : Instance) (machine : Machine)
    (previous : Valid marker base proof machine) :
    Valid marker base proof {machine with inner := NativeGoldPackedZeroVerifier.finish (NativeGoldSingleZeroVerifier.statement shape) machine.inner} := by
  unfold NativeGoldPackedZeroVerifier.finish
  split
  · exact ⟨previous.1,previous.2.1,trivial,previous.2.2.2⟩
  · split <;> exact ⟨previous.1,previous.2.1,trivial,previous.2.2.2⟩

private theorem prepare_valid (marker : TranscriptFrame.Frame) (safe : Marker marker) (base : Transcript) (shape : Shape) (proof : Instance) (phase : Ready)
    (machine : Machine) (small : Small shape) (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (previous : Valid marker base proof machine) :
    PreparedValid marker base machine.inner.state.transcript proof (NativeGoldSingleZeroVerifier.prepare phase shape proof machine) := by
  cases phase with
  | equality =>
    simp only [NativeGoldSingleZeroVerifier.prepare]
    split
    · split
      · exact ⟨avoiding_refl marker _,previous.1,previous.2.1,previous.1,by
          change (utf8 "packed zero atomic equality v4").length < TranscriptFrame.lengthLimit
          decide +kernel,previous.2.2.2,rfl⟩
      · exact ⟨avoiding_refl marker _, fail_valid marker base proof machine previous _⟩
    · exact ⟨avoiding_refl marker _,previous.1,previous.2.1,trivial,previous.2.2.2⟩
  | first =>
    simp only [NativeGoldSingleZeroVerifier.prepare]
    split
    · have localExtension := NativeGoldSingleZeroFrameBounds.bind_first_avoiding machine.inner.state.transcript shape proof small first marker (safe.2 _ (by simp))
      have extension := previous.1.trans localExtension
      exact ⟨localExtension,extension,previous.2.1,extension,by
        change (utf8 "packed zero atomic first coins v4").length < TranscriptFrame.lengthLimit
        decide +kernel,previous.2.2.2,rfl⟩
    · exact ⟨avoiding_refl marker _, fail_valid marker base proof machine previous _⟩
  | round =>
    simp only [NativeGoldSingleZeroVerifier.prepare]
    split
    · split
      · exact ⟨avoiding_refl marker _, fail_valid marker base proof machine previous _⟩
      · rename_i expected found
        split
        · exact ⟨avoiding_refl marker _, fail_valid marker base proof machine previous _⟩
        · rename_i bound computed
          have checked := NativeGoldSingleZeroFrameBounds.begin_tail_avoiding machine.inner.state.transcript shape proof expected bound small computed marker (safe.2 _ (by simp)) (safe.2 _ (by simp))
          exact ⟨checked.1,previous.1.trans checked.1,fun _ => checked.2,trivial,previous.2.2.2⟩
    · rename_i active
      have tailBound : machine.tailBound = true := by cases flag : machine.tailBound <;> simp_all
      split
      · split
        · split
          · exact ⟨avoiding_refl marker _, fail_valid marker base proof machine previous _⟩
          · rename_i packet computed
            split
            · exact ⟨avoiding_refl marker _, fail_valid marker base proof machine previous _⟩
            · rename_i message selected
              split
              · have fits := previous.2.1 tailBound message
                  (NativeGoldSingleZeroFrameBounds.single_packet_member proof _ packet message computed selected)
                have bound : AvoidingExtension marker machine.inner.state.transcript (NativeGoldSingleZeroWire.bindRound machine.inner.state.transcript message) := by
                  exact AvoidingExtension.absorb marker _ ⟨1, utf8 "packed round", _⟩
                    ⟨by change (utf8 "packed round").length < TranscriptFrame.lengthLimit; decide +kernel, fits⟩
                    (fun same => safe.2 _ (by simp) (congrArg (·.label) same))
                exact ⟨bound,previous.1.trans bound,previous.2.1,previous.1.trans bound,by
                  change (utf8 "packed independent challenges").length < TranscriptFrame.lengthLimit
                  decide +kernel,previous.2.2.2,rfl⟩
              · exact ⟨avoiding_refl marker _, fail_valid marker base proof machine previous _⟩
        · exact ⟨avoiding_refl marker _, fail_valid marker base proof machine previous _⟩
      · refine ⟨?_, finish_valid marker base shape proof machine previous⟩
        unfold NativeGoldPackedZeroVerifier.finish
        split
        · exact avoiding_refl marker _
        · split <;> exact avoiding_refl marker _

private theorem after_valid (marker : TranscriptFrame.Frame) (base : Transcript) (proof : Instance) (machine : Machine) (request : Request)
    (status : NativeFieldVector.Status) (previous : Valid marker base proof machine) (valid : StatusAvoids marker base status)
    (afterCurrent : StatusAvoids marker machine.inner.state.transcript status) :
    Valid marker base proof (NativeGoldSingleZeroVerifier.afterField proof machine request status) := by
  cases status with
  | suspended field => exact ⟨previous.1,previous.2.1,⟨valid,afterCurrent⟩,previous.2.2.2⟩
  | finished field after =>
    have extended : ∀ draw ∈ machine.inner.draws ++ [⟨request, field, after⟩],
        StateAvoids marker base draw.coefficients := by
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

private theorem tick_valid (marker : TranscriptFrame.Frame) (safe : Marker marker) (base : Transcript) (shape : Shape) (proof : Instance) (machine : Machine) (world : World)
    (small : Small shape) (first : NativeGoldPackedChecks.checkFirst shape proof.first = true)
    (previous : Valid marker base proof machine) :
    Valid marker base proof (NativeGoldSingleZeroVerifier.tickExecute shape proof machine world).1 := by
  cases control : machine.inner.control with
  | finished claims => simpa only [NativeGoldSingleZeroVerifier.tickExecute,control] using previous
  | failed error => simpa only [NativeGoldSingleZeroVerifier.tickExecute,control] using previous
  | ready phase =>
    have checked := prepare_valid marker safe base shape proof phase machine small first previous
    cases computed : NativeGoldSingleZeroVerifier.prepare phase shape proof machine with
    | inl stopped =>
      rw [computed] at checked
      simpa only [NativeGoldSingleZeroVerifier.tickExecute,control,computed] using checked.2
    | inr pair =>
      rcases pair with ⟨bound,request⟩
      rw [computed] at checked
      have checked := checked.2
      change AvoidingExtension marker base bound.inner.state.transcript ∧
        (bound.tailBound = true → ∀ row ∈ proof.rest.val, (NativeLookupRequestWire.rowCodec.encode row).length < TranscriptFrame.lengthLimit) ∧
        AvoidingExtension marker base request.before ∧ request.label.length < TranscriptFrame.lengthLimit ∧
        DrawsExtend marker base bound ∧ request.before = bound.inner.state.transcript at checked
      have prepared := prime_prepare marker safe request.before
      have pending := AvoidingExtension.beginField marker (NativePrimeRequest.prepare request.before .vector) request.label
        NativeFields.goldilocksModulus request.count.val checked.2.2.2.1 (by rw [safe.1]; decide)
      simp only [NativeGoldSingleZeroVerifier.tickExecute,control,computed]
      have fromRequest := prepared.trans pending
      have relative : AvoidingExtension marker bound.inner.state.transcript
          (NativeGoldPackedZeroFieldInvariant.fieldPhase request).pending := by
        rw [← checked.2.2.2.2.2]
        exact fromRequest
      exact ⟨checked.1, checked.2.1,
        ⟨⟨checked.2.2.1.trans fromRequest, checked.2.2.2.1⟩, ⟨relative, checked.2.2.2.1⟩⟩,
        checked.2.2.2.2.1⟩
  | sampling request field =>
    have active : StateAvoids marker base field ∧ StateAvoids marker machine.inner.state.transcript field := by
      simpa only [control] using previous.2.2.1
    have evolved := drive_status marker safe base NativeFields.goldilocksModulus 1 field world active.1
    have afterCurrent := drive_status marker safe machine.inner.state.transcript
      NativeFields.goldilocksModulus 1 field world active.2
    simpa only [NativeGoldSingleZeroVerifier.tickExecute,control] using after_valid marker base proof machine request _ previous evolved afterCurrent

private theorem execute_valid (marker : TranscriptFrame.Frame) (safe : Marker marker) (base : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (machine : Machine) (world : World)
    (small : Small shape) (first : NativeGoldPackedChecks.checkFirst shape proof.first = true) (previous : Valid marker base proof machine) :
    Valid marker base proof (NativeGoldSingleZeroVerifier.execute shape proof fuel machine world).1 := by
  induction fuel generalizing machine with
  | zero => exact previous
  | succ fuel ih => exact ih _ (tick_valid marker safe base shape proof machine world small first previous)

private theorem initialized_valid (marker : TranscriptFrame.Frame) (safe : Marker marker) (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (small : Small shape) :
    Valid marker parent proof (NativeGoldSingleZeroVerifier.execute shape proof fuel (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1 := by
  cases computed : NativeGoldSingleZeroWire.begin parent shape proof with
  | error reason =>
    have terminal : ∃ error, (NativeGoldSingleZeroVerifier.initial parent shape proof).inner.control = .failed error := by
      simp only [NativeGoldSingleZeroVerifier.initial,computed]
      exact ⟨_,rfl⟩
    rw [NativeGoldSingleZeroVerifier.execute_terminal shape proof fuel _ world (Or.inr terminal)]
    simp only [NativeGoldSingleZeroVerifier.initial,computed]
    cases reason with
    | metadata => exact ⟨avoiding_refl marker _, by simp, trivial, by simp [DrawsExtend]⟩
    | first => exact ⟨NativeGoldSingleZeroFrameBounds.bind_shape_avoiding parent shape small marker (safe.2 _ (by simp)), by simp, trivial, by simp [DrawsExtend]⟩
  | ok pair =>
    rcases pair with ⟨bound,info⟩
    have original := NativeGoldSingleZeroWire.begin_spec parent bound shape proof info computed
    have valid : Valid marker parent proof (NativeGoldSingleZeroVerifier.initial parent shape proof) := by
      simp only [NativeGoldSingleZeroVerifier.initial,computed]
      exact ⟨by rw [original.2.2]; exact NativeGoldSingleZeroFrameBounds.bind_shape_avoiding parent shape small marker (safe.2 _ (by simp)),by simp,trivial,by simp [DrawsExtend]⟩
    exact execute_valid marker safe parent shape proof fuel _ world small original.2.1 valid

theorem execute_avoiding (parent : Transcript) (shape : Shape) (proof : Instance) (fuel : ℕ) (world : World)
    (small : Small shape) (marker : TranscriptFrame.Frame) (safe : Marker marker) :
    AvoidingExtension marker parent (NativeGoldSingleZeroVerifier.execute shape proof fuel
      (NativeGoldSingleZeroVerifier.initial parent shape proof) world).1.inner.state.transcript :=
  (initialized_valid marker safe parent shape proof fuel world small).1

end
end FormalProof4FHE.HasteBoots.NativeGoldSingleZeroMarkerExtension
