module

public import FormalProof4FHE.HasteBoots.SingleOpeningFieldInputView
public import FormalProof4FHE.HasteBoots.NativeFields

@[expose] public section

namespace FormalProof4FHE.HasteBoots.NativeBabyBearSingleFieldInput

open InputIndexedOracle (Input)
open NativeRootMessage (Digest)
open NativeTranscript (utf8)
open NativeUsizeMessage (Usize)
open TranscriptFrame (Frame encodeMany littleEndian)
open SingleOpeningFieldInputView (Data contextFrame openingFrame typedFrame primeFrame readBinding)

/-- The single-opening challenge binds a distinct label and the BabyBear
modulus. Context and opening frames share the canonical unsigned wire layout. -/
def label : Input := utf8 "mw random linear test"

def fieldFrame (count : Usize) : Frame :=
  ⟨4, label, littleEndian 16 NativeFields.babyBearModulus ++ littleEndian 8 count.val⟩

structure View where
  before : List Frame
  data : Data
  count : Usize

def View.frames (view : View) : List Frame :=
  view.before ++ [contextFrame view.data, openingFrame view.data, typedFrame, primeFrame, fieldFrame view.count]

def View.phase (view : View) (profile : Digest) : NativeTranscript.FieldPhase :=
  NativePrimeRequest.phase NativeFields.babyBearModulus
    (NativeGoldPcsBinding.appendBound ⟨encodeMany view.before, profile⟩ view.data.context view.data.root view.data.query view.data.claimed)
    .vector label view.count

def readFrames : List Frame → Option View
  | field :: prime :: typed :: opening :: context :: rest => do
    let count ← NativeIndexInputView.readU64 (field.message.drop 16)
    if field = fieldFrame count ∧ prime = primeFrame ∧ typed = typedFrame ∧ 0 < count.val then
      let data ← readBinding context opening
      some ⟨rest.reverse, data, count⟩
    else none
  | _ => none

def parse (input : Input) : Option View :=
  (TranscriptFrame.decodeAll input).bind (fun frames => readFrames frames.reverse)

theorem phase_input (view : View) (profile : Digest) : (view.phase profile).pending.input = encodeMany view.frames := by
  rw [View.frames, SingleOpeningExposure.encodeMany_append]
  simp only [View.phase, NativePrimeRequest.phase, NativeTranscript.beginField, NativePrimeRequest.prepare,
    TypedFieldRequest.prepare, NativeGoldPcsBinding.appendBound, NativeTranscript.appendBytes, NativeTranscript.absorb,
    encodeMany, fieldFrame, primeFrame, typedFrame, contextFrame, openingFrame, SingleOpeningExposure.contextFrame,
    SingleOpeningExposure.openingFrame, List.append_nil, List.append_assoc]
  rfl

theorem readFrames_sound (frames : List Frame) (view : View) (found : readFrames frames = some view) :
    frames = view.frames.reverse ∧ 0 < view.count.val := by
  unfold readFrames at found
  split at found
  next field prime typed opening context rest =>
    obtain ⟨count, _, found⟩ := Option.bind_eq_some_iff.mp found
    split at found
    next checks =>
      obtain ⟨data, binding, equal⟩ := Option.bind_eq_some_iff.mp found
      cases Option.some.inj equal
      have parts := SingleOpeningFieldInputView.readBinding_sound context opening data binding
      refine ⟨?_, checks.2.2.2⟩
      simp only [View.frames, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.reverse_reverse]
      rw [checks.1, checks.2.1, checks.2.2.1, parts.1, parts.2]
    next => contradiction
  next => contradiction

theorem parse_sound (input : Input) (view : View) (parsed : parse input = some view) (profile : Digest) :
    (view.phase profile).pending.input = input ∧ 0 < view.count.val ∧
      ∀ entry ∈ view.frames, TranscriptFrame.Valid entry := by
  obtain ⟨frames, decoded, found⟩ := Option.bind_eq_some_iff.mp parsed
  obtain ⟨same, positive⟩ := readFrames_sound frames.reverse view found
  have equal : frames = view.frames := by
    simpa only [List.reverse_reverse] using congrArg List.reverse same
  obtain ⟨valid, inputEq⟩ := TranscriptFrame.decodeAll_sound input frames decoded
  rw [equal] at valid inputEq
  exact ⟨by rw [phase_input, inputEq], positive, valid⟩

theorem parse_native (view : View) (profile : Digest) (positive : 0 < view.count.val)
    (valid : ∀ entry ∈ view.frames, TranscriptFrame.Valid entry) :
    parse (view.phase profile).pending.input = some view := by
  have tail : (fieldFrame view.count).message.drop 16 = littleEndian 8 view.count.val := by
    change (littleEndian 16 NativeFields.babyBearModulus ++ littleEndian 8 view.count.val).drop 16 = _
    simpa only [TranscriptFrame.littleEndian_length] using
      (List.drop_left (l₁ := littleEndian 16 NativeFields.babyBearModulus) (l₂ := littleEndian 8 view.count.val))
  rw [phase_input, parse, TranscriptFrame.decodeAll_encodeMany _ valid, Option.bind_some]
  cases view
  simp only [View.frames, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    readFrames, tail, NativeIndexInputView.readU64_encode, Option.bind_eq_bind, Option.bind_some, positive, and_self,
    ite_true, SingleOpeningFieldInputView.readBinding_native, List.reverse_reverse]

/-- The parsed single-opening key names the same root used by the
shared checkpoint ledger. -/
theorem parse_mentions (input : Input) (view : View) (parsed : parse input = some view) (profile : Digest) :
    (view.data.context, view.data.root) ∈ NativeParentLedger.direct input := by
  obtain ⟨key, _, valid⟩ := parse_sound input view parsed profile
  have mentioned := SingleOpeningExposure.mentioned view.before [typedFrame, primeFrame, fieldFrame view.count]
    view.data.context view.data.root view.data.query view.data.claimed valid
  rw [← key, phase_input]
  exact mentioned

end FormalProof4FHE.HasteBoots.NativeBabyBearSingleFieldInput
