module
public import FormalProof4FHE.HasteBoots.NativeTranscriptFraming
import all Init.Data.String.Defs
@[expose] public section

/-! Valid native transcript extensions retain every ordered direct source
mention. Adjacent single-opening pairs already present in the parent survive
appending; new pairs at the boundary may add mentions. No root is deduplicated. -/
namespace FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
open NativeTranscript (Transcript)
open NativeRootInputView (mentions frameSources single)
open NativeTranscriptExtension (Extends)
open NativeTranscriptFraming (Framed)

theorem prefix_mentions (before after : List TranscriptFrame.Frame) :
    (mentions before).Sublist (mentions (before++after)) := by
  induction before with
  | nil => exact List.nil_sublist _
  | cons frame tail ih =>
      cases tail with
      | nil =>
          simp only [mentions,List.cons_append,List.nil_append,List.append_nil]
          rw [List.append_assoc]
          exact List.sublist_append_left _ _
      | cons next rest =>
          change ((frameSources frame).getD [] ++ (single frame next).toList ++ mentions (next::rest)).Sublist
            ((frameSources frame).getD [] ++ (single frame next).toList ++ mentions ((next::rest)++after))
          exact List.Sublist.append (List.Sublist.refl _) ih

theorem direct {before after : Transcript} (framed : Framed before) (extension : Extends before after) :
    (NativeParentLedger.direct before.input).Sublist (NativeParentLedger.direct after.input) := by
  obtain ⟨frames,bytes,valid⟩ := framed
  have decoded : TranscriptFrame.decodeAll before.input = some frames := by
    rw [bytes]
    exact TranscriptFrame.decodeAll_encodeMany frames valid
  obtain ⟨suffix,later⟩ := extension.frames frames decoded
  simp only [NativeParentLedger.direct,NativeRootInputView.raw,decoded,later,Option.map_some,Option.getD_some]
  exact prefix_mentions frames suffix

private theorem appendFrames (left right : List TranscriptFrame.Frame) :
    TranscriptFrame.encodeMany (left ++ right) =
      TranscriptFrame.encodeMany left ++ TranscriptFrame.encodeMany right := by
  induction left with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.cons_append, TranscriptFrame.encodeMany, ih, List.append_assoc]

private theorem babyBearBinding_decode (parent target : Transcript)
    (binding : NativeBabyBearKeySwitchBinding.Binding) (before after : List TranscriptFrame.Frame)
    (decoded : TranscriptFrame.decodeAll parent.input = some before)
    (fits : (NativeBabyBearKeySwitchBinding.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (afterValid : ∀ frame ∈ after, TranscriptFrame.Valid frame)
    (targetBytes : target.input = (NativeBabyBearKeySwitchBinding.append parent binding).input ++
      TranscriptFrame.encodeMany after) :
    TranscriptFrame.decodeAll target.input = some (before ++
      ⟨1, NativeBabyBearKeySwitchBinding.label, NativeBabyBearKeySwitchBinding.codec.encode binding⟩ :: after) := by
  have ⟨beforeValid, beforeBytes⟩ := TranscriptFrame.decodeAll_sound parent.input before decoded
  let frame : TranscriptFrame.Frame :=
    ⟨1, NativeBabyBearKeySwitchBinding.label, NativeBabyBearKeySwitchBinding.codec.encode binding⟩
  have frameValid : TranscriptFrame.Valid frame := by
    refine ⟨?_, fits⟩
    change NativeBabyBearKeySwitchBinding.label.length < TranscriptFrame.lengthLimit
    decide +kernel
  have bytes : target.input = TranscriptFrame.encodeMany (before ++ frame :: after) := by
    rw [targetBytes]
    change (parent.input ++ TranscriptFrame.encode frame) ++ TranscriptFrame.encodeMany after = _
    rw [beforeBytes, appendFrames]
    simp only [TranscriptFrame.encodeMany, List.append_assoc]
  have valid : ∀ f ∈ before ++ frame :: after, TranscriptFrame.Valid f := by
    intro f present
    rcases List.mem_append.mp present with prior | later
    · exact beforeValid f prior
    · rcases List.mem_cons.mp later with rfl | rest
      · exact frameValid
      · exact afterValid f rest
  rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid]

private theorem babyBearBinding_frames (parent target : Transcript)
    (binding : NativeBabyBearKeySwitchBinding.Binding) (before : List TranscriptFrame.Frame)
    (decoded : TranscriptFrame.decodeAll parent.input = some before)
    (fits : (NativeBabyBearKeySwitchBinding.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (extension : Extends (NativeBabyBearKeySwitchBinding.append parent binding) target) :
    ∃ after : List TranscriptFrame.Frame,
      TranscriptFrame.decodeAll target.input = some (before ++
        ⟨1, NativeBabyBearKeySwitchBinding.label, NativeBabyBearKeySwitchBinding.codec.encode binding⟩ :: after) := by
  obtain ⟨after, afterValid, targetBytes, _⟩ := extension
  exact ⟨after, babyBearBinding_decode parent target binding before after decoded fits afterValid targetBytes⟩

theorem babyBearIncrement_mem (parent target : Transcript)
    (binding : NativeBabyBearKeySwitchBinding.Binding) (source : NativeCanonicalLookupWire.Source)
    (degree : binding.degree.val = 6)
    (selected : NativeBabyBearKeySwitchBinding.incrementSource binding 7 = some source)
    (framed : Framed parent)
    (fits : (NativeBabyBearKeySwitchBinding.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (extension : Extends (NativeBabyBearKeySwitchBinding.append parent binding) target) :
    source ∈ NativeParentLedger.direct target.input := by
  obtain ⟨before, bytes, valid⟩ := framed
  have decoded : TranscriptFrame.decodeAll parent.input = some before := by
    rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid]
  obtain ⟨after, found⟩ := babyBearBinding_frames parent target binding before decoded fits extension
  simp only [NativeParentLedger.direct, NativeRootInputView.raw, found, Option.map_some, Option.getD_some]
  exact (NativeRootInputView.recognized_sources _ _
    (List.mem_append_right _ List.mem_cons_self) _
    (NativeRootInputView.babyBearIncrement_complete binding source degree selected)).subset
      List.mem_cons_self

/-- The byte input of the challenge fixes the binding at the first frame after
a common, complete parent. Later frames may differ in decomposition hypotheses. -/
theorem babyBearBinding_eq_of_input_eq (parent otherParent target otherTarget : Transcript)
    (binding otherBinding : NativeBabyBearKeySwitchBinding.Binding)
    (framed : Framed parent)
    (parentEq : parent.input = otherParent.input)
    (inputEq : target.input = otherTarget.input)
    (fits : (NativeBabyBearKeySwitchBinding.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (otherFits : (NativeBabyBearKeySwitchBinding.codec.encode otherBinding).length < TranscriptFrame.lengthLimit)
    (extension : Extends (NativeBabyBearKeySwitchBinding.append parent binding) target)
    (otherExtension : Extends (NativeBabyBearKeySwitchBinding.append otherParent otherBinding) otherTarget) :
    binding = otherBinding := by
  obtain ⟨before, bytes, valid⟩ := framed
  have decoded : TranscriptFrame.decodeAll parent.input = some before := by
    rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid]
  obtain ⟨after, found⟩ := babyBearBinding_frames parent target binding before decoded fits extension
  obtain ⟨otherAfter, otherFound⟩ := babyBearBinding_frames otherParent otherTarget otherBinding before
    (parentEq ▸ decoded) otherFits otherExtension
  rw [inputEq, otherFound] at found
  have frames := List.append_cancel_left (Option.some.inj found)
  have frame := (List.cons.inj frames).1
  have payload := congrArg TranscriptFrame.Frame.message frame
  have exactRead := congrArg (NativeExactCodec.read NativeBabyBearKeySwitchBinding.codec) payload
  rw [NativeExactCodec.read_encode, NativeExactCodec.read_encode] at exactRead
  exact (Option.some.inj exactRead).symm

/-- A transcript extension that does not replace the outer key-switch binding. -/
def ExtendsWithoutKeySwitch (before after : Transcript) : Prop :=
  ∃ suffix : List TranscriptFrame.Frame,
    (∀ frame ∈ suffix, TranscriptFrame.Valid frame) ∧
    after.input = before.input ++ TranscriptFrame.encodeMany suffix ∧
    after.profile = before.profile ∧
    ∀ frame ∈ suffix, ¬ (frame.kind = 1 ∧ frame.label = NativeBabyBearKeySwitchBinding.label)

theorem ExtendsWithoutKeySwitch.extends {before after : Transcript}
    (extension : ExtendsWithoutKeySwitch before after) : Extends before after := by
  obtain ⟨suffix, valid, bytes, profile, _⟩ := extension
  exact ⟨suffix, valid, bytes, profile⟩

theorem ExtendsWithoutKeySwitch.trans {before middle after : Transcript}
    (earlier : ExtendsWithoutKeySwitch before middle)
    (later : ExtendsWithoutKeySwitch middle after) : ExtendsWithoutKeySwitch before after := by
  obtain ⟨first, firstValid, firstBytes, firstProfile, firstAbsent⟩ := earlier
  obtain ⟨last, lastValid, lastBytes, lastProfile, lastAbsent⟩ := later
  refine ⟨first ++ last, ?_, ?_, lastProfile.trans firstProfile, ?_⟩
  · intro frame member
    rcases List.mem_append.mp member with old | new
    · exact firstValid frame old
    · exact lastValid frame new
  · rw [lastBytes, firstBytes, appendFrames, List.append_assoc]
  · intro frame member
    rcases List.mem_append.mp member with old | new
    · exact firstAbsent frame old
    · exact lastAbsent frame new

theorem ExtendsWithoutKeySwitch.refl (state : Transcript) : ExtendsWithoutKeySwitch state state :=
  ⟨[], by simp, by simp [TranscriptFrame.encodeMany], rfl, by simp⟩

theorem ExtendsWithoutKeySwitch.absorb (state : Transcript) (frame : TranscriptFrame.Frame)
    (valid : TranscriptFrame.Valid frame)
    (different : ¬ (frame.kind = 1 ∧ frame.label = NativeBabyBearKeySwitchBinding.label)) :
    ExtendsWithoutKeySwitch state (NativeTranscript.absorb state frame.kind frame.label frame.message) := by
  refine ⟨[frame], ?_, ?_, rfl, ?_⟩
  · simpa only [List.mem_singleton, forall_eq] using valid
  · simp only [NativeTranscript.absorb, TranscriptFrame.encodeMany, List.append_nil]
  · simpa only [List.mem_singleton, forall_eq] using different

theorem ExtendsWithoutKeySwitch.of_avoiding {before after : Transcript}
    (extension : Extends before after)
    (avoid : ∀ message, NativeTranscriptFraming.AvoidingExtension
      ⟨1, NativeBabyBearKeySwitchBinding.label, message⟩ before after) :
    ExtendsWithoutKeySwitch before after := by
  obtain ⟨suffix, valid, bytes, profile⟩ := extension
  refine ⟨suffix, valid, bytes, profile, ?_⟩
  intro frame member named
  obtain ⟨other, otherValid, otherBytes, _, absent⟩ := avoid frame.message
  have encoded := List.append_cancel_left (bytes.symm.trans otherBytes)
  have same := TranscriptFrame.encodeMany_injective suffix other valid otherValid encoded
  have frameEq : (⟨1, NativeBabyBearKeySwitchBinding.label, frame.message⟩ : TranscriptFrame.Frame) = frame := by
    cases frame
    simp only [TranscriptFrame.Frame.mk.injEq]
    exact ⟨named.1.symm, named.2.symm, True.intro⟩
  exact absent (frameEq.symm ▸ (same ▸ member))

def lastKeySwitchFrame : List TranscriptFrame.Frame → Option TranscriptFrame.Frame
  | [] => none
  | frame :: tail =>
    (lastKeySwitchFrame tail).orElse (fun _ =>
      if frame.kind = 1 ∧ frame.label = NativeBabyBearKeySwitchBinding.label then some frame else none)

private theorem lastKeySwitchFrame_absent (suffix : List TranscriptFrame.Frame)
    (absent : ∀ frame ∈ suffix, ¬ (frame.kind = 1 ∧ frame.label = NativeBabyBearKeySwitchBinding.label)) :
    lastKeySwitchFrame suffix = none := by
  induction suffix with
  | nil => rfl
  | cons head tail ih =>
    rw [lastKeySwitchFrame, ih (fun frame member => absent frame (List.mem_cons_of_mem head member))]
    exact ite_eq_right (absent head List.mem_cons_self)

private theorem lastKeySwitchFrame_prefix (before suffix : List TranscriptFrame.Frame)
    {frame : TranscriptFrame.Frame} (found : lastKeySwitchFrame suffix = some frame) :
    lastKeySwitchFrame (before ++ suffix) = some frame := by
  induction before with
  | nil => exact found
  | cons head tail ih =>
    rw [List.cons_append, lastKeySwitchFrame, ih]
    rfl

def readLatestKeySwitchBinding (input : InputIndexedOracle.Input) :
    Option NativeBabyBearKeySwitchBinding.Binding :=
  (TranscriptFrame.decodeAll input).bind fun frames =>
    (lastKeySwitchFrame frames).bind fun frame => NativeExactCodec.read NativeBabyBearKeySwitchBinding.codec frame.message

theorem readLatestKeySwitchBinding_complete (parent target : Transcript)
    (binding : NativeBabyBearKeySwitchBinding.Binding)
    (framed : Framed parent)
    (fits : (NativeBabyBearKeySwitchBinding.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (extension : ExtendsWithoutKeySwitch (NativeBabyBearKeySwitchBinding.append parent binding) target) :
    readLatestKeySwitchBinding target.input = some binding := by
  obtain ⟨before, bytes, valid⟩ := framed
  have decoded : TranscriptFrame.decodeAll parent.input = some before := by
    rw [bytes, TranscriptFrame.decodeAll_encodeMany _ valid]
  obtain ⟨after, afterValid, targetBytes, _, absent⟩ := extension
  let frame : TranscriptFrame.Frame :=
    ⟨1, NativeBabyBearKeySwitchBinding.label, NativeBabyBearKeySwitchBinding.codec.encode binding⟩
  have found : lastKeySwitchFrame (frame :: after) = some frame := by
    rw [lastKeySwitchFrame, lastKeySwitchFrame_absent after absent]
    rfl
  rw [readLatestKeySwitchBinding, babyBearBinding_decode parent target binding before after decoded fits afterValid targetBytes]
  change (lastKeySwitchFrame (before ++ frame :: after)).bind _ = _
  rw [lastKeySwitchFrame_prefix before _ found, Option.bind_some]
  exact NativeExactCodec.read_encode _ _

theorem babyBearBinding_eq_of_latest_input_eq (parent otherParent target otherTarget : Transcript)
    (binding otherBinding : NativeBabyBearKeySwitchBinding.Binding)
    (framed : Framed parent) (otherFramed : Framed otherParent)
    (fits : (NativeBabyBearKeySwitchBinding.codec.encode binding).length < TranscriptFrame.lengthLimit)
    (otherFits : (NativeBabyBearKeySwitchBinding.codec.encode otherBinding).length < TranscriptFrame.lengthLimit)
    (extension : ExtendsWithoutKeySwitch (NativeBabyBearKeySwitchBinding.append parent binding) target)
    (otherExtension : ExtendsWithoutKeySwitch (NativeBabyBearKeySwitchBinding.append otherParent otherBinding) otherTarget)
    (inputEq : target.input = otherTarget.input) :
    binding = otherBinding := by
  have left := readLatestKeySwitchBinding_complete parent target binding framed fits extension
  have right := readLatestKeySwitchBinding_complete otherParent otherTarget otherBinding otherFramed otherFits otherExtension
  exact Option.some.inj (left.symm.trans ((congrArg readLatestKeySwitchBinding inputEq).trans right))

end FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
