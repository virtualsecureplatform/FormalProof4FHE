module

public import FormalProof4FHE.HasteBoots.NativeTranscriptExtension
import all Init.Data.String.Defs
@[expose] public section

/-! Structural transcript framing is preserved by valid append-only native transitions. This is a proof invariant, not an added verifier check or a Rust decoder refinement claim. -/
namespace FormalProof4FHE.HasteBoots.NativeTranscriptFraming
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript utf8)
open NativeRootMessage (Digest)
open NativeTranscriptExtension (Extends)
noncomputable section

def Framed (state : Transcript) : Prop := ∃ frames : List TranscriptFrame.Frame,
  state.input = TranscriptFrame.encodeMany frames ∧ ∀ frame ∈ frames, TranscriptFrame.Valid frame

private theorem encodeMany_append (first later : List TranscriptFrame.Frame) :
    TranscriptFrame.encodeMany (first++later) = TranscriptFrame.encodeMany first ++ TranscriptFrame.encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,TranscriptFrame.encodeMany,ih,List.append_assoc]

theorem of_decode (state : Transcript) (frames : List TranscriptFrame.Frame)
    (decoded : TranscriptFrame.decodeAll state.input = some frames) : Framed state := by
  have sound := TranscriptFrame.decodeAll_sound state.input frames decoded
  exact ⟨frames,sound.2,sound.1⟩

theorem framed_iff_decode (state : Transcript) : Framed state ↔ (TranscriptFrame.decodeAll state.input).isSome = true := by
  constructor
  · rintro ⟨frames,bytes,valid⟩
    rw [bytes,TranscriptFrame.decodeAll_encodeMany frames valid]
    rfl
  · intro parsed
    cases decoded : TranscriptFrame.decodeAll state.input with
    | none => rw [decoded] at parsed; contradiction
    | some frames => exact of_decode state frames decoded

theorem of_extension {before after : Transcript} (valid : Framed before) (extension : Extends before after) : Framed after := by
  obtain ⟨frames,bytes,framed⟩ := valid
  obtain ⟨suffix,valid,appended,_⟩ := extension
  refine ⟨frames++suffix,?_,?_⟩
  · rw [appended,bytes,encodeMany_append]
  · intro frame member
    rcases List.mem_append.mp member with old | added
    · exact framed frame old
    · exact valid frame added

theorem empty (profile : Digest) : Framed ⟨[],profile⟩ := ⟨[],rfl,by simp⟩

theorem absorb (state : Transcript) (valid : Framed state) (kind : Fin 9) (label message : Input)
    (fits : TranscriptFrame.Valid ⟨kind,label,message⟩) : Framed (NativeTranscript.absorb state kind label message) :=
  of_extension valid (NativeTranscriptExtension.absorb state kind label message fits)

theorem new (application : Input) (profile : Digest) (fits : application.length < TranscriptFrame.lengthLimit) :
    Framed (NativeTranscript.new application profile) := by
  apply absorb _ (absorb _ (absorb _ (empty profile) 0 (utf8 "protocol") (utf8 "HasteBoots framed SHAKE256 v1")
    (by unfold TranscriptFrame.Valid; decide +kernel)) 0 (utf8 "application") application
      ⟨by change (utf8 "application").length < TranscriptFrame.lengthLimit; decide +kernel,fits⟩) 0 (utf8 "trusted profile") (List.ofFn profile)
  exact ⟨by change (utf8 "trusted profile").length < TranscriptFrame.lengthLimit; decide +kernel,by simp only [List.length_ofFn]; decide +kernel⟩

/-- A framed transcript whose decoded frames exclude a designated marker. -/
def Avoids (marker : TranscriptFrame.Frame) (state : Transcript) : Prop :=
  ∃ frames : List TranscriptFrame.Frame, state.input = TranscriptFrame.encodeMany frames ∧
    (∀ frame ∈ frames, TranscriptFrame.Valid frame) ∧ marker ∉ frames

/-- A byte-exact suffix that excludes the marker preserves the invariant. -/
def AvoidingExtension (marker : TranscriptFrame.Frame) (before after : Transcript) : Prop :=
  ∃ suffix : List TranscriptFrame.Frame, (∀ frame ∈ suffix, TranscriptFrame.Valid frame) ∧
    after.input = before.input ++ TranscriptFrame.encodeMany suffix ∧ after.profile = before.profile ∧ marker ∉ suffix

theorem AvoidingExtension.extends {marker : TranscriptFrame.Frame} {before after : Transcript}
    (h : AvoidingExtension marker before after) : Extends before after := by
  obtain ⟨suffix, valid, bytes, profile, _⟩ := h
  exact ⟨suffix, valid, bytes, profile⟩

theorem AvoidingExtension.trans {marker : TranscriptFrame.Frame} {before middle after : Transcript}
    (left : AvoidingExtension marker before middle) (right : AvoidingExtension marker middle after) :
    AvoidingExtension marker before after := by
  obtain ⟨first, firstValid, firstBytes, firstProfile, firstAbsent⟩ := left
  obtain ⟨last, lastValid, lastBytes, lastProfile, lastAbsent⟩ := right
  refine ⟨first ++ last, ?_, ?_, lastProfile.trans firstProfile, ?_⟩
  · intro frame present
    exact (List.mem_append.mp present).elim (firstValid frame) (lastValid frame)
  · rw [lastBytes, firstBytes, encodeMany_append, List.append_assoc]
  · exact fun present => (List.mem_append.mp present).elim firstAbsent lastAbsent

theorem AvoidingExtension.absorb (marker : TranscriptFrame.Frame) (state : Transcript)
    (frame : TranscriptFrame.Frame) (valid : TranscriptFrame.Valid frame) (different : marker ≠ frame) :
    AvoidingExtension marker state (NativeTranscript.absorb state frame.kind frame.label frame.message) :=
  ⟨[frame], by simpa using valid, by simp [NativeTranscript.absorb, TranscriptFrame.encodeMany], rfl,
    by simpa using different⟩

theorem Avoids.of_extension {marker : TranscriptFrame.Frame} {before after : Transcript}
    (initial : Avoids marker before) (extension : AvoidingExtension marker before after) : Avoids marker after := by
  obtain ⟨frames, initialBytes, initialValid, initialAbsent⟩ := initial
  obtain ⟨suffix, suffixValid, appended, _, suffixAbsent⟩ := extension
  refine ⟨frames ++ suffix, ?_, ?_, ?_⟩
  · rw [appended, initialBytes, encodeMany_append]
  · intro frame present
    exact (List.mem_append.mp present).elim (initialValid frame) (suffixValid frame)
  · exact fun present => (List.mem_append.mp present).elim initialAbsent suffixAbsent

theorem Avoids.new (marker : TranscriptFrame.Frame) (application : Input) (profile : Digest)
    (fits : application.length < TranscriptFrame.lengthLimit) (kind : marker.kind ≠ 0) :
    Avoids marker (NativeTranscript.new application profile) := by
  have empty : Avoids marker ⟨[], profile⟩ := ⟨[], rfl, by simp, by simp⟩
  refine ((empty.of_extension (AvoidingExtension.absorb marker _
    ⟨0, utf8 "protocol", utf8 "HasteBoots framed SHAKE256 v1"⟩
    (by unfold TranscriptFrame.Valid; decide +kernel) (fun same => kind (congrArg (·.kind) same)))).of_extension
    (AvoidingExtension.absorb marker _ ⟨0, utf8 "application", application⟩
      ⟨by change (utf8 "application").length < _; decide +kernel, fits⟩
      (fun same => kind (congrArg (·.kind) same)))).of_extension
    (AvoidingExtension.absorb marker _ ⟨0, utf8 "trusted profile", List.ofFn profile⟩
      ⟨by change (utf8 "trusted profile").length < _; decide +kernel,
        by simp only [List.length_ofFn]; decide +kernel⟩ (fun same => kind (congrArg (·.kind) same)))

theorem challenge_bytes (state : Transcript) (label : Input) (count : ℕ) (world : World)
    (labelFits : label.length < TranscriptFrame.lengthLimit) (countFits : count < TranscriptFrame.lengthLimit) :
    Extends state (NativeTranscript.challengeBytes world state label count).run.1.2 := by
  exact (NativeTranscriptExtension.absorb state 2 label (TranscriptFrame.littleEndian 8 count)
    ⟨labelFits,by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩).trans
    (NativeTranscriptExtension.absorb _ 3 label _ ⟨labelFits,by
      change (InputIndexedOracle.bytes world _ 0 count).length < _
      simpa only [InputIndexedOracle.bytes,List.length_ofFn] using countFits⟩)
theorem AvoidingExtension.challenge_bytes (marker : TranscriptFrame.Frame) (state : Transcript)
    (label : Input) (count : ℕ) (world : World)
    (labelFits : label.length < TranscriptFrame.lengthLimit) (countFits : count < TranscriptFrame.lengthLimit)
    (header : marker.kind ≠ 2) (receipt : marker.kind ≠ 3) :
    AvoidingExtension marker state (NativeTranscript.challengeBytes world state label count).run.1.2 := by
  exact (AvoidingExtension.absorb marker state ⟨2, label, TranscriptFrame.littleEndian 8 count⟩
    ⟨labelFits, by rw [TranscriptFrame.littleEndian_length]; decide +kernel⟩
    (fun same => header (congrArg (·.kind) same))).trans
    (AvoidingExtension.absorb marker _ ⟨3, label, _⟩ ⟨labelFits, by
      change (InputIndexedOracle.bytes world _ 0 count).length < _
      simpa only [InputIndexedOracle.bytes, List.length_ofFn] using countFits⟩
      (fun same => receipt (congrArg (·.kind) same)))

theorem AvoidingExtension.beginField (marker : TranscriptFrame.Frame) (state : Transcript)
    (label : Input) (p count : ℕ) (labelFits : label.length < TranscriptFrame.lengthLimit)
    (kind : marker.kind ≠ 4) :
    AvoidingExtension marker state (NativeTranscript.beginField state label p count).run.1.pending :=
  AvoidingExtension.absorb marker state ⟨4, label,
    TranscriptFrame.littleEndian 16 p ++ TranscriptFrame.littleEndian 8 count⟩
    ⟨labelFits, by simp only [List.length_append, TranscriptFrame.littleEndian_length]; decide +kernel⟩
    (fun same => kind (congrArg (·.kind) same))

theorem AvoidingExtension.finishField (marker : TranscriptFrame.Frame) (phase : NativeTranscript.FieldPhase)
    (world : World) (labelFits : phase.label.length < TranscriptFrame.lengthLimit) (kind : marker.kind ≠ 5) :
    AvoidingExtension marker phase.pending (NativeTranscript.finishField world phase).run.1 :=
  AvoidingExtension.absorb marker phase.pending ⟨5, phase.label, _⟩
    ⟨labelFits, by
      change (NativeTranscript.receipt world phase.consumed).run.1.length < _
      rw [NativeTranscript.receipt_length]
      decide +kernel⟩ (fun same => kind (congrArg (·.kind) same))

end
end FormalProof4FHE.HasteBoots.NativeTranscriptFraming
