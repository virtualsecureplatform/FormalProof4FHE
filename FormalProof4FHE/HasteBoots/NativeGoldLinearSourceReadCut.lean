module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearRootView
public import FormalProof4FHE.HasteBoots.NativeRootExtensionMentions
public import FormalProof4FHE.HasteBoots.ProgramSourceReadCut
public import FormalProof4FHE.HasteBoots.NativePrimeIndexExtension
@[expose] public section

/-! Ordered literal linear sources survive append-only transcript ancestry.
At the actual first positive read of such an input, including an earlier
prequery, their immutable owner logs are selected from the preceding history.
This is same-world owner stability, not challenge freshness or PP provenance. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut
open NativeTranscript (Transcript Observation)
open NativeCanonicalLookupWire (Source)
open NativeGoldLinearWire (Relations)
open NativeTranscriptFraming (Framed)
open NativeTranscriptExtension (Extends)
open InputIndexedOracle (World)
open OracleProgram (Program run runPrefix)
noncomputable section

private theorem encodeMany_append (first later : List TranscriptFrame.Frame) :
    TranscriptFrame.encodeMany (first++later) = TranscriptFrame.encodeMany first ++ TranscriptFrame.encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,TranscriptFrame.encodeMany,ih,List.append_assoc]

theorem frames (state : Transcript) (priorFrames : List TranscriptFrame.Frame)
    (bytes : state.input = TranscriptFrame.encodeMany priorFrames)
    (sources : NativePrefixCodec.Vector Source) (relations : Relations) :
    (NativeGoldLinearWire.append state sources relations).input = TranscriptFrame.encodeMany
      (priorFrames++[⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload sources relations⟩]) := by
  change state.input ++ TranscriptFrame.encode _ = _
  rw [bytes,encodeMany_append]
  simp only [TranscriptFrame.encodeMany,List.append_nil,NativeGoldLinearMessage.label]

theorem direct (state : Transcript) (sources : NativePrefixCodec.Vector Source) (relations : Relations)
    (framed : Framed state)
    (fits : TranscriptFrame.Valid ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload sources relations⟩) :
    sources.val.Sublist (NativeParentLedger.direct (NativeGoldLinearWire.append state sources relations).input) := by
  obtain ⟨priorFrames,bytes,valid⟩ := framed
  rw [frames state priorFrames bytes sources relations]
  have allValid : ∀ frame ∈ priorFrames++[⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload sources relations⟩],
      TranscriptFrame.Valid frame := by
    intro frame member
    rcases List.mem_append.mp member with old | added
    · exact valid frame old
    · cases List.mem_singleton.mp added; exact fits
  change sources.val.Sublist ((NativeRootInputView.raw _).getD [])
  rw [NativeRootInputView.raw_complete _ allValid,Option.getD_some]
  exact NativeRootInputView.recognized_sources _ _ (by simp) _ (NativeGoldLinearRootView.complete sources relations)

theorem extended (state after : Transcript) (sources : NativePrefixCodec.Vector Source) (relations : Relations)
    (framed : Framed state)
    (fits : TranscriptFrame.Valid ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload sources relations⟩)
    (extension : Extends (NativeGoldLinearWire.append state sources relations) after) :
    sources.val.Sublist (NativeParentLedger.direct after.input) := by
  have boundFramed : Framed (NativeGoldLinearWire.append state sources relations) :=
    NativeTranscriptFraming.absorb state framed 1 NativeGoldLinearMessage.label _ fits
  exact (direct state sources relations framed fits).trans (NativeRootExtensionMentions.direct boundFramed extension)

theorem prime_pending (state prior : Transcript) (sources : NativePrefixCodec.Vector Source) (relations : Relations)
    (framed : Framed state)
    (fits : TranscriptFrame.Valid ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload sources relations⟩)
    (extension : Extends (NativeGoldLinearWire.append state sources relations) prior)
    (p : ℕ) (kind : TypedFieldRequest.Kind) (label : InputIndexedOracle.Input) (count : NativeUsizeMessage.Usize)
    (labelFits : label.length < TranscriptFrame.lengthLimit) :
    sources.val.Sublist (NativeParentLedger.direct (NativePrimeRequest.phase p prior kind label count).pending.input) := by
  apply extended state _ sources relations framed fits
  exact extension.trans ((NativePrimeIndexExtension.prime_prepare prior kind).trans
    (NativeTranscriptExtension.beginField _ label p count.val labelFits))

theorem first_entries {A : Type} (state after : Transcript) (sources : NativePrefixCodec.Vector Source) (relations : Relations)
    (framed : Framed state)
    (fits : TranscriptFrame.Valid ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload sources relations⟩)
    (extension : Extends (NativeGoldLinearWire.append state sources relations) after)
    {program : Program A} {world : World}
    (first : ProgramFirstStreamRead.First program world after.input) :
    (sources.val.map (fun key => (key,SourceHistoryOwnerLog.selected
      (runPrefix first.position program world).run.2 key.1 key.2))).Sublist
        (ProgramSourceReadCut.entries program first.position world) := by
  rw [ProgramSourceReadCut.first_entries first]
  exact ((extended state after sources relations framed fits extension).trans
    (ProgramSourceReadCut.direct_sourceKeys _ _)).map _

theorem owner (dummy : NativeRootMessage.Digest) {A : Type}
    (state after : Transcript) (sources : NativePrefixCodec.Vector Source) (relations : Relations)
    (framed : Framed state)
    (fits : TranscriptFrame.Valid ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload sources relations⟩)
    (extension : Extends (NativeGoldLinearWire.append state sources relations) after)
    {program : Program A} {world : World}
    (first : ProgramFirstStreamRead.First program world after.input) (key : Source) (member : key ∈ sources.val) :
    SourceHistoryOwnerLog.selected (run program world).run.2 key.1 key.2 =
      SourceHistoryOwnerLog.selected (runPrefix first.position program world).run.2 key.1 key.2 := by
  apply ProgramSourceReadCut.resolved dummy first key
  rw [←ProgramSourceReadCut.sourceKeys_eq_native dummy]
  exact ((extended state after sources relations framed fits extension).trans
    (ProgramSourceReadCut.direct_sourceKeys _ _)).subset member
end
end FormalProof4FHE.HasteBoots.NativeGoldLinearSourceReadCut
