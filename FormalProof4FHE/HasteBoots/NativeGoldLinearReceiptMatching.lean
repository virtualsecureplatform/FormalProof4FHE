module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence
public import FormalProof4FHE.HasteBoots.OrderedReceiptMatching
@[expose] public section

/-! Equal actual pending bytes and the derived native phase ordinal identify
earlier receipts by position. Arbitrary parent receipt counts are derived,
not supplied. Raw consumed-byte traces fix coefficients on refined fibers,
modulo the existing receipt collision event. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptMatching
open NativeGoldLinearReceiptSequence (Ordered frame)
open NativeGoldNttRelationSampling (Compression)
open NativeGoldLinearReaders (Reader)
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript Observation)
noncomputable section

theorem suffix (before otherBefore : Transcript) (world other : World) (after otherAfter : Compression)
    (offset otherOffset ordinal : ℕ) (input otherInput : Input)
    (left : Ordered before world after offset ordinal input)
    (right : Ordered otherBefore other otherAfter otherOffset ordinal otherInput) (same : input = otherInput) :
    ((after.entries.drop offset).take ordinal).map (frame world) =
      ((otherAfter.entries.drop otherOffset).take ordinal).map (frame other) := by
  have ordered := left.2.symm.trans ((congrArg ReceiptFrameView.frames same).trans right.2)
  have lengths := congrArg List.length ordered
  simp only [List.length_append,List.length_map,List.length_take,Nat.min_eq_left left.1,Nat.min_eq_left right.1] at lengths
  have prefixLength : (ReceiptFrameView.frames before.input).length = (ReceiptFrameView.frames otherBefore.input).length := by omega
  exact OrderedReceiptMatching.suffix_equal _ _ _ _ prefixLength ordered

theorem message {width otherWidth : NativeUsizeMessage.Usize} {fuel otherFuel : ℕ} {world other : World}
    {base otherBase before otherBefore : Transcript} {after otherAfter : Compression} {log otherLog : List Observation}
    {offset otherOffset ordinal i : ℕ} {input otherInput : Input}
    (left : Ordered before world after offset ordinal input)
    (right : Ordered otherBefore other otherAfter otherOffset ordinal otherInput) (same : input = otherInput)
    (less : i < ordinal)
    (reader : Reader width fuel world base after log (offset+i))
    (otherReader : Reader otherWidth otherFuel other otherBase otherAfter otherLog (otherOffset+i)) :
    (NativeTranscript.receipt world reader.entry.1.state.phase.consumed).run.1 =
      (NativeTranscript.receipt other otherReader.entry.1.state.phase.consumed).run.1 := by
  have equal := suffix before otherBefore world other after otherAfter offset otherOffset ordinal input otherInput left right same
  have selected := congrArg (fun entries => entries[i]?) equal
  simp only [List.getElem?_map,List.getElem?_take,List.getElem?_drop,less,ite_true,reader.atEntry,otherReader.atEntry,Option.map_some] at selected
  have frames := Option.some.inj selected
  rw [NativeGoldLinearReceiptSequence.frame_eq reader,NativeGoldLinearReceiptSequence.frame_eq otherReader] at frames
  exact congrArg TranscriptFrame.Frame.message frames

theorem coefficients {A : Type} {past : World → NativeTranscript.Execution A} (replay : ObservationReplay.Replayable past)
    {width otherWidth : NativeUsizeMessage.Usize} {fuel otherFuel : ℕ} {world other : World}
    {base otherBase before otherBefore : Transcript} {after otherAfter : Compression} {log otherLog : List Observation}
    {offset otherOffset ordinal i : ℕ} {input otherInput : Input}
    (left : Ordered before world after offset ordinal input)
    (right : Ordered otherBefore other otherAfter otherOffset ordinal otherInput) (same : input = otherInput)
    (less : i < ordinal)
    (reader : Reader width fuel world base after log (offset+i))
    (otherReader : Reader otherWidth otherFuel other otherBase otherAfter otherLog (otherOffset+i))
    (leftNamed : reader.entry.1.state.phase.consumed ∈ ReceiptPayloadView.payloads (past world).run.2)
    (rightNamed : otherReader.entry.1.state.phase.consumed ∈ ReceiptPayloadView.payloads (past other).run.2)
    (fiber : (ReceiptCandidateCompletion.extend past other).run = (ReceiptCandidateCompletion.extend past world).run) :
    otherReader.entry.1.state.values = reader.entry.1.state.values ∨ ReceiptDigestFixation.Collision (past world).run.2 world :=
  ReceiptDigestFixation.coefficients_on_fiber replay world other NativeFields.goldilocksModulus (by decide +kernel)
    reader.entry.1.state otherReader.entry.1.state (NativeGoldLinearPhaseLineage.traced reader) (NativeGoldLinearPhaseLineage.traced otherReader)
    leftNamed rightNamed fiber (ReceiptDigestFixation.receipt_digest_equal _ _ _ _ (message left right same less reader otherReader))

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptMatching
