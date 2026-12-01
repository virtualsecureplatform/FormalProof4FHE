module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseLineage
public import FormalProof4FHE.HasteBoots.ReceiptSequence
import all Init.Data.String.Defs
@[expose] public section

/-! Exact receipt lists at every original linear phase. The arbitrary parent
receipt prefix is retained; new receipts are indexed by native phase, with
multiplicity, separately from any prefilled compression-entry prefix. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence
open NativeGoldNttRelationSampling (Draw Compression Result sample step step_spec)
open NativeGoldLinearSampling (Trace request)
open NativeGoldLinearReaders (Reader)
open NativeGoldLinearReaderCuts (phase)
open NativeGoldLinearPhaseFrames (requestFrames receiptFrame)
open NativeTranscript (Transcript Observation)
open NativeUsizeMessage (Usize)
open InputIndexedOracle (World)
open OracleProgram (run)
open ReceiptSequence (Framed)
open ReceiptFrameView (frames)
noncomputable section

abbrev Entry := Draw × NativeGoldCoefficientsQuery.Pair

def frame (world : World) (entry : Entry) : TranscriptFrame.Frame := receiptFrame world entry.1.state

theorem frame_eq {width : Usize} {fuel : ℕ} {world : World} {base : Transcript} {after : Compression}
    {log : List Observation} {ordinal : ℕ} (reader : Reader width fuel world base after log ordinal) :
    frame world reader.entry = ReceiptFrameView.frame world reader.entry.1.state.phase := by
  simp only [frame,receiptFrame,ReceiptFrameView.frame,(NativeGoldLinearPhaseLineage.fields reader).2]

theorem pending (width : Usize) (parent : Transcript) (framed : Framed parent) :
    Framed (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector NativeGoldLinearPhaseFrames.label width).pending ∧
    frames (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector NativeGoldLinearPhaseFrames.label width).pending.input = frames parent.input := by
  have appended := ReceiptSequence.append parent _ (requestFrames width) framed
    (NativeGoldLinearPhaseFrames.request_valid width) (NativeGoldLinearPhaseFrames.pending_input width parent)
  simpa [requestFrames] using appended

theorem finished (width : Usize) (fuel : ℕ) (parent : Transcript) (world : World)
    (state : NativeFieldVector.State) (next : Transcript) (framed : Framed parent)
    (computed : (run (sample fuel (request width parent)) world).run.1 = .finished state next) :
    Framed next ∧ frames next.input = frames parent.input ++ [receiptFrame world state] := by
  have appended := ReceiptSequence.append parent next (requestFrames width++[receiptFrame world state]) framed
    (by
      intro entry member
      rcases List.mem_append.mp member with requested | receipt
      · exact NativeGoldLinearPhaseFrames.request_valid width entry requested
      · cases List.mem_singleton.mp receipt
        exact NativeGoldLinearPhaseFrames.receipt_valid world state)
    (NativeGoldLinearPhaseFrames.finished width fuel parent world state next computed).1
  simpa [requestFrames,receiptFrame] using appended

theorem trace {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {log : List Observation} (executed : Trace width fuel world count before result log)
    (after : Compression) (done : result = .done after) :
    Framed before.parent → ∃ suffix : List Entry, after.entries = before.entries ++ suffix ∧ suffix.length = count ∧
      Framed after.parent ∧ frames after.parent.input = frames before.parent.input ++ suffix.map (frame world) ∧
      ∀ index : Fin count, ∃ entry, suffix[index.val]? = some entry ∧
        frames (NativeGoldLinearPhaseTrace.pending entry).input = frames before.parent.input ++ (suffix.take index.val).map (frame world) := by
  induction executed with
  | done progress =>
    intro framed
    cases done
    refine ⟨[],by simp,rfl,framed,by simp,?_⟩
    exact fun index => Fin.elim0 index
  | stopped remaining progress status log executed result stopped =>
    cases computed : step progress (request width progress.parent) status <;> simp_all
  | passed remaining progress next status log later result executed advanced tail ih =>
    intro framed
    obtain ⟨state,parent,pair,statusAt,paired,same⟩ := step_spec progress next _ status advanced
    have collected := (congrArg Prod.fst executed).trans statusAt
    have first := finished width fuel progress.parent world state parent framed collected
    have nextFrames : Framed next.parent ∧ frames next.parent.input = frames progress.parent.input ++ [receiptFrame world state] := by
      simpa only [same] using first
    obtain ⟨suffix,entries,length,finalFramed,finalFrames,phases⟩ := ih done nextFrames.1
    let head : Entry := (⟨request width progress.parent,state,parent⟩,pair)
    refine ⟨head::suffix,?_,by simp only [List.length_cons,length],finalFramed,?_,?_⟩
    · rw [entries,same]
      simp only [head,List.append_assoc,List.singleton_append]
    · rw [finalFrames,nextFrames.2]
      simp only [List.map_cons,List.append_assoc,List.singleton_append,frame,head]
    · intro index
      by_cases zero : index.val = 0
      · refine ⟨head,by simp only [zero,List.getElem?_cons_zero],?_⟩
        change frames (NativePrimeRequest.phase NativeFields.goldilocksModulus progress.parent .vector NativeGoldLinearPhaseFrames.label width).pending.input = _
        rw [(pending width progress.parent framed).2,zero]
        simp only [List.take_zero,List.map_nil,List.append_nil]
      · let laterIndex : Fin remaining := ⟨index.val-1,by have := index.isLt; omega⟩
        obtain ⟨entry,atEntry,entryFrames⟩ := phases laterIndex
        have position : index.val = laterIndex.val+1 := by dsimp only [laterIndex]; omega
        refine ⟨entry,?_,?_⟩
        · rw [position,List.getElem?_cons_succ]
          exact atEntry
        · rw [entryFrames,nextFrames.2,position,List.take_succ_cons,List.map_cons]
          simp only [frame,head,List.append_assoc,List.singleton_append]


def Ordered (before : Transcript) (world : World) (after : Compression) (offset ordinal : ℕ)
    (input : InputIndexedOracle.Input) : Prop :=
  ordinal ≤ (after.entries.drop offset).length ∧ frames input = frames before.input ++
    ((after.entries.drop offset).take ordinal).map (frame world)

theorem reader {width : Usize} {fuel : ℕ} {world : World} {count : ℕ} {before : Compression}
    {result : Result} {traceLog history : List Observation}
    (executed : Trace width fuel world count before result traceLog) (after : Compression) (done : result = .done after)
    (framed : Framed before.parent) (index : Fin count)
    (reader : Reader width fuel world before.parent after history (before.entries.length+index.val)) :
    Ordered before.parent world after before.entries.length index.val (phase reader).pending.input := by
  obtain ⟨suffix,entries,length,_,_,phases⟩ := trace executed after done framed
  obtain ⟨entry,atEntry,entryFrames⟩ := phases index
  have actual : after.entries[before.entries.length+index.val]? = some entry := by
    rw [entries]
    simpa only [List.getElem?_append_right,le_add_iff_nonneg_right,Nat.zero_le,add_tsub_cancel_left] using atEntry
  have same := Option.some.inj (reader.atEntry.symm.trans actual)
  constructor
  · rw [entries,List.drop_left,length]
    exact Nat.le_of_lt index.isLt
  · change frames (NativeGoldLinearPhaseTrace.pending reader.entry).input = _
    rw [same,entries,List.drop_left]
    exact entryFrames

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearReceiptSequence
