module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames
public import FormalProof4FHE.HasteBoots.NativeGoldLinearRootView
import all Init.Data.String.Defs
@[expose] public section

/-! Select the last literal linear binding and count field headers after it.
The typed frame fold never scans inside message payloads. This is an analysis
view, not an added wire check or a native proof-deserializer refinement. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView
open TranscriptFrame (Frame encodeMany)
open NativeCanonicalLookupWire (Source)
open NativeGoldLinearWire (Relations)
open NativeGoldLinearPhaseFrames (requestFrames receiptFrame)
open InputIndexedOracle (Input World)
noncomputable section

abbrev State := Option (Frame × ℕ)

def binding (keys : NativePrefixCodec.Vector Source) (relations : Relations) : Frame :=
  ⟨1,NativeGoldLinearMessage.label,NativeGoldLinearWire.payload keys relations⟩

def update (state : State) (frame : Frame) : State :=
  if frame.kind = 1 ∧ frame.label = NativeGoldLinearMessage.label then some (frame,0)
  else state.map (fun value => (value.1,value.2 + if frame.kind = 4 then 1 else 0))

def scan (frames : List Frame) : State := frames.foldl update none

def fromInput (input : Input) : State := (TranscriptFrame.decodeAll input).bind scan

theorem scan_binding (before : List Frame) (keys : NativePrefixCodec.Vector Source) (relations : Relations) :
    scan (before++[binding keys relations]) = some (binding keys relations,0) := by
  simp only [scan,List.foldl_append,List.foldl_cons,List.foldl_nil,update,binding,and_self,ite_true]

theorem request_from (state : State) (width : NativeUsizeMessage.Usize) :
    (requestFrames width).foldl update state = state.map (fun value => (value.1,value.2+1)) := by
  have typed : NativeTranscript.utf8 "typed request kind" ≠ NativeGoldLinearMessage.label := by decide +kernel
  have prime : NativeTranscript.utf8 "field challenge kind" ≠ NativeGoldLinearMessage.label := by decide +kernel
  cases state with
  | none => simp [requestFrames,update,typed,prime]
  | some value =>
    rcases value with ⟨frame,count⟩
    simp [requestFrames,update,typed,prime]

theorem receipt_from (state : State) (world : World) (collected : NativeFieldVector.State) :
    update state (receiptFrame world collected) = state := by
  cases state with
  | none => rfl
  | some value =>
    rcases value with ⟨frame,count⟩
    simp [receiptFrame,update]

theorem completed_from (state : State) (width : NativeUsizeMessage.Usize) (world : World) (collected : NativeFieldVector.State) :
    (requestFrames width++[receiptFrame world collected]).foldl update state = state.map (fun value => (value.1,value.2+1)) := by
  rw [List.foldl_append,request_from]
  simp only [List.foldl_cons,List.foldl_nil,receipt_from]

theorem request_scan (before : List Frame) (width : NativeUsizeMessage.Usize) :
    scan (before++requestFrames width) = (scan before).map (fun value => (value.1,value.2+1)) := by
  simpa only [scan,List.foldl_append] using request_from (scan before) width

theorem completed_scan (before : List Frame) (width : NativeUsizeMessage.Usize) (world : World) (collected : NativeFieldVector.State) :
    scan (before++(requestFrames width++[receiptFrame world collected])) = (scan before).map (fun value => (value.1,value.2+1)) := by
  simpa only [scan,List.foldl_append] using completed_from (scan before) width world collected

theorem from_encoded (frames : List Frame) (valid : ∀ frame ∈ frames, TranscriptFrame.Valid frame) :
    fromInput (encodeMany frames) = scan frames := by
  rw [fromInput,TranscriptFrame.decodeAll_encodeMany frames valid]
  rfl

theorem unique (input : Input) (leftKeys rightKeys : NativePrefixCodec.Vector Source) (leftRelations rightRelations : Relations)
    (leftOrdinal rightOrdinal : ℕ)
    (left : fromInput input = some (binding leftKeys leftRelations,leftOrdinal+1))
    (right : fromInput input = some (binding rightKeys rightRelations,rightOrdinal+1)) :
    leftKeys = rightKeys ∧ leftRelations = rightRelations ∧ leftOrdinal = rightOrdinal := by
  have same := Option.some.inj (left.symm.trans right)
  have payload := congrArg (fun value : Frame × ℕ => value.1.message) same
  change NativeGoldLinearWire.payload leftKeys leftRelations = NativeGoldLinearWire.payload rightKeys rightRelations at payload
  rw [←NativeGoldLinearRootView.payload,←NativeGoldLinearRootView.payload] at payload
  have decoded := congrArg (NativeExactCodec.read NativeGoldLinearMessage.codec) payload
  rw [NativeExactCodec.read_encode,NativeExactCodec.read_encode] at decoded
  have data := Option.some.inj decoded
  exact ⟨congrArg Prod.fst data,congrArg Prod.snd data,by have count := congrArg Prod.snd same; omega⟩

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearFrameView
