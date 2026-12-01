module
public import FormalProof4FHE.HasteBoots.NativeGoldLinearReaders
public import FormalProof4FHE.HasteBoots.NativeFieldReceipt
import all Init.Data.String.Defs
@[expose] public section

/-! Exact original linear prime-field request and receipt frames. Rejected
candidate chunks change the raw consumed-byte receipt, but neither insert
frames nor replace the original pending request. -/
namespace FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames
open InputIndexedOracle (Input World)
open NativeTranscript (Transcript utf8)
open NativeUsizeMessage (Usize)
open TranscriptFrame (Frame encodeMany littleEndian)
open OracleProgram (run)
noncomputable section

def label : Input := utf8 "packed linear independent challenges"

def requestFrames (width : Usize) : List Frame :=
  [⟨1,utf8 "typed request kind",TypedFieldRequest.kindBytes .vector⟩,
   ⟨1,utf8 "field challenge kind",utf8 "prime vector"⟩,
   ⟨4,label,littleEndian 16 NativeFields.goldilocksModulus ++ littleEndian 8 width.val⟩]

def receiptFrame (world : World) (state : NativeFieldVector.State) : Frame :=
  ⟨5,label,(NativeTranscript.receipt world state.phase.consumed).run.1⟩

theorem request_valid (width : Usize) : ∀ frame ∈ requestFrames width, TranscriptFrame.Valid frame := by
  intro frame member
  simp only [requestFrames,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl
  · unfold TranscriptFrame.Valid
    decide +kernel
  · unfold TranscriptFrame.Valid
    decide +kernel
  · constructor
    · change label.length < TranscriptFrame.lengthLimit
      decide +kernel
    · simp only [List.length_append,TranscriptFrame.littleEndian_length]
      decide +kernel

theorem receipt_valid (world : World) (state : NativeFieldVector.State) : TranscriptFrame.Valid (receiptFrame world state) := by
  constructor
  · change label.length < TranscriptFrame.lengthLimit
    decide +kernel
  · change (NativeTranscript.receipt world state.phase.consumed).run.1.length < _
    rw [NativeTranscript.receipt_length]
    decide +kernel

theorem encode_append (first later : List Frame) :
    encodeMany (first++later) = encodeMany first ++ encodeMany later := by
  induction first with
  | nil => rfl
  | cons frame rest ih => simp only [List.cons_append,encodeMany,ih,List.append_assoc]

theorem pending_input (width : Usize) (parent : Transcript) :
    (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending.input =
      parent.input ++ encodeMany (requestFrames width) := by
  change (NativePrimeRequest.prepare parent .vector).input ++ TranscriptFrame.encode _ = _
  rw [NativePrimeRequest.prepare_input]
  simp only [requestFrames,encodeMany,List.append_assoc,List.append_nil]

theorem finish_input (phase : NativeTranscript.FieldPhase) (world : World) :
    (NativeTranscript.finishField world phase).run.1.input = phase.pending.input ++
      TranscriptFrame.encode ⟨5,phase.label,(NativeTranscript.receipt world phase.consumed).run.1⟩ := rfl

theorem finished (width : Usize) (fuel : ℕ) (parent : Transcript) (world : World)
    (state : NativeFieldVector.State) (next : Transcript)
    (computed : (run (NativeGoldNttRelationSampling.sample fuel (NativeGoldLinearSampling.request width parent)) world).run.1 = .finished state next) :
    next.input = parent.input ++ encodeMany (requestFrames width ++ [receiptFrame world state]) ∧ next.profile = parent.profile := by
  obtain ⟨raw,executed,done,_⟩ := NativeFieldReceipt.finished_origin NativeFields.goldilocksModulus fuel width.val
    (NativePrimeRequest.prepare parent .vector) label world state next computed
  have fields := NativeTranscriptExtension.execute_fields NativeFields.goldilocksModulus fuel
    (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width) width.val) world
  have stateAt : (NativeFieldVector.execute NativeFields.goldilocksModulus fuel
      (NativeFieldVector.initial (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width) width.val) world).1 = state :=
    congrArg Prod.fst executed
  rw [stateAt] at fields
  change state.phase.pending = (NativePrimeRequest.phase NativeFields.goldilocksModulus parent .vector label width).pending ∧
    state.phase.label = label at fields
  constructor
  · rw [done,finish_input,fields.1,fields.2,pending_input,encode_append]
    simp only [receiptFrame,encodeMany,List.append_nil,List.append_assoc]
  · rw [done]
    change state.phase.pending.profile = parent.profile
    rw [fields.1]
    rfl

end
end FormalProof4FHE.HasteBoots.NativeGoldLinearPhaseFrames
