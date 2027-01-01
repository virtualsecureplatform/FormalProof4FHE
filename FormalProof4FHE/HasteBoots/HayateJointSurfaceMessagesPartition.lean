module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPieces

@[expose] public section
/-! Calculate the challenge blocks of the two batched verifiers from their actual schedules. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 1024

open InputIndexedOracle (World)
open Wire (Bytes)
open HayateRustTokens (Token Event)
open HayateFlow (Cursor)
open HayatePayload (Stream fields atSlot parent child)
open HayateRustFrames (CleanLabel values values_append values_field values_skip kept_bytes field_valid)
open HayateHistory (Page frames)
open NativeTranscript (Transcript utf8 absorb appendBytes challengeBytes requestInput forkChild)
open HayateParent (decoded)
open CircuitFlow (Visit Park snapshot unpark Seen)
open TranscriptFrame (Frame lengthLimit littleEndian)
open HayateCallList (effective)
open HayateConsistency (Log)
namespace Caller.Messages
variable {α : Type} {w : World} {x y u z : Cursor} {t : Token} {ts us : List Token}
    {xs ys : List Bytes} {log : CallLog α} {first second : ArgumentsAt α}
variable {a b key : Bytes} {s owner : Transcript} {j n : ℕ}
    {park : Park} {page : Page} {X : Type} {enc : X ↪ Bytes}
    {db : Log X} {here : List Bytes} {root extra : Stream}
variable {state : Buffer}
open HayateRustMessages (Note publish printed printed_append)
variable {listen : String → Prop} {ms ns : List Note} {note : Note}
    {rest : List Token} {sample : Buffer} {tag : String}

open Feedback (Replay Read)
open HayatePackedMessages (Offset)
variable {body seq pre post : List Token} {ds ls rs : List Bytes} {o : Offset}
    {start slot : ℕ} {data : Bytes}
open Circuit.Replay (Spec)
open HayateNative (Batch)
open HayateLocations (Version)
open HayateSchedule (keyEarly keyLate prefixLate fusedLate)
open HayateRustSeries (flatten)
variable {v : Version} {b₀ : Batch} {g : ℕ}

theorem AtLookup.early (cut : AtLookup state ts body start slot data)
    (run : Recorded w ts ds) : (piece ds 0 start).length = start := by
  obtain ⟨pre,post,rfl,rfl,_⟩ := cut.child
  rw [piece,List.drop_zero,List.length_take,run.length,count_append,count_append]
  omega

theorem digit_count (k : ℕ) : digitDraws k = k*8 := by
  rw [digitDraws,(HayateCollect.counts ..).1,List.length_replicate]

theorem switch_intro (b : Batch) (ds : List Bytes) :
    piece ds 0 (Spec.switching b g v).xs.length =
      flatten (fun i : Fin b.gates => piece ds (i.val*8) 8) ++
        piece ds (digitDraws b.gates) (1+6*(7+2)) := by
  change piece ds 0 (keyEarly b.gates).length = _
  rw [keyEarly,List.length_append,piece_append]
  change piece ds 0 (digitDraws b.gates) ++ _ = _
  rw [digit_count,piece_flatten]
  simp only [Nat.zero_add,(HayateCollect.counts ..).1,List.length_replicate]
  rfl

theorem switch_end (b : Batch) (ds : List Bytes) (offset : ℕ) :
    piece ds offset (Spec.switching b g v).ys.length =
      flatten (fun i : Fin b.gates => piece ds (offset+i.val*9) 9) := by
  change piece ds offset (keyLate b.gates).length = _
  rw [keyLate,(HayateCollect.counts ..).1,List.length_replicate,piece_flatten]

theorem fused_end (b : Batch) (ds : List Bytes) (offset : ℕ) :
    piece ds offset (Spec.fused b g).ys.length =
      flatten (fun i : Fin b.gates => piece ds (offset+i.val*37) 37) := by
  change piece ds offset (fusedLate b.gates).length = _
  rw [fusedLate,(HayateCollect.counts ..).1,List.length_append,
    List.length_replicate,List.length_replicate,piece_flatten]

theorem prefix_end (b : Batch) (ds : List Bytes) (offset : ℕ) :
    piece ds offset (Spec.prefixed b g).ys.length =
      piece ds offset (17+b.bits+2) ++ piece ds (offset+(17+b.bits+2)) 8 := by
  change piece ds offset (prefixLate b.bits).length = _
  rw [prefixLate,List.length_append,List.length_replicate,List.length_replicate,piece_append]
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
