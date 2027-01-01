module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesAcross

@[expose] public section
/-! Partition recorded challenges into consecutive calls and per-gate blocks. -/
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
open HayateRustSeries (flatten)

def piece (ds : List Bytes) (i n : ℕ) := (ds.drop i).take n

theorem piece_append (ds : List Bytes) (i j k : ℕ) :
    piece ds i (j+k) = piece ds i j ++ piece ds (i+j) k := by
  unfold piece
  rw [←List.drop_drop,←List.take_add]

theorem piece_flatten (ds : List Bytes) (i k n : ℕ) :
    piece ds i (k*n) = flatten (fun j : Fin k => piece ds (i+j.val*n) n) := by
  induction k generalizing i with
  | zero => simp [piece,flatten]
  | succ k ih =>
    rw [Nat.succ_mul,Nat.add_comm (k*n),piece_append,HayateRustSeries.cons,ih]
    congr 1
    · simp
    apply congrArg flatten
    funext j
    simp only [Fin.tail,Fin.val_succ,Nat.succ_mul]
    congr 1
    omega

theorem piece_cover (ds : List Bytes) {early middle late : ℕ}
    (total : ds.length ≤ early+middle+late) :
    ds = piece ds 0 early ++ piece ds early middle ++ piece ds (early+middle) late := by
  have h := piece_append ds 0 early middle
  have h' := piece_append ds 0 (early+middle) late
  rw [Nat.zero_add] at h h'
  rw [←h,←h',piece,List.drop_zero,List.take_of_length_le total]

/-- A point query need only be located by its draw count. It publishes
no matrix or polynomial for the ZeroCheck parser. -/
def Located (ts body : List Token) (start : ℕ) :=
  ∃ pre post, ts = pre ++ body ++ post ∧ Draws.count pre = start

theorem AtRun.located (cut : AtRun state ts body start o) : Located ts body start := by
  obtain ⟨pre,post,eq,time,_⟩ := cut
  exact ⟨pre,post,eq,time⟩

theorem Located.read (cut : Located ts body start)
    (run : Recorded w ts ds) (used : ∃ seq, body = seq ++ rest) :
    ∃ x y keys, Read w x body rest y keys ∧ keys = piece ds start keys.length := by
  obtain ⟨pre,post,rfl,rfl⟩ := cut
  obtain ⟨seq,rfl⟩ := used
  have observed := run.middle (pre := pre) (body := seq) (post := rest ++ post)
    (by simp only [List.append_assoc]) rfl
  obtain ⟨x,y,replay⟩ := observed.2
  exact ⟨x,y,_,replay.read _,by unfold piece;rw [observed.length]⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
