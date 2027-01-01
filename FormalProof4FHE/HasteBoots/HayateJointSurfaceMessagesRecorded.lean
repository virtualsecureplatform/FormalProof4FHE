module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesBatch

@[expose] public section
/-! Recover a helper's challenge slice from one accepted operation list. -/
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
/-- The observed sequence of effective requests for this exact operation
list. Splitting either list determines the corresponding cut in the other. -/
def Recorded (w : World) (ts : List Token) (ds : List Bytes) :=
  (∀ t ∈ ts, Draws.ordinary t) ∧ ∃ x y, Replay w x ts y ds

theorem Recorded.length (run : Recorded w ts ds) : ds.length = Draws.count ts := by
  obtain ⟨ordinary,x,y,_,db,here,xs,seen,logged,trace,rfl⟩ := run
  exact Nat.add_left_cancel ((Draws.trace trace seen logged ordinary).1.symm.trans
    (Draws.counted trace))

theorem Recorded.split (run : Recorded w (ts ++ us) ds) :
    Recorded w ts (ds.take (Draws.count ts)) ∧ Recorded w us (ds.drop (Draws.count ts)) := by
  obtain ⟨ordinary,x,y,actual⟩ := run
  obtain ⟨mid,ls,rs,rfl,left,right⟩ := actual.split
  have front : Recorded w ts ls :=
    ⟨fun t mem => ordinary t (List.mem_append_left _ mem),x,mid,left⟩
  have tail : Recorded w us rs :=
    ⟨fun t mem => ordinary t (List.mem_append_right _ mem),mid,y,right⟩
  rw [←front.length,List.take_left,List.drop_left]
  exact ⟨front,tail⟩

theorem Recorded.middle (run : Recorded w ts ds)
    (cut : ts = pre ++ body ++ post) (time : Draws.count pre = start) :
    Recorded w body ((ds.drop start).take (Draws.count body)) := by
  rw [cut,List.append_assoc] at run
  rw [←time]
  exact run.split.2.split.1

theorem AtRun.recorded (cut : AtRun state ts body start o)
    (run : Recorded w ts ds) :
    Recorded w body ((ds.drop start).take (Draws.count body)) := by
  obtain ⟨pre,post,eq,time,_⟩ := cut
  exact run.middle eq time

theorem AtLookup.recorded (cut : AtLookup state ts body start slot data)
    (run : Recorded w ts ds) :
    Recorded w body ((ds.drop start).take (Draws.count body)) := by
  obtain ⟨pre,post,eq,time,_⟩ := cut.child
  exact run.middle eq time

/-- A successful helper consumes an exact prefix. Its initial and final
cursors and its effective requests are recovered from the outer trace. -/
theorem AtRun.read_prefix (cut : AtRun state ts body start o)
    (run : Recorded w ts ds) (used : ∃ seq, body = seq ++ rest) :
    ∃ x y keys, Read w x body rest y keys ∧ keys = (ds.drop start).take keys.length := by
  obtain ⟨seq,rfl⟩ := used
  have observed := cut.prefix.recorded run
  obtain ⟨x,y,replay⟩ := observed.2
  exact ⟨x,y,_,replay.read _,by rw [observed.length]⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
