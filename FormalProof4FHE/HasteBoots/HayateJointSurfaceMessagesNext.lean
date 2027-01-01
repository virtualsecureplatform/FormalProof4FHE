module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPosted

@[expose] public section
/-! Advance the parent draw and message counters through a sequence of ZeroChecks. -/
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

open HayateRustPrime (Packet firstTag roundTag printed_prefix)
open HayateRustPrime renaming watched → packedLabel
open HayatePackedMessages (Offset Posted first round)
open HayateHadamard (shape)
variable {q : Packet n} {d m i start : ℕ} {limit : n ≤ 68}
    {o : Offset} {body : List Token} {pr : HayateZero.Proof (shape d) n}
theorem AtRun.prefix (cut : AtRun state ts (body ++ rest) start o) :
    AtRun state ts body start o := by
  obtain ⟨pre,post,rfl,here⟩ := cut
  exact ⟨pre,rest ++ post,by simp only [List.append_assoc],here⟩

theorem AtRun.next (cut : AtRun state ts (body ++ rest) start o)
    (out : Emits packedLabel body q.notes) :
    AtRun state ts rest (start+(n+2)) (o.shift n 1) := by
  obtain ⟨pre,post,rfl,rfl,top,rfl⟩ := cut
  refine ⟨pre ++ body,post,by simp only [List.append_assoc],?_,?_⟩
  · rw [count_append,out.count,packet_size]
  rw [Buffer.final_append]
  exact ⟨(out.level _).trans top,out.offset top⟩

theorem AtRun.after_weights (cut : AtRun state ts (body ++ rest) start o)
    (out : Emits packedLabel body [none]) :
    AtRun state ts rest (start+1) o := by
  obtain ⟨pre,post,rfl,rfl,top,rfl⟩ := cut
  refine ⟨pre ++ body,post,by simp only [List.append_assoc],?_,?_⟩
  · rw [count_append,out.count,List.length_singleton]
  rw [Buffer.final_append]
  refine ⟨(out.level _).trans top,?_⟩
  have same (tag : String) (watch : packedLabel tag) :
      fields tag ((state.final pre).final body).outer = fields tag (state.final pre).outer := by
    rw [←Buffer.top_eq ((out.level _).trans top),out.finish _ _ watch,Buffer.top_eq top,
      show printed tag [none] = [] from rfl,List.append_nil]
  rw [Buffer.offset,Buffer.offset,same _ (.inl rfl),same _ (.inr rfl)]

theorem AtRun.packet (cut : AtRun state ts body start o)
    (run : Prints packedLabel body rest q.notes) (limit : n ≤ 68) :
    PacketAt state ts start o (q.proof d limit) ∧
      AtRun state ts rest (start+(n+2)) (o.shift n 1) := by
  obtain ⟨seq,rfl,msg⟩ := run
  exact ⟨⟨q,limit,seq,rfl,cut.prefix,msg⟩,cut.next msg⟩
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
