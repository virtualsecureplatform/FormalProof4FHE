module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesTree

@[expose] public section
/-! Prefix the tree by the exact sequence of lookup requests, two draws per request. -/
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


open HayateRustTreeBytes (prompts Encoded Empty count_join count_nil vacant)
variable {jobs : ℕ} {path : HayateProductTree.Path jobs n} {fit : jobs < 2^64}
    {offset : ℕ}

theorem empty_after (clear : Empty ms) (i n : ℕ) :
    Empty (ms ++ prompts i n) := by
  constructor
  · rw [count_join,clear.top,vacant (by decide +kernel)]
  · rw [count_join,clear.steps,vacant (by decide +kernel)]
  · rw [count_join,clear.kids,vacant (by decide +kernel)]

theorem Emits.lookup {pre post : List Token}
    (em : Emits CleanLabel ts (prompts 0 jobs ++ ms)) (code : Encoded fit path ms)
    (start : Draws.count pre = offset)
    (live : (state.final pre).inChild = true)
    (empty : Empty (prior (state.final pre).inner)) :
    TreeAt state (pre ++ ts ++ post) (offset + 2*jobs) fit path := by
  intro j lt s idx
  have step := HayateRustTreeBytes.size 0 jobs
  have len := em.count
  rw [List.length_append,step,code.length] at len
  rw [←start,Nat.add_assoc,samples_at _ _ _ _ (by omega)] at idx
  have visible := (em.child live idx).right (by omega)
  rw [step,Nat.add_sub_cancel_left] at visible
  exact code.read (empty_after empty _ _) visible

theorem Emits.after_fork {pre post : List Token}
    (em : Emits CleanLabel ts (prompts 0 jobs ++ ms)) (code : Encoded fit path ms)
    (start : Draws.count pre = offset) (a b : Bytes) :
    TreeAt state (pre ++ .fork a b :: (ts ++ post)) (offset + 2*jobs) fit path := by
  have time : Draws.count (pre ++ [.fork a b]) = offset := by
    rw [count_append,←start]
    rfl
  rw [show pre ++ .fork a b :: (ts ++ post) =
    (pre ++ [.fork a b]) ++ ts ++ post by simp [List.append_assoc]]
  refine em.lookup code time ?_ ?_
  · rw [Buffer.final_append]
    rfl
  rw [Buffer.final_append]
  exact ⟨rfl,rfl,rfl⟩

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
