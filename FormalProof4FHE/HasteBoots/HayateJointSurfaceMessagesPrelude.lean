module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesLookup

@[expose] public section
/-! Locate the count vector and the initial child frames of a clear lookup. -/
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

open HayateRustGkr (childName childContext multiplicities expanded)
open HayateTypedInput (marker basis)
open HayateRustTreeBytes (Empty)
variable {offset slot : ℕ} {data : Bytes} {body : List Token}

/-- The clear lookup publishes two parent vectors, forks a new transcript,
records its checkpoint and selects the extension field. -/
def enter (data flat : Bytes) : List Token :=
  [.append (utf8 multiplicities) data,.append (utf8 expanded) flat,
   .fork (utf8 childName) (utf8 childContext),.snapshot true,
   Feedback.note (marker true),Feedback.note basis,.field HayateFlow.identity 0 []]

theorem count_enter (data flat : Bytes) : Draws.count (enter data flat) = 0 := by
  simp [enter,Feedback.note,Draws.count,Draws.cost]

theorem entered (s : Buffer) (data flat : Bytes) :
    (s.final (enter data flat)).inChild = true ∧
      Empty (prior (s.final (enter data flat)).inner) := by
  refine ⟨rfl,?_⟩
  change Empty (prior [marker true,basis])
  constructor <;> decide +kernel

/-- A cut in a primitive operation log. The slot and the draw offset are
measured immediately before the two parent vectors are written. -/
def AtLookup (state : Buffer) (ts body : List Token) (offset slot : ℕ) (data : Bytes) :=
  ∃ pre flat post root, ts = pre ++ enter data flat ++ body ++ post ∧
    Draws.count pre = offset ∧ state.final pre = .top root ∧
    (fields multiplicities root).length = slot

theorem AtLookup.sent (cut : AtLookup state ts body offset slot data) :
    Before state ts multiplicities slot data offset := by
  obtain ⟨pre,flat,post,root,rfl,time,here,place⟩ := cut
  refine Before.emit (us := pre) (tail := (enter data flat).tail ++ body ++ post) ?_ here place time.le
  simp only [List.append_assoc,enter,List.cons_append,List.nil_append,List.tail_cons]

theorem AtLookup.child (cut : AtLookup state ts body offset slot data) :
    ∃ pre post, ts = pre ++ body ++ post ∧ Draws.count pre = offset ∧
      (state.final pre).inChild = true ∧ Empty (prior (state.final pre).inner) := by
  obtain ⟨pre,flat,post,_,rfl,time,_⟩ := cut
  refine ⟨pre ++ enter data flat,post,rfl,?_,?_⟩
  · rw [count_append,count_enter,Nat.add_zero,time]
  rw [Buffer.final_append]
  exact entered _ _ _
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
