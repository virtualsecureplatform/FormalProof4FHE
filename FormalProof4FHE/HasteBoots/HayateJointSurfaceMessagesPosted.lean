module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesPackets

@[expose] public section
/-! Read the first matrix and each round row at their own challenge deadlines. -/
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
theorem AtRun.by_time (whereAt : AtRun state ts body start o)
    (out : Emits packedLabel body q.notes) (small : i < n+2)
    (early : start+i ≤ j) (idx : (state.samples ts)[j]? = some sample) :
    ∃ xs s, o = Buffer.offset (.top xs) ∧ s <+: sample.outer ∧
      ∀ tag, packedLabel tag → fields tag s =
        fields tag xs ++ printed tag (q.notes.take (i+1)) := by
  have lt := lt_of_le_of_lt early (List.getElem?_eq_some_iff.mp idx).choose
  have present := List.getElem?_eq_getElem lt
  obtain ⟨xs,eq,fields⟩ := whereAt.read out small present
  exact ⟨xs,_,eq,Buffer.outer_mono early present idx,fields⟩

theorem AtRun.posted (whereAt : AtRun state ts body start o)
    (out : Emits packedLabel body q.notes)
    (idx : (state.samples ts)[j]? = some sample) :
    Posted sample.outer o (q.proof d limit) (j-start) := by
  constructor
  · intro ready
    refine ⟨q.head,?_,rfl⟩
    obtain ⟨xs,s,rfl,le,read⟩ := whereAt.by_time out (i := 1) (by omega) (by omega) idx
    apply retained le
    have msg := read firstTag (.inl rfl)
    rw [(printed_prefix q 0).1] at msg
    change atSlot s firstTag (fields firstTag xs).length = _
    rw [atSlot,msg,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  intro h ready
  refine ⟨q.tail h,?_,rfl⟩
  obtain ⟨xs,s,rfl,le,read⟩ := whereAt.by_time out (i := h.val+2) (by omega) (by omega) idx
  apply retained le
  have msg := read roundTag (.inr rfl)
  rw [show h.val+2+1 = h.val+1+2 by omega,(printed_prefix q _).2] at msg
  change atSlot s roundTag ((fields roundTag xs).length + h.val) = _
  rw [atSlot,msg,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_take_of_lt (Nat.lt_succ_self h.val),
    List.getElem?_eq_getElem (by simp),List.getElem_ofFn]
  rfl

/-- Each packet is anchored at its first challenge. Its messages remain
readable even if later methods have also appended to the parent. -/
def PacketAt (state : Buffer) (ts : List Token) (start : ℕ) (o : Offset)
    (pr : HayateZero.Proof (shape d) n) :=
  ∃ (q : Packet n) (limit : n ≤ 68) (body : List Token), q.proof d limit = pr ∧
    AtRun state ts body start o ∧ Emits packedLabel body q.notes

theorem PacketAt.posted (sent : PacketAt state ts start o pr)
    (idx : (state.samples ts)[j]? = some sample) :
    Posted sample.outer o pr (j-start) := by
  obtain ⟨q,limit,ops,rfl,here,out⟩ := sent
  exact here.posted out idx
end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
