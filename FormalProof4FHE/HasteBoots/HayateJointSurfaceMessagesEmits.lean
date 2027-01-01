module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesWritten

@[expose] public section
/-! Concatenate the messages emitted by successive translated verifier methods. -/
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


def Buffer.inChild : Buffer → Bool
  | .top _ => false
  | .nested .. => true

def Buffer.current : Buffer → Stream
  | .top xs | .nested _ xs => xs

/-- Ordinary operations cannot open, reset or close a child transcript. -/
def interior : Token → Prop
  | .append .. | .bytes .. => True
  | .field label _ _ => label ≠ HayateFlow.identity
  | _ => False

/-- A list of messages, each indexed by the following draw. The observer
can be restricted to a particular family of message labels. -/
structure Emits (listen : String → Prop) (ts : List Token) (ms : List Note) : Prop where
  count : Draws.count ts = ms.length
  level : ∀ s : Buffer, (s.final ts).inChild = s.inChild
  finish : ∀ (s : Buffer) tag, listen tag → fields tag (s.final ts).current =
    fields tag s.current ++ printed tag ms
  read : ∀ {s : Buffer} {j : ℕ} {b : Buffer}, (s.samples ts)[j]? = some b →
    b.inChild = s.inChild ∧ ∀ tag, listen tag →
      fields tag b.current = fields tag s.current ++ printed tag (ms.take (j+1))
  clean : ∀ t ∈ ts, interior t

theorem Emits.nil (listen : String → Prop) : Emits listen [] [] := by
  refine ⟨rfl,fun s => rfl,?_,?_,by simp⟩
  · intro s tag _
    exact (List.append_nil _).symm
  intro s j b hit
  simp [Buffer.samples] at hit

theorem count_append (ts us : List Token) :
    Draws.count (ts ++ us) = Draws.count ts + Draws.count us := by
  simp only [Draws.count,List.map_append,List.sum_append]

theorem Emits.join (first : Emits listen ts ms) (tail : Emits listen us ns) :
    Emits listen (ts ++ us) (ms ++ ns) := by
  refine ⟨by rw [count_append,first.count,tail.count,List.length_append],?_,?_,?_,
    fun t mem => (List.mem_append.mp mem).elim (first.clean t) (tail.clean t)⟩
  · intro s
    rw [Buffer.final_append,tail.level,first.level]
  · intro s tag ok
    rw [Buffer.final_append,tail.finish _ _ ok,first.finish _ _ ok,printed_append,
      List.append_assoc]
  intro s j b hit
  rw [Buffer.samples_append] at hit
  have size := (Buffer.samples_len s ts).trans first.count
  by_cases before : j < (s.samples ts).length
  · rw [List.getElem?_append_left before] at hit
    rw [List.take_append_of_le_length (by omega : j+1 ≤ ms.length)]
    exact first.read hit
  have later := le_of_not_gt before
  rw [List.getElem?_append_right later,size] at hit
  obtain ⟨lev,read⟩ := tail.read hit
  refine ⟨lev.trans (first.level _),?_⟩
  intro tag ok
  rw [read _ ok,first.finish _ _ ok,List.take_append,List.take_of_length_le
    (by omega : ms.length ≤ j+1),printed_append,List.append_assoc,
    show j+1-ms.length = j-ms.length+1 by omega]

/-- A method consumes an exact prefix while leaving the remaining
operations for the next method. -/
def Prints (listen : String → Prop) (ts us : List Token) (ms : List Note) :=
  ∃ taken, ts = taken ++ us ∧ Emits listen taken ms

theorem Prints.join (first : Prints listen ts us ms) (tail : Prints listen us rest ns) :
    Prints listen ts rest (ms ++ ns) := by
  obtain ⟨taken,rfl,a⟩ := first
  obtain ⟨next,rfl,b⟩ := tail
  exact ⟨_,(List.append_assoc ..).symm,a.join b⟩

theorem Prints.done (h : Prints listen ts [] ms) : Emits listen ts ms := by
  obtain ⟨taken,rfl,a⟩ := h
  rwa [List.append_nil]

theorem Prints.nil (listen : String → Prop) (ts : List Token) :
    Prints listen ts ts [] := ⟨[],rfl,.nil _⟩

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
