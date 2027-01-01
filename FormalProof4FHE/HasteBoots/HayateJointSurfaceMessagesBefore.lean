module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesWrites

@[expose] public section
/-! A parent message written by a given draw number remains available at all later draws. -/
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
open HayateMessageRead (Supplied)
open HayateGkrMessages (Sent SentLayer)
open HayatePackedMessages (Offset Posted)
open HayateHadamard (shape)
open HayateLocations (Version)
open NativePrefixCodec (Codec)
open Notice (Layout)
variable {v : Version} {A B : Type} {r d m jobs : ℕ} {fit : jobs < 2^64}
    {o : Offset} {tag : String} {codec : Codec A} {convert : A → B} {word : B}
open Notice.Layout (single16 single17 singleKey many16 many17 manyKey)
open ByteOracle.Xof.Deferred.Packed (Suite)
open HayateNative (Batch)
open Circuit.Replay (Spec)
variable {k : ℕ} {i : Fin 6} {goal : Circuit.Statement k → Prop} {task : Spec i k goal}
    {f : Notice.Fields task} {layout : Notice.Layout f}
    {l : Circuit.Replay.Rotation k} {right : Circuit.Replay.Key k} {cfg : Suite l right}
open Notice.Headers (Session)
open HayateParentBytes (name secondary)
open HayateDesign (Setup)
open HayateStatementWords (Key)
variable {small : k ≤ 1024} {side : Bool} {h : Session v k} {book : Stream}
    {main : Buffer} {ls : List Buffer} {body : task.P} {setup : Setup} {pk : Key}
    {raw : List HayateProfiles.Tape}
variable {data : Bytes} {state : Buffer} {index deadline : ℕ}


theorem retained (le : root <+: extra) (got : atSlot root tag index = some data) :
    atSlot extra tag index = some data := by
  obtain ⟨tail,rfl⟩ := le
  obtain ⟨left,right,rfl,eq⟩ := HayatePayload.present got
  rw [List.append_assoc,List.cons_append,←eq]
  exact HayatePayload.occurrence ..

namespace Buffer

theorem push_le (s : Buffer) (t : Token) : s.outer <+: (s.push t).outer := by
  cases t <;> try exact List.prefix_refl _
  cases s with
  | top => exact List.prefix_append ..
  | nested => exact List.prefix_refl _

theorem final_le (s : Buffer) (ts : List Token) : s.outer <+: (s.final ts).outer := by
  induction ts generalizing s with
  | nil => exact List.prefix_refl _
  | cons t ts ih => exact (s.push_le t).trans (ih _)

theorem final_append (s : Buffer) (ts us : List Token) :
    s.final (ts ++ us) = (s.final ts).final us := List.foldl_append

theorem sample_le (idx : (state.samples ts)[j]? = some main) : state.outer <+: main.outer := by
  induction ts generalizing state j with
  | nil => simp [samples] at idx
  | cons t ts ih =>
    rw [samples] at idx
    split at idx
    · exact (state.push_le t).trans (ih idx)
    cases j with
    | zero =>
      cases Option.some.inj idx
      exact List.prefix_refl _
    | succ => exact (state.push_le t).trans (ih idx)

end Buffer

/-- An ordinary field is present by a specified draw number. -/
def Before (state : Buffer) (ts : List Token) (tag : String) (index : ℕ)
    (data : Bytes) (deadline : ℕ) :=
  ∃ pre post, ts = pre ++ post ∧ Draws.count pre ≤ deadline ∧
    atSlot (state.final pre).outer tag index = some data

theorem Before.emit {tail : List Token} (cut : ts = us ++ .append (utf8 tag) data :: tail)
    (top : state.final us = .top root)
    (slot : (fields tag root).length = index) (early : Draws.count us ≤ deadline) :
    Before state ts tag index data deadline := by
  refine ⟨us ++ [.append (utf8 tag) data],tail,by rw [List.append_assoc];exact cut,?_,?_⟩
  · simpa only [Draws.count,List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Draws.cost,Nat.add_zero] using early
  rw [Buffer.final_append,top,←slot]
  exact HayatePayload.occurrence root [] tag data

theorem Before.last (sent : Before state ts tag index data deadline) :
    atSlot (state.final ts).outer tag index = some data := by
  obtain ⟨pre,post,rfl,_,got⟩ := sent
  rw [Buffer.final_append]
  exact retained (Buffer.final_le _ _) got

theorem Before.at_sample (sent : Before state ts tag index data deadline) (ready : deadline ≤ j)
    (idx : (state.samples ts)[j]? = some main) : atSlot main.outer tag index = some data := by
  obtain ⟨pre,post,rfl,time,got⟩ := sent
  have before : (state.samples pre).length ≤ j := by
    rw [Buffer.samples_len]
    exact time.trans ready
  rw [Buffer.samples_append,List.getElem?_append_right before] at idx
  exact retained (Buffer.sample_le idx) got

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
