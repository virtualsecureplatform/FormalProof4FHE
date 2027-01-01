module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesTyped
public import FormalProof4FHE.HasteBoots.HayateRustTreeBytes

@[expose] public section
/-! Locate every product-tree layer by its draw offset in the recorded child. -/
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


def prior (xs : Stream) : List Note :=
  xs.map fun f => if f.kind = 1 then some (f.label,f.message) else none

theorem prior_printed (xs : Stream) (tag : String) :
    printed tag (prior xs) = fields tag xs := by
  induction xs with
  | nil => rfl
  | cons f xs ih =>
    by_cases posted : f.kind = 1 <;> by_cases matchTag : f.label = utf8 tag <;>
      simp only [printed,prior,fields,List.map_cons,List.filterMap_cons,posted,matchTag,
        HayateRustMessages.select,ite_true,ite_false,true_and,false_and] at *
    all_goals simp [ih]

theorem Buffer.child_eq (live : state.inChild = true) : state.current = state.inner := by
  cases state with
  | top => cases live
  | nested => rfl

theorem Buffer.top_eq (free : state.inChild = false) : state.current = state.outer := by
  cases state with
  | top => rfl
  | nested => cases free

open HayateRustTreeBytes (Encoded Empty)

theorem Emits.child (em : Emits CleanLabel ts ms) {i : ℕ} (live : state.inChild = true)
    (hit : (state.samples ts)[i]? = some sample) :
    HayateRustTreeBytes.Seen sample.inner (prior state.inner) i ms := by
  intro j tag v clean le mem
  obtain ⟨level,read⟩ := em.read hit
  have ok := read tag clean
  rw [Buffer.child_eq (level.trans live),Buffer.child_eq live] at ok
  have len : j < ms.length := (List.getElem?_eq_some_iff.mp mem).choose
  have hit : ms[j] = publish tag v := (List.getElem?_eq_some_iff.mp mem).choose_spec
  have all := List.take_append_drop (j+1) ms
  have eq : ms.take (i+1) = ms.take j ++ publish tag v :: (ms.drop (j+1)).take (i-j) := by
    have a : ms.take (j+1) ++ (ms.drop (j+1)).take (i-j) = ms.take (i+1) := by
      conv => rhs; rw [← all,List.take_append,List.take_of_length_le
        (show (ms.take (j+1)).length ≤ i+1 by simp;omega)]
      rw [List.length_take,Nat.min_eq_left len,show i+1-(j+1) = i-j by omega]
    rw [← a,← List.take_append_getElem len,hit,List.append_assoc,List.singleton_append]
  rw [atSlot,ok,HayateRustTreeBytes.count,prior_printed,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,eq,printed_append,HayateRustTreeBytes.count,List.getElem?_append_right le_rfl,Nat.sub_self]
  simp [printed,publish,HayateRustMessages.select]

theorem samples_at (state : Buffer) (pre seq post : List Token)
    (small : j < Draws.count seq) :
    (state.samples (pre ++ seq ++ post))[Draws.count pre+j]? =
      ((state.final pre).samples seq)[j]? := by
  have size := (state.final pre).samples_len seq
  rw [List.append_assoc,Buffer.samples_append,List.getElem?_append_right
    (by rw [Buffer.samples_len];omega),Buffer.samples_len,Nat.add_sub_cancel_left,
    Buffer.samples_append,List.getElem?_append_left (by omega)]

variable {jobs : ℕ} {path : HayateProductTree.Path jobs n} {fit : jobs < 2^64}
    {offset : ℕ}

def TreeAt (state : Buffer) (ts : List Token) (offset : ℕ)
    (fit : jobs < 2^64) (path : HayateProductTree.Path jobs n) :=
  ∀ j < (HayateProductTree.calls n).length, ∀ s,
    (state.samples ts)[offset+j]? = some s → HayateGkrMessages.Sent s.inner fit path j

/-- Only the top, polynomial and child evaluation labels must be fresh
at entry. The tree indices follow from the translated message sequence. -/
theorem Emits.tree {pre post : List Token}
    (em : Emits CleanLabel ts ms) (code : Encoded fit path ms)
    (start : Draws.count pre = offset)
    (live : (state.final pre).inChild = true)
    (empty : Empty (prior (state.final pre).inner)) :
    TreeAt state (pre ++ ts ++ post) offset fit path := by
  intro j lt s idx
  rw [←start,samples_at _ _ _ _ (by rwa [em.count,code.length])] at idx
  exact code.read empty (em.child live idx)

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
