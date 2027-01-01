module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesOperations

@[expose] public section
/-! Capture the visible messages before each effective field or byte draw. -/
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


theorem Mirrors.at_key (h : Mirrors x state) (same : ∀ name, fields name (frames key) =
    values name x.current) : state.Matches (snapshot x.parent key []) := by
  cases h with
  | top free current =>
    rw [free]
    exact ⟨fun label => (same label).trans (current _),fun _ _ => rfl⟩
  | nested live _ _ quote current =>
    rw [live]
    exact ⟨quote,fun label clean => (same label).trans (current _ clean)⟩

theorem cost_eq (ev : Event w x t y xs) (seen : Seen enc db x here) (ok : Draws.ordinary t) :
    Draws.cost t = (effective xs).length :=
  Nat.add_left_cancel ((Draws.amount ev).symm.trans (Draws.event ev seen ok).1)

/-- The request frame contributes no public message of its own. This
also identifies the correct parent if the draw occurs inside a fork. -/
theorem Mirrors.visible (h : Mirrors x state) (ev : Event w x t y xs)
    (seen : Seen enc db x here) (ok : Draws.ordinary t) (one : effective xs = [key]) :
    state.Matches (snapshot x.parent key []) := by
  have count := cost_eq ev seen ok
  rw [one,List.length_singleton] at count
  have dec := (decoded.of seen.frame.2.choose_spec).1
  cases ev with
  | hash | snapshot | parent | append | fork | finish => cases count
  | bytes a n fit _ _ =>
    have mem : key ∈ [requestInput x.current a n] :=
      (List.mem_filter.mp (show key ∈ effective _ from one.symm ▸ List.mem_cons_self)).1
    obtain rfl := List.mem_singleton.mp mem
    have legal : TranscriptFrame.Valid ⟨2,a,littleEndian 8 n⟩ :=
      ⟨fit,by rw [TranscriptFrame.littleEndian_length];decide⟩
    exact h.at_key (values_skip dec legal (by decide))
  | field a n r fit _ _ _ =>
    have no : ¬ HayateDomains.challenge (HayateFlow.receipt r) :=
      HayateDomains.receipt r.phase.consumed
    have mem : key ∈ effective [HayateFieldRequest.address x.current a n,HayateFlow.receipt r] :=
      one.symm ▸ List.mem_cons_self
    obtain ⟨present,yes⟩ := List.mem_filter.mp mem
    rcases List.mem_cons.mp present with eq | rest
    · subst key
      exact h.at_key (values_skip dec (field_valid fit n) (by decide))
    obtain rfl := List.mem_singleton.mp rest
    exact (no (of_decide_eq_true yes)).elim

namespace Buffer

def samples : Buffer → List Token → List Buffer
  | _,[] => []
  | s,t::ts =>
      let rest := samples (s.push t) ts
      if Draws.cost t = 0 then rest else s :: rest

def final (s : Buffer) (ts : List Token) := ts.foldl push s

theorem samples_len (s : Buffer) (ts : List Token) : (s.samples ts).length = Draws.count ts := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    rw [samples,Draws.count,List.map_cons,List.sum_cons]
    have small : Draws.cost t = 0 ∨ Draws.cost t = 1 := by
      cases t <;> simp [Draws.cost]
      exact em _
    rcases small with zero|one
    · simpa only [zero,ite_true,Nat.zero_add,Draws.count] using ih (s.push t)
    simp only [one,one_ne_zero,ite_false,List.length_cons,ih,Draws.count,Nat.add_comm]

theorem samples_append (s : Buffer) (ts us : List Token) :
    s.samples (ts ++ us) = s.samples ts ++ (s.final ts).samples us := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    simp only [List.cons_append,samples,ih,final,List.foldl_cons]
    split <;> rfl

end Buffer

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
