module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceMessagesVisible

@[expose] public section
/-! Index the replay by the actual effective challenge visits. -/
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


/-- The replay is compositional across primitive-method boundaries. -/
theorem Mirrors.trace (h : Mirrors x state) (run : HayateRustTokens.Trace w x ts y xs)
    (prior : Seen enc db x here) (seen : CircuitFlow.Logged enc db w xs) :
    Mirrors y (state.final ts) := by
  induction run generalizing here state with
  | nil => exact h
  | cons ev _ ih =>
    have next := CircuitFlow.step ev prior (fun _ mem => seen _ (List.mem_append_left _ mem))
    exact ih (h.step prior ev) next.1 (fun _ mem => seen _ (List.mem_append_right _ mem))

theorem Buffer.later (state : Buffer) (t : Token) (ts : List Token) (j : ℕ) :
    (state.samples (t::ts))[Draws.cost t+j]? = ((state.push t).samples ts)[j]? := by
  have small : Draws.cost t = 0 ∨ Draws.cost t = 1 := by
    cases t <;> simp [Draws.cost]
    exact em _
  rcases small with zero|one
  · simp only [samples,zero,Nat.zero_add,ite_true]
  simp only [samples,one,one_ne_zero,ite_false,Nat.one_add,List.getElem?_cons_succ]

/-- Index by occurrence, including when the byte addresses of two
requests are equal. -/
theorem Mirrors.sample (h : Mirrors x state) (run : HayateRustTokens.Trace w x ts y xs)
    (prior : Seen enc db x here) (seen : CircuitFlow.Logged enc db w xs)
    (pass : ∀ t ∈ ts, Draws.ordinary t)
    (visit : Visit w x ts j key park) :
    ∃ b, (state.samples ts)[j]? = some b ∧ b.Matches (snapshot park key []) := by
  induction run generalizing here state j with
  | nil => cases visit
  | @cons x mid y t ts us vs ev _ ih =>
    have ok := pass t List.mem_cons_self
    cases visit with
    | first step one =>
      obtain ⟨rfl,rfl⟩ := Pages.event_eq ev step rfl
      have count := cost_eq step prior ok
      rw [one,List.length_singleton] at count
      exact ⟨state,by simp [Buffer.samples,count],h.visible step prior ok one⟩
    | later step rest =>
      obtain ⟨rfl,rfl⟩ := Pages.event_eq ev step rfl
      rw [← cost_eq step prior ok,Buffer.later]
      have next := CircuitFlow.step step prior (fun _ mem => seen _ (List.mem_append_left _ mem))
      exact ih (h.step prior step) next.1 (fun _ mem => seen _ (List.mem_append_right _ mem))
        (fun _ mem => pass _ (List.mem_cons_of_mem _ mem)) rest

end Caller.Messages

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
