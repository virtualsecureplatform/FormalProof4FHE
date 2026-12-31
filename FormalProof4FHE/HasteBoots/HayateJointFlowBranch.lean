module
public import FormalProof4FHE.HasteBoots.HayateJointFlowRoot

@[expose] public section
/-! A forked circuit inherits the parent's prior pages.
Each child request carries the same digest until the child closes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open Finset HayateOrbit HayateAffineFold
open scoped Classical
noncomputable section

open NativeFields
open NativeRootMessage (Digest)
open Wire (Bytes)
open NativeBatch (History append_link drawLog)
open HayateConsistency (Log)
open InputIndexedOracle (World block)
open HayateHistory (Event Page frames scan cost emit localKeys isChild)
open HayateParent (decoded)
open HayateChildren (effective)
open NativeChildSeedView (HasHeader)
open NativeTranscript (Transcript utf8 absorb appendBytes challengeBytes requestInput
  finishField forkChild finishLinkedChild)
open TranscriptFrame (Frame lengthLimit littleEndian)
open HayateAncestry (seedInput finishInput)
open HayateRustTokens (Token Trace)
open HayateFlow (Cursor identity)
open HayateDomains (challenge framed)
open NativeFieldVector (State)
set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 1024

namespace CircuitFlow
variable {X : Type} {enc : X ↪ Bytes} {log : Log X}
    {n j : ℕ} {es : List Event} {s t owner : Transcript} {W : World}
    {here xs ys : List Bytes} {k : Fin 9} {a b : Bytes} {x y z : Cursor}
    {ts : List Token} {token : Token} {park : Option (Transcript × Bytes)}

def unpark (owner : Transcript) : Bytes :=
  TranscriptFrame.encodeMany (frames owner.input).dropLast

structure Active (enc : X ↪ Bytes) (log : Log X) (n : ℕ)
    (owner : Transcript) (a : Bytes) (s : Transcript) (es : List Event) : Prop where
  parked : Regular enc log n owner es
  small : a.length < lengthLimit
  space : n < 4
  quoted : ∃ (p : Transcript) (d profile : Digest) (context : Bytes),
    History enc log p es n ∧ Journal.held enc log p.input d ∧ p.input = unpark owner ∧ HasHeader s profile a context d

namespace Active

variable (h : Active enc log n owner a s es)
include h

theorem head : framed s := by
  obtain ⟨_,_,_,_,_,_,_,header⟩ := h.quoted
  refine ⟨?_,_,(HayateChild.header header).1⟩
  obtain ⟨_,_,eq⟩ := header
  rw [eq]
  rfl

theorem page : ∃ p, Journal.Written enc log s.input p ∧
    p.keys = es.flatMap emit ++ localKeys s.input := by
  obtain ⟨p,d,pr,ctx,hist,hit,prior,header⟩ := h.quoted
  exact ⟨⟨p.input,es,some s.input⟩,⟨hist.links,hist.count.trans_le h.space.le,
    .inr ⟨(HayateChild.header header).2,rfl,d,header.quote,hit⟩⟩,rfl⟩

variable {l : Bytes} (valid : TranscriptFrame.Valid ⟨k,l,b⟩)
include valid

theorem more : Active enc log n owner a (absorb s k l b) es := by
  obtain ⟨p,d,pr,ctx,hist,hit,prior,header⟩ := h.quoted
  exact ⟨h.parked,h.small,h.space,p,d,pr,ctx,hist,hit,prior,header.absorb _ _ _ valid⟩

theorem quiet (no : effective ⟨k,l,b⟩ ≠ true) (other : k ≠ 7) :
    localKeys (absorb s k l b).input = localKeys s.input := by
  obtain ⟨_,_,_,_,_,_,_,header⟩ := h.quoted
  rw [localKeys,(HayateParent.next (HayateChild.header header).1 valid).2,
    HayateHistory.quiet _ _ no other]
  rfl

theorem draw (yes : effective ⟨k,l,b⟩ = true) :
    let q := absorb s k l b
    localKeys q.input = localKeys s.input ++ [q.input] := by
  obtain ⟨_,_,_,_,_,_,_,header⟩ := h.quoted
  have e := HayateParent.next (HayateChild.header header).1 valid
  dsimp only
  rw [localKeys,e.2,HayateHistory.drawn _ _ yes,← e.2,e.1.exact,List.filterMap_append]
  rfl

end Active

inductive Watching (enc : X ↪ Bytes) (log : Log X) (n : ℕ) :
    Option (Transcript × Bytes) → Transcript → List Bytes → Prop where
  | root {s : Transcript} {es : List Event} (h : Regular enc log n s es) : Watching enc log n none s (es.flatMap emit)
  | child {owner s : Transcript} {a : Bytes} {es : List Event} (h : Active enc log n owner a s es) :
      Watching enc log n (some (owner,a)) s (es.flatMap emit ++ localKeys s.input)

namespace Watching
variable (h : Watching enc log n park s here)
include h

theorem frame : framed s := by
  cases h with
  | root h => exact h.frame
  | child h => exact h.head

theorem parent (eq : park = some (owner,a)) : framed owner := by
  subst park
  cases h with
  | child h => exact h.parked.frame

variable (valid : TranscriptFrame.Valid ⟨k,a,b⟩)
include valid

theorem quiet (no : effective ⟨k,a,b⟩ ≠ true) (other : k ≠ 7) :
    Watching enc log n park (absorb s k a b) here := by
  cases h with
  | root h => exact .root (h.quiet valid no other)
  | child h =>
    have current := Watching.child (h.more valid)
    rwa [h.quiet valid no other] at current

theorem draw (yes : effective ⟨k,a,b⟩ = true) :
    let q := absorb s k a b
    Watching enc log n park q (here ++ [q.input]) ∧
    ∃ p, Journal.Written enc log q.input p ∧ p.keys = here ++ [q.input] := by
  cases h with
  | root h =>
    obtain ⟨next,page⟩ := h.draw valid yes
    have state := Watching.root next
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,emit] at state
    exact ⟨state,_,page,by simp [Page.keys,emit]⟩
  | child h =>
    have next := h.more valid
    have state := Watching.child next
    obtain ⟨p,read,keys⟩ := next.page
    rw [h.draw valid yes,← List.append_assoc] at state keys
    exact ⟨state,p,read,keys⟩

end Watching

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
