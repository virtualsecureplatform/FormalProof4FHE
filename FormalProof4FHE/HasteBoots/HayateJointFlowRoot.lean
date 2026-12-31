module
public import FormalProof4FHE.HasteBoots.HayateJointCallLog

@[expose] public section
/-! Track the circuit transcript directly from recorded hash
addresses, with no injectivity assumption on the hash or its replies. -/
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

structure Regular (enc : X ↪ Bytes) (log : Log X) (n : ℕ) (s : Transcript)
    (es : List Event) : Prop where
  hist : History enc log s es n
  tag : HayateFlowState.Tagged s
  enough : 1 < (frames s.input).length
  root : ¬isChild s.input
  bound : n ≤ 4

namespace Regular

theorem start (app : Bytes) (digest : Digest) (fit : app.length < lengthLimit)
    (main : app ≠ HayateChildren.app) :
    Regular enc log 0 (NativeTranscript.new app digest) [] := by
  have h := HayateParent.initial (old := fun _ => none) app digest fit main
  have empty : scan (frames (NativeTranscript.new app digest).input) = [] := by
    exact List.eq_nil_of_length_eq_zero h.done.length_eq
  refine ⟨⟨h.valid,?_,h.count⟩,rfl,h.enough,h.root,Nat.zero_le _⟩
  rw [empty]
  exact .nil

variable (h : Regular enc log n s es) (valid : TranscriptFrame.Valid ⟨k,a,b⟩)
include h

theorem frame : framed s := ⟨h.tag,_,h.hist.dec⟩

include valid

theorem extended {es' : List Event} {m : ℕ} (le : m ≤ 4)
    (next : History enc log (absorb s k a b) es' m) :
    Regular enc log m (absorb s k a b) es' := by
  refine ⟨next,HayateFlowState.tagged h.tag _ _ _,?_,?_,le⟩
  · rw [(HayateParent.next h.hist.dec valid).2,List.length_append]
    exact Nat.lt_add_right _ h.enough
  rw [isChild,(HayateParent.next h.hist.dec valid).2,List.getElem?_append_left h.enough]
  exact h.root

theorem quiet (no : effective ⟨k,a,b⟩ ≠ true) (other : k ≠ 7) :
    Regular enc log n (absorb s k a b) es :=
  h.extended valid h.bound (h.hist.quiet valid no other)

theorem draw (yes : effective ⟨k,a,b⟩ = true) :
    let q := absorb s k a b
    Regular enc log n q (es ++ [.inl q.input]) ∧
    Journal.Written enc log q.input ⟨q.input,es ++ [.inl q.input],none⟩ := by
  let q := absorb s k a b
  have e := HayateParent.next h.hist.dec valid
  have scanned : scan (frames q.input) = scan (frames s.input) ++ [.inl q.input] := by
    rw [e.2,HayateHistory.drawn _ _ yes,← e.2,e.1.exact]
  have link : ∀ {ms : List HayateHistory.Mark} {events : List Event},
      List.Forall₂ (Journal.Link enc log) ms events →
      List.Forall₂ (Journal.Link enc log) (ms ++ [.inl q.input]) (events ++ [.inl q.input]) := by
    intro ms events ok
    induction ok with
    | nil => exact .cons (.same _) .nil
    | cons x _ ih => exact .cons x ih
  have next : History enc log q (es ++ [.inl q.input]) n :=
    ⟨e.1,by rw [scanned];exact link h.hist.links,
      by rw [scanned,HayateHistory.add,h.hist.count];rfl⟩
  have ready := h.extended valid h.bound next
  exact ⟨ready,next.links,next.count.trans_le h.bound,.inl ⟨ready.root,rfl,rfl⟩⟩

end Regular

end CircuitFlow

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
