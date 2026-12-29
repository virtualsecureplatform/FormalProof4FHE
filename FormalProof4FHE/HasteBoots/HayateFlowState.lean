module
public import FormalProof4FHE.HasteBoots.HayateFlow
import all Init.Data.String.Defs

@[expose] public section
/-!
# The invariant at an active native reader

The counter records the number of effective requests. The
unobserved decomposition into parent and local addresses
comes from the transition history. Before each request the
input is a complete frame stream starting with the header.
-/
namespace FormalProof4FHE.HasteBoots.HayateFlowState

open InputIndexedOracle (Input World)
open NativeTranscript (Transcript absorb utf8 challengeBytes requestInput finishField receipt)
open NativeRootMessage (Digest)
open NativeFieldVector (State)
open TranscriptFrame (lengthLimit littleEndian)
open HayateDomains (framed)
open HayateOperations (Track Branch)
open HayateFlow (Cursor parked start message drawn header identity)
open HayateFieldRequest (address phase)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1650000
set_option maxRecDepth 22000

def Tagged (t : Transcript) := t.input.head? = some 0

theorem tagged {t : Transcript} (tag : Tagged t) (k : Fin 9) (a b : Input) :
    Tagged (absorb t k a b) := by
  change (t.input ++ _).head? = some 0
  rw [List.head?_append, show t.input.head? = some 0 from tag]
  rfl

structure Valid (db : Cache) (xs : List Input) (c : Cursor) : Prop where
  head : Tagged c.current
  bound : c.children ≤ 4
  parked_ok : ∀ p a, c.parent = some (p,a) →
    Tagged p ∧ a.length < lengthLimit ∧ c.children < 4
  count : c.draws = xs.length
  trace : ∃ b here, parked b = c.parent ∧ b.all here = xs ∧ Track db c.children b here c.current

variable {db : Cache} {xs : List Input} {c : Cursor}

theorem init (a : Input) (p : Digest) (fit : a.length < lengthLimit)
    (main : a ≠ HayateChildren.app) : Valid db [] (start a p) :=
  ⟨rfl,by exact Nat.zero_le _,by simp [start],rfl,
    .intro .root ⟨[],rfl,rfl,HayateOperations.start a p fit main⟩⟩

theorem Valid.input (v : Valid db xs c) : framed c.current := by
  obtain ⟨b,l,_,_,t⟩ := v.trace
  refine ⟨v.head,HayateHistory.frames c.current.input,?_⟩
  cases b with
  | root => obtain ⟨_,p⟩ := t; exact p.valid
  | active p a rest =>
    obtain ⟨_,_,h⟩ := t
    obtain ⟨_,_,_,_,_,_,_,_,_,hh⟩ := h.linked
    exact (HayateChild.header hh).1

theorem Valid.seen (v : Valid db xs c) : HayateChronology.Seen db xs := by
  obtain ⟨_,_,_,rfl,t⟩ := v.trace
  exact t.seen

theorem Valid.ordered (v : Valid db xs c) :
    xs.Pairwise (HayateParentOrder.Earlier db) := by
  obtain ⟨_,_,_,rfl,t⟩ := v.trace
  exact t.ordered

theorem more {b : Branch} (l : List Input) (x : Input) :
    b.all (l ++ [x]) = b.all l ++ [x] := by
  cases b <;> simp [Branch.all]

theorem Valid.append (v : Valid db xs c) (a b : Input)
    (fit : a.length < lengthLimit) (len : b.length < lengthLimit) :
    Valid db xs (message c a b) := by
  obtain ⟨branch,l,p,h,t⟩ := v.trace
  exact ⟨tagged v.head 1 a b,v.bound,v.parked_ok,v.count,
    branch,l,p,h,HayateOperations.append t fit len⟩

theorem Valid.bytes (v : Valid db xs c) (free : ¬ Collision db) (w : World)
    (a : Input) (n : ℕ) (fit : a.length < lengthLimit) (len : n < lengthLimit)
    (regular : a ≠ HayateSeeds.label ∧ a ≠ utf8 "classical child finish") :
    Valid db (xs ++ [requestInput c.current a n])
      (drawn c (challengeBytes w c.current a n).run.1.2 1) := by
  obtain ⟨b,l,p,h,t⟩ := v.trace
  refine ⟨?_,v.bound,v.parked_ok,by simp [drawn,v.count],
    b,l ++ [requestInput c.current a n],p,?_,?_⟩
  · exact tagged (tagged v.head 2 a (littleEndian 8 n)) 3 a
      (challengeBytes w c.current a n).run.1.1
  · rw [more,h]
  exact HayateOperations.bytes t w n fit len free v.bound regular

theorem Valid.field (v : Valid db xs c) (free : ¬ Collision db) (w : World)
    (a : Input) (n : ℕ) (r : State) (fit : a.length < lengthLimit)
    (typed : a = identity → n = 0)
    (ans : HayateStreamField.read w c.current a n = some r) :
    Valid db (if a = identity then xs else xs ++ [address c.current a n])
      (drawn c (finishField w r.phase).run.1 (if a = identity then 0 else 1)) := by
  obtain ⟨b,l,p,h,t⟩ := v.trace
  obtain ⟨same,label⟩ := header ans
  have fits : r.phase.label.length < lengthLimit := by rwa [label]
  have tag : Tagged (finishField w r.phase).run.1 := by
    apply tagged (t := r.phase.pending) _ 5 r.phase.label (receipt w r.phase.consumed).run.1
    rw [same]
    exact tagged v.head 4 a _
  refine ⟨tag,v.bound,v.parked_ok,by by_cases e : a = identity <;> simp [drawn,v.count,e],?_⟩
  by_cases e : a = identity
  · simp only [ite_eq_left e]
    refine ⟨b,l,p,h,HayateOperations.received _ _ fits ?_⟩
    rw [same,typed e,e]
    exact HayateOperations.identity t _
  simp only [ite_eq_right e]
  refine ⟨b,l ++ [address c.current a n],p,by rw [more,h],HayateOperations.received _ _ fits ?_⟩
  rw [same]
  exact HayateOperations.field t _ n fit free v.bound e

end
end FormalProof4FHE.HasteBoots.HayateFlowState
