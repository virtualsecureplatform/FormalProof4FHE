module
public import FormalProof4FHE.HasteBoots.HayateChild
import all Init.Data.String.Defs

@[expose] public section
/-!
# Native transcript operations preserve history recovery

The active branch stores the parent at suspension. Finishing
uses this same parent and the original child label. A field
request contributes one address, independent of its number
of candidate reads, including a possible short tape.
-/
namespace FormalProof4FHE.HasteBoots.HayateOperations

open InputIndexedOracle (Input World block)
open NativeRootMessage (Digest)
open NativeTranscript (utf8 Transcript FieldPhase new absorb appendBytes requestInput
  challengeBytes beginField drawField finishField receipt forkChild finishLinkedChild)
open TranscriptFrame (Valid littleEndian lengthLimit)
open HayateChildren (effective app)
open HayateAncestry (seedInput finishInput)
open HayateChronology (Seen)
open HayateParent (Parent)
open HayateChild (Child)
open WhirMultiProof (Cache Collision)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 20000

inductive Branch where
  | root
  | active (parked : Transcript) (name : Input) (saved : List Input)

def Track (old : Cache) (n : ℕ) (b : Branch) (l : List Input) (s : Transcript) : Prop :=
  match b with
  | .root => ∃ es, Parent old n es l s
  | .active p _ saved => ∃ es, Parent old n es saved p ∧ Child old n es saved l s p

def Branch.all (b : Branch) (l : List Input) :=
  match b with
  | .root => l
  | .active _ _ saved => saved ++ l

variable {old : Cache} {n : ℕ} {b : Branch} {l : List Input} {s : Transcript}
    {k : Fin 9} {label value : Input}

theorem start (a : Input) (profile : Digest) (fits : a.length < lengthLimit) (main : a ≠ app) :
    Track old 0 .root [] (new a profile) :=
  ⟨_,HayateParent.initial a profile fits main⟩

theorem Track.seen (t : Track old n b l s) : Seen old (b.all l) := by
  cases b with
  | root => obtain ⟨_,p⟩ := t; exact p.earlier
  | active => obtain ⟨_,_,c⟩ := t; exact c.earlier

theorem Track.ordered (t : Track old n b l s) :
    (b.all l).Pairwise (HayateParentOrder.Earlier old) := by
  cases b with
  | root => obtain ⟨_,p⟩ := t; exact p.order.sorted
  | active =>
    obtain ⟨_,_,c⟩ := t
    obtain ⟨_,_,_,_,_,_,_,order,_⟩ := c.linked
    exact order.sorted

theorem Track.quiet (t : Track old n b l s) (fit : Valid ⟨k,label,value⟩)
    (skip : effective ⟨k,label,value⟩ ≠ true) (kind : k ≠ 7) :
    Track old n b l (absorb s k label value) := by
  cases b with
  | root => obtain ⟨_,p⟩ := t; exact ⟨_,p.quiet fit skip kind⟩
  | active => obtain ⟨_,p,c⟩ := t; exact ⟨_,p,c.quiet fit skip kind⟩

theorem Track.draw (t : Track old n b l s) (fit : Valid ⟨k,label,value⟩)
    (free : ¬ Collision old) (bound : n ≤ 4) (yes : effective ⟨k,label,value⟩ = true) :
    let z := absorb s k label value
    Track old n b (l ++ [z.input]) z := by
  cases b with
  | root => obtain ⟨_,p⟩ := t; exact ⟨_,p.draw fit free bound yes⟩
  | active => obtain ⟨_,p,c⟩ := t; exact ⟨_,p,c.draw fit free bound yes⟩

theorem append (t : Track old n b l s) (a : label.length < lengthLimit)
    (v : value.length < lengthLimit) : Track old n b l (appendBytes s label value) :=
  t.quiet ⟨a,v⟩ (by simp [effective]) (by decide)

theorem bytes (t : Track old n b l s) (world : World) (count : ℕ)
    (a : label.length < lengthLimit) (v : count < lengthLimit)
    (free : ¬ Collision old) (bound : n ≤ 4)
    (regular : label ≠ HayateSeeds.label ∧ label ≠ utf8 "classical child finish") :
    Track old n b (l ++ [requestInput s label count]) (challengeBytes world s label count).run.1.2 := by
  let x := absorb s 2 label (littleEndian 8 count)
  have ask : Track old n b (l ++ [x.input]) x :=
    t.draw ⟨a,by rw [TranscriptFrame.littleEndian_length]; decide⟩ free bound
      (by simp [effective,regular])
  change Track old n b (l ++ [x.input]) (absorb x 3 label
    (challengeBytes world s label count).run.1.1)
  exact ask.quiet ⟨a,by rw [NativeTranscript.challenge_length]; exact v⟩
    (by simp [effective]) (by decide)

theorem field (t : Track old n b l s) (modulus count : ℕ)
    (a : label.length < lengthLimit) (free : ¬ Collision old) (bound : n ≤ 4)
    (regular : label ≠ utf8 "typed extension identity") :
    let x := (beginField s label modulus count).run.1.pending
    Track old n b (l ++ [x.input]) x := by
  apply t.draw (k := 4) (label := label)
    (value := littleEndian 16 modulus ++ littleEndian 8 count) _ free bound
  · simp [effective,regular]
  exact ⟨a,by rw [List.length_append,TranscriptFrame.littleEndian_length,
    TranscriptFrame.littleEndian_length]; decide⟩

theorem identity (t : Track old n b l s) (modulus : ℕ) :
    Track old n b l (beginField s (utf8 "typed extension identity") modulus 0).run.1.pending := by
  apply t.quiet (k := 4) (label := utf8 "typed extension identity")
    (value := littleEndian 16 modulus ++ littleEndian 8 0)
  · exact ⟨by change (utf8 "typed extension identity").length < lengthLimit; decide +kernel,
      by rw [List.length_append,TranscriptFrame.littleEndian_length,
        TranscriptFrame.littleEndian_length]; decide⟩
  · simp [effective]
  decide

theorem candidates (world : World) (u : FieldPhase) (amount : ℕ)
    (t : Track old n b l u.pending) :
    Track old n b l (drawField world u amount).run.1.2.pending := t

theorem received (world : World) (u : FieldPhase) (a : u.label.length < lengthLimit)
    (t : Track old n b l u.pending) :
    Track old n b l (finishField world u).run.1 := by
  change Track old n b l (absorb u.pending 5 u.label (receipt world u.consumed).run.1)
  exact t.quiet ⟨a,by rw [NativeTranscript.receipt_length]; decide⟩
    (by simp [effective]) (by decide)

theorem fork (world : World) (t : Track old n .root l s)
    (a : label.length < lengthLimit) (v : value.length < lengthLimit)
    (logged : old (seedInput s label value) = some (block world (seedInput s label value) 0 64)) :
    let z := (forkChild world s label value).run.1
    Track old n (.active z.1 label l) [] z.2 := by
  obtain ⟨es,p⟩ := t
  exact ⟨es,HayateChild.fork world p a v logged⟩

theorem finish (world : World) {p : Transcript} {saved : List Input}
    (t : Track old n (.active p label saved) l s) (a : label.length < lengthLimit)
    (logged : old (finishInput s) = some (block world (finishInput s) 0 64)) :
    Track old (n+1) .root (saved ++ l) (finishLinkedChild world p s label).run.1.1 := by
  obtain ⟨_,hp,c⟩ := t
  exact ⟨_,HayateChild.finish c world hp a logged⟩

end
end FormalProof4FHE.HasteBoots.HayateOperations
