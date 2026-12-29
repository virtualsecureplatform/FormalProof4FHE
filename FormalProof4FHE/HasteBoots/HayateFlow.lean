module
public import FormalProof4FHE.HasteBoots.HayateCallList
public import FormalProof4FHE.HasteBoots.HayateReaderProgram
public import FormalProof4FHE.HasteBoots.HayateWordLoop
import all Init.Data.String.Defs

@[expose] public section
/-!
# Native transcript operations and their list of byte calls

A field operation reads at its framed header and then at the
receipt input for the actual variable-length prefix. The empty
extension declaration also has two calls. A child opens with a
seed and rejoins the suspended parent with the original label.
Additional hash or checkpoint calls may intervene.
-/
namespace FormalProof4FHE.HasteBoots.HayateFlow

open InputIndexedOracle (Input World)
open NativeTranscript (Transcript utf8 new appendBytes challengeBytes requestInput
  finishField forkChild finishLinkedChild)
open NativeRootMessage (Digest)
open NativeFieldVector (State)
open TranscriptFrame (lengthLimit)
open HayateOperations (Branch)
open HayateAncestry (seedInput finishInput)
open HayateFieldRequest (address)
open HayateDomains (challenge)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

def identity := utf8 "typed extension identity"

def receipt (r : State) := NativeFieldReceipt.input r.phase

def parked : Branch → Option (Transcript × Input)
  | .root => none
  | .active p a _ => some (p,a)

structure Cursor where
  current : Transcript
  parent : Option (Transcript × Input)
  children : ℕ
  draws : ℕ

def start (app : Input) (p : Digest) : Cursor := ⟨new app p,none,0,0⟩

def message (c : Cursor) (a v : Input) : Cursor :=
  {c with current := appendBytes c.current a v}

def drawn (c : Cursor) (s : Transcript) (extra : ℕ) : Cursor :=
  {c with current := s, draws := c.draws+extra}

def split (c : Cursor) (a : Input) (p : Transcript × Transcript) : Cursor :=
  {c with current := p.2, parent := some (p.1,a)}

def join (c : Cursor) (s : Transcript) : Cursor := ⟨s,none,c.children+1,c.draws⟩

inductive Walk (w : World) : List Input → Cursor → Prop
  | begin (app : Input) (p : Digest) (fits : app.length < lengthLimit)
      (main : app ≠ HayateChildren.app) : Walk w [] (start app p)
  | hash {l c} (h : Walk w l c) (x : Input) (other : ¬ challenge x) : Walk w (l ++ [x]) c
  | append {l c} (h : Walk w l c) (a v : Input)
      (fit : a.length < lengthLimit) (len : v.length < lengthLimit) :
      Walk w l (message c a v)
  | bytes {l c} (h : Walk w l c) (a : Input) (n : ℕ)
      (fit : a.length < lengthLimit) (len : n < lengthLimit)
      (ordinary : a ≠ HayateSeeds.label ∧ a ≠ utf8 "classical child finish") :
      Walk w (l ++ [requestInput c.current a n])
        (drawn c (challengeBytes w c.current a n).run.1.2 1)
  | field {l c} (h : Walk w l c) (a : Input) (n : ℕ) (r : State)
      (fit : a.length < lengthLimit) (len : n ≤ 548)
      (typed : a = identity → n = 0)
      (answer : HayateStreamField.read w c.current a n = some r) :
      Walk w (l ++ [address c.current a n, receipt r])
        (drawn c (finishField w r.phase).run.1 (if a = identity then 0 else 1))
  | fork {l c} (h : Walk w l c) (a v : Input)
      (fit : a.length < lengthLimit) (len : v.length < lengthLimit)
      (root : c.parent = none) (space : c.children < 4) :
      Walk w (l ++ [seedInput c.current a v])
        (split c a (forkChild w c.current a v).run.1)
  | finish {l c} (h : Walk w l c) (p : Transcript) (a : Input)
      (active : c.parent = some (p,a)) :
      Walk w (l ++ [finishInput c.current])
        (join c (finishLinkedChild w p c.current a).run.1.1)

variable {w : World} {l : List Input} {c : Cursor}

theorem header {a : Input} {n : ℕ} {r : State}
    (eq : HayateStreamField.read w c.current a n = some r) :
    r.phase.pending = (HayateFieldRequest.phase c.current a n).pending ∧ r.phase.label = a := by
  obtain ⟨k,h⟩ := (HayateStreamField.complete _ _ _ _).mp eq
  obtain ⟨_,e,_,_⟩ := NativeFieldReceipt.finished_origin HayateCollector.prime k n
    c.current a w r _ h
  have h := NativeFieldVector.header_preserved HayateCollector.prime k
    (NativeFieldVector.initial (HayateFieldRequest.phase c.current a n) n) w
  unfold HayateFieldRequest.phase at h
  rw [e] at h
  exact h

theorem count (h : Walk w l c) : c.draws ≤ l.length := by
  induction h with
  | begin => exact le_rfl
  | hash _ _ _ ih => exact ih.trans (by simp)
  | append _ _ _ _ _ ih => exact ih
  | bytes _ _ _ _ _ _ ih => simp only [drawn,List.length_append,List.length_singleton]; omega
  | field _ _ _ _ _ _ _ _ ih =>
    simp only [drawn,List.length_append,List.length_cons,List.length_nil]
    split <;> omega
  | fork _ _ _ _ _ _ _ ih => exact ih.trans (by simp)
  | finish _ _ _ _ ih => exact ih.trans (by simp)

end
end FormalProof4FHE.HasteBoots.HayateFlow
