module
public import FormalProof4FHE.HasteBoots.HayateRustReplay
public import FormalProof4FHE.HasteBoots.HayateRustSegments

@[expose] public section
/-!
# Framed calls on a verifier path

The operation list includes reply data. The input list is the sequence
of exact reader keys, with a second key for each field receipt. A hash
returns a 64-byte digest of the concatenation fed to SHAKE. Both parent
snapshots use the suspended cursor, even during a child computation.
-/
namespace FormalProof4FHE.HasteBoots.HayateRustTokens

open InputIndexedOracle (Input World block bytes)
open HayateFlow (Cursor identity message drawn split join receipt)
open NativeTranscript (Transcript utf8 absorb challengeBytes requestInput forkChild finishLinkedChild
  finishField)
open HayateAncestry (seedInput finishInput)
open HayateFieldRequest (address)
open HayateDomains (challenge)
open TranscriptFrame (lengthLimit)
open HayateCallList (effective Logged)
open scoped Classical

noncomputable section
set_option maxRecDepth 21000
set_option maxHeartbeats 1700000

inductive Token where
  | hash (addr answer : Input)
  | snapshot (parent : Bool)
  | append (label body : Input)
  | bytes (label : Input) (n : Nat) (answer : Input)
  | field (label : Input) (n : Nat) (values : List Nat)
  | fork (label context : Input)
  | finish

def snapshot (t : Transcript) := (absorb t 8 (utf8 "parent checkpoint") []).input

inductive Event (w : World) (c : Cursor) : Token → Cursor → List Input → Prop
  | hash (a : Input) (other : ¬ challenge a) : Event w c (.hash a (bytes w a 0 64)) c [a]
  | snapshot : Event w c (.snapshot false) c [HayateRustTokens.snapshot c.current]
  | parent (u : Transcript) (a : Input) (linked : c.parent = some (u,a)) :
      Event w c (.snapshot true) c [HayateRustTokens.snapshot u]
  | append (a x : Input) (fit : a.length < lengthLimit) (len : x.length < lengthLimit) :
      Event w c (.append a x) (message c a x) []
  | bytes (a : Input) (n : ℕ) (fit : a.length < lengthLimit) (len : n < lengthLimit)
      (ordinary : a ≠ HayateSeeds.label ∧ a ≠ utf8 "classical child finish") :
      Event w c (.bytes a n (challengeBytes w c.current a n).run.1.1)
        (drawn c (challengeBytes w c.current a n).run.1.2 1) [requestInput c.current a n]
  | field (a : Input) (n : ℕ) (z : NativeFieldVector.State) (fit : a.length < lengthLimit)
      (bounded : n ≤ 548) (typed : a = identity → n = 0)
      (read : HayateStreamField.read w c.current a n = some z) :
      Event w c (.field a n z.values)
        (drawn c (finishField w z.phase).run.1 (if a = identity then 0 else 1))
        [address c.current a n,receipt z]
  | fork (a v : Input) (fit : a.length < lengthLimit) (len : v.length < lengthLimit)
      (empty : c.parent = none) (space : c.children < 4) :
      Event w c (.fork a v) (split c a (forkChild w c.current a v).run.1) [seedInput c.current a v]
  | finish (u : Transcript) (a : Input) (active : c.parent = some (u,a)) :
      Event w c .finish (join c (finishLinkedChild w u c.current a).run.1.1) [finishInput c.current]

inductive Trace (w : World) : Cursor → List Token → Cursor → List Input → Prop
  | nil (x : Cursor) : Trace w x [] x []
  | cons {x y z t ts xs ys} (first : Event w x t y xs) (rest : Trace w y ts z ys) :
      Trace w x (t::ts) z (xs ++ ys)

variable {w : World} {x y z : Cursor} {t : Token} {ts us : List Token} {xs ys : List Input}

theorem Event.one (call : Event w x t y xs) : Trace w x [t] y xs := by
  simpa only [List.append_nil] using Trace.cons call (.nil _)

theorem Trace.append (first : Trace w x ts y xs) (second : Trace w y us z ys) :
    Trace w x (ts ++ us) z (xs ++ ys) := by
  induction first with
  | nil => exact second
  | cons call _ ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons call (ih second)

theorem Trace.first (h : Trace w x (t :: ts) y xs) :
    ∃ z zs rest, Event w x t z zs ∧ Trace w z ts y rest ∧ xs = zs ++ rest := by
  cases h with
  | cons call rest => exact ⟨_,_,_,call,rest,rfl⟩

theorem Trace.only (h : Trace w x [t] y xs) : Event w x t y xs := by
  obtain ⟨_,_,_,a,b,rfl⟩ := h.first
  cases b
  rwa [List.append_nil]

theorem Trace.hash {addr ans : Input} (h : Trace w x [.hash addr ans] y xs) :
    y = x ∧ xs = [addr] ∧ ¬ challenge addr ∧ ans = bytes w addr 0 64 := by
  cases h.only with
  | hash _ no => exact ⟨rfl,rfl,no,rfl⟩

theorem Trace.scalar {a : Input} {xs' : List ℕ}
    (h : Trace w x [.field a 6 xs'] y xs) :
    ∃ r, HayateStreamField.read w x.current a 6 = some r ∧ xs' = r.values ∧
      y = drawn x (finishField w r.phase).run.1 1 ∧ xs = [address x.current a 6,receipt r] ∧
      a.length < lengthLimit ∧ a ≠ identity := by
  cases h.only with
  | field _ _ r fit _ typed read =>
    have ne : a ≠ identity := fun e => by have := typed e; contradiction
    exact ⟨r,read,rfl,by rw [ite_eq_right ne],rfl,fit,ne⟩

end
end FormalProof4FHE.HasteBoots.HayateRustTokens
