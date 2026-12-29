module
public import FormalProof4FHE.HasteBoots.HayateLedger

@[expose] public section
/-!
# A verifier using the native byte and field operations

Each command compiles to a local step or a single stream query.
Field requests are followed by a separate receipt query before
control returns to the verifier. An unavailable parent, oversized
address or fifth child causes rejection. The cursor carries the
parked parent but no challenge list, cache or decoding witness.
-/
namespace FormalProof4FHE.HasteBoots.HayateCommands

open InputIndexedOracle (World Input)
open NativeTranscript (Transcript utf8 absorb new appendBytes)
open NativeFieldVector (State)
open TranscriptFrame (lengthLimit littleEndian)
open HayateFlow (Cursor message drawn parked start identity)
open HayateReaderProgram (Program Step)
open HayateWire (contents)
open HayateByteDomain (bounded)
open HayateFieldRequest (address)
open HayateAncestry (seedInput finishInput)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 22000

inductive Command (S : Type)
  | reject
  | next (value : S)
  | hash (x : Input) (n : ℕ) (other : ¬ HayateDomains.challenge x) (resume : Input → S)
  | append (a x : Input) (fit : a.length < lengthLimit) (len : x.length < lengthLimit) (value : S)
  | bytes (a : Input) (n : ℕ) (fit : a.length < lengthLimit) (len : n < lengthLimit)
      (ordinary : a ≠ HayateSeeds.label ∧ a ≠ utf8 "classical child finish") (resume : Input → S)
  | field (a : Input) (n : ℕ) (fit : a.length < lengthLimit) (len : n ≤ 548)
      (typed : a = identity → n = 0) (resume : State → S)
  | fork (a x : Input) (fit : a.length < lengthLimit) (len : x.length < lengthLimit) (value : S)
  | finish (value : S)

inductive Mode (S : Type)
  | ready (c : Cursor) (value : S)
  | pending (c : Cursor) (a : Input) (n : ℕ) (r : State) (value : S)

variable {S : Type} (m : ℕ)

def get (x : Input) (n : ℕ) (next : Input → Mode S) : Step m (Mode S) :=
  if h : x.length ≤ m then .get (bounded x h) n (some ∘ next) else .pure none

def collect (c : Cursor) (a : Input) (n : ℕ) (resume : State → S) : Step m (Mode S) :=
  if h : (address c.current a n).length ≤ m then
    .field c.current a n h (fun r => some (.pending c a n r (resume r)))
  else .pure none

def answer (s : Transcript) (a : Input) (n : ℕ) (data : Input) :=
  absorb (absorb s 2 a (littleEndian 8 n)) 3 a data

def child (s : Transcript) (a x seed : Input) :=
  let base := new (utf8 "HasteBoots framed SHAKE256 child v1") s.profile
  let name := appendBytes base (utf8 "child label") a
  let context := appendBytes name (utf8 "child context") x
  appendBytes context (utf8 "parent seed") seed

def openChild (c : Cursor) (a x seed : Input) :=
  let p := answer (absorb c.current 6 a x) HayateSeeds.label 64 seed
  HayateFlow.split c a (p,child c.current a x seed)

def closeField (c : Cursor) (a : Input) (r : State) (digest : Input) :=
  let value := littleEndian 16 r.phase.consumed.length ++ digest
  let t := absorb r.phase.pending 5 r.phase.label value
  drawn c t (if a = identity then 0 else 1)

def command (c : Cursor) : Command S → Step m (Mode S)
  | .reject => .pure none
  | .next z => .pure (some (.ready c z))
  | .hash x n _ f => get m x n (fun data => .ready c (f data))
  | .append a x _ _ z => .pure (some (.ready (message c a x) z))
  | .bytes a n _ _ _ f => get m (NativeTranscript.requestInput c.current a n) n
      (fun data => .ready (drawn c (answer c.current a n data) 1) (f data))
  | .field a n _ _ _ f => collect m c a n f
  | .fork a x _ _ z =>
    if c.parent = none ∧ c.children < 4 then get m (seedInput c.current a x) 64
        (fun seed => .ready (openChild c a x seed) z)
    else .pure none
  | .finish z =>
    match c.parent with
    | some (p,a) => get m (finishInput c.current) 64
      (fun d => .ready (HayateFlow.join c (absorb p 7 a d)) z)
    | none => .pure none

abbrev Driver (S : Type) := ℕ → Cursor → S → Command S

def program (p : Driver S) : Program m (Mode S) := fun i =>
  fun
  | .ready c z => command m c (p i c z)
  | .pending c a _ r z => get m (HayateFlow.receipt r) 64 (fun d => .ready (closeField c a r d) z)

def verifier (p : Driver S) := HayateReaderProgram.machine (program m p)

def accept (count : ℕ) (verify : S → Prop) : Option (Mode S) → Prop
  | some (.ready c z) => c.draws = count ∧ verify z
  | _ => False

end
end FormalProof4FHE.HasteBoots.HayateCommands
