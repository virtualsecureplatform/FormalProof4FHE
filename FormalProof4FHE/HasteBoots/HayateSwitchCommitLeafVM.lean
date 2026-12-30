module
public import FormalProof4FHE.HasteBoots.HayateSwitchCommitBuffers

@[expose] public section
/-! Iterator and vector operations for the extracted commitment leaf
closure. The two caller-owned cells hold the output slice and scratch
buffers. Each appended u64 is encoded with eight little-endian bytes. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

variable {X : Type}

open InputIndexedOracle (Byte)
open NativeRootMessage (Digest)
open Wire
open Wire.Replay.Honest (root input)
open Source.Code (Entry Path Total)
namespace Commit

namespace Leaf
open NativeFieldRepresentation
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)

abbrev HashFn := Store → Option V
abbrev Mem := Locals Data Unit
abbrev Answer := Option (V × Mem)

def iter (addr n : ℕ) (j : ℕ) : V := .iter n (fun i => .subptr addr [i]) j

def enumerate : V → Option V
  | .iter n f j => some (.iter n (fun i => .pair (.word i) (f i)) j)
  | _ => none

def step (n : ℕ) (f : Store) (r : ℕ) : V × V :=
  if r < n then (.present (f r),.iter n f (r+1))
  else (.absent,.iter n f r)

def advance (k : ℕ) (m : Mem) : Answer := do
  let .iter n f r := m.slots k | none
  let v := step n f r
  some (v.1,m.write k v.2)

def alter (k j : ℕ) (xs : Option Bytes) (m : Mem) : Answer :=
  (edit (m.slots k) j xs).map fun v => (.empty,m.write k v)

def atIndex (n : ℕ) (f : Store) (i : ℕ) :=
  if i < n then some (f i) else none

def calls (hash : HashFn) : Calls Data Unit := fun id xs m =>
  match id,xs with
  | 494,[.ptr k] => do
    let .vector n _ := m.slots k | none
    some (iter k n 0,m)
  | 495,[it] => (enumerate it).map (·,m)
  | 496,[it] => some (it,m)
  | 497,[.ptr k] | 506,[.ptr k] => advance k m
  | 499,[.subptr k [j]] => alter k j none m
  | 331,[.subptr k [j],v] => do
    let ys ← Node.message v
    alter k j (some ys) m
  | 194,[.word i] => some (bytes (littleEndian 8 i),m)
  | 504,[.vector w _] => some (.word w,m)
  | 505,[.vector w g] => some (.iter w g 0,m)
  | 507,[.vector n f,.word i] => (atIndex n f i).map (·,m)
  | 330,[v] => (scalar v).map (·,m)
  | 498,[v] | 500,[v,.fn 501] => some (v,m)
  | 502,[.vector 8 g] => (hash g).map (·,m)
  | 503,[.ptr k,v] => Node.copyTo v k m
  | _,_ => none

def vm (h : HashFn) : VM := ⟨globals,calls h⟩
abbrev p := Code.commitBatch
abbrev dst := p.locals.length
abbrev buf := dst+1

def slot (i : ℕ) : V := .subptr buf [i]
def entries : Store := fun i => .pair (.word i) (slot i)
def cursor (j : ℕ) : V := .iter 8 entries j

def args (rows : V) (group : ℕ) :=
  [single rows,Cell.pair (.ptr buf) (.pair (.word group) (.ptr dst))]

def arguments (rows : V) (group : ℕ) (old temp : V) :=
  Code.external p (args rows group) old ++ [temp]

def fuel (w : ℕ) := 4+(8*(14+w*7)+6)

def batch (h : HashFn) (rows : V) (group : ℕ) (old temp : V) : Option V := do
  let .vector w _ := rows | none
  (Code.observe (vm h) p (Code.invoke (vm h) p (fuel w) (arguments rows group old temp) ())).map
    (fun x => x.2.1)

end Leaf

end Commit
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
