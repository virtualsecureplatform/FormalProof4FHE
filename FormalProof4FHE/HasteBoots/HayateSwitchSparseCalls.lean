module
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeScalar
public import FormalProof4FHE.HasteBoots.HayateSwitchSparseBytes

@[expose] public section
/-! Local slice, vector and iterator operations for sparse authentication.
Hash helpers return both the digest vector and the ordered messages that
they passed to the backend. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw Pair Entry Group node single group)
open TranscriptFrame (littleEndian)
open Wire

namespace Merkle
variable {n d width : ℕ}


abbrev Hashes := List Digest × List Input

structure Hashing where
  leaves : List ℕ → List Raw → ℕ → Option Hashes
  groups : List Input → Option Hashes

def optionNum : V → Option ℕ
  | .data 1 get => some (num (get 0))
  | _ => none

def checked (i j : ℕ) : V :=
  if i*j < 2^64 then .present (.word (i*j)) else .absent

def nextAux (k : ℕ) (m : Mem) : Reply Data (List Input) :=
  match m.slots k with
  | .custom (.hashes []) => some (.absent,m)
  | .custom (.hashes (x::xs)) => some (.present (.custom (.hash x)),m.write k (.custom (.hashes xs)))
  | _ => none

def nextLevel (k : ℕ) (m : Mem) : Reply Data (List Input) :=
  match m.slots k with
  | .custom (.range _ 0) => some (.absent,m)
  | .custom (.range l (d+1)) =>
    some (.present (.word l),m.write k (.custom (.range (l+1) d)))
  | _ => none

def emit (m : Mem) (p : Hashes) : V × Mem :=
  (.custom (.hashes p.1),{m with state := m.state ++ p.2})

def storeBytes (m : Mem) (k a b : ℕ) (ys : Input) : Reply Data (List Input) :=
  match m.slots k with
  | .vector n get =>
    if a + ys.length = b ∧ b ≤ n then
      some (.empty,m.write k (.vector n (copy get a b ys)))
    else none
  | _ => none

def pushBytes (m : Mem) (k : ℕ) (xs : Input) : Reply Data (List Input) :=
  match m.slots k with
  | .custom (.buffers us) => some (.empty,m.write k (.custom (.buffers (us ++ [xs]))))
  | _ => none

def pathCalls (fn : Hashing) : Calls Data (List Input) := fun id xs m =>
  match id,xs with
  | 28,[.custom (.hashes hs),.word i] => hs[i]?.map fun x => (.custom (.hash x),m)
  | 29,[.custom (.hash x)] => (Shake.view x).map fun b => (.custom (.bytes b),m)
  | 33,[x] | 101,[x] | 208,[x] | 209,[x] | 212,[x] | 221,[x] | 224,[x] => some (x,m)
  | 99,[.custom (.raw ys)] => some (.word ys.length,m)
  | 100,[.vector n _] | 217,[.vector n _] => some (.word n,m)
  | 201,[.vector n _] => some (.flag (decide (n = 0)),m)
  | 202,[.vector n get,.word 2] => some (.custom (.windows (indices n get)),m)
  | 203,[.ptr k,_] =>
    match m.slots k with
    | .custom (.windows ys) => (disorder ys).map (·,m)
    | _ => none
  | 204,[.word x,.word y] => some (checked x y,m)
  | 205,[x,y] => some (.flag (decide (optionNum x ≠ optionNum y)),m)
  | 206,[x] => some (x,m)
  | 207,[.vector n get,.custom (.raw ys),.word w] => (fn.leaves (indices n get) ys w).map (emit m)
  | 210,[.word _] => some (.custom (.buffers []),m)
  | 211,[.word 1,.word d] => some (.custom (.range 1 d),m)
  | 213,[.ptr k] => nextLevel k m
  | 214,[.ptr k] => nextAux k m
  | 215,[.ptr k] => some (.empty,m.write k (.custom (.buffers [])))
  | 216,[.data tag _] => some (.flag (decide (tag = 0)),m)
  | 218,[.vector n get,.vector u read] => some (.flag (decide (indices n get = indices u read)),m)
  | 219,[.vector n get,.word i] => if i < n then some (get i,m) else none
  | 220,[.custom (.buffers us)] => some (.word us.length,m)
  | 222,[.ptr k,.word count] =>
    match m.slots k with
    | .vector n get => some (.empty,m.write k (.vector (min n count) get))
    | _ => none
  | 223,[.custom (.hash r)] => some (.custom (.hashes [r]),m)
  | 225,[.custom (.hashes hs),.custom (.hashes rs)] => some (.flag (decide (hs = rs)),m)
  | 226,[.custom (.buffers us)] => (fn.groups us).map (emit m)
  | 227,[.vector n get,.word i] => some (if i < n then .present (get i) else .absent,m)
  | 228,[x,y] => some (.flag (decide (optionNum x = optionNum y)),m)
  | 229,[.ptr k,.word i] =>
    match m.slots k with
    | .vector n _ => if i < n then some (.subptr k [i],m) else none
    | _ => none
  | 230,[.ptr k,r] => some (.custom (.slice k (num (r.field 0)) (num (r.field 1))),m)
  | 231,[.word i] => some (.custom (.bytes (littleEndian 4 i)),m)
  | 232,[.custom (.slice k a b),.custom (.bytes ys)] => storeBytes m k a b ys
  | 233,[.ptr k,r] =>
    match m.slots k with
    | .vector n _ => some (.custom (.slice k (num (r.field 0)) n),m)
    | _ => none
  | 234,[.ptr k,.vector 134 get] => pushBytes m k (readBytes 134 get)
  | _,_ => none

def vm (fn : Hashing) : Machine Data (List Input) :=
  ⟨fun i => if i = 31 then .word 64 else .empty,pathCalls fn⟩

abbrev Path (fn : Hashing) := Code.Path (vm fn) Code.sparse
abbrev Total (fn : Hashing) := Code.Total (vm fn) Code.sparse

end Merkle

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
