module
public import FormalProof4FHE.HasteBoots.HayateSwitchWeightParallel

@[expose] public section
/-! Interpret weight_digest over an ordered collection, an incremental hash state and a query log. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open HayateDesign NativeFields
open HayateGoldSix (K)
open HayateAffineFold HayateOrbit
open PublicCoin Wire Wire.Replay
open NativeRootMessage (Digest)
open Finset

namespace Weight
variable {a : Setup} {j k : Fin 6} {d n : ℕ}
open InputIndexedOracle (Input Byte)
open TranscriptFrame (littleEndian)
open NativeTranscript (utf8)
open NativeRootMessage (payload)
open WhirMultiProof (Raw raw)

abbrev Frame := Code.Entry Data Log
abbrev Answer := Option (V × Logged)

def exactChunks (xs : Values) : V := .custom (.batches (groups xs) (tail xs))
def digests (ds : List Digest) : V := .custom (.digests ds)
def remaining (j : ℕ) (ys : List Values) : V := .pair (.word j) (.custom (.blocks ys))

def nextDigest (m : Logged) (p : ℕ) : Answer :=
  match m.slots p with
  | .custom (.digests []) => some (.absent,m)
  | .custom (.digests (d::ds)) => some (.present (digest d),m.write p (digests ds))
  | _ => none

def nextBlock (m : Logged) (p : ℕ) : Answer :=
  match (m.slots p).field 0,(m.slots p).field 1 with
  | .word _,.custom (.blocks []) => some (.absent,m)
  | .word j,.custom (.blocks (x::xs)) =>
    some (.present (.pair (.word j) (elems x)),m.write p (remaining (j+1) xs))
  | _,_ => none

def record (m : Logged) (r : Option (V × Log)) : Answer :=
  r.map fun s => (s.1,{m with state := m.state ++ s.2})

def vmWith (H : Hash) (run : Batch.Runner) : Machine Data Log :=
  ⟨globals,fun id vs m =>
    match id,vs with
    | 9,[.custom (.elements xs)] => some (.word xs.length,m)
    | 2,[.word n] => record m (header n)
    | 21,[.custom (.elements xs),.word 2048] => some (exactChunks xs,m)
    | 22,[.custom (.batches _ ys)] => some (elems ys,m)
    | 23,[v] | 25,[v] | 26,[v] | 27,[v] | 29,[v] | 34,[v] => some (v,m)
    | 24,[.custom (.batches xs _),initCap,cap] => record m (parallel run initCap cap xs)
    | 28,[.custom (.groups rows)] => some (digests rows.flatten,m)
    | 30,[.ptr p] => nextDigest m p
    | 32,[.custom (.digest d)] => (Shake.view d).map fun b => (bytes b,m)
    | 17,[.ptr p,v] => feed m p v
    | 31,[.custom (.elements xs),.word 256] => some (.custom (.blocks (Blocks.chunks 255 xs)),m)
    | 33,[.custom (.blocks ys)] => some (remaining 0 ys,m)
    | 35,[.ptr p] => nextBlock m p
    | 36,[.custom (.groups rows)] => some (.word rows.length,m)
    | 1,[.word i,.custom (.elements xs)] => record m (scalar H i xs)
    | 18,[.ptr p] => output H m p
    | _,_ => none⟩

def vm (H : Hash) := vmWith H (Batch.execute H)

abbrev Path (H : Hash) := Code.Path (vm H) Code.weightDigest

def entry (xs : Values) : Frame := ⟨0,[(1,elems xs)],[]⟩
def prepared (xs : Values) : Frame :=
  ⟨10,[(2,hash (Wire.header xs.length)),(8,elems (tail xs)),(12,exactChunks xs)],[]⟩
def collected (H : Hash) (xs : Values) : Frame :=
  ⟨12,[(2,hash (Wire.header xs.length)),(8,elems (tail xs)),(11,combined H xs)],first xs⟩
def streaming (H : Hash) (xs : Values) (buf : Bytes) (ds : List Digest) : Frame :=
  ⟨22,[(2,hash buf),(8,elems (tail xs)),(10,combined H xs),(22,digests ds)],first xs⟩
def finishing (H : Hash) (xs : Values) (buf : Bytes) (log : Log) (j : ℕ)
    (ys : List Values) : Frame :=
  ⟨32,[(2,hash buf),(10,combined H xs),(37,remaining j ys)],log⟩

end Weight

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
