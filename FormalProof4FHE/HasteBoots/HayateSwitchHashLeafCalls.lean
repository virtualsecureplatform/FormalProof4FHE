module
public import FormalProof4FHE.HasteBoots.HayateSwitchHashChunks

@[expose] public section
/-! The zip of the mutable lane iterator with the positions and
columns yields one distinct buffer reference per triple. The scalar
map is consumed by extend on the remaining columns. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Byte Input)
open NativeRootMessage (Digest)
open WhirMultiProof (Raw raw)
open TranscriptFrame (littleEndian)
open Wire

namespace Hashing
variable {n d width : ℕ}


def chunkNext (m : Mem) (k : ℕ) : Answer :=
  match m.slots k with
  | .custom (.chunks []) => some (.absent,m)
  | .custom (.chunks (g::gs)) =>
    some (.present (.pair (.custom (.indices g.1)) (.custom (.raw g.2))),
      m.write k (.custom (.chunks gs)))
  | _ => none

def columnNext (m : Mem) (k : ℕ) : Answer :=
  match m.slots k with
  | .custom (.jobs _ _ []) => some (.absent,m)
  | .custom (.jobs p i (x::xs)) =>
    some (.present (.pair (.pair (.subptr p [i]) (.word x.1)) (.custom (.raw x.2))),
      m.write k (.custom (.jobs p (i+1) xs)))
  | _ => none

def columnsCall (api : Backend) (pack : Pack) : Calls Data (List Message) := fun id xs m =>
  match id,xs with
  | 100,[.custom (.indices ids)] => some (.word ids.length,m)
  | 102,[.custom (.raw ys),.word w] => some (.custom (.cols (Columns.pieces w ys)),m)
  | 169,[x] | 308,[x] | 314,[x,_] | 315,[x] | 318,[x] | 320,[x,.fn 321] => some (x,m)
  | 304,[cap] =>
    match cap.field 0 with
    | .word w => (initBuffers w).map fun ys => (.custom (.messages ys),m)
    | _ => none
  | 305,[.custom (.indices ids),.word n] =>
    some (.custom (.parts (Blocks.chunks (n-1) ids)),m)
  | 306,[.custom (.raw ys),.word n] =>
    some (.custom (.cols (Blocks.chunks (n-1) ys)),m)
  | 307,[.custom (.parts ids),.custom (.cols ys)] => some (.custom (.chunks (ids.zip ys)),m)
  | 309,[.ptr k] => chunkNext m k
  | 310,[.ptr p] =>
    match m.slots p with
    | .custom (.messages us) => some (.custom (.slots p us.length),m)
    | _ => none
  | 311,[.custom (.slots p n),.custom (.indices ids)] =>
    some (.custom (.lanes p (ids.take n)),m)
  | 312,[.custom (.indices ids),.custom (.cols ys)] => some (.custom (.columns (ids.zip ys)),m)
  | 313,[.custom (.lanes p ids),.custom (.cols ys)] => some (.custom (.jobs p 0 (ids.zip ys)),m)
  | 316,[.ptr k,.custom (.columns ys)] => do
    let (hs,us) ← sequential api ys
    extend {m with state := m.state ++ us} k hs
  | 317,[.ptr k] => columnNext m k
  | _,_ => leafCall api pack id xs m

def leafVM (api : Backend) (pack : Pack) : Machine Data (List Message) :=
  ⟨Code.sexticGlobal,columnsCall api pack⟩

abbrev vm (api : Backend) := leafVM api Transcript.concatenated
abbrev LeafPath (api : Backend) := Code.Path (vm api) Code.leaves
abbrev LeafTotal (api : Backend) := Code.Total (vm api) Code.leaves

structure State where
  w : ℕ
  hs : List Digest
  log : List Message
  buf : List Message
  gs : List Chunk

def State.frame (s : State) (pc : ℕ) (extra : Live Data := []) : Frame :=
  ⟨pc,extra ++ [(3,.word s.w),(4,.custom (.hashes s.hs)),(7,.custom (.messages s.buf)),
    (18,.custom (.chunks s.gs))],s.log⟩

def State.read (s : State) (g : Chunk) (pc : ℕ) :=
  s.frame pc [(23,.custom (.indices g.1)),(24,.custom (.raw g.2))]

def State.fill (s : State) (i : ℕ) (xs : List ColumnData) :=
  s.frame 35 [(38,.custom (.jobs 7 i xs))]

def State.append (s : State) (api : Backend) (us : List Message) :=
  {s with hs := s.hs ++ us.map api.hash,log := s.log ++ us}

end Hashing

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
