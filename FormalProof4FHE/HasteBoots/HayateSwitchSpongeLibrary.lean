module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeOutResult
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeCommitTagged

@[expose] public section
/-! Slice indexing, fallible conversion to an eight-byte array,
little-endian loads and the SIMD services used by both absorb
routines. The unchecked unwrap has no result on a length error.
The permutation acts independently on the 25 words of each lane. -/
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
open Source.Code (Entry Path Total)
namespace Sponge
variable {W : Type}

def regionAt (n : ℕ) (g : Store W) (a b : ℕ) : Option (V W) :=
  if a ≤ b ∧ b ≤ n then some (.vector (b-a) fun j => g (a+j)) else none

def slice (n : ℕ) (g : Store W) (r : V W) : Option (V W) := do
  let .word a := r.field 0 | none
  let .word b := r.field 1 | none
  regionAt n g a b

def bits (f : Store W) : Chunk := fun i => byte (f i.val)

def getPart : V W → Chunk
  | .custom (.part v) => v
  | _ => fun _ => 0

def load (k : Kernel W) (f : Store W) : Vector W :=
  fun i => k.load (getPart (f i.val))

def mix (k : Kernel W) (v u : Vector W) : Vector W := fun i => k.mix (v i) (u i)

def getSIMD (k : Kernel W) : V W → Vector W
  | .custom (.simd v) => v
  | _ => fun _ => k.zero

def permute (k : Kernel W) : V W → Option (V W)
  | .vector 25 g => some (packed (k.step (getSIMD k ∘ g)))
  | _ => none

theorem permute_eq (k : Kernel W) (s : State W) :
    permute k (packed s) = some (packed (k.step s)) := rfl

def outputCells (v : Vector Digest) : V W :=
  .vector 8 fun i => if h : i < 8 then bytes 64 (v ⟨i,h⟩) else .empty

def squeeze (k : Kernel W) (v : V W) := (Squeeze.extract k v).map (outputCells (W := W))

theorem squeeze_eq (k : Kernel W) (s : State W) :
    squeeze k (packed s) = some (outputCells (k.output s)) := by
  rw [squeeze,Squeeze.extract_eq]
  rfl

theorem output_eq (v : Vector Digest) :
    Squeeze.read (outputCells (W := W) v) = some v := by
  apply congrArg some
  funext i j
  change byte ((if h : i.val < 8 then bytes 64 (v ⟨i.val,h⟩) else (Cell.empty : V W)).part j.val) = _
  rw [dite_eq_left i.isLt]
  simp only [bytes,Cell.part,j.isLt,ite_true,dite_true,byte_octet]

def values (xs : Bytes) : Store W := fun j => octet (xs[j]?.getD 0)

def input (xs : Bytes) : V W := .vector xs.length (values xs)

def constants : Bank (Data W)
  | 183 => .word 136
  | 184 => .word 17
  | _ => .empty

def common (k : Kernel W) : Calls (Data W) Unit := fun id xs m =>
  match id,xs with
  | 171,[r] => (range r).map (·,m)
  | 172,[.ptr a] => next a m
  | 734,[] => some (simd (fun _ => k.zero),m)
  | 735,[.ptr a] => (permute k (m.slots a)).map fun state => (.empty,m.write a state)
  | 741,[v] => (squeeze k v).map (·,m)
  | 738,[v] => some (v,m)
  | 739,[.vector 8 f] => some (simd (load k f),m)
  | 743,[.custom (.simd x),.custom (.simd y)] => some (simd (mix k x y),m)
  | 745,[.vector n f,r] | 740,[.vector n f,r] => (slice n f r).map (·,m)
  | 742,[.vector 8 f] => some (.present (.vector 8 f),m)
  | 742,[_] => some (.absent,m)
  | 744,[.data 1 f] => some (f 0,m)
  | 393,[.vector 8 f] => some (part (bits f),m)
  | 451,[.custom (.portion a i start len),v] => copyTo a i start len v m
  | _,_ => none

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
