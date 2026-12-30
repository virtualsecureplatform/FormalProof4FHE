module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeLibrary

@[expose] public section
/-! The tagged-node adapter works on eight adjacent pairs of digests.
The first range iterator constructs one rate block per pair. Its
word offset wraps modulo 2^32 as in wrapping_add on the u32 base. -/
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

namespace Tag

open TranscriptFrame (littleEndian)

structure Request where
  level : ℕ
  start : ℕ
  pair : ℕ → Digest × Digest

def address (x : Request) (j : ℕ) := (x.start + j%2^32)%2^32

def pairs (x : Request) : V W := .vector 8 fun j =>
  .pair (bytes 64 (x.pair j).1) (bytes 64 (x.pair j).2)

def zero (k : Kernel W) : State W := fun _ _ => k.zero

def vm (k : Kernel W) : VM W :=
  ⟨constants,fun id xs m =>
    match id,xs with
    | 846,[.word a,.word b] => some (.word ((a+b)%2^32),m)
    | 847,[.subptr a [i],r] => (index a (m.slots a) i r).map (·,m)
    | 450,[.word x] => some (.vector 4 (values (littleEndian 4 x)),m)
    | _,_ => common k id xs m⟩

abbrev p := Code.treeTagged

def args (x : Request) : List (V W) := [.word x.level,.word x.start,pairs x]

def live (k : Kernel W) (x : Request) (g : Grid W) (j : ℕ) : Live (Data W) :=
  [(1,.word x.level),(2,.word x.start),(3,pairs x),(4,packed (zero k)),
    (6,grid 8 136 g),(10,counter j 8)]

def loop (k : Kernel W) (x : Request) (g : Grid W) (j : ℕ) : Frame W :=
  ⟨5,live k x g j,()⟩

def each (k : Kernel W) (x : Request) (g : Grid W) (j pc : ℕ) (rest : Live (Data W) := []) :
    Frame W :=
  ⟨pc,rest ++ [(15,.word j),(16,.word (address x j))] ++ live k x g (j+1),()⟩

variable (k : Kernel W) (x : Request) (g : Grid W) {i j : ℕ}

theorem enter : (loop k x blank 0).has (Code.invoke (vm k) p 3 (args x) ()) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem take (hj : j < 8) : Path (vm k) p (loop k x g j) 3 (each k x g j 14) := by
  intro b
  refine more 10 11 7 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem first (hj : j < 8) :
    Path (vm k) p (each k x g j 14) 2 (each k x g j 21 [(20,.word j),(22,.word 0)]) := by
  intro b
  refine through 17 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

def tag (g : Grid W) (j : ℕ) := place g j 0 (.word 1)

theorem writeTag (hj : j < 8) :
    Path (vm k) p (each k x g j 21 [(20,.word j),(22,.word 0)]) 2
      (each k x (tag g j) j 31 [(24,.word x.level),(25,.word j),(27,.word 1)]) := by
  intro b
  refine through 25 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,replace_grid g _ hj (by decide),rfl,trivial⟩

def head (x : Request) (g : Grid W) (j : ℕ) := place (tag g j) j 1 (.word x.level)

theorem writeLevel (hj : j < 8) :
    Path (vm k) p (each k x (tag g j) j 31 [(24,.word x.level),(25,.word j),(27,.word 1)]) 1
      (each k x (head x g j) j 35 [(33,.word j)]) := by
  intro b
  refine through 35 hj rfl ?_
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,replace_grid (tag g j) _ hj (by decide),rfl,trivial⟩

end Tag

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
