module
public import FormalProof4FHE.HasteBoots.HayateSwitchSpongeSpec
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeShakeWide

@[expose] public section
/-! The generic eight-input body receives the same word services
as the tagged routine. The only new slice operations are prefix
mutation and suffix borrowing. Debug assertions are disabled by
the extracted release constant. The equal-length precondition is
checked by the caller. -/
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

namespace Wide

abbrev p := Code.absorbEight

def dest (a : ℕ) (v : V W) (i : ℕ) (r : V W) : Option (V W) := do
  let .word len := r.field 0 | none
  region a v i 0 len

def source (n : ℕ) (f : Store W) (r : V W) : Option (V W) := do
  let .word off := r.field 0 | none
  regionAt n f off n

def vm (k : Kernel W) : VM W :=
  ⟨constants,fun id xs m =>
    match id,xs with
    | 193,[.vector n _] => some (.word n,m)
    | 736,[.subptr a [i],r] => (dest a (m.slots a) i r).map (·,m)
    | 737,[.vector n f,r] => (source n f r).map (·,m)
    | _,_ => common k id xs m⟩

def live (g : Grid W) (n o : ℕ) (s : State W) : Live (Data W) :=
  [(1,grid 8 n g),(2,.word n),(14,packed s),(16,.word o)]

def loop (g : Grid W) (n o : ℕ) (s : State W) : Frame W :=
  ⟨15,live g n o s,()⟩

def initial (k : Kernel W) : State W := fun _ _ => k.zero

theorem enter (k : Kernel W) (g : Grid W) (n : ℕ) :
    (loop g n 0 (initial k)).has (Code.invoke (vm k) p 5 [grid 8 n g] ()) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

inductive Block where
  | direct (n o : ℕ) (bound : o+136 ≤ n) (fits : n < 2^64)
  | padded

def Block.offset : Block → ℕ
  | .direct _ o _ _ => o
  | .padded => 0

def Block.locals (d : Block) (g : Grid W) (s : State W) (w : ℕ) : Live (Data W) :=
  match d with
  | .direct n o _ _ => (23,counter w 17) :: live g n o s
  | .padded => [(110,counter w 17),(14,packed s),(74,grid 8 136 g)]

def outer (d : Block) (g : Grid W) (s : State W) (w : ℕ) : Frame W :=
  ⟨match d with | .direct .. => 22 | .padded => 42,d.locals g s w,()⟩

def Block.pos (d : Block) (w : ℕ) := d.offset + w*8

end Wide

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
