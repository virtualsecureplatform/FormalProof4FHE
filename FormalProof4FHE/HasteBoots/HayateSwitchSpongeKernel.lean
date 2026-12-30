module
public import FormalProof4FHE.HasteBoots.HayateSwitchWatch
public import FormalProof4FHE.HasteBoots.HayateSwitchShakeReturn
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeShakeSqueeze

@[expose] public section
/-! An eight-lane state has 25 words per lane. A little-endian u64 is
represented by its eight bytes in memory order. Loading a rate word,
XOR, a single-lane permutation and serializing a word are parameters.
No property of Keccak is used in the byte-layout arguments. -/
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

abbrev Chunk := Fin 8 → Byte
abbrev Lane (W : Type) := Fin 25 → W
abbrev Vector (W : Type) := Fin 8 → W
abbrev State (W : Type) := ℕ → Vector W

structure Kernel (W : Type) where
  zero : W
  load : Chunk → W
  store : W → Chunk
  mix : W → W → W
  permute : Lane W → Lane W

def Kernel.step (k : Kernel W) (s : State W) : State W := fun j i =>
  if h : j < 25 then k.permute (fun w => s w.val i) ⟨j,h⟩ else k.zero

def Kernel.output (k : Kernel W) (s : State W) (i : Fin 8) : Digest :=
  fun j => k.store (s (j.val/8) i) ⟨j.val%8,by omega⟩

inductive Data (W : Type) where
  | part (word : Chunk)
  | simd (word : Vector W)
  | portion (slot row start len : ℕ)

abbrev V (W : Type) := Cell (Data W)
abbrev VM (W : Type) := Machine (Data W) Unit
abbrev Store (W : Type) := ℕ → V W
abbrev Grid (W : Type) := ℕ → Store W
abbrev Mem (W : Type) := Locals (Data W) Unit
abbrev Answer (W : Type) := Option (V W × Mem W)
abbrev Frame (W : Type) := Entry (Data W) Unit

def byte : V W → Byte
  | .word n => Fin.ofNat 256 n
  | _ => 0

def octet (b : Byte) : V W := .word b.val
theorem byte_octet (b : Byte) : byte (octet (W := W) b) = b :=
  Fin.ext (Nat.mod_eq_of_lt b.isLt)

def bytes (n : ℕ) (f : Fin n → Byte) : V W := .vector n fun j =>
  if h : j < n then octet (f ⟨j,h⟩) else .empty

def part (x : Chunk) : V W := .custom (.part x)
def simd (v : Vector W) : V W := .custom (.simd v)
def packed (s : State W) : V W := .vector 25 (simd ∘ s)
def grid (n m : ℕ) (g : Grid W) : V W := .vector n fun i => .vector m (g i)

def blank : Grid W := fun _ _ => .word 0
def put (g : Store W) (j : ℕ) (v : V W) : Store W := fun i => if i = j then v else g i
def place (g : Grid W) (i j : ℕ) (v : V W) : Grid W :=
  fun r => if r = i then put (g i) j v else g r

theorem replace_grid {n m i j : ℕ} (g : Grid W) (v : V W) (hi : i < n) (hj : j < m) :
    (grid n m g).replace [i,j] v = grid n m (place g i j v) := by
  simp only [grid,Cell.replace,hi,hj,ite_true]
  congr 1
  funext r
  by_cases h : r = i <;> simp [h,place]
  rfl

def counter (j n : ℕ) : V W := .iter n Cell.word j

def range (r : V W) : Option (V W) := do
  let .word a := r.field 0 | none
  let .word b := r.field 1 | none
  some (counter a b)

def advance (n j : ℕ) : V W × V W :=
  if j < n then (.present (.word j),counter (j+1) n)
  else (.absent,counter j n)

def next (k : ℕ) (m : Mem W) : Option (V W × Mem W) := do
  let .iter n _ j := m.slots k | none
  let v := advance n j
  some (v.1,m.write k v.2)

end Sponge
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
