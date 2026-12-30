module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedFinish
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedAccumulate
public import FormalProof4FHE.HasteBoots.HayateSwitchDotScalar

@[expose] public section
/-! Slices are arrays of raw sextic rows. Use element offsets for
the Rust pointer operations, then let the gather body interpret its
eight-row window in bytes. The remainder calls the scalar program
on the two actual subslices. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Packed
open NativeFields NativeFieldRepresentation
open HayateGoldSix HayateGoldSix.Simd

open Wire (Sextic value)
namespace Tile
open Source.Code (Entry Path Total)

abbrev Rows := ℕ → Sextic
abbrev M := Locals Reg Unit

def row (a : Sextic) : V :=
  .vector 6 fun i => if h : i < 6 then single (a ⟨i,h⟩) else single (word 0)

def rows (n : ℕ) (a : Rows) : V := .vector n (fun i => row (a i))

def readRows (f : ℕ → V) : Rows := fun i => Output.unpackRow (f i)

theorem read_row (a : Sextic) : Output.unpackRow (row a) = a := by
  funext i
  fin_cases i <;> rfl

theorem read_rows (a : Rows) : readRows (fun i => row (a i)) = a :=
  funext fun i => read_row (a i)

theorem unpack_array (a : Columns) : unpack (array a) = a := by
  funext i
  fin_cases i <;> rfl

def portion (a : Rows) (start : ℕ) : Rows := fun i => a (start+i)

def tail (n m : ℕ) (a b : Rows) : Option Sextic :=
  (Arithmetic.Dot.Task.scalar (Arithmetic.Dot.list n a) (Arithmetic.Dot.list m b)
    (min n m)).map Arithmetic.unpackRow

theorem tail_run (n m : ℕ) (a b : Rows) (fit : min n m ≤ 2^63) :
    ∃ c, tail n m a b = some c ∧
      value c = ∑ i ∈ Finset.range (min n m), value (a i) * value (b i) := by
  obtain ⟨v,r,ok⟩ := (Arithmetic.Dot.Task.mk n m a b).scalar_run fit
  exact ⟨_,congrArg (Option.map Arithmetic.unpackRow) r,ok⟩

structure Ops where
  native : Words.Ops
  new : ℕ → ℕ
  load : Rows → ℕ → Option Columns
  init : Option Buffer
  add : Buffer → Columns → Columns → Option Buffer
  finish : Buffer → Option Sextic

def actual : Ops :=
  ⟨Words.source,Words.make,fun a i => (gather a i).map unpack,initial,accumulate,Output.finish⟩

def fast : Ops :=
  ⟨Words.model,fun x => x,fun a i => some (columns a i),some empty,
    fun s a b => some (combine s a b),fun s => some (Output.result s)⟩

attribute [local irreducible] gather accumulate Output.finish initial

theorem actual_eq : actual = fast := by
  unfold actual fast
  rw [Words.source_eq,show Words.make = (fun x => x) from funext Words.make_eq]
  congr 1
  · exact funext fun a => funext (columns_run a)
  · exact initial_run
  · exact funext fun s => funext fun a => funext (accumulate_run s a)
  · exact funext Output.finish_run

def globals : Bank Reg
  | 134 => .word (2^32-1)
  | 135 => .word goldilocksModulus
  | 136 => .word (2^20)
  | _ => .empty

def iter (i n : ℕ) : V := .iter n (fun _ => .empty) i

def update (op : Words.Ops) (v : V) (i : ℕ) (x : U) : Option V :=
  match v.part i with
  | .custom y => some (v.replace [i] (single (op.write .plus (y 0) x)))
  | _ => none

def shared (op : Ops) (id : ℕ) (xs : List V) (m : M) : Reply Reg Unit :=
  match id,xs with
  | 322,[.vector n _] => some (.word n,m)
  | 323,[.word n,.word k] => some (.word (min n k),m)
  | 438,[.word x] => some (single (word x),m)
  | 318,[.word x] => some (single (word (op.new x)),m)
  | 78,[.data 0 get] =>
    match get 0,get 1 with
    | .word i,.word n => some (iter i n,m)
    | _,_ => none
  | 79,[.ptr p] =>
    match m.slots p with
    | .iter n _ i =>
      if i < n then some (.present (.word i),m.write p (iter (i+1) n))
      else some (.absent,m)
    | _ => none
  | 209,[.subptr p [i],.custom x] =>
    (update op.native (m.slots p) i (x 0)).map (fun v => (.empty,m.write p v))
  | 441,[.vector n get] => some (.iter n get 0,m)
  | 443,[.iter n get 0,.word i] =>
    if i ≤ n then some (.iter n get i,m) else none
  | 444,[.iter n get i] =>
    if i+8 ≤ n then (op.load (readRows get) i).map (fun a => (array a,m)) else none
  | _,_ => none

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
