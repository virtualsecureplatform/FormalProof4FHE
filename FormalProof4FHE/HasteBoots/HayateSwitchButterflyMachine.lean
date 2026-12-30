module
public import FormalProof4FHE.HasteBoots.HayateSwitchButterflyMemory

@[expose] public section
/-! Memory and call semantics of the AVX-512 pair kernel. The release
check matches the add_8x and sub_8x bodies to the very same functions
used in the packed extension product. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

namespace Butterfly
open NativeFields NativeFieldRepresentation HayateGoldSix.Simd
open Packed (E V single)
open Native (Seq)
open Source.Code (Entry Path)
open Dif.Buffers (both start invoke)

def iter (i n : ℕ) : V := .iter n (fun _ => .empty) i

def globals : Bank Reg
  | 166 => .word (2^32-1)
  | _ => .empty

def next (m : M) (p : ℕ) : Reply Reg Unit :=
  match m.slots p with
  | .iter n _ i =>
    if i < n then some (.present (.word i),m.write p (iter (i+1) n))
    else some (.absent,m)
  | _ => none

def common (id : ℕ) (xs : List V) (m : M) : Reply Reg Unit :=
  match id,xs with
  | 272,[.vector n _] => some (.word n,m)
  | 540,[.word n,.word k] => some (.word (min n k),m)
  | 78,[.data 0 get] =>
    match get 0,get 1 with
    | .word i,.word n => some (iter i n,m)
    | _,_ => none
  | 79,[.ptr p] => next m p
  | _,_ => none

def calls (id : ℕ) (xs : List V) (m : M) : Reply Reg Unit :=
  match id,xs with
  | 572,[.word n] => some (single (word n),m)
  | 573,[.ptr p] => some (.ptr p,m)
  | 574,[.ptr p,.word i] => some (.subptr p [i],m)
  | 575,[.subptr p [i]] => (load (m.slots p) i).map (·,m)
  | 576,_ => (Packed.basic 507 xs).map (·,m)
  | 577,[.subptr p [i],.custom r] =>
    (store (m.slots p) i r).map (fun v => (.absent,m.write p v))
  | 578,_ => (Packed.basic 550 xs).map (·,m)
  | _,_ => common id xs m

def vm : VM := ⟨globals,calls⟩
abbrev body := Code.pairVector

def args (p : Body) : List V := [.ptr p.locals.length,.ptr (p.locals.length+1)]

structure Task where
  n : ℕ
  x : Seq
  y : Seq

namespace Task
variable (t : Task)

def count := t.n / 8
def left (i : ℕ) := array t.n (changed addition t.x t.x t.y i)
def right (i : ℕ) := array t.n (changed subtraction t.y t.x t.y i)
def a (i : ℕ) := block t.x i
def b (i : ℕ) := block t.y i

def frame (i j k pc : ℕ) (extra : Live Reg := []) : Frame :=
  ⟨pc,[(3,.word t.n),(8,E),(10,.word t.count),(13,.ptr 89),(16,.ptr 90),
    (22,iter k t.count),(89,t.left i),(90,t.right j)] ++ extra,()⟩

def head (i : ℕ) := t.frame i i i 17
def beginAt := Dif.Buffers.start body (args body) (array t.n t.x) (array t.n t.y) ()

theorem enter : (t.head 0).has (vm.run body t.beginAt 9) := by
  refine ⟨rfl,rfl,?_,rfl,?_,rfl,rfl,?_,?_,?_,trivial⟩
  · change Cell.word (min t.n t.n) = (Cell.word t.n : V)
    rw [min_self]
  · change Cell.word (min t.n t.n / 8) = (Cell.word t.count : V)
    rw [min_self]
    rfl
  · change iter 0 (min t.n t.n / 8) = iter 0 t.count
    rw [min_self]
    rfl
  · change array t.n t.x = t.left 0
    rw [left,initial]
  · change array t.n t.y = t.right 0
    rw [right,initial]

end Task

end Butterfly
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
