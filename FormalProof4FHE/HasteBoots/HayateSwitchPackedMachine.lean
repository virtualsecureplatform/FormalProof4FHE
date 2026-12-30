module
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedSlices

@[expose] public section
/-! Execution model for ext6_dot_avx512. Verify the length mask on
the 64-bit target, the legal slice endpoints, and the three constants
passed into the borrowed accumulator on every call. -/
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
open Output (same)

def applyStep (op : Ops) (v x y : V) :=
  (op.add (read v) (unpack x) (unpack y)).map pack

def applyFinish (op : Ops) (v : V) := (op.finish (read v)).map row

def suffix (n : ℕ) (get : ℕ → V) (i j : ℕ) : Option V :=
  if i ≤ j ∧ j ≤ n then some (.vector (j-i) (fun k => get (i+k))) else none

def calls (op : Ops) (id : ℕ) (xs : List V) (m : M) : Reply Reg Unit :=
  match id,xs with
  | 439,[] => op.init.map (fun s => (pack s,m))
  | 440,[.vector n get,.data 0 r] =>
    match r 0,r 1 with
    | .word i,.word j => (suffix n get i j).map (·,m)
    | _,_ => none
  | 325,[.vector n a,.vector k b] =>
    (tail n k (readRows a) (readRows b)).map (fun c => (row c,m))
  | 445,[.ptr p,x,y,.custom e,.custom t,.custom z] =>
    if same e eps && same t Simd.base && same z (word 1) then
      (applyStep op (m.slots p) x y).map (fun v => (.empty,m.write p v))
    else none
  | 442,[s,.custom e,.custom t,.custom p] =>
    if same e eps && same t Simd.base && same p modulus then
      (applyFinish op s).map (·,m)
    else none
  | _,_ => shared op id xs m

def engine (op : Ops) : Machine Reg Unit := ⟨globals,calls op⟩

abbrev vm := engine fast
abbrev body := Code.avxDot

theorem apply_step (s : Buffer) (a b : Columns) :
    applyStep fast (pack s) (array a) (array b) = some (pack (combine s a b)) := by
  rw [applyStep,read_pack,unpack_array,unpack_array]
  rfl

theorem apply_finish (s : Buffer) :
    applyFinish fast (pack s) = some (row (Output.result s)) := by
  rw [applyFinish,read_pack]
  rfl

structure Task where
  n : ℕ
  m : ℕ
  a : Rows
  b : Rows

namespace Task
variable (t : Task)

def limit := min t.n t.m
def main := t.limit &&& 18446744073709551608
def next (i : ℕ) := min (i+2^20) t.main
def atIndex (i : ℕ) := value (t.a i) * value (t.b i)
def upto (j : ℕ) := ∑ i ∈ Finset.range j, t.atIndex i
def args := [rows t.n t.a,rows t.m t.b]

def common : Live Reg :=
  [(1,rows t.n t.a),(2,rows t.m t.b),(3,.word t.limit),(8,E),(10,B),(12,I),(13,P),
    (17,.word t.main)]

def outer (start : ℕ) (acc : Sextic) : Entry Reg Unit :=
  ⟨17,(20,.word start)::(15,row acc)::t.common,()⟩

def inner (last i : ℕ) (acc : Sextic) (s : Buffer) : Entry Reg Unit :=
  ⟨29,(29,.word i)::(28,pack s)::(24,.word last)::(15,row acc)::t.common,()⟩

def zero : Sextic := fun _ => word 0

theorem enter : (t.outer 0 zero).has (Code.invoke vm body 9 t.args ()) := by
  refine ⟨rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change Cell.vector 6 (fun _ => single (word 0)) = row zero
  unfold row zero
  simp

theorem zero_value : value zero = 0 := by
  apply basis.equivFun.injective
  rw [value,LinearEquiv.apply_symm_apply,map_zero]
  rfl

end Task

end Tile

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
