module
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffOps
public import FormalProof4FHE.HasteBoots.HayateSwitchExpandRows

@[expose] public section
/-! Vec and slice calls of linear::eq. The boxed singleton occupies
a fresh frame slot, and initialization reads the cell written by the
extracted projection before transferring it into the Vec. -/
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

namespace Expansion
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


abbrev State := Locals K Unit
abbrev Entry := Code.Entry K Unit
abbrev Answer := Option (V × State)

def fresh : ℕ := Code.equality.locals.length

def uninitialized : V := .pair .empty (.pair (.pair .empty .empty) .empty)

def allocate (m : State) : Answer :=
  some (.pair (.pair (.ptr fresh) .empty) .empty,m.write fresh uninitialized)

def singleton (m : State) (v : V) : Answer := do
  let .ptr k := (v.field 0).field 0 | none
  let .vector 1 fetch := (m.slots k).select [1,0,0] | none
  let .custom x := fetch 0 | none
  some (arr 1 (fun _ => x),m.write k .empty)

def grow (n : ℕ) (get : ℕ → V) (size : ℕ) (x : K) (i : ℕ) : V :=
  if i < size then if i < n then get i else .custom x else .empty

def resize (m : State) (k size : ℕ) (x : K) : Answer := do
  let .vector n get := m.slots k | none
  some (.empty,m.write k (.vector size (grow n get size x)))

def access (m : State) (k i : ℕ) : Answer := do
  let .vector n _ := m.slots k | none
  if i < n then some (.subptr k [i],m) else none

def subtract (m : State) (k i : ℕ) (y : K)
    (assign : K → K → K := (· - ·)) : Answer := do
  let .vector n get := m.slots k | none
  if i < n then
    let .custom x := get i | none
    some (.empty,m.write k (.vector n (put get i (assign x y))))
  else none

def calls (op : Arithmetic.Coeff.Ops) : Calls K Unit := fun id xs m =>
  match id,xs with
  | 73,[] => allocate m
  | 74,[] => some (.custom op.one,m)
  | 75,[v] => singleton m v
  | 63,[.vector n get] => some (.iter n get 0,m)
  | 64,[.ptr k] | 79,[.ptr k] => moveNext m k
  | 76,[] => some (.custom op.zero,m)
  | 77,[.ptr k,.word size,.custom x] => resize m k size x
  | 78,[r] => do
    let .word 0 := r.field 0 | none
    let .word n := r.field 1 | none
    some (.iter n Cell.word 0,m)
  | 80,[.custom x,.custom y] => some (.custom (op.mul x y),m)
  | 81,[.ptr k,.word i] => access m k i
  | 82,[.subptr k [i],.custom y] => subtract m k i y op.subAssign
  | _,_ => none

def vm : Machine K Unit :=
  ⟨Code.sexticGlobal,coreCalls (calls Arithmetic.Coeff.spec)⟩

def sourceVM : Machine K Unit :=
  ⟨Code.sexticGlobal,coreCalls (calls Arithmetic.Coeff.source)⟩

theorem sourceVM_eq : sourceVM = vm := by
  rw [sourceVM,Arithmetic.Coeff.source_eq]
  rfl

abbrev Path := Code.Path vm Code.equality

theorem alloc_shape : fresh = 50 := rfl

theorem grow_eq (n : ℕ) (f : Fn) (x : K) :
    grow n (vals n f) (n*2) 0 = partialCells n f x 0 := by
  funext i
  by_cases h : i < n <;> simp [grow,vals,partialCells,partialRow,h]

def outer (z : Fn) (d u : ℕ) (pc : ℕ := 11) (extra : Live K := []) : Entry :=
  ⟨pc,[(2,arr (2^u) (coeff z u)),(8,.iter d (vals d z) u)] ++ extra,()⟩

def initial (z : Fn) (d : ℕ) : Entry := ⟨0,[(1,arr d z)],()⟩

theorem init (z : Fn) (d : ℕ) : Path (initial z d) 5 (outer z d 0) := by
  intro b
  refine ⟨rfl,rfl,?_,rfl,trivial⟩
  change arr 1 (fun _ => 1) = arr (2^0) (coeff z 0)
  rw [show coeff z 0 = (fun _ => 1) from funext fun i => by simp [coeff]]
  rfl

end Expansion

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
