module
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeHashEngine
public import FormalProof4FHE.HasteBoots.HayateSwitchCodeBorrow
public import FormalProof4FHE.HasteBoots.HayateSwitchWire

@[expose] public section
/-! Execution of the SHAKE adapters. The digest crate is modeled by an
append-only input and a single 64-byte read from a fresh reader. Only
that read queries the primitive. The reset must return the empty state
to the caller through the mutable field reference. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Source
open HayateRustUllbc
open scoped Classical
noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 1024

open InputIndexedOracle (Input Byte)
open NativeRootMessage (Digest)
open Wire

namespace Shake

inductive Data where
  | bytes (xs : Input)
  | inner (xs : Input)
  | reader (xs : Input)
  | spent
  | raw (x : Digest)
  | outputs (ds : List Digest)

abbrev V := Cell Data
abbrev Mem := Locals Data (List Input)

def wrap (v : V) : V := .pair v .empty
def engine (xs : Input) := wrap (.custom (.inner xs))
def result (d : Digest) := wrap (.custom (.raw d))

def borrow (d : Digest) : Option Digest := do
  let .custom (.raw out) ← Code.evaluate (Code.plain fun _ _ => none)
    Code.digestView 1 [result d] | none
  pure out

def view (d : Digest) : Option Input := (borrow d).map List.ofFn

def init : Option V := Code.evaluate (Code.plain fun id xs =>
    match id,xs with
    | 187,[] => some (.custom (.inner []))
    | _,_ => none) Code.shakeDefault 2 []

def new : Option V := Code.evaluate (Code.plain fun id xs =>
    match id,xs with
    | 199,[] => init
    | _,_ => none) Code.shakeNew 2 []

def unpack (v : V) : Option Input :=
  match v.field 0 with
  | .custom (.inner xs) => some xs
  | _ => none

def start := new.bind unpack

theorem borrow_eq (d : Digest) : borrow d = some d := by rfl
theorem view_eq (d : Digest) : view d = some (List.ofFn d) := by rfl
theorem start_eq : start = some [] := by rfl

def save (m : Mem) (addr v : V) : Mem := { m with slots := m.slots.store addr v }

def updateCall : Calls Data (List Input) := fun id args m => do
  let (188,[a,.custom (.bytes ys)]) := (id,args) | none
  let .custom (.inner xs) := a.deref m.slots | none
  pure (.empty,save m a (.custom (.inner (xs ++ ys))))

def append (xs ys : Input) : Option Input := do
  let (_,v,_) ← Code.mutate ⟨Code.sexticGlobal,updateCall⟩ Code.shakeUpdate 1
    [Code.borrow Code.shakeUpdate,.custom (.bytes ys)] (engine xs) []
  unpack v

theorem append_eq (xs ys : Input) : append xs ys = some (xs ++ ys) := by rfl

def resetCall (H : Hash) : Calls Data (List Input) := fun id args m =>
  match id,args with
  | 200,[a] => some (a.deref m.slots,save m a (.custom (.inner [])))
  | 189,[.custom (.inner xs)] => some (.custom (.reader xs),m)
  | 201,[r,out] => do
    let .custom (.reader xs) := r.deref m.slots | none
    let .vector 64 _ := out.deref m.slots | none
    let next := save (save m r (.custom .spent)) out (.custom (.raw (H xs)))
    pure (.empty,{next with state := m.state ++ [xs]})
  | _,_ => none

def finish (H : Hash) (xs : Input) : Option (Digest × Input × List Input) := do
  let (v,e,log) ← Code.mutate ⟨Code.sexticGlobal,resetCall H⟩ Code.shakeReset 3
    [Code.borrow Code.shakeReset] (engine xs) []
  let .custom (.raw d) := v.field 0 | none
  pure (d,← unpack e,log)

theorem finish_eq (H : Hash) (xs : Input) : finish H xs = some (H xs,[],[xs]) := by rfl

end Shake
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
