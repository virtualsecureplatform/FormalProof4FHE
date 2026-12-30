module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsField
public import FormalProof4FHE.HasteBoots.HayateSwitchCoeffOps
public import FormalProof4FHE.HasteBoots.HayateSwitchShrinkView

@[expose] public section
/-! Fold services for the explicit vector, the enumerated mutable
loops and the drain of discarded tensor factors. All heap writes
are checked against the captured receiver and the allocation length. -/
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

namespace Shrink
variable {a : Setup} {j k : Fin 6} {d n : ℕ}


def unpack (x : Cell K) : K := match x with | .custom u => u | _ => 0

def equality (d : ℕ) (z : Fn) : Option V := do
  let .vector n get ← Expansion.execute d z | none
  some (values n (unpack ∘ get))

theorem equality_eq (d : ℕ) (z : Fn) (lt : d < 64) :
    equality d z = some (values (2^d) (Chunk.weights d z)) := by
  rw [equality,Expansion.execute_eq _ lt]
  have same : unpack ∘ Expansion.vals (2^d) (Expansion.coeff z d) = Chunk.weights d z := by
    funext i
    by_cases h : i < 2^d <;> simp [Expansion.vals,h,unpack,Chunk.weights]
  change some (values (2^d) (unpack ∘ Expansion.vals (2^d) (Expansion.coeff z d))) = _
  rw [same]

def transform (m : Mem) (addr k n : ℕ) (w src : Fn) (x : K) : Ans := do
  let y ← Chunk.parallel k (Chunk.capture k n w src) x
  some (.empty,m.write addr (values k (Expansion.extend y)))

def forEach (m : Mem) (addr : ℕ) (capture : V) : Ans := do
  let .custom (.fill k x) := m.slots addr | none
  let .word 256 := capture.field 0 | none
  let .custom (.values n w) := capture.field 1 | none
  let .custom (.values len src) := (capture.field 2).field 0 | none
  let .word width := capture.field 3 | none
  if len = n*width ∧ k = width then transform m addr k n w src x else none

def Heap.scalePower (h : Heap) (i : ℕ) (x : K) (mulAssign : K → K → K := (· * ·)) :=
  {h with scale := Function.update h.scale i (mulAssign (h.scale i) x)}

def Heap.update (h : Heap) (i : ℕ) (t : Term) :=
  {h with tensor := Function.update h.tensor i t}

def Heap.scaleTensor (h : Heap) (i : ℕ) (x : K) (mulAssign : K → K → K := (· * ·)) :=
  h.update i {(h.tensor i) with scale := mulAssign (h.tensor i).scale x}

def Heap.retain (h : Heap) (i keep : ℕ) :=
  h.update i {(h.tensor i) with len := keep}

def drained (t : Term) (keep : ℕ) :=
  Cell.iter (t.len-keep) fun j => factors (t.get (keep+j))

def drain (m : Mem) (k i : ℕ) (range : V) : Ans := do
  let .word keep := range.field 0 | none
  let h := m.state
  let t := h.tensor i
  if k = owner ∧ i < h.terms ∧ keep ≤ t.len then
    some (drained t keep 0,{m with state := h.retain i keep})
  else none

def power (x : Goldilocks) (k : ℕ) : Option V := do
  let .custom y ← Binary.power x k | none
  some (base y)

theorem power_eq (x : Goldilocks) (k : ℕ) :
    power x k = some (base (x^k)) := by
  rw [power,Binary.power_eq]
  rfl

def calls (native : Words.FieldOps) (op : Arithmetic.Coeff.Ops) : Calls Data Heap := fun id xs m =>
  match id,xs with
  | 24,[.custom (.values d z)] => (equality d z).map (·,m)
  | 148,[cow] => some (cow.field 0,m)
  | 5,[.custom (.values n _)] | 10,[.custom (.values n _)] => some (.word n,m)
  | 76,[] => some (ext op.zero,m)
  | 112,[.custom (.ext x),.word k] => some (.custom (.fill k x),m)
  | 124,[x] | 151,[x] | 158,[x] => some (x,m)
  | 150,[.ptr dst,.word 256] => some (.ptr dst,m)
  | 152,[.ptr dst,cap] => forEach m dst cap
  | 141,[.subptr k [3]] => if k = owner then some (.iter m.state.powers pRef 0,m) else none
  | 137,[.subptr k [2]] => if k = owner then some (.iter m.state.terms tRef 0,m) else none
  | 143,[.ptr k] | 138,[.ptr k] | 64,[.ptr k] | 160,[.ptr k] => moveNext m k
  | 63,[.custom (.values d z)] | 142,[.custom (.values d z)] => some (.iter d (weight z) 0,m)
  | 22,[.word k] => if k = 0 then none else some (.word k.log2,m)
  | 153,[.custom (.base x),.word k] => (power x k).map (·,m)
  | 74,[] => some (ext op.one,m)
  | 155,[] => some (base native.one,m)
  | 157,[.custom (.base x),.custom (.base y)] => some (base (native.binary .minus x y),m)
  | 159,[.custom (.ext x),.custom (.base y)] => some (ext (op.scale x y),m)
  | 136,[.custom (.ext x),.custom (.ext y)] => some (ext (op.add x y),m)
  | 111,[.subptr k [3,i,1],.custom (.ext x)] =>
    if k = owner ∧ i < m.state.powers then some (.empty,{m with state := m.state.scalePower i x op.mulAssign})
    else none
  | 111,[.subptr k [2,i,0],.custom (.ext x)] =>
    if k = owner ∧ i < m.state.terms then some (.empty,{m with state := m.state.scaleTensor i x op.mulAssign})
    else none
  | 161,[.ptr k,.custom (.base x)] => do
    let .custom (.base y) := m.slots k | none
    some (.empty,m.write k (base (native.write .times y x)))
  | 154,[.subptr k [2,i,1],range] => drain m k i range
  | 156,[.iter n f 0,.iter k g 0] =>
    some (.iter (min n k) (fun i => .pair (f i) (g i)) 0,m)
  | 162,[.custom (.ext x),.custom (.ext y)] => some (ext (op.sub x y),m)
  | 80,[.custom (.ext x),.custom (.ext y)] => some (ext (op.mul x y),m)
  | _,_ => none

def vm : Machine Data Heap :=
  ⟨Code.sexticGlobal,calls Words.fieldModel Arithmetic.Coeff.spec⟩

def sourceVM : Machine Data Heap :=
  ⟨Code.sexticGlobal,calls Words.fieldSource Arithmetic.Coeff.source⟩

theorem sourceVM_eq : sourceVM = vm := by
  rw [sourceVM,Words.fieldSource_eq,Arithmetic.Coeff.source_eq]
  rfl

abbrev Path := Code.Path vm Code.fold

end Shrink

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
