module
public import FormalProof4FHE.HasteBoots.HayateSwitchWordsOps
public import FormalProof4FHE.HasteBoots.HayateSwitchPackedGather

@[expose] public section
/-! The horizontal sum stores all eight lanes and uses the actual
iterator over the tail. A scalar field cell is represented by its raw
word, broadcast into the custom cell type. -/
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

open NativeGoldArithmetic (add add_value)

theorem word_val (x : U) : word x.val = x :=
  Fin.ext (Nat.mod_eq_of_lt x.isLt)

def single (x : U) : V := .custom (dup x)

def asWord : V → Option U
  | .custom r => some (r 0)
  | _ => none

def store (r : Reg) : V :=
  .vector 8 fun i => if h : i < 8 then .word (r ⟨i,h⟩).val else .empty

def sumCalls (op : Words.Ops) (create : ℕ → ℕ) (id : ℕ) (xs : List V) (m : Locals Reg Unit) : Reply Reg Unit :=
  match id,xs with
  | 551,[.ptr p] => some (.ptr p,m)
  | 552,[.ptr p,.custom r] =>
    match m.slots p with
    | .vector 8 _ => some (.empty,m.write p (store r))
    | _ => none
  | 318,[.word x] => some (single (word (create x)),m)
  | 553,[.vector n get,.data 0 range] =>
    match range 0 with
    | .word i =>
      if i ≤ n then some (.vector (n-i) (fun j => get (i+j)),m) else none
    | _ => none
  | 554,[.vector n get] => some (.iter n get 0,m)
  | 555,[.ptr p] => moveNext m p
  | 209,[.ptr p,.custom y] =>
    match m.slots p with
    | .custom x => some (.empty,m.write p (single (op.write .plus (x 0) (y 0))))
    | _ => none
  | _,_ => none

def hsum (r : Reg) : Option U :=
  (Code.evaluate ⟨Code.sexticGlobal,sumCalls Words.source Words.make⟩ Code.avxSum 45 [.custom r]).bind asWord

def horizontal (r : Reg) : U :=
  add (add (add (add (add (add (add (r 0) (r 1)) (r 2)) (r 3)) (r 4)) (r 5)) (r 6)) (r 7)

attribute [local irreducible] add word

theorem hsum_run (r : Reg) : hsum r = some (horizontal r) := by
  rw [hsum,Words.source_eq,show Words.make = (fun x => x) from funext Words.make_eq]
  change some (add (add (add (add (add (add (add (word (r 0).val) (word (r 1).val)) (word (r 2).val)) (word (r 3).val)) (word (r 4).val)) (word (r 5).val)) (word (r 6).val)) (word (r 7).val)) = _
  simp only [word_val,horizontal]

theorem horizontal_value (r : Reg) :
    goldValue (horizontal r) = ∑ i, goldValue (r i) := by
  simp only [horizontal,add_value,Fin.sum_univ_succ,Finset.univ_eq_empty,
    Finset.sum_empty,add_zero,add_assoc]
  rfl

theorem hsum_value (r : Reg) :
    (hsum r).map goldValue = some (∑ i, goldValue (r i)) := by
  rw [hsum_run,Option.map_some,horizontal_value]

end Packed

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Source
