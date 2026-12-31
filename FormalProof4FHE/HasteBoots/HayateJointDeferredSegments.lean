module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredSlice

@[expose] public section
/-! Lifted claims partition the targets in physical table
order. No prefix wraps, the slices are contiguous, and the final
offset is the full target length. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint
open scoped Classical
noncomputable section

open HayateRustUllbc
open HayateSwitch.Source
set_option maxRecDepth 36000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 1024

namespace Library

variable {X H : Type}


namespace Deferred

def splitAt (proof : Cell X) : Nat → List (Cell X) → Option (List (Cell X) × Nat)
  | start,[] => some ([],start)
  | start,x::xs => do
    let (row,next) ← slice proof start x
    let (rest,stop) ← splitAt proof next xs
    return (row::rest,stop)

def segments (get : Nat → Cell X) : Nat → List Nat → List (Cell X)
  | _,[] => []
  | start,n::ns => segment get start n :: segments get (start+n) ns

def opened (proof : Cell X) (n : Nat) (get : Nat → Cell X) : Option (Cell X × Nat) :=
  (splitAt proof 0 (List.ofFn fun j : Fin n => get j)).map fun r => ((ofList id r.1).cell,r.2)

theorem split_eq (body get : Nat → Cell X) (n start : Nat) (xs : List Nat)
    (eq : body 3 = .vector n get) (total : start + xs.sum = n) (fit : n < 2^64) :
    splitAt (.data 0 body) start (xs.map Cell.word) = some (segments get start xs,n) := by
  induction xs generalizing start with
  | nil =>
    rw [List.sum_nil,Nat.add_zero] at total
    subst start
    rfl
  | cons x xs ih =>
    rw [List.sum_cons,← Nat.add_assoc] at total
    rw [List.map_cons,splitAt,slice_eq body get n start x eq (by omega) fit]
    change ((splitAt (.data 0 body) (start+x) (xs.map Cell.word)).bind
      (fun r => some (segment get start x :: r.1,r.2))) = _
    rw [ih (start+x) total]
    rfl

theorem opened_eq {t : Nat} (rows : Fin t → Nat) (take : Nat → Cell X)
    (body get : Nat → Cell X) (n : Nat) (eq : body 3 = .vector n get)
    (counts : ∀ j : Fin t, take j.val = .word (rows j))
    (total : (List.ofFn rows).sum = n) (fit : n < 2^64) :
    opened (.data 0 body) t take = some ((ofList id (segments get 0 (List.ofFn rows))).cell,n) := by
  have list : (List.ofFn fun j : Fin t => take j) = (List.ofFn rows).map Cell.word := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext counts)
  rw [opened,list,split_eq body get n 0 _ eq (by rw [Nat.zero_add,total]) fit]
  rfl

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
