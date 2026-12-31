module
public import FormalProof4FHE.HasteBoots.HayateJointDeferredBodies
public import FormalProof4FHE.HasteBoots.HayateJointOperand
public import FormalProof4FHE.HasteBoots.HayateSwitchFrameVectors

@[expose] public section
/-! The count iterator calls the actual checked-add closure.
An overflowing prefix yields None, including for uneven groups. -/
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

def countVM (X : Type) : Machine X Unit where
  globals _ := .empty
  call id args m := match id,args with
    | 94,[.word x,.word y] =>
      some (if x+y < 2^64 then .present (.word (x+y)) else .absent,m)
    | _,_ => none

def add (n : Nat) (x : Cell X) : Option Nat :=
  let m : Locals X Unit := ⟨fun i => if i = 2 then .pair (.word n) x else .empty,()⟩
  match (countVM X).run addCount (.atBlock 0 m) 2 with
  | .returned (.data 1 get) _ =>
    match get 0 with
    | .word k => some k
    | _ => none
  | _ => none

theorem add_eq (m n : Nat) :
    add (X := X) m (.word n) = if m+n < 2^64 then some (m+n) else none := by
  let locals : Locals X Unit :=
    ⟨fun i => if i = 2 then .pair (.word m) (.word n) else .empty,()⟩
  let c : Code X Unit := ⟨addCount,countVM X⟩
  let b := c.before ⟨0,[],()⟩ locals.slots 0 0
  have run : (countVM X).run addCount (.atBlock 0 locals) 1 =
      .atBlock 2 (b.write 0 (if m+n < 2^64 then .present (.word (m+n)) else .absent)) := rfl
  unfold add
  dsimp only
  rw [Machine.run,run]
  by_cases lt : m+n < 2^64 <;> simp only [lt,↓reduceIte] <;> rfl

def total : Nat → List (Cell X) → Option Nat
  | n,[] => some n
  | n,x::xs => (add n x).bind fun y => total y xs

theorem total_eq (xs : List Nat) (n : Nat) (fit : n < 2^64) :
    total n (xs.map (Cell.word (X := X))) =
      if n + xs.sum < 2^64 then some (n + xs.sum) else none := by
  induction xs generalizing n with
  | nil => rw [List.map_nil,total,List.sum_nil,Nat.add_zero,ite_eq_left fit]
  | cons x xs ih =>
    rw [List.map_cons,total,add_eq,List.sum_cons,← Nat.add_assoc]
    split
    · rename_i h
      exact ih _ h
    rw [ite_eq_right (by omega : ¬ n+x+xs.sum < 2^64)]
    rfl

def count (n : Nat) (get : Nat → Cell X) : Cell X :=
  match total 0 (List.ofFn fun j : Fin n => get j) with
  | some m => .present (.word m)
  | none => .absent

theorem count_eq {n : Nat} (rows : Fin n → Nat) (get : Nat → Cell X)
    (eq : ∀ j : Fin n, get j.val = .word (rows j)) (fit : (List.ofFn rows).sum < 2^64) :
    count n get = .present (.word (List.ofFn rows).sum) := by
  have list : (List.ofFn fun j : Fin n => get j) = (List.ofFn rows).map Cell.word := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext eq)
  rw [count,list,total_eq _ _ (by decide),Nat.zero_add,ite_eq_left fit]

end Deferred
end Library

end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint
