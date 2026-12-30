module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcEval

@[expose] public section
/-!
# Move operands in order and preserve copies
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMove

open HayateRustUllbc HayateRustUllbcHeap HayateRustUllbcStore
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem after : Heap} {x : Operand} {v : Datum} {p : Place} {xs : List Operand}
    {values : List Datum}
/-- Reading a move consumes its place. A copy and a literal leave
    the frame unchanged. -/
def take (mem : Heap) (x : Operand) : Option (Datum × Heap) := do
  let v ← operand mem x
  match x with
  | .move p => return (v,← write mem p .vacant)
  | _ => return (v,mem)

def takeAll (mem : Heap) : List Operand → Option (List Datum × Heap)
  | [] => some ([],mem)
  | x :: xs => do
    let (v,next) ← take mem x
    let (vs,after) ← takeAll next xs
    return (v :: vs,after)

theorem original (h : take mem x = some (v,after)) : operand mem x = some v := by
  rw [take] at h
  obtain ⟨z,read,run⟩ := Option.bind_eq_some_iff.mp h
  cases x with
  | move p =>
    obtain ⟨next,_,eq⟩ := Option.bind_eq_some_iff.mp run
    cases eq
    exact read
  | _ => cases run; exact read

theorem moved (h : take mem (.move p) = some (v,after)) :
    ∃ ptr, address mem p = some ptr ∧ ptr.load mem = some v ∧ ptr.load after = none := by
  have read := original h
  rw [operand,HayateRustUllbcHeap.read] at read
  obtain ⟨ptr,addr,loaded⟩ := Option.bind_eq_some_iff.mp read
  rw [take] at h
  obtain ⟨z,_,run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨next,update,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  rw [write,addr] at update
  exact ⟨ptr,addr,loaded,load_store (v := .vacant) update⟩

theorem copied (h : take mem (.copy p) = some (v,after)) :
    after = mem ∧ read mem p = some v := by
  have original := original h
  rw [take,original] at h
  cases h
  exact ⟨rfl,original⟩
theorem cons {args : List Operand} (h : takeAll mem (x :: args) = some (values,after)) :
    ∃ d next vs, take mem x = some (d,next) ∧
      takeAll next args = some (vs,after) ∧ values = d :: vs := by
  rw [takeAll] at h
  obtain ⟨⟨d,next⟩,hd,run⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨vs,endMem⟩,tail,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact ⟨_,_,_,hd,tail,rfl⟩

theorem length (h : takeAll mem xs = some (values,after)) : values.length = xs.length := by
  induction xs generalizing mem values with
  | nil => cases h; rfl
  | cons x xs ih =>
    obtain ⟨d,next,vs,_,tail,rfl⟩ := cons h
    exact congrArg Nat.succ (ih tail)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMove
