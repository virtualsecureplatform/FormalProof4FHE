module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSchedule
public import FormalProof4FHE.HasteBoots.HayateRustUllbcInventory

@[expose] public section
/-!
# Install actual Rust word arguments and leave all temporary slots vacant
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFrame

open HayateRustUllbc HayateRustUllbcHeap HayateRustSource
open HayateRustWordFlow (entry)
open HayateRustCalls (Call)
open HayateRustUllbcInput (usize)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {i d k : Nat} {a : Call α} {mem : Heap}
/-- Input layout for non-word arguments and for indirect storage.
    The caller cannot initialize the return slot or any temporary. -/
structure Image where
  argument : Nat → Datum
  global : Nat → Datum
  allocated : Nat → Datum

def isWord (fn : Body) (k : Nat) := fn.locals[k+1]? == some usize

def inputSlots (fn : Body) :=
  ((List.range fn.arity).filter (isWord fn)).map Nat.succ

set_option maxHeartbeats 65000000 in
theorem verified :
    (List.range count).all (fun i => inputSlots (sourceBody i) == wordInputs i) = true := by
  decide +kernel

theorem indices (top : i < count) :
    inputSlots (sourceBody i) = wordInputs i :=
  beq_iff_eq.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top))

theorem selected (top : i < count) (live : d ∈ entry i 1) :
    ∃ k, d = k+1 ∧ k < (sourceBody i).arity ∧ isWord (sourceBody i) k = true := by
  have h := HayateRustWordFlow.boundary top live
  rw [← indices top] at h
  obtain ⟨k,hit,rfl⟩ := List.mem_map.mp h
  obtain ⟨lt,ok⟩ := List.mem_filter.mp hit
  exact ⟨k,rfl,List.mem_range.mp lt,ok⟩
def fits (a : Call α) : Nat → Bool
  | 0 => false
  | k+1 => match a.arg k with
    | .word n => decide (n < 2^64)
    | _ => false

def layout (fn : Body) (a : Call α) (seed : Image) : Heap
  | .localSlot 0 => .vacant
  | .localSlot (k+1) =>
    if k < fn.arity then
      if isWord fn k then .bits (a.arg k).num else seed.argument k
    else .vacant
  | .global idx => seed.global idx
  | .allocation idx => seed.allocated idx

def enter (i : Nat) (a : Call α) (seed : Image) : Option Heap :=
  let fn := sourceBody i
  if (inputSlots fn).all (fits a) then some (layout fn a seed) else none

variable {seed : Image}

theorem initialized (ok : enter i a seed = some mem) :
    mem = layout (sourceBody i) a seed ∧ (inputSlots (sourceBody i)).all (fits a) = true := by
  unfold enter at ok
  dsimp only at ok
  split at ok <;> first | contradiction | exact ⟨(Option.some.inj ok).symm,by assumption⟩

theorem temporary (ok : enter i a seed = some mem) (lt : (sourceBody i).arity < d) :
    mem (.localSlot d) = .vacant := by
  rw [(initialized ok).1]
  cases d with
  | zero => rfl
  | succ k => simp only [layout,ite_eq_right (show ¬ k < (sourceBody i).arity by omega)]

theorem empty_return (ok : enter i a seed = some mem) :
    mem (.localSlot 0) = .vacant := by rw [(initialized ok).1]; rfl
theorem live_word (top : i < count) (live : d ∈ entry i 1)
    (ok : enter i a seed = some mem) :
    mem (.localSlot d) = .bits (HayateRustWordEval.initial a d) ∧
      HayateRustWordEval.initial a d < 2^64 := by
  obtain ⟨rfl,all⟩ := initialized ok
  have typed := List.all_eq_true.mp all d
    ((indices top).symm ▸ HayateRustWordFlow.boundary top live)
  obtain ⟨k,rfl,lt,word⟩ := selected top live
  simp only [layout,ite_eq_left lt,word,ite_true,HayateRustWordEval.initial, true_and]
  rw [fits] at typed
  cases h : a.arg k <;> rw [h] at typed <;> try contradiction
  exact of_decide_eq_true typed
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFrame
