module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSignatures

@[expose] public section
/-!
# Normal Rust control transfers and return checks from actual frame memory
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcExit

open HayateRustUllbc HayateRustUllbcHeap HayateRustSource
open HayateRustUllbcMove (take original)
open HayateRustUllbcEffects (Change effects)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {mem out : Heap} {i j k d y n : Nat} {test : Operand} {expected : Bool}
    {reason : Panic} {pc : Option Nat} {e : End}
def checked (i : Nat) : Bool :=
  ((sourceBody i).locals.head?.map releaseLayout.resultType).getD false

set_option maxHeartbeats 73000000 in
theorem verified :
    (List.range count).all (fun i => checked i == (methods i).checked) = true := by decide +kernel

theorem same (top : i < count) : checked i = (methods i).checked :=
  beq_iff_eq.mp (List.all_eq_true.mp verified i (List.mem_range.mpr top))

/-- Drop glue receives the moved value and the destructor declaration.
    Its side effects obey the same restrictions as other calls. -/
abbrev Dispose := Nat → Heap → Datum → Option (List Change)

def drop (cleanup : Dispose) (mem : Heap) (p : Place) (id : Nat) : Option Heap := do
  let (v,after) ← take mem (.move p)
  effects after [v] (← cleanup id after v)

def readBits (mem : Heap) (test : Operand) : Option (Nat × Heap) := do
  let (v,after) ← take mem test
  return (← v.bits?,after)

def success : Datum → Bool
  | .data decl (some 0) [x] => releaseLayout.resultDecl decl && x.present.isSome
  | _ => false

def result (check : Bool) (mem : Heap) : Option Datum := do
  let v ← (mem (.localSlot 0)).present
  if check && !success v then none else some v

def choose (n fallback : Nat) : List (Nat × Nat) → Nat
  | [] => fallback
  | (x,d) :: rest => if n = x then d else choose n fallback rest
/-- The result of normal control is either a block number or a
    return. Abort, failed checks and invalid Booleans have no result. -/
def leave (cleanup : Dispose) (check : Bool) (mem : Heap) :
    End → Option (Option Nat × Heap)
  | .abort _ => none
  | .ret => do
    let _ ← result check mem
    return (none,mem)
  | .jump j | .call _ j _ => some (some j,mem)
  | .drop p id j _ => do return (some j,← drop cleanup mem p id)
  | .check test expected _ j _ => do
    let (n,after) ← readBits mem test
    if n = expected.toNat then some (some j,after) else none
  | .bool test y n => do
    let (b,after) ← readBits mem test
    match b with
    | 0 => some (some n,after)
    | 1 => some (some y,after)
    | _ => none
  | .switchInt test table fallback => do
    let (b,after) ← readBits mem test
    return (some (choose b fallback table),after)

variable {cleanup : Dispose} {check : Bool}

theorem bits (ok : readBits mem test = some (n,out)) :
    ∃ v, operand mem test = some v ∧ v.bits? = some n ∧ take mem test = some (v,out) := by
  rw [readBits] at ok
  obtain ⟨⟨v,after⟩,took,run⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨z,read,eq⟩ := Option.bind_eq_some_iff.mp run
  cases eq
  exact ⟨v,original took,read,took⟩

theorem asserted (ok : leave cleanup check mem (.check test expected reason j k) = some (pc,out)) :
    pc = some j ∧ readBits mem test = some (expected.toNat,out) := by
  rw [leave] at ok
  obtain ⟨⟨b,after⟩,got,run⟩ := Option.bind_eq_some_iff.mp ok
  simp only at run
  split at run
  · rename_i eq
    cases run
    exact ⟨rfl,eq ▸ got⟩
  · contradiction
theorem branch (ok : leave cleanup check mem (.bool test y n) = some (pc,out)) :
    (readBits mem test = some (0,out) ∧ pc = some n) ∨
    (readBits mem test = some (1,out) ∧ pc = some y) := by
  rw [leave] at ok
  obtain ⟨⟨b,after⟩,got,run⟩ := Option.bind_eq_some_iff.mp ok
  match b with
  | 0 => cases run; exact .inl ⟨got,rfl⟩
  | 1 => cases run; exact .inr ⟨got,rfl⟩
  | _+2 => contradiction

theorem switch {table : List (Nat × Nat)}
    (ok : leave cleanup check mem (.switchInt test table d) = some (pc,out)) :
    ∃ b, readBits mem test = some (b,out) ∧ pc = some (choose b d table) := by
  rw [leave] at ok
  obtain ⟨⟨b,after⟩,got,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact ⟨b,got,rfl⟩

theorem checked_return (ok : leave cleanup true mem .ret = some (pc,out)) :
    pc = none ∧ out = mem ∧ ∃ v, (mem (.localSlot 0)).present = some v ∧ success v = true := by
  rw [leave] at ok
  obtain ⟨v,read,eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  rw [result] at read
  obtain ⟨x,hit,run⟩ := Option.bind_eq_some_iff.mp read
  cases h : success x <;> simp only [h] at run <;> try contradiction
  exact ⟨rfl,rfl,x,hit,h⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcExit
