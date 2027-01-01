module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceStatics

@[expose] public section
/-! Only a write replacing an entire local with a scalar or tagged variant can change a control register. Subobject updates and allocation are covered without a frame condition. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call Model)
open HayateRustRun (Run Effects)
open HayateRustAccepted (Surface)
open HayateRustUllbc
open HayateRustUllbcProjection (Code Hook compile statements terminator)
open HayateRustUllbcValidation (blockOK table hookOK endOK)
open HayateRustMir (Block Register SiteRef)
open HayateRustOperands (Normal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 42000
set_option exponentiation.threshold 1024

namespace MachineCode
variable {α S : Type} {i j : Nat} {raw : BasicBlock} {b : Block} {m : Model α} {fx : Effects α S}
    {a : Call α} {s : Surface} {x y : S}
open HayateRustUllbcHeap (Datum Heap Address Root operand read)
open HayateRustUllbcCall (Function Request Reply prepare resolve)
open HayateRustUllbcEffects (effects Change)
open HayateRustUllbcStore (write replace store root_eq)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcEval (tagOrBits unsigned)
open HayateRustUllbcExit (Dispose)
variable {k d n u fuel depth : Nat} {inv : Invocation} {req : Request} {ref : SiteRef}
    {mem tail post after : Heap} {v val : Datum} {xs : List Datum} {ans : Reply}
    {cleanup : Dispose} {pc : Option Nat} {op : ResultOp}
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcStore (rebuild away)
variable {slot : Root} {r : Register} {ptr : HayateRustUllbcHeap.Address} {src : Place} {arg : HayateRustUllbc.Operand}
    {args : List HayateRustUllbc.Operand} {tag : Nat} {rhs : HayateRustUllbc.Value} {st : HayateRustUllbc.Step} {ss : List HayateRustUllbc.Step}
open HayateRustUllbcRvalue (borrow aggregate)
open HayateRustUllbcHeap (address)
variable {x₀ x₁ : HayateRustUllbc.Operand} {expr : BinOp} {form : Aggregate} {cv : Cast}
open HayateRustMir (Statement Instruction Tick Steps Workers)
open HayateRustUllbcProjection (assignment lower)
variable {D : Type} {mark : D} {hook : Hook} {last : Bool} {stmt : Statement}
open HayateRustUllbcEffects (destination follow)
open HayateRustUllbcExit (leave readBits drop choose)
open HayateRustMir (Arm Method Terminator Exit markers)
open HayateRustJumps (Jump)
variable {code : Method} {term : Terminator} {exit : End} {cond : HayateRustUllbc.Operand}
    {ts us : List (Tick D)} {cs : List Change} {c : Change} {before : Heap}

def writes : Change → Datum
  | .allocate _ v | .update _ v => v

def Plain (before : Heap) (xs : List Datum) (cs : List Change) :=
  ∀ c ∈ cs, ∀ d, destination before xs c = some (.root (.localSlot d)) →
    ∀ n, tagOrBits (writes c) = some n → tagOrBits (before (.localSlot d)) = some n

theorem no_writes (before : Heap) (xs : List Datum) : Plain before xs [] := by
  intro c h
  cases h

theorem isolated (none : ∀ p d, (follow before xs p).bind Datum.target ≠
    some (.root (.localSlot d))) (cs : List Change) : Plain before xs cs := by
  intro c _ d h
  cases c with
  | allocate => cases h
  | update p v => exact (none p d h).elim

theorem changed (ok : HayateRustUllbcEffects.apply before xs mem c = some after) :
    ∃ ptr, destination before xs c = some ptr ∧ store mem ptr (writes c) = some after := by
  rw [HayateRustUllbcEffects.apply] at ok
  obtain ⟨ptr,addr,ok⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨ptr,addr,?_⟩
  cases c with
  | allocate =>
    simp only at ok
    split at ok <;> first | contradiction | exact ok
  | update => exact ok

/-- All destinations are resolved against the same call entrance.
Multiple writes to an alias may temporarily clear and restore a tag. -/
def Restores (loc : Root) (before : Heap) (xs : List Datum) (cs : List Change) :=
  ∀ c ∈ cs, destination before xs c = some (.root loc) →
    ∀ n, tagOrBits (writes c) = some n → tagOrBits (before loc) = some n

theorem cell_changes (loc : Root) (safe : Restores loc before xs cs)
    (prev : ∀ n, tagOrBits (mem loc) = some n → tagOrBits (before loc) = some n)
    (ok : cs.foldlM (HayateRustUllbcEffects.apply before xs) mem = some after) :
    ∀ n, tagOrBits (after loc) = some n → tagOrBits (before loc) = some n := by
  induction cs generalizing mem with
  | nil =>
    cases ok
    exact prev
  | cons c cs ih =>
    rw [List.foldlM_cons] at ok
    obtain ⟨mid,first,tail⟩ := Option.bind_eq_some_iff.mp ok
    refine ih (fun c h => safe c (List.mem_cons_of_mem _ h)) ?_ tail
    obtain ⟨ptr,addr,wrote⟩ := changed first
    by_cases atRoot : ptr = .root loc
    · subst ptr
      have fixed := safe c List.mem_cons_self addr
      cases loc <;> simp only [store,Option.some.injEq] at wrote <;> try contradiction
      all_goals rw [←wrote,root_eq];exact fixed
    exact fun n h => prev n (cell_store loc wrote (fun eq => (atRoot eq).elim) n h)

theorem changes (safe : Plain before xs cs) (ok : effects before xs cs = some after) :
    Stable before after :=
  fun d => cell_changes (.localSlot d) (fun c h => safe c h d) (fun _ h => h) ok

def DropSafe (cleanup : Dispose) :=
  ∀ id mem v cs, cleanup id mem v = some cs → Plain mem [v] cs

theorem dropped (safe : DropSafe cleanup) (ok : drop cleanup mem src i = some after) :
    Stable mem after := by
  rw [drop] at ok
  obtain ⟨⟨v,t⟩,got,ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨cs,clean,rest⟩ := Option.bind_eq_some_iff.mp ok
  exact (moved got).trans (changes (safe i t v cs clean) rest)

theorem test_stable (ok : readBits mem cond = some (n,after)) : Stable mem after := by
  obtain ⟨v,_,_,got⟩ := HayateRustUllbcExit.bits ok
  exact moved got

theorem left_stable (safe : DropSafe cleanup)
    (ok : leave cleanup false mem exit = some (pc,after)) : Stable mem after := by
  cases exit with
  | abort => contradiction
  | ret =>
    rw [leave] at ok
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact .refl _
  | jump | call =>
    cases ok
    exact .refl _
  | drop =>
    rw [leave] at ok
    obtain ⟨_,drop,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    exact dropped safe drop
  | check => exact test_stable (HayateRustUllbcExit.asserted ok).2
  | bool =>
    rcases HayateRustUllbcExit.branch ok with ⟨read,_⟩ | ⟨read,_⟩ <;> exact test_stable read
  | switchInt =>
    obtain ⟨_,read,_⟩ := HayateRustUllbcExit.switch ok
    exact test_stable read

end MachineCode

end

end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
