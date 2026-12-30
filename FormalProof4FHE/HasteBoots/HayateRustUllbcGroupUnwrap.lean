module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGroupHashed

@[expose] public section
/-!
# Follow the digest vector through Try::branch and both discriminant switches
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGroupUnwrap

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Operand Place)
open HayateRustUllbcHeap (Datum Heap Root Address)
open HayateRustUllbcRvalue (step assign evaluate)
open HayateRustUllbcSlotEffects (intact arguments moved body exit)
open HayateRustUllbcReadOnlyCalls (Quiet keeps)
open HayateRustUllbcGuards (separate avoids follow need)
open HayateRustUllbcSeparate (writing taking)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuardTail (SafeDrop dropped later)
open HayateRustUllbcHashState (Output digest Read service Bytes)
open HayateRustUllbcCall (Reply Request prepare prepared)
open HayateRustUllbcExit (Dispose leave)
open HayateRustUllbcDriver (Handler Receipt call invoke block run Next)
open HayateRustUllbcStack (Frame Imports Child handler children)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcTableServices (Eval helpers)
open HayateRustUllbcReplay (Good completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcStackReturn (at_site Returned)
open HayateRustUllbcGuardMoves (original transferred)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcMove (take takeAll)
open HayateRustUllbcDigestReturns (Produced library)
open HayateRustUllbcStore (replace root_eq write)
open HayateRustUllbcVectorSites (raw)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupLayout
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcGroupFields
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcGroupFirst (measured)
open HayateRustUllbcGroupSelect
open HayateRustUllbcGroupMembers (borrowed withMembers)
open HayateRustUllbcGroupMembers (asking)
open HayateRustUllbcGroupLeafArgs
open HayateRustUllbcExit (success)
open HayateRustUllbcLeafSlots (handlerFor)
open HayateRustUllbcGroupHashed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u fuel depth gas : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {a : Reply} {ev : Option Receipt} {xs : List Datum}
    {lib : Imports S} {cleanup : Dispose} {h env : Handler S} {p : Local}
    {orders : Order S} {child : Child S} {read : Read} {e : End} {v : Datum} {z : Output}
variable {eval : Eval} {req : Request} {cur : Heap}
variable {ds : List Output} {msg : Bytes}
variable {addr : Address} {cap len : Nat}
variable {base prior : Heap} {index : Nat}
variable {l : Layout} {changes : List (Nat × Datum)}
    {ty src dst dest arg f q field inner : Nat} {mode : Bool}
variable {members : List Datum} {ans : Reply} {final changed : Heap}
theorem preserved (ctx : Rooted base l k mem)
    (im : ∀ x, after (push x) = mem (push x))
    (h₁ : after (.localSlot 1) = mem (.localSlot 1))
    (h₂ : after (.localSlot 2) = mem (.localSlot 2))
    (h₃ : after (.localSlot 3) = mem (.localSlot 3))
    (h₄ : after (.localSlot 4) = mem (.localSlot 4))
    (h₅ : after (.localSlot 5) = mem (.localSlot 5))
    (h₆ : after (.localSlot 6) = mem (.localSlot 6)) : Rooted base l k after :=
  ctx.put _ (fun x => (im x).trans (ctx.image x)) (h₁.trans ctx.table)
    (h₂.trans ctx.queries) (h₃.trans ctx.depth) (h₄.trans ctx.width)
    (h₅.trans ctx.index) (h₆.trans ctx.root)

def continued (ds : List Output) := Datum.data 1100 (some 0) [vector ds]

theorem branched (ctx : Rooted base l k mem) (ok : mem (.localSlot 15) = result ds)
    (ran : Run eval p orders read env cleanup fuel depth branch mem s = some r) :
    r.pc = some 8 ∧ Rooted base l k r.heap ∧ r.heap (.localSlot 14) = continued ds := by
  rw [← overwrite ok] at ran
  cases ran
  exact ⟨rfl,preserved ctx (by intro x; cases x <;> rfl) rfl rfl rfl rfl rfl rfl,rfl⟩
theorem switched (ctx : Rooted base l k mem) (ok : mem (.localSlot 14) = continued ds)
    (ran : block h cleanup worker switch mem s = some r) :
    r.pc = some 9 ∧ Rooted base l k r.heap ∧ r.heap (.localSlot 14) = continued ds := by
  rw [← overwrite ok] at ran
  cases ran
  exact ⟨rfl,preserved ctx (by intro x; cases x <;> rfl) rfl rfl rfl rfl rfl rfl,rfl⟩

theorem extracted (ctx : Rooted base l k mem) (ok : mem (.localSlot 14) = continued ds)
    (ran : block h cleanup worker payload mem s = some r) :
    r.pc = some 12 ∧ Rooted base l k r.heap ∧ r.heap (.localSlot 13) = vector ds := by
  rw [← overwrite ok] at ran
  cases ran
  exact ⟨rfl,preserved ctx (by intro x; cases x <;> rfl) rfl rfl rfl rfl rfl rfl,rfl⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGroupUnwrap
