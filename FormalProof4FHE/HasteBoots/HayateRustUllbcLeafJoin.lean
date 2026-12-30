module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafJoinArgs

@[expose] public section
/-!
# Follow the successful join through ControlFlow and restore the scratch vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafJoin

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
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcGroupSlice (firstBlock flag flag_lt)
open HayateRustUllbcRelocate (value push address map_eq)
open HayateRustUllbcMirror (enter mirror Mirror)
open HayateRustUllbcLeafSlots (result vector each Run handlerFor method top ticket)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcCallbackChild (forwarded)
open HayateRustUllbcCallbackFrame (twice)
open HayateRustUllbcGroupFields (edit edited)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcExit (success)
open HayateRustUllbcGuardRun (continuation)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (scheduled)
open HayateRustUllbcLocalLibrary (restrict)
open HayateRustUllbcLeafLayout
open HayateRustUllbcLeafStart
open HayateRustUllbcLeafCounts
open HayateRustUllbcLeafBuffers
open HayateRustUllbcLeafPosition
open HayateRustUllbcLeafJoinArgs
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
variable {ans : Reply} {row scratch : List Datum} {x : Nat}
variable {l : Layout}
theorem joined (ops : Operations eval) (c : Cursor base l k ds mem)
    (tmp : mem (.localSlot 22) = .vector scratch)
    (ran : Run eval p orders read env cleanup fuel depth (raw 25) mem s = some r)
    (next : r.pc = some 28 → success (r.heap (.localSlot 30)) = true) :
    r.pc = some 28 ∧ Cursor base l k ds r.heap ∧
      ∃ row, l.Joined eval base k row ∧ r.heap (.localSlot 30) = (assembled row).value := by
  have term : (raw 25).exit = .call joinCall 28 22 := rfl
  obtain ⟨go,reply,run,heap,_⟩ := returned (i := 25) (d := 3339) (op := .joinBlocks)
    (dst := 30) (ty := 69660) ops.quiet rfl term rfl rfl (preparing_join c tmp)
      (joined_args mem l k ds scratch) ran
  have good := next go
  rw [heap,root_eq] at good
  obtain ⟨row,rfl⟩ := ops.join run good
  have im : Mirror base (afterJoin mem l k ds scratch) := by
    intro root
    refine Eq.trans ?_ (c.image root)
    cases root <;> rfl
  rw [heap]
  exact ⟨go,c.keep_inputs _ (HayateRustUllbcGroupLayout.Layout.updated im _ _)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl,row,⟨_,_,im,run⟩,rfl⟩

def rowFlow (row : List Datum) := Datum.data 1158 (some 0) [.vector row]
theorem row_branch (c : Cursor base l k ds mem)
    (ok : mem (.localSlot 30) = (assembled row).value)
    (ran : Run eval p orders read env cleanup fuel depth (raw 28) mem s = some r) :
    r.pc = some 30 ∧ Cursor base l k ds r.heap ∧
      r.heap (.localSlot 29) = rowFlow row := by
  rw [← overwrite ok] at ran
  cases ran
  refine ⟨rfl,c.keep_inputs _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members c.hashes c.index,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem row_switch (c : Cursor base l k ds mem)
    (ok : mem (.localSlot 29) = rowFlow row)
    (ran : block h cleanup method (raw 30) mem s = some r) :
    r.pc = some 31 ∧ Cursor base l k ds r.heap ∧
      r.heap (.localSlot 29) = rowFlow row := by
  rw [← overwrite ok] at ran
  cases ran
  refine ⟨rfl,c.keep_inputs _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members c.hashes c.index,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
theorem row_value (c : Cursor base l k ds mem)
    (ok : mem (.localSlot 29) = rowFlow row)
    (ran : block h cleanup method (raw 31) mem s = some r) :
    r.pc = some 33 ∧ Cursor base l k ds r.heap ∧
      r.heap (.localSlot 22) = .vector row := by
  rw [← overwrite ok] at ran
  cases ran
  refine ⟨rfl,c.keep_inputs _ ?_ c.context c.columns c.heights c.mode
    c.queries c.width c.members c.hashes c.index,rfl⟩
  intro root
  refine Eq.trans ?_ (c.image root)
  cases root <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafJoin
