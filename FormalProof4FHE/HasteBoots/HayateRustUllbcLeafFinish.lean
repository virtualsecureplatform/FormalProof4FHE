module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafRoute

@[expose] public section
/-!
# Recover successful continuations and the returned digest list
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafFinish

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
open HayateRustUllbcLeafJoin
open HayateRustUllbcLeafPick
open HayateRustUllbcLeafRow
open HayateRustUllbcLeafHashArgs
open HayateRustUllbcLeafHashed
open HayateRustUllbcLeafBorrow (pushCall)
open HayateRustUllbcLeafPush
open HayateRustUllbcLeafRoute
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
variable {rs : List Row} {item : Row}
abbrev Exec (eval : Eval) (p : Local) (orders : Order S) (read : Read) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) :=
  run (handlerFor eval p orders read env cleanup fuel depth) cleanup method

theorem proceed (ran : Exec eval p orders read env cleanup fuel depth gas (some j) mem s =
      some (post,t)) :
    ∃ n r, n < gas ∧ Run eval p orders read env cleanup fuel depth (raw j) mem s = some r ∧
      Exec eval p orders read env cleanup fuel depth n r.pc r.heap r.state = some (post,t) := by
  cases gas with
  | zero => contradiction
  | succ n =>
    obtain ⟨_,r,pos,step,tail⟩ := HayateRustUllbcDriver.split ran
    exact ⟨n,r,Nat.lt_succ_self _,by rw [raw,pos]; exact step,tail⟩

theorem later_step (safe : SafeDrop cleanup)
    (ran : Exec eval p orders read env cleanup fuel depth gas pc mem s = some (post,t))
    (good : Good method none post) : later method pc mem :=
  continuation (fuel := fuel) (depth := depth) (f := (helpers eval p).payload)
    (lib := restrict (producing (helpers eval p))
      (scheduled orders (HayateRustUllbcDigestSites.separate (service read) env)))
    safe top ran good

theorem passed (safe : SafeDrop cleanup) (hit : source method j = some (raw j))
    (plan : HayateRustUllbcGuardBlocks.pass method d (raw j) = true)
    (ran : Exec eval p orders read env cleanup fuel depth gas pc mem s = some (post,t))
    (good : Good method none post) (go : pc = some j) :
    success (mem (.localSlot d)) = true := by
  rw [go] at ran
  obtain ⟨_,_,_,step,tail⟩ := proceed ran
  exact succeeds hit plan step (later_step safe tail good)

theorem same (hit : source method j = some bb)
    (ran : Run eval p orders read env cleanup fuel depth bb mem s = some r) : r.state = s :=
  HayateRustUllbcDigestReceiver.step_state
    (HayateRustUllbcDigestReceiver.nested (helpers eval p) orders (service read)
      env cleanup fuel depth) (by decide +kernel) (source_mem hit) ran
theorem returned_vector (safe : SafeDrop cleanup) (c : Cursor base l k ds mem)
    (ran : Exec eval p orders read env cleanup fuel depth gas (some 26) mem s = some (post,t)) :
    post (.localSlot 0) = result ds ∧
      Follows (handlerFor eval p orders read env cleanup fuel depth) cleanup base l []
        (some 26) mem s := by
  obtain ⟨n26,r26,lt26,run26,tail26⟩ := proceed ran
  obtain ⟨go26,packed₀⟩ := packed safe c run26
  rw [go26] at tail26
  obtain ⟨n29,r29,lt29,run29,tail29⟩ := proceed tail26
  obtain ⟨go29,get⟩ := done packed₀ run29
  rw [go29,Exec,run] at tail29
  have eq : r29.heap = post := (Prod.mk.inj (Option.some.inj tail29)).1
  refine ⟨eq ▸ get,?_⟩
  refine link (j := 26) rfl (by decide +kernel) run26 go26 ⟨_,packed₀⟩ ?_
  refine link (j := 29) rfl (by decide +kernel) run29 go29 ⟨_,packed₀⟩ ?_
  exact .stop
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafFinish
