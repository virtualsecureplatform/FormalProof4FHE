module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafIteration

@[expose] public section
/-!
# Collect exactly one successful row join and digest per remaining index
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafScan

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
open HayateRustUllbcLeafFinish
open HayateRustUllbcLeafIteration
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
/-- Induct on raw evaluator fuel. This covers every successful trace,
    including immediate exit with no further calls. -/
theorem scan (safe : SafeDrop cleanup) (ops : Operations eval)
    (c : Cursor base l k ds mem) (tmp : mem (.localSlot 22) = .vector scratch)
    (ran : Exec eval p orders read env cleanup fuel depth gas (some 20) mem s = some (post,t))
    (good : Good method none post) :
    ∃ rs, Ready eval base l k rs ∧ post (.localSlot 0) = result (ds ++ rs.map Row.output) ∧
      Follows (handlerFor eval p orders read env cleanup fuel depth) cleanup base l rs
        (some 20) mem s := by
  induction gas using Nat.strongRecOn generalizing k ds mem scratch s with
  | ind gas ih =>
    obtain ⟨n20,r20,lt20,run20,tail20⟩ := proceed ran
    obtain ⟨go20,c20,tmp20,x,y⟩ := measured c tmp run20
    rw [go20] at tail20
    obtain ⟨n23,r23,lt23,run23,tail23⟩ := proceed tail20
    obtain ⟨go23,c23,tmp23⟩ := tested c20 tmp20 x y run23
    by_cases lt : k < l.ids.length
    · rw [ite_eq_left lt] at go23
      rw [go23] at tail23
      obtain ⟨item,n,after,u,h,hit,join,c₁,tmp₁,suffix,trace⟩ :=
        iteration safe ops c23 tmp23 lt tail23 good
      obtain ⟨rest,ok,ret,live⟩ := ih n (by omega) c₁ tmp₁ suffix
      refine ⟨item::rest,ok.prepend hit join,?_,?_⟩
      · rw [ret,List.append_assoc]
        rfl
      refine link (j := 20) rfl (by decide +kernel) run20 go20 y ?_
      refine link (j := 23) rfl (by decide +kernel) run23 go23 True.intro ?_
      exact trace _ live
    rw [ite_eq_right lt] at go23
    rw [go23] at tail23
    have len : k = l.ids.length := Nat.le_antisymm c.bound (Nat.le_of_not_lt lt)
    obtain ⟨ret,live⟩ := returned_vector safe c23 tail23
    refine ⟨[],⟨len,by intro i x e; simp at e⟩,by simpa using ret,?_⟩
    refine link (j := 20) rfl (by decide +kernel) run20 go20 y ?_
    refine link (j := 23) rfl (by decide +kernel) run23 go23 True.intro ?_
    exact live
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafScan
