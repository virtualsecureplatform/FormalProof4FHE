module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafFinish

@[expose] public section
/-!
# Recover the hash position, joined row and digest from one complete leaf iteration
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafIteration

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
/-- A whole successful iteration, including the private invocation,
    advances the cursor once. The trace can be extended with whatever
    calls the remaining run produces. -/
theorem iteration (safe : SafeDrop cleanup) (ops : Operations eval)
    (c : Cursor base l k ds mem) (tmp : mem (.localSlot 22) = .vector scratch)
    (lt : k < l.ids.length)
    (ran : Exec eval p orders read env cleanup fuel depth gas (some 25) mem s = some (post,t))
    (good : Good method none post) :
    ∃ item : Row, ∃ n after u, n < gas ∧ l.ids[k]? = some item.index ∧ l.Joined eval base k item.values ∧
      Cursor base l (k+1) (ds ++ [item.output]) after ∧
      after (.localSlot 22) = .vector item.values ∧
      Exec eval p orders read env cleanup fuel depth n (some 20) after u = some (post,t) ∧
      ∀ rest, Follows (handlerFor eval p orders read env cleanup fuel depth)
        cleanup base l rest (some 20) after u →
      Follows (handlerFor eval p orders read env cleanup fuel depth) cleanup base l
        (item::rest) (some 25) mem s := by
  obtain ⟨n25,r25,lt25,run25,tail25⟩ := proceed ran
  obtain ⟨go25,c25,row,joined₀,v30⟩ := joined ops c tmp run25
    (passed safe (j := 28) rfl join_pass tail25 good)
  rw [go25] at tail25
  obtain ⟨n28,r28,lt28,run28,tail28⟩ := proceed tail25
  obtain ⟨go28,c28,v29⟩ := row_branch c25 v30 run28
  rw [go28] at tail28
  obtain ⟨n30,r30,lt30,run30,tail30⟩ := proceed tail28
  obtain ⟨go30,c30,v29'⟩ := row_switch c28 v29 run30
  rw [go30] at tail30
  obtain ⟨n31,r31,lt31,run31,tail31⟩ := proceed tail30
  obtain ⟨go31,c31,v22⟩ := row_value c30 v29' run31
  rw [go31] at tail31
  obtain ⟨n33,r33,lt33,run33,tail33⟩ := proceed tail31
  obtain ⟨go33,held,pos,len⟩ := picking c31 v22 run33
  rw [go33] at tail33
  obtain ⟨n36,r36,lt36,run36,tail36⟩ := proceed tail33
  obtain ⟨go36,pick⟩ := picked held pos (List.getElem?_eq_getElem lt) run36
  rw [go36] at tail36
  obtain ⟨n38,r38,lt38,run38,tail38⟩ := proceed tail36
  obtain ⟨go38,view,got,_⟩ := deref pick run38
  rw [go38] at tail38
  obtain ⟨n40,r40,lt40,run40,tail40⟩ := proceed tail38
  obtain ⟨go40,c40,tmp40,ptr,z,v44,record⟩ := hashed safe view got run40
  rw [go40] at tail40
  obtain ⟨n41,r41,lt41,run41,tail41⟩ := proceed tail40
  obtain ⟨go41,c41,tmp41⟩ := pushed c40 tmp40 ptr v44 run41
  rw [go41] at tail41
  obtain ⟨n42,r42,lt42,run42,tail42⟩ := proceed tail41
  obtain ⟨go42,c42,tmp42⟩ := incremented c41 tmp41 lt run42
  rw [go42] at tail42
  let item : Row := ⟨l.ids[k],row,z⟩
  refine ⟨item,n42,_,_,by omega,List.getElem?_eq_getElem lt,joined₀,c42,tmp42,tail42,?_⟩
  intro rest suffix
  refine link (j := 25) rfl (by decide +kernel) run25 go25 ⟨_,v30⟩ ?_
  refine link (j := 28) rfl (by decide +kernel) run28 go28 ⟨_,v29⟩ ?_
  refine link (j := 30) rfl (by decide +kernel) run30 go30 ⟨_,v29⟩ ?_
  refine link (j := 31) rfl (by decide +kernel) run31 go31 ⟨_,v29'⟩ ?_
  refine link (j := 33) rfl (by decide +kernel) run33 go33 len ?_
  refine link (j := 36) rfl (by decide +kernel) run36 go36 pick.count ?_
  refine link (j := 38) rfl (by decide +kernel) run38 go38 True.intro ?_
  refine link (j := 40) rfl (by decide +kernel) run40 go40 ⟨item,rest,rfl,record⟩ ?_
  refine link (j := 41) rfl (by decide +kernel) run41 go41 True.intro ?_
  refine link (j := 42) rfl (by decide +kernel) run42 go42 True.intro ?_
  exact suffix
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafIteration
