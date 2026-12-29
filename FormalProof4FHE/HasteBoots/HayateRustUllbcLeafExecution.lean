module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafScan

@[expose] public section
/-!
# Recover table_hashes from an arbitrary successful Rust run
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcLeafExecution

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
open HayateRustUllbcLeafScan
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
/-- A successful table hash execution returns precisely the digest
    sequence of the private calls along its own path. -/
theorem trace (safe : SafeDrop cleanup) (ops : Operations eval) (valid : l.Valid base)
    (ran : Exec eval p orders read env cleanup fuel depth gas (some 0)
      (enter method base l.args) s = some (post,t))
    (good : Good method none post) :
    l.Counted eval base ∧ ∃ rs, Ready eval base l 0 rs ∧
      post (.localSlot 0) = result (rs.map Row.output) ∧
      Follows (handlerFor eval p orders read env cleanup fuel depth) cleanup base l rs
        (some 0) (enter method base l.args) s := by
  have ctx := initial valid
  obtain ⟨n0,r0,lt0,run0,tail0⟩ := proceed ran
  obtain ⟨go0,eq0⟩ := prepared_count ctx run0
  rw [go0] at tail0
  obtain ⟨n2,r2,lt2,run2,tail2⟩ := proceed tail0
  have test := run2
  rw [eq0] at test
  obtain ⟨go2,count,c2,v9⟩ := count_result ops ctx test
    (passed safe (j := 4) rfl count_pass tail2 good)
  rw [go2] at tail2
  obtain ⟨n4,r4,lt4,run4,tail4⟩ := proceed tail2
  obtain ⟨go4,c4,v8⟩ := branch c2 v9 run4
  rw [go4] at tail4
  obtain ⟨n6,r6,lt6,run6,tail6⟩ := proceed tail4
  obtain ⟨go6,c6,v8'⟩ := switch c4 v8 run6
  rw [go6] at tail6
  obtain ⟨n7,r7,lt7,run7,tail7⟩ := proceed tail6
  obtain ⟨go7,c7,v20⟩ := capacity c6 v8' run7
  rw [go7] at tail7
  obtain ⟨n11,r11,lt11,run11,tail11⟩ := proceed tail7
  obtain ⟨go11,c11,v19⟩ := allocate c7 v20 run11
  rw [go11] at tail11
  obtain ⟨n15,r15,lt15,run15,tail15⟩ := proceed tail11
  obtain ⟨go15,c15,v19',v22⟩ := allocated c11 v19 run15
  rw [go15] at tail15
  obtain ⟨n17,r17,lt17,run17,tail17⟩ := proceed tail15
  obtain ⟨go17,c17,tmp⟩ := initialized c15 v19' v22 run17
  rw [go17] at tail17
  obtain ⟨rs,ok,ret,live⟩ := scan safe ops c17 tmp tail17 good
  refine ⟨count,rs,ok,ret,?_⟩
  have arg0 : r0.heap (.localSlot 13) = .bits l.ids.length := by rw [eq0]; rfl
  refine link (j := 0) rfl (by decide +kernel) run0 go0 arg0 ?_
  refine link (j := 2) rfl (by decide +kernel) run2 go2 v9 ?_
  refine link (j := 4) rfl (by decide +kernel) run4 go4 v8 ?_
  refine link (j := 6) rfl (by decide +kernel) run6 go6 v8 ?_
  refine link (j := 7) rfl (by decide +kernel) run7 go7 v20 ?_
  refine link (j := 11) rfl (by decide +kernel) run11 go11 True.intro ?_
  refine link (j := 15) rfl (by decide +kernel) run15 go15 True.intro ?_
  refine link (j := 17) rfl (by decide +kernel) run17 go17 True.intro ?_
  exact live
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcLeafExecution
