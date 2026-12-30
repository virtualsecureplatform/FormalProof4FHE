module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableEnvironment

@[expose] public section
/-!
# Use the same original Rust table environment for every group
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableFrames

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source)
open HayateRustUllbcWorkerInputs (Plan)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcStack (handler)
open HayateRustUllbcDriver (Handler Receipt Next block invoke)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request prepare)
open HayateRustUllbcTableInput
open HayateRustUllbcRvalue (step assign)
open HayateRustUllbcMove (take)
open HayateRustUllbcStore (write)
open HayateRustUllbc (Value)
open HayateRustUllbcDriver (call)
open HayateRustUllbcExit (leave)
open HayateRustUllbcMove (takeAll)
open HayateRustUllbcGuards (keeps avoids separate)
open HayateRustUllbcSeparate (taking writing kept)
open HayateRustUllbcTableRange (interval borrowed rangeMem measured converted)
open HayateRustUllbc (Aggregate)
open HayateRustUllbcConditions (source_mem)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcTableSize (Size cases_table at_batch)
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcTableState (early)
open HayateRustUllbcRvalue (borrow)
open HayateRustUllbcTableRoots (Same fixed)
open HayateRustUllbcRvalue (evaluate ascribe)
open HayateRustUllbcTableBorrows (captures operands)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcClosure (restored)
open HayateRustUllbcWorkerInputs (receiver)
open HayateRustUllbcTableExecution (batchCall)
open HayateRustMir (SiteRef Poll)
open HayateRustUllbcCall (Service)
open HayateRustUllbcWorkerEvent (Batch)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcPhases (Phase phases)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcTableEnvironment (Bound args actual arguments)
open HayateRustUllbcTableExecution (prepared_batch)
open HayateRustUllbcTableRoots (length_same range_same)
open HayateRustUllbcStack (Frame Imports)
open HayateRustUllbcParallel (Each accepted)
open HayateRustUllbcDriver (run)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcTableJobs (at_index)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {n j i k d fuel depth : Nat}
    {mem after out : Heap} {s t : S} {req : Request} {inv : Invocation} {bb : BasicBlock}
    {p : Local} {orders : Order S} {env h : Handler S} {cleanup : Dispose}
    {a b : Address} {xs : List Datum} {r : Next S} {ev : Option Receipt}
variable {m b₀ init : Heap} {v : Datum} {base : Root}
variable {x y : Nat}
variable {host : Heap} {plan : Plan} {c u : Nat} {mode : Bool}
    {ph : Phase} {srv : Service} {ref job : SiteRef} {how : Poll} {oper : Operands}
variable {gas : Nat} {post : Heap}
/-- Track the two prologue blocks with their actual heaps. -/
theorem prologue (arity : xs.length = (sourceBody tablePaths.id).arity)
    (size : Input mem xs n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 0) (enter tablePaths.id mem xs) s = some (out,t)) :
    ∃ g, ∃ init : Heap, init (.localSlot 5) = interval n ∧
      Same (enter tablePaths.id mem xs) init ∧
      run (handler (libraryFor p orders env) cleanup fuel depth)
        cleanup tablePaths.id g (some 4) init s = some (out,t) := by
  obtain _|g := gas
  · contradiction
  obtain ⟨bb,r,hit,move,rest⟩ := HayateRustUllbcDriver.split done
  cases entries.1.symm.trans hit
  have load := loaded arity size
  obtain ⟨pc,slot,state,_⟩ := measured load move
  rw [pc,state] at rest
  obtain _|k := g
  · contradiction
  obtain ⟨bb₂,r₂,hit₂,move₂,rest₂⟩ := HayateRustUllbcDriver.split rest
  cases entries.2.1.symm.trans hit₂
  obtain ⟨pc₂,ready,state₂⟩ := converted slot move₂
  rw [pc₂,state₂] at rest₂
  exact ⟨k,r₂.heap,ready,(length_same load move).trans (range_same slot move₂),rest₂⟩
/-- The same borrowed environment is used at every group index.
    No simulation relation or protocol library law is required. -/
theorem callbacks (arity : xs.length = (sourceBody tablePaths.id).arity)
    (size : Input mem xs n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 0) (enter tablePaths.id mem xs) s = some (out,t))
    (good : Good tablePaths.id none out) :
    ∃ host, Bound mem xs host ∧ ∃ ns : List Nat, ns.Perm (List.range n) ∧
      ∀ k, k < n → k ∈ ns ∧ ∃ d x y post, depth = d+1 ∧
        Frame (libraryFor p orders env) cleanup fuel d tableCallback.id x host
          (args k) post accepted y := by
  obtain ⟨_,_,slot,same,next⟩ := prologue arity size done
  obtain ⟨req,after,plan,_,_,_,body,moved,range,ran⟩ := prepared_batch slot next good
  obtain ⟨_,_,sel,known⟩ := ran.selected
  obtain ⟨pos,envOk⟩ := actual arity size same body moved sel known
  let ns := HayateRustUllbcParallel.select plan (orders tablePaths.id 4 s after req)
  have perm : ns.Perm (List.range n) := by
    have full := HayateRustUllbcParallel.complete plan (orders tablePaths.id 4 s after req)
    rwa [range,HayateRustUllbcWorkerInputs.Source.length,Nat.sub_zero] at full
  refine ⟨_,envOk,ns,perm,?_⟩
  intro k lt
  have seen := perm.symm.subset (List.mem_range.mpr lt)
  obtain ⟨d,x,y,post,lower,frame⟩ := at_index ran.frames seen
  rw [arguments pos range] at frame
  exact ⟨seen,d,x,y,post,lower,frame⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableFrames
