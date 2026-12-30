module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcCallbackChild

@[expose] public section
/-!
# Recover each actual verify_table_group call from one accepting Rust table-path run
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableGroups

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation Place Step Operand)
open HayateRustUllbcHeap (Datum Heap Address Root read)
open HayateRustUllbcStore (replace write)
open HayateRustUllbcRelocate (push value address)
open HayateRustUllbcMirror (mirror enter argument)
open HayateRustUllbcConditions (source source_mem)
open HayateRustUllbcDriver (Handler Receipt Next block invoke run call)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcCall (Request Reply prepare)
open HayateRustUllbcRvalue (step assign borrow)
open HayateRustUllbcMove (take)
open HayateRustUllbcStack (handler Frame Imports)
open HayateRustUllbcParallel (accepted)
open HayateRustUllbcTableBorrows (captures)
open HayateRustUllbcTableEnvironment (Bound args)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcPrivateImage (Words)
open HayateRustCalls (Call)
open HayateRustUllbcCallbackFrame
open HayateRustUllbcStackReturn (Returned at_site result)
open HayateRustUllbcExit (leave)
open HayateRustUllbcCallSites (primary)
open HayateRustReturnValues (target)
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcCallbackOperands (verify term prepared visible moved values)
open HayateRustUllbcWriteback (reply_iff paths Updates)
open HayateRustUllbcStore (root_eq)
open HayateRustUllbcCallbackChild (forwarded forwarded_call)
open HayateRustUllbcTableInput (Input)
open HayateRustUllbcTableFrames (callbacks)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcReplay (Good)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α S : Type} {i j k n len x y u gas d fuel depth : Nat} {a b : Address}
    {mem host after post out init : Heap} {c : Call α} {xs : List Datum}
    {s t : S} {r : Next S} {ans : Reply} {lib : Imports S} {cleanup : Dispose}
    {req : Request} {inv : Invocation} {ev : Option Receipt}
variable {cur : Heap}
variable {h : Handler S} {changed last : Heap}
variable {p : Local} {env : Handler S} {orders : Order S}
theorem doubly_relocated (base : Mirror mem host) (next : Mirror host after) (a : Address) :
    (twice a).load after = (a.load mem).map (fun v => value push (value push v)) := by
  rw [twice,next.load,base.load,Option.map_map]
  rfl
/-- A common host heap for every group. Each method returns unit,
    receives the same four relocated arguments and its own index,
    and starts in a heap that mirrors all caller locations. -/
theorem groups (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs)
    (size : Input mem xs n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 0) (enter tablePaths.id mem xs) s = some (out,t))
    (good : Good tablePaths.id none out) :
    ∃ host, Bound mem xs host ∧ Mirror mem host ∧
      ∃ ns : List Nat, ns.Perm (List.range n) ∧ ∀ k, k < n →
        k ∈ ns ∧ ∃ d u v after last, depth = d+2 ∧ Mirror host after ∧
          Frame (libraryFor p orders env) cleanup fuel d tableWorker.id u
            after (forwarded xs k) last accepted v := by
  obtain ⟨host,bound,ns,perm,all⟩ := callbacks arity size done good
  refine ⟨host,bound,bound.same.outer,ns,perm,?_⟩
  intro k lt
  obtain ⟨used,inner,u,v,_,first,ran⟩ := all k lt
  obtain ⟨after,d,last,second,same,frame⟩ := forwarded_call bound arity word ran
  exact ⟨used,d,u,v,after,last,by omega,same,frame⟩
/-- Empty inputs need no callback depth. A nonempty table requires
    both closure and group frames in every successful execution. -/
theorem enough (arity : xs.length = (sourceBody tablePaths.id).arity)
    (word : Words tablePaths.id c xs)
    (size : Input mem xs n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 0) (enter tablePaths.id mem xs) s = some (out,t))
    (good : Good tablePaths.id none out) (pos : 0 < n) : 2 ≤ depth := by
  obtain ⟨_,_,_,_,_,all⟩ := groups arity word size done good
  obtain ⟨_,_,_,_,_,_,eq,_⟩ := all 0 pos
  omega
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableGroups
