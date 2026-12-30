module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableExecution

@[expose] public section
/-!
# Recover a complete permutation and a successful Rust frame at each table index
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableJobs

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
open HayateRustUllbcTableClosure (batch)
open HayateRustMir (SiteRef Poll)
open HayateRustUllbcProjection (Hook)
open HayateRustUllbcCall (Service)
open HayateRustUllbcWorkerEvent (Batch)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcPhases (Phase phases)
open HayateRustUllbcOperands (Operands)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcTableSize (items Size)
open HayateRustUllbcDriver (run)
open HayateRustUllbcGuardTail (later)
open HayateRustUllbcWorkerReturn (Completed performed)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcGuardBlocks (first)
open HayateRustReturnValues (target)
open HayateRustUllbcParallel (accepted Each select)
open HayateRustUllbcTableExecution (batchCall length_step range_step invoked)
open HayateRustUllbcWorkerInputs (receiver)
open HayateRustUllbcStack (Frame Imports)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {n j i k d fuel depth : Nat}
    {mem after out : Heap} {s t : S} {req : Request} {inv : Invocation} {bb : BasicBlock}
    {p : Local} {orders : Order S} {env h : Handler S} {cleanup : Dispose}
    {a b : Address} {xs : List Datum} {r : Next S} {ev : Option Receipt}
variable {args : List Operand} {op : Step} {ops : List Step}
variable {ref job : SiteRef} {how : Poll} {plan : Plan} {srv : Service}
    {ph : Phase} {oper : Operands} {init : Heap}
variable {gas : Nat} {post : Heap}
variable {ns : List Nat} {lib : Imports S}
theorem at_index (all : Each lib cleanup fuel depth i mem plan ns s t) (used : j ∈ ns) :
    ∃ d x y post, depth = d+1 ∧ Frame lib cleanup fuel d i x (plan.heap mem) (plan.values j)
      post accepted y := by
  induction all with
  | nil => contradiction
  | cons eq frame _ ih =>
    rcases List.mem_cons.mp used with rfl|tail
    · exact ⟨_,_,_,_,eq,frame⟩
    exact ih tail
/-- No simulation, transcript or protocol assumptions. A good Rust
    execution of this frame runs every group in some order, starting
    and ending with the exact states of the enclosing call. -/
theorem trace (arity : xs.length = (sourceBody tablePaths.id).arity)
    (size : Input mem xs n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 0) (enter tablePaths.id mem xs) s = some (out,t))
    (good : Good tablePaths.id none out) :
    ∃ after, ∃ plan : Plan, ∃ ns : List Nat, plan.items = .range 0 n ∧
      ns.Perm (List.range n) ∧
      Each (libraryFor p orders env) cleanup fuel depth tableCallback.id after plan ns s t := by
  obtain ⟨_,_,_,slot,later⟩ := length_step (loaded arity size) done
  obtain ⟨_,_,_,range,next⟩ := range_step slot later
  obtain ⟨req,after,plan,_,_,shape,all⟩ := invoked range next good
  refine ⟨after,plan,_,shape,?_,all.frames⟩
  have bound := HayateRustUllbcParallel.complete plan (orders tablePaths.id 4 s after req)
  rwa [shape,HayateRustUllbcWorkerInputs.Source.length,Nat.sub_zero] at bound
theorem every_index (arity : xs.length = (sourceBody tablePaths.id).arity)
    (size : Input mem xs n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 0) (enter tablePaths.id mem xs) s = some (out,t))
    (good : Good tablePaths.id none out) :
    ∃ after, ∃ plan : Plan, ∃ ns : List Nat, ns.Nodup ∧ ns.length = n ∧
      ∀ j, j < n → j ∈ ns ∧ ∃ d x y post, depth = d+1 ∧
        Frame (libraryFor p orders env) cleanup fuel d tableCallback.id x
          (plan.heap after) [.pointer (.root (.localSlot plan.slot)) none,
            .tuple [.bits j]] post accepted y := by
  obtain ⟨after,plan,ns,shape,perm,all⟩ := trace arity size done good
  refine ⟨after,plan,ns,perm.symm.nodup_iff.mp List.nodup_range,
    perm.length_eq.trans List.length_range,?_⟩
  intro j lt
  have seen := perm.symm.subset (List.mem_range.mpr lt)
  obtain ⟨d,x,y,post,lower,frame⟩ := at_index all seen
  have values : plan.values j = [.pointer (.root (.localSlot plan.slot)) none,
      .tuple [.bits j]] := by
    simp [Plan.values,shape,HayateRustUllbcWorkerInputs.Source.item]
  rw [values] at frame
  exact ⟨seen,d,x,y,post,lower,frame⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableJobs
