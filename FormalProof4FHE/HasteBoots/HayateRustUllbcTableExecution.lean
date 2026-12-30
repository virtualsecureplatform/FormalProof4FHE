module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableSize

@[expose] public section
/-!
# Follow the verifier from slice measurement through the returned batch state
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableExecution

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
theorem final_step (done : run h cleanup tablePaths.id gas (some 6) mem s = some (out,t))
    (good : Good tablePaths.id none out) :
    later tablePaths.id (some 6) mem ∧ s = t := by
  obtain _|g := gas
  · contradiction
  obtain ⟨bb,r,hit,move,rest⟩ := HayateRustUllbcDriver.split done
  cases entries.2.2.2.symm.trans hit
  obtain ⟨cur,after,body,called,exit⟩ := completed move
  change some (cur,s,(none : Option Receipt)) = some (after,r.state,r.receipt) at called
  change ((HayateRustUllbcExit.result false after).bind fun _ => some (none,after)) =
    some (r.pc,r.heap) at exit
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp exit
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq)
  obtain ⟨val,st⟩ := Prod.mk.inj (Option.some.inj called)
  rw [← pc,← heap,← val,← (Prod.mk.inj st).1,run] at rest
  cases rest
  have result := good rfl rfl
  rw [HayateRustUllbcSeparate.preserved (d := 0) (by decide +kernel) body] at result
  exact ⟨result,rfl⟩
theorem length_step (ok : Loaded mem n)
    (done : run h cleanup tablePaths.id gas (some 0) mem s = some (out,t)) :
    ∃ g, ∃ next : Heap, gas = g+1 ∧ next (.localSlot 7) = Datum.bits n ∧
      run h cleanup tablePaths.id g (some 2) next s = some (out,t) := by
  obtain _|g := gas
  · contradiction
  obtain ⟨bb,r,hit,move,rest⟩ := HayateRustUllbcDriver.split done
  cases entries.1.symm.trans hit
  obtain ⟨nxt,slot,state,_⟩ := measured ok move
  rw [nxt,state] at rest
  exact ⟨g,r.heap,rfl,slot,rest⟩

theorem range_step (ok : mem (.localSlot 7) = .bits n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth) cleanup
      tablePaths.id gas (some 2) mem s = some (out,t)) :
    ∃ g, ∃ next : Heap, gas = g+1 ∧ next (.localSlot 5) = interval n ∧
      run (handler (libraryFor p orders env) cleanup fuel depth) cleanup
        tablePaths.id g (some 4) next s = some (out,t) := by
  obtain _|g := gas
  · contradiction
  obtain ⟨bb,r,hit,move,rest⟩ := HayateRustUllbcDriver.split done
  cases entries.2.1.symm.trans hit
  obtain ⟨nxt,slot,state⟩ := converted ok move
  rw [nxt,state] at rest
  exact ⟨g,r.heap,rfl,slot,rest⟩
def batchCall : Invocation :=
  ⟨.slot 0 8008,.direct 2644 HayateRustUllbcWorkerTargets.methodName,
    [.move (.slot 5 74010),.move (.slot 9 74035)]⟩

theorem prepared_batch (ok : mem (.localSlot 5) = interval n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 4) mem s = some (out,t))
    (good : Good tablePaths.id none out) :
    ∃ req after, ∃ plan : Plan, ∃ post ev cur,
      batchBlock.body.foldlM step mem = some cur ∧
      prepare cur batchCall = some (req,after) ∧ plan.items = .range 0 n ∧
      Completed p orders env cleanup fuel depth tablePaths.id 4 tableCallback.id
        s after req batchCall post t ev plan := by
  obtain _|g := gas
  · contradiction
  obtain ⟨bb,r,hit,move,rest⟩ := HayateRustUllbcDriver.split done
  cases entries.2.2.1.symm.trans hit
  obtain ⟨cur,post,body,called,exit⟩ := completed move
  have term : batchBlock.exit = .call batchCall 6 5 := rfl
  have pos : first tablePaths.id batchBlock batchCall =
    some (.invoke ⟨1,0,8⟩ 0 .result (some ⟨3,0,9⟩)) := rfl
  have slot := batch ok body
  rw [term,leave] at exit
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj exit)
  rw [← pc,← heap] at rest
  obtain ⟨good,state⟩ := final_step rest good
  rw [term,call] at called
  cases prep : prepare cur batchCall with
  | none => rw [invoke,prep] at called; contradiction
  | some pair =>
    obtain ⟨rq,after⟩ := pair
    obtain ⟨j,a,fn,frames⟩ := performed (by decide +kernel)
      (source_mem entries.2.2.1) term pos prep called good
    have bodyEq : target tablePaths.id ⟨3,0,9⟩ = .body tableCallback.id := rfl
    cases bodyEq.symm.trans fn
    obtain ⟨_,_,sel,get⟩ := frames.selected
    exact ⟨rq,after,a,post,r.receipt,cur,body,prep,items term slot prep sel get,state ▸ frames⟩

theorem invoked (ok : mem (.localSlot 5) = interval n)
    (done : run (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id gas (some 4) mem s = some (out,t))
    (good : Good tablePaths.id none out) :
    ∃ req after, ∃ plan : Plan, ∃ post ev, plan.items = .range 0 n ∧
      Completed p orders env cleanup fuel depth tablePaths.id 4 tableCallback.id
        s after req batchCall post t ev plan := by
  obtain ⟨req,after,plan,post,ev,_,_,_,shape,found⟩ := prepared_batch ok done good
  exact ⟨req,after,plan,post,ev,shape,found⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableExecution
