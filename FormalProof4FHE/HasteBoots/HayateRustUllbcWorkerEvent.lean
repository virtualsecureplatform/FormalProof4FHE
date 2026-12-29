module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerReturn

@[expose] public section
/-!
# Relate a monitored worker instruction to the exact stateful batch and closure
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerEvent

open HayateRustSource (sourceBody siteHooks count resultImplementation workerImplementation
  workerRange workerResult workerProducer Producer releaseLayout)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Request Reply Service Function prepare)
open HayateRustUllbcHeap (Datum Heap Address Root)
open HayateRustUllbcStore (replace)
open HayateRustUllbcStack (Child Imports Frame handler children)
open HayateRustUllbcExit (Dispose success)
open HayateRustUllbcLocalLibrary (Local library observer)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustMir (SiteRef)
open HayateRustUllbcWorkerInputs
open HayateRustUllbcWorkerAdapters (active converted)
open HayateRustUllbcWorkerSites (verified)
open HayateRustUllbcStack (child_iff)
open HayateRustUllbcStackReturn (good_iff)
open HayateRustUllbcReplay (Good)
open HayateRustUllbcParallel (Order select run accepted Each)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcInput (call)
open HayateRustUllbcWorkerLink (callback at_site)
open HayateRustUllbc (End)
open HayateRustUllbcCall (prepared)
open HayateRustUllbcStore (write)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcWorkerLibrary (dispatch external handled scheduled libraryFor report)
open HayateRustUllbcGuardCheck (poll)
open HayateRustUllbcGuardTail (later)
open HayateRustUllbcGuardRun (accepts_iff)
open HayateRustUllbcGuardBlocks (first)
open HayateRustUllbcProjection (callee)
open HayateRustMir (Poll Instruction)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcWorkerPosition (from_callee)
open HayateRustReturnValues (target)
open HayateRustUllbcWorkerReturn (Completed performed parallel)
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcBlock (tick)
open HayateRustUllbcCallPosition (Head located)
open HayateRustUllbcEvent (Event)
open HayateRustUllbcDriver (Next block)
open HayateRustUllbcOperands (Operands)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u n c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref job : SiteRef}
    {enumerated : Bool} {p : Local} {op : Producer}
variable {xs : List Datum}
variable {a : Plan} {f : Function} {l : Nat}
variable {q : S} {order : List Nat} {v : Datum}
variable {env : Handler S} {orders : Order S} {ev : Option Receipt}
    {α : Type} {visible : Nat → Nat → List α → Service} {seen : List α}
variable {how : Poll} {r : Nat}
variable {ph : Phase} {srv : Service} {init : Heap} {step : Next S} {args : Operands}
structure Batch (p : Local) (orders : Order S) (env : Handler S)
    (cleanup : Dispose) (fuel depth i : Nat) (bb : BasicBlock) (n : Nat)
    (s : S) (step : Next S) (mem : Heap) (ph : Phase)
    (ref : SiteRef) (d : Nat) (how : Poll) (job : SiteRef) (args : Operands)
    (after : Heap) (req : Request) (inv : Invocation) (k : Nat) (a : Plan) : Prop where
  phase : (phases i bb)[n]? = some ph
  position : (instructions i bb)[n]? = some (.invoke ref d how (some job))
  read : args = .call req
  term : ∃ j u, bb.exit = .call inv j u ∧ step.pc = some j
  site : siteHooks i bb.number = .worker ref job
  poll : how = .result
  moved : prepare (clear mem ph.dead) inv = some (req,after)
  target : HayateRustReturnValues.target i job = .body k
  completed : Completed p orders env cleanup fuel depth i bb.number k s
    after req inv step.heap step.state step.receipt a
theorem executed (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (phase : (phases i bb)[n]? = some ph)
    (pos : (instructions i bb)[n]? = some (.invoke ref d how (some job)))
    (prior : ((phases i bb).take n).foldlM (tick srv) init = some mem)
    (done : block (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup i bb init s = some step)
    (next : later i step.pc step.heap)
    (event : Event srv mem out ph (.invoke ref d how (some job)) args after) :
    ∃ req inv k a, Batch p orders env cleanup fuel depth i bb n s step mem ph
      ref d how job args after req inv k a := by
  cases event with
  | @call inv req _ _ _ _ _ shape ran =>
    have seen : Head ph (.invoke ref d how (some job)) inv := .invoke shape
    obtain ⟨_,_,j,u,term,first⟩ := located phase pos seen
    obtain ⟨_,_,eq,called,nxt⟩ := HayateRustUllbcCallPrefix.executed phase pos seen prior done
    cases term.symm.trans eq
    rw [nxt] at next
    obtain ⟨k,a,fn,all⟩ := performed top hit term first ran.moved called next
    exact ⟨req,inv,k,a,phase,pos,rfl,⟨j,u,term,nxt⟩,
      (parallel first).1,(parallel first).2,ran.moved,fn,all⟩
theorem Batch.restored (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (batch : Batch p orders env cleanup fuel depth i bb n s step mem ph
      ref d how job args after req inv k a) :
    let before := clear mem ph.dead
    ∃ x ty z, inv.args = [.move (.slot x ty),.move (.slot a.slot z)] ∧ x ≠ a.slot ∧
      a.closure = before (.localSlot a.slot) ∧
      a.heap after = replace before (.localSlot x) .vacant := by
  obtain ⟨_,_,term,_⟩ := batch.term
  obtain ⟨_,_,sel,ok⟩ := batch.completed.selected
  obtain ⟨_,_,_,shape,off,cl,eq,_⟩ :=
    HayateRustUllbcClosure.restored top hit term batch.site batch.moved sel ok
  exact ⟨_,_,_,shape,off,cl,eq⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerEvent
