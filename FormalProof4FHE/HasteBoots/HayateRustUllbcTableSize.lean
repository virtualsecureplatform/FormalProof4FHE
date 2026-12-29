module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableClosure

@[expose] public section
/-!
# Derive the full table worker range from the input slice metadata
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableSize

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
theorem cases_table (hit : bb ∈ (sourceBody tablePaths.id).blocks) :
    bb = lengthBlock ∨ bb = rangeBlock ∨ bb = batchBlock ∨ bb = endBlock := by
  change bb ∈ [lengthBlock,rangeBlock,batchBlock,endBlock] at hit
  simpa using hit

theorem at_batch (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (label : siteHooks tablePaths.id bb.number = .worker ref job) : bb = batchBlock := by
  rcases cases_table hit with rfl|rfl|rfl|rfl <;> first | contradiction | rfl
/-- Track only the data needed before entering the Rayon batch. -/
def Size (n : Nat) : Option Nat → Heap → Prop
  | some 0, mem => Loaded mem n
  | some 2, mem => mem (.localSlot 7) = .bits n
  | some 4, mem => mem (.localSlot 5) = interval n
  | _, _ => True

theorem preserved (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (before : Size n (some bb.number) mem)
    (ran : block (handler (libraryFor p orders env) cleanup fuel depth)
      cleanup tablePaths.id bb mem s = some r) :
    Size n r.pc r.heap := by
  rcases cases_table hit with rfl|rfl|rfl|rfl
  · obtain ⟨pc,len,_⟩ := measured (n := n) before ran
    rw [pc]
    exact len
  · obtain ⟨pc,slot,_⟩ := converted (n := n) before ran
    rw [pc]
    exact slot
  · obtain ⟨_,cur,_,_,exit⟩ := completed ran
    have pc : r.pc = some 6 := (Prod.mk.inj (Option.some.inj exit)).1.symm
    rw [pc]
    trivial
  · obtain ⟨_,cur,_,_,exit⟩ := completed ran
    change ((HayateRustUllbcExit.result false cur).bind
      fun _ => some (none,cur)) = some (r.pc,r.heap) at exit
    obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp exit
    have pc : r.pc = none := (Prod.mk.inj (Option.some.inj eq)).1.symm
    rw [pc]
    trivial
theorem items {c u : Nat} {mode : Bool}
    (term : batchBlock.exit = .call inv k u)
    (slot : mem (.localSlot 5) = interval n)
    (moved : prepare mem inv = some (req,after))
    (sel : HayateRustUllbcWorkerTargets.resolve req.func = some (j,c,mode))
    (ok : HayateRustUllbcWorkerInputs.plan after req c mode = some plan) :
    plan.items = .range 0 n := by
  have fn := (HayateRustUllbcWorkerLink.resolved moved).symm.trans sel
  have shape : inv.args = [.move (.slot 5 74010),.move (.slot 9 74035)] ∧ mode = false := by
    cases term
    change HayateRustUllbcWorkerTargets.lookup 2644 = some (j,c,mode) at fn
    have pair := (HayateRustUllbcWorkerLink.identified fn).2
    change some (2910,1222,false) = some ((sourceBody j).decl,c,mode) at pair
    exact ⟨rfl,(Prod.mk.inj (Prod.mk.inj (Option.some.inj pair)).2).2.symm⟩
  have values := (HayateRustUllbcClosure.moved_both moved sel shape.1 (by decide)).1
  obtain ⟨_,_,iter,_,_,_,raw,_,seq⟩ := HayateRustUllbcClosure.decoded ok
  rw [slot,raw] at values
  have eq := (List.cons.inj values).1
  rw [eq,shape.2] at seq
  exact (Option.some.inj seq).symm

theorem range (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (before : Size n (some bb.number) init)
    (prior : ((phases tablePaths.id bb).take i).foldlM (tick srv) init = some mem)
    (ran : Batch p orders env cleanup fuel depth tablePaths.id bb i s r mem ph
      ref d how job oper after req inv j plan) :
    plan.items = .range 0 n := by
  have here := ran.site
  obtain rfl := at_batch hit here
  obtain ⟨l,u,term,_⟩ := ran.term
  have seen := HayateRustUllbcReport.head hit term ran.phase ran.position (ref := ref) rfl
  have start := HayateRustUllbcCallPrefix.before_call ran.phase ran.position seen prior
  have slot := batch (n := n) before start
  obtain ⟨_,_,sel,ok⟩ := ran.completed.selected
  exact items term slot ran.moved sel ok
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableSize
