module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableBorrows

@[expose] public section
/-!
# Identify the moved closure and all its references with the original inputs
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcTableEnvironment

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
/-- Relate the borrowed closure in the worker's caller to the
    table-path inputs before either frame was entered. -/
structure Bound (mem : Heap) (xs : List Datum) (host : Heap) : Prop where
  same : Same (enter tablePaths.id mem xs) host
  closure : ∃ a b len, xs[0]? = some (.pointer a none) ∧
    xs[1]? = some (.pointer b (some len)) ∧ host (.localSlot 9) =
      captures (address push a) (address push b) len
theorem slice (arity : xs.length = (sourceBody tablePaths.id).arity)
    (same : Same (enter tablePaths.id mem xs) init)
    (read : init (.localSlot 2) = .pointer b (some n)) :
    ∃ a, xs[1]? = some (.pointer a (some n)) ∧ address push a = b := by
  have lt : 1 < xs.length := by rw [arity]; decide +kernel
  have pos := List.getElem?_eq_getElem lt
  obtain ⟨v,eq⟩ : ∃ v, xs[1]? = some v := ⟨_,pos⟩
  have loaded : value push v = .pointer b (some n) := (same.arguments arity eq).symm.trans read
  cases v <;> try contradiction
  rename_i a len
  change Datum.pointer (address push a) len = .pointer b (some n) at loaded
  cases loaded
  exact ⟨_,eq,rfl⟩
theorem actual (arity : xs.length = (sourceBody tablePaths.id).arity)
    (input : Input mem xs n) (same : Same (enter tablePaths.id mem xs) init)
    (body : batchBlock.body.foldlM step init = some out)
    (moved : prepare out batchCall = some (req,after))
    (sel : resolve req.func = some (k,c,mode))
    (known : HayateRustUllbcWorkerInputs.plan after req c mode = some plan) :
    plan.slot = 9 ∧ Bound mem xs (plan.heap after) := by
  obtain ⟨a,_,first,_⟩ := input
  have table : init (.localSlot 1) = .pointer (address push a) none :=
    same.arguments arity first
  obtain ⟨b,len,second,cap,kept⟩ := operands table body
  obtain ⟨src,ptr,rfl⟩ := slice arity same second
  have term : batchBlock.exit = .call batchCall 6 5 := rfl
  have label : siteHooks tablePaths.id batchBlock.number =
      .worker ⟨1,0,8⟩ ⟨3,0,9⟩ := rfl
  obtain ⟨d,_,_,shape,_,closure,heap,_⟩ :=
    restored (by decide +kernel) (source_mem entries.2.2.1) term label moved sel known
  have ids : d = 5 ∧ plan.slot = 9 := by
    unfold batchCall at shape
    simp only [List.cons.injEq,Operand.move.injEq,Place.slot.injEq] at shape
    exact ⟨shape.1.1.symm,shape.2.1.1.symm⟩
  rw [ids.1] at heap
  refine ⟨ids.2,?_,a,src,len,first,ptr,?_⟩
  · rw [heap]
    exact (same.trans kept).put (by simp [fixed]) _
  · rw [← ids.2,receiver,closure,ids.2,cap]
theorem event (arity : xs.length = (sourceBody tablePaths.id).arity)
    (input : Input mem xs n) (same : Same (enter tablePaths.id mem xs) init)
    (hit : bb ∈ (sourceBody tablePaths.id).blocks)
    (prior : ((phases tablePaths.id bb).take i).foldlM (tick srv) init = some m)
    (ran : Batch p orders env cleanup fuel depth tablePaths.id bb i s r m ph
      ref d how job oper after req inv j plan) :
    plan.slot = 9 ∧ Bound mem xs (plan.heap after) := by
  obtain rfl := at_batch hit ran.site
  obtain ⟨l,u,term,_⟩ := ran.term
  have label := HayateRustUllbcReport.head hit term ran.phase ran.position (ref := ref) rfl
  have body := HayateRustUllbcCallPrefix.before_call ran.phase ran.position label prior
  have eq : inv = batchCall := by cases term; rfl
  subst inv
  obtain ⟨_,_,sel,known⟩ := ran.completed.selected
  exact actual arity input same body ran.moved sel known

def args (n : Nat) : List Datum :=
  [.pointer (.root (.localSlot 9)) none,.tuple [.bits n]]

theorem arguments (slot : plan.slot = 9) (range : plan.items = .range 0 n) (k : Nat) :
    plan.values k = args k := by
  simp [Plan.values,args,slot,range,HayateRustUllbcWorkerInputs.Source.item]
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcTableEnvironment
