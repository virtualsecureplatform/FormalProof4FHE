module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParallel

@[expose] public section
/-!
# Execute recognized Rayon batches before dispatch to the remaining imports
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerLibrary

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
/-- The handler supplied by the environment cannot call a worker or
    supply the result of a resolved parallel computation. -/
def scheduled (orders : Order S) (env : Handler S) : Imports S := fun child i j s mem req =>
  match resolve req.func with
  | none => env i j s mem req
  | some (k,c,enumerated) => do
    let a ← plan mem req c enumerated
    run child k mem a (select a (orders i j s mem req)) s
def libraryFor (p : Local) (orders : Order S) (env : Handler S) : Imports S :=
  library (producing p) (scheduled orders env)

/-- The visible reply for a completed batch is fixed. Use the
    original conversion for private and other monitored calls. -/
def report (visible : Nat → Nat → List α → Service) (i j : Nat) (seen : List α) : Service :=
  fun mem req =>
    match implementation i j req.func, resolve req.func with
    | none, some _ => some accepted
    | _, _ => visible i j seen mem req

theorem private_reply (inside : implementation i j req.func = some k) :
    report visible i j seen mem req = visible i j seen mem req := by rw [report,inside]

theorem callback_reply (outside : implementation i j req.func = none)
    (worker : resolve req.func = some (k,c,enumerated)) :
    report visible i j seen mem req = some accepted := by rw [report,outside,worker]
theorem dispatch (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (label : siteHooks i bb.number = .worker ref job)
    (args : prepare mem inv = some (req,after))
    (sel : resolve req.func = some (k,c,enumerated)) :
    let lib := libraryFor p orders env
    handler lib cleanup fuel depth i bb.number s after req =
      (plan after req c enumerated).bind fun a =>
        run (children lib cleanup fuel depth) k after a
          (select a (orders i bb.number s after req)) s := by
  have outside := (callback top hit label term args).1
  have onSite : primary (siteHooks i bb.number) = some ref := by rw [label]; rfl
  dsimp only [libraryFor]
  rw [HayateRustUllbcStack.foreign outside,active top hit term onSite args,scheduled,sel]
  rfl

theorem external (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (label : siteHooks i bb.number = .worker ref job)
    (args : prepare mem inv = some (req,after)) :
    call req.invocation = some (.external inv) := by
  obtain ⟨_,_,_,_,_,name,_⟩ := at_site top hit label term
  rw [(prepared args).1,call,name]
  rfl
theorem handled {h : Handler S} (args : prepare mem inv = some (req,after))
    (kind : call req.invocation = some (.external inv))
    (ran : invoke h i j s mem inv = some (out,t,ev)) :
    ∃ ans changed, h i j s after req = some (ans,t) ∧
      ev = some ⟨after,req,ans⟩ ∧
      effects after req.values ans.changes = some changed ∧
      write changed inv.dest ans.value = some out := by
  rw [invoke,args] at ran
  simp only [Option.bind_eq_bind,Option.bind_some,answer,kind] at ran
  obtain ⟨⟨_,_,_⟩,gave,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨r,st⟩,sent,eq⟩ := Option.bind_eq_some_iff.mp gave
  cases eq
  obtain ⟨v,valid,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨changed,wrote,ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨dest,assigned,eq⟩ := Option.bind_eq_some_iff.mp ran
  cases eq
  exact ⟨r,changed,sent,rfl,wrote,by rw [present valid]; exact assigned⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerLibrary
