module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDigestCalls

@[expose] public section
/-!
# Derive receiver preservation for arbitrary nested digest executions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReceiver

open HayateRustSource (sourceBody siteHooks count digestBodies)
open HayateRustUllbc (BasicBlock Invocation Target)
open HayateRustUllbcCall (Request Reply Service prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation route)
open HayateRustUllbcWorkerTargets (resolve raw)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcDriver (Handler Next block run)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcStack (Child Imports Frame children handler)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcWorkerLibrary (libraryFor scheduled)
open HayateRustUllbcLocalLibrary (Local)
open HayateRustUllbcWorkerInputs (Plan)
open HayateRustMir (SiteRef)
open HayateRustUllbcDigestSites (check hashing separate Digests verified)
open HayateRustUllbcWorkerAdapters (active)
open HayateRustUllbcLocalReceipt (entered)
open HayateRustUllbcConditions (source_mem)
open HayateRustUllbcDigestCalls (Stable call)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref : SiteRef}
    {p : Local} {orders : Order S} {env h : Handler S} {r : Next S}
    {mode : Bool} {a : Plan} {ns : List Nat} {xs : List Datum} {pc : Option Nat}
variable {dig : Digests} {gas : Nat}
theorem step_state
    (stable : Stable (children (libraryFor p orders (separate dig env)) cleanup fuel depth))
    (family : i ∈ digestBodies) (hit : bb ∈ (sourceBody i).blocks)
    (ran : block (handler (libraryFor p orders (separate dig env)) cleanup fuel depth)
      cleanup i bb mem s = some r) : r.state = s := by
  cases seen : r.receipt with
  | none =>
    have ok := HayateRustUllbcReplay.charged ran
    rw [seen] at ok
    exact ok
  | some recd =>
    obtain ⟨_,_,_,_,term,moved,ok⟩ := entered ran seen
    exact call stable family hit term moved ok
theorem method
    (stable : Stable (children (libraryFor p orders (separate dig env)) cleanup fuel depth))
    (family : i ∈ digestBodies)
    (ran : run (handler (libraryFor p orders (separate dig env)) cleanup fuel depth)
      cleanup i gas pc mem s = some (out,t)) : t = s := by
  induction gas generalizing pc mem s with
  | zero =>
    cases pc <;> cases ran
    rfl
  | succ gas ih =>
    cases pc with
    | none => cases ran; rfl
    | some n =>
      obtain ⟨b,step,hit,ok,tail⟩ := HayateRustUllbcDriver.split ran
      exact (ih tail).trans (step_state stable family (source_mem hit) ok)
/-- Induction on nesting depth covers both direct calls and
    callbacks made by the library. There is no assumption on the
    result variant or what non-digest methods do to the state. -/
theorem nested (p : Local) (orders : Order S) (dig : Digests) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) :
    Stable (children (libraryFor p orders (separate dig env)) cleanup fuel depth) := by
  induction depth with
  | zero =>
    intro k s mem xs ans t _ ran
    contradiction
  | succ d ih =>
    intro k s mem xs ans t family ran
    obtain ⟨_,frame⟩ := HayateRustUllbcStack.child_iff.mp ran
    exact method ih family frame.executed

theorem receiver (family : i ∈ digestBodies)
    (frame : Frame (libraryFor p orders (separate dig env)) cleanup fuel depth i
      s mem xs out ans t) : t = s :=
  method (nested p orders dig env cleanup fuel depth) family frame.executed
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDigestReceiver
