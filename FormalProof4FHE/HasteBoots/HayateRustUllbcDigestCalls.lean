module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcDigestSites

@[expose] public section
/-!
# Preserve the receiver across arbitrary digest calls and early batch exits
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDigestCalls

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
theorem checked (family : i ∈ digestBodies) :
    i < count ∧ (sourceBody i).blocks.all (check i) = true := by
  obtain ⟨top,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified.2.1 i family)
  exact ⟨of_decide_eq_true top,ok⟩
/-- A digest family call can use an unobserved helper, recurse
    within the family, or invoke one of the three SHAKE methods.
    This check uses the actual request after the operand moves. -/
theorem restricted (family : i ∈ digestBodies) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (moved : prepare mem inv = some (req,after)) :
    (match implementation i bb.number req.func with
    | some k => digestBodies.contains k
    | none =>
      match primary (siteHooks i bb.number) with
      | none => true
      | some _ =>
        match resolve req.func with
        | some (k,_,_) => digestBodies.contains k
        | none => hashing req.invocation.func) = true := by
  rw [HayateRustUllbcTargets.resolved _ _ moved,HayateRustUllbcWorkerLink.resolved moved,
    (HayateRustUllbcCall.prepared moved).1]
  have ok := List.all_eq_true.mp (checked family).2 bb hit
  rw [check,term] at ok
  exact ok

def Stable (sub : Child S) : Prop :=
  ∀ ⦃k s mem xs ans t⦄, k ∈ digestBodies → sub k s mem xs = some (ans,t) → t = s
/-- The error arm can stop a batch early. No assumption of an
    accepted reply, nonempty range or particular order is needed. -/
theorem batch (stable : Stable child) (family : k ∈ digestBodies)
    (ran : HayateRustUllbcParallel.run child k mem a ns s = some (ans,t)) : t = s := by
  induction ns generalizing s with
  | nil => cases ran; rfl
  | cons n ns ih =>
    rw [HayateRustUllbcParallel.run] at ran
    obtain ⟨⟨_,q⟩,frame,more⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨ok,_,done⟩ := Option.bind_eq_some_iff.mp more
    have same := stable family frame
    subst q
    cases ok
    · cases done; rfl
    exact ih done
theorem call
    (stable : Stable (children (libraryFor p orders (separate dig env)) cleanup fuel depth))
    (family : i ∈ digestBodies) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (moved : prepare mem inv = some (req,after))
    (ran : handler (libraryFor p orders (separate dig env)) cleanup fuel depth
      i bb.number s after req = some (ans,t)) : t = s := by
  have top := (checked family).1
  have ok := restricted family hit term moved
  cases sel : implementation i bb.number req.func with
  | some k =>
    rw [HayateRustUllbcStack.internal sel] at ran
    rw [sel] at ok
    exact stable (List.contains_iff_mem.mp ok) ran
  | none =>
    cases obs : primary (siteHooks i bb.number) with
    | none =>
      rw [libraryFor,HayateRustUllbcLocalLibrary.local_call top hit obs term moved] at ran
      obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ran
      exact (Prod.mk.inj eq).2.symm
    | some ref =>
      rw [sel,obs] at ok
      rw [HayateRustUllbcStack.foreign sel,libraryFor,active top hit term obs moved,
        scheduled] at ran
      cases worker : resolve req.func with
      | none =>
        rw [worker] at ok
        change hashing req.invocation.func = true at ok
        simp only [worker,separate,ok,ite_true] at ran
        obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ran
        exact (Prod.mk.inj eq).2.symm
      | some workerInfo =>
        obtain ⟨k,c,b⟩ := workerInfo
        rw [worker] at ok ran
        obtain ⟨a,_,reply⟩ := Option.bind_eq_some_iff.mp ran
        exact batch stable (List.contains_iff_mem.mp ok) reply
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDigestCalls
