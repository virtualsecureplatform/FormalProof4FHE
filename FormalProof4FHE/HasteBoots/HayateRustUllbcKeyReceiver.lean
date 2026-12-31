module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyFrame

@[expose] public section
/-!
# Receiver state is preserved across the canonical setup checks
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyReceiver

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
open HayateRustUllbcDigestSites (hashing separate Digests)
open HayateRustUllbcWorkerAdapters (active)
open HayateRustUllbcLocalReceipt (entered)
open HayateRustUllbcConditions (source_mem)
open scoped Classical
noncomputable section
set_option maxHeartbeats 12000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref : SiteRef}
    {p : Local} {orders : Order S} {env h : Handler S} {r : Next S}
    {mode : Bool} {a : Plan} {ns : List Nat} {xs : List Datum} {pc : Option Nat}
variable {dig : Digests} {gas : Nat}

open HayateRustUllbcKeyServices (install site)

/-- The setup validators, their key wrappers, and both context
    checks make only private calls into this list or the digest family.
    The only other tracked call is the read-only key_columns service. -/
def methods : List Nat := [57,60,64,73,74,80]

def check (i : Nat) (b : BasicBlock) : Bool :=
  match b.exit with
  | .call inv .. =>
    match route i b.number inv.func with
    | some k => methods.contains k || digestBodies.contains k
    | none =>
      match primary (siteHooks i b.number) with
      | none => true
      | some _ => (raw inv.func).isNone && site i b.number
  | _ => true

set_option maxHeartbeats 92000000 in
theorem verified :
    methods.all (fun i => decide (i < count) && (sourceBody i).blocks.all (check i)) = true := by
  decide +kernel

theorem checked (family : i ∈ methods) :
    i < count ∧ (sourceBody i).blocks.all (check i) = true := by
  obtain ⟨top,ok⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp verified i family)
  exact ⟨of_decide_eq_true top,ok⟩
theorem restricted (family : i ∈ methods) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (moved : prepare mem inv = some (req,after)) :
    (match implementation i bb.number req.func with
    | some k => methods.contains k || digestBodies.contains k
    | none =>
      match primary (siteHooks i bb.number) with
      | none => true
      | some _ => (resolve req.func).isNone && site i bb.number) = true := by
  rw [HayateRustUllbcTargets.resolved _ _ moved,HayateRustUllbcWorkerLink.resolved moved]
  have ok := List.all_eq_true.mp (checked family).2 bb hit
  rw [check,term] at ok
  exact ok

def Stable (sub : Child S) : Prop :=
  ∀ ⦃k s mem xs ans t⦄, k ∈ methods → sub k s mem xs = some (ans,t) → t = s
theorem call
    (stable : Stable (children (libraryFor p orders (separate dig (install env))) cleanup fuel depth))
    (family : i ∈ methods) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u) (moved : prepare mem inv = some (req,after))
    (ran : handler (libraryFor p orders (separate dig (install env))) cleanup fuel depth
      i bb.number s after req = some (ans,t)) : t = s := by
  have top := (checked family).1
  have ok := restricted family hit term moved
  cases sel : implementation i bb.number req.func with
  | some k =>
    rw [HayateRustUllbcStack.internal sel] at ran
    rw [sel] at ok
    rcases Bool.or_eq_true_iff.mp ok with family'|digest
    · exact stable (List.contains_iff_mem.mp family') ran
    exact HayateRustUllbcDigestReceiver.nested p orders dig (install env) cleanup fuel depth
      (List.contains_iff_mem.mp digest) ran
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
        have active := (Bool.and_eq_true_iff.mp ok).2
        simp only [worker,separate,install,active,ite_true] at ran
        split at ran <;> obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp ran <;>
          exact (Prod.mk.inj eq).2.symm
      | some workerInfo =>
        rw [worker] at ok
        cases (Bool.and_eq_true_iff.mp ok).1

theorem step_state
    (stable : Stable (children (libraryFor p orders (separate dig (install env))) cleanup fuel depth))
    (family : i ∈ methods) (hit : bb ∈ (sourceBody i).blocks)
    (ran : block (handler (libraryFor p orders (separate dig (install env))) cleanup fuel depth)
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
    (stable : Stable (children (libraryFor p orders (separate dig (install env))) cleanup fuel depth))
    (family : i ∈ methods)
    (ran : run (handler (libraryFor p orders (separate dig (install env))) cleanup fuel depth)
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
/-- Induct on nesting depth, without assuming any result variant. -/
theorem nested (p : Local) (orders : Order S) (dig : Digests) (env : Handler S)
    (cleanup : Dispose) (fuel depth : Nat) :
    Stable (children (libraryFor p orders (separate dig (install env))) cleanup fuel depth) := by
  induction depth with
  | zero =>
    intro k s mem xs ans t _ ran
    contradiction
  | succ d ih =>
    intro k s mem xs ans t family ran
    obtain ⟨_,frame⟩ := HayateRustUllbcStack.child_iff.mp ran
    exact method ih family frame.executed

theorem receiver (family : i ∈ methods)
    (frame : Frame (libraryFor p orders (separate dig (install env))) cleanup fuel depth i
      s mem xs out ans t) : t = s :=
  method (nested p orders dig env cleanup fuel depth) family frame.executed

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyReceiver
