module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTableJobs
public import FormalProof4FHE.HasteBoots.HayateRustSource.Hashing

@[expose] public section
/-!
# Check all callees of the digest routines and separate hash memory from the receiver
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDigestSites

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
/-- Only the three SHAKE operations use the digest service. All
    arguments and any mutations of the hasher are represented in
    the request, heap and returned changes. -/
def hashing : Target → Bool
  | .direct _ name =>
    name == "pcs::utils::hash::Hash::new" ||
    name == "pcs::utils::hash::impl::update_hash_value" ||
    name == "pcs::utils::hash::impl::output_reset"
  | _ => false

abbrev Digests := Nat → Nat → Service

def separate (dig : Digests) (rest : Handler S) : Handler S := fun i j s mem req =>
  if hashing req.invocation.func then (dig i j mem req).map fun v => (v,s)
  else rest i j s mem req
/-- Classify the remaining monitored imports in the closed family.
    Check both kinds of recursion, ordinary methods and Fn::call. -/
def check (i : Nat) (b : BasicBlock) : Bool :=
  match b.exit with
  | .call inv .. =>
    match route i b.number inv.func with
    | some k => digestBodies.contains k
    | none =>
      match primary (siteHooks i b.number) with
      | none => true
      | some _ =>
        match raw inv.func with
        | some (k,_,_) => digestBodies.contains k
        | none => hashing inv.func
  | _ => true

def calls (i : Nat) :=
  (sourceBody i).blocks.filter fun b =>
    match b.exit with
    | .call inv .. => hashing inv.func
    | _ => false

set_option maxHeartbeats 280000000 in
set_option maxRecDepth 150000 in
theorem verified :
    digestBodies.length = 47 ∧
    digestBodies.all (fun i => decide (i < count) && (sourceBody i).blocks.all (check i)) = true ∧
    (digestBodies.flatMap calls).length = 54 ∧
    ([155,149,158,163] : List Nat).all digestBodies.contains = true := by
  decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDigestSites
