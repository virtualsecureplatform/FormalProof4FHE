module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateImage
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcWorkers

@[expose] public section
/-!
# Resolve the four parallel closures by their Rust Fn implementations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerTargets

open HayateRustSource (sourceBody siteHooks releaseLayout count workerImplementation)
open HayateRustUllbc (BasicBlock Invocation Target)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap Address)
open HayateRustUllbcTargets (index implementation)
open HayateRustUllbcCallSites (primary body)
open HayateRustUllbcProjection (Hook callee)
open HayateRustUllbcWriteback (paths)
open HayateRustUllbcExit (checked success)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u closure : Nat} {bb : BasicBlock} {ref job : SiteRef}
    {inv : Invocation} {req : Request} {mem after : Heap} {enumerated : Bool}
def methodName := "rayon::iter::ParallelIterator::try_for_each"

def lookup (decl : Nat) : Option (Nat × Nat × Bool) := do
  let (worker,closure,enumerated) ← workerImplementation decl
  return (← index worker,closure,enumerated)

def raw : Target → Option (Nat × Nat × Bool)
  | .direct d _ => lookup d
  | _ => none

def resolve : Function → Option (Nat × Nat × Bool)
  | .direct d => lookup d
  | _ => none

def checkWorker (i : Nat) (inv : Invocation) (ref job : SiteRef) : Bool :=
  match raw inv.func with
  | none => false
  | some (k,_,_) =>
    inv.func.path == methodName && inv.args.length == 2 && (body i ref).isNone &&
    body i job == some k && (sourceBody k).arity == 2 && (paths k).isEmpty && checked k


def check (i : Nat) (bb : BasicBlock) : Bool :=
  let hooks := siteHooks i bb.number
  match bb.exit with
  | .call inv .. =>
    match hooks with
    | .worker r job => checkWorker i inv r job
    | _ => (raw inv.func).isNone && inv.func.path != methodName
  | _ => true

def sites :=
  (List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun b =>
    match b.exit with
    | .call inv .. => raw inv.func
    | _ => none

set_option maxHeartbeats 300000000 in
set_option maxRecDepth 98000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (check i)) = true ∧
      sites = [(155,1171,true),(149,1127,true),(158,1205,true),(163,1222,false)] := by
  decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerTargets
