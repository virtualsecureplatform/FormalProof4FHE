module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerPosition

@[expose] public section
/-!
# Check the return conventions of the 407 private invocations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateKinds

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
open HayateRustUllbcWorkerTargets
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustMir (Instruction Poll)
open HayateRustUllbcCallPosition (Head located)
open HayateRustUllbcPrivateEvent (head)
open HayateRustUllbcProjection (regular)
open HayateRustUllbcWorkerLink (primary_not_body)
open HayateRustUllbcCallPrefix (unnamed)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k d u closure : Nat} {bb : BasicBlock} {ref job : SiteRef}
    {inv : Invocation} {req : Request} {mem after : Heap} {enumerated : Bool}
variable {op : Instruction} {p : Phase} {how : Poll} {opt : Option SiteRef}
variable {label : Hook} {n dst : Nat}
def matchesShape (label : Hook) (inv : Invocation) (k : Nat) : Bool :=
  match label with
  | .visit _ => !checked k && k != HayateRustSource.multiPath.id
  | .call _ => checked k && releaseLayout.resultType inv.dest.ty
  | .predicate _ =>
    k == HayateRustSource.multiPath.id && !checked k && inv.dest.ty == releaseLayout.boolean
  | _ => false

def checkShape (i : Nat) (b : BasicBlock) : Bool :=
  let label := siteHooks i b.number
  match b.exit, (primary label).bind (body i) with
  | .call inv .., some k => matchesShape label inv k
  | _, _ => true

def tally (filter : Hook → Bool) :=
  ((List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun b =>
    let label := siteHooks i b.number
    if filter label then (primary label).bind (body i) else none).length

set_option maxHeartbeats 550000000 in
set_option maxRecDepth 150000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (checkShape i)) = true ∧
      tally (fun h => match h with | .visit _ => true | _ => false) = 127 ∧
      tally (fun h => match h with | .call _ => true | _ => false) = 266 ∧
      tally (fun h => match h with | .predicate _ => true | _ => false) = 14 := by
  decide +kernel

theorem at_site (top : i < count) (hit : bb ∈ (sourceBody i).blocks)
    (term : bb.exit = .call inv j u)
    (site : primary (siteHooks i bb.number) = some ref)
    (internal : target i ref = .body n) :
    matchesShape (siteHooks i bb.number) inv n = true := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp verified.1 i (List.mem_range.mpr top)) bb hit
  simp only [checkShape,term,site,Option.bind_some,body,internal] at h
  exact h
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPrivateKinds
