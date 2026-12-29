module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcTargets

@[expose] public section
/-!
# Check the target and arity of calls independently of the projection labels
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcCallSites

open HayateRustSource (sourceBody siteHooks count traitImplementation)
open HayateRustUllbc (BasicBlock Invocation Target)
open HayateRustUllbcProjection (Hook)
open HayateRustMir (SiteRef)
open HayateRustUllbcCall (Function Request prepare resolve)
open HayateRustUllbcHeap (Heap)
open HayateRustUllbcTargets (index route declaration implementation)
open HayateRustUllbcAlignment (monitoring)
open HayateRustReturnValues (target)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {i j k u n decl : Nat} {bb : BasicBlock} {inv : Invocation} {fn : Target}
    {req : Request} {ref : SiteRef} {mem after : Heap}
variable {label : Hook} {m : Nat}
/-- This primary call is the one made by the terminator. Indexed
    workers have a separate call site inside the library. -/
def primary : Hook → Option SiteRef
  | .visit ref | .call ref | .predicate ref | .worker ref _ => some ref
  | _ => none

def body (i : Nat) (ref : SiteRef) :=
  match HayateRustReturnValues.target i ref with
  | .body k => some k
  | .foreign _ => none

def imported (inv : Invocation) :=
  match HayateRustUllbcInput.call inv with
  | some (.external _) => true
  | _ => false

def supported (i j : Nat) (fn : Target) :=
  match fn with
  | .trait .. => (declaration i j fn).isSome
  | _ => true

def check (i : Nat) (bb : BasicBlock) : Bool :=
  match bb.exit with
  | .call inv .. =>
    let actual := route i bb.number inv.func
    let projected := (primary (siteHooks i bb.number)).bind (body i)
    supported i bb.number inv.func && actual == projected &&
      match actual with
      | none => true
      | some k => decide (inv.args.length = (sourceBody k).arity) && imported inv
  | _ => true

def countCalls (fn : Target → Bool) :=
  ((List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun bb =>
    match bb.exit with
    | .call inv .. => if fn inv.func then route i bb.number inv.func else none
    | _ => none).length

set_option maxHeartbeats 600000000 in
set_option maxRecDepth 180000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all (check i)) = true ∧
    countCalls (fun t => match t with | .direct .. => true | _ => false) = 387 ∧
    countCalls (fun t => match t with | .trait .. => true | _ => false) = 20 := by
  decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcCallSites
