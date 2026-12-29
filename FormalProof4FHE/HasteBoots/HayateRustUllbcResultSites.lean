module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcResult

@[expose] public section
/-!
# Check Result dispatch and coverage on the complete set of release bodies
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcResultSites

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation ResultOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcExit (checked success Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcStack (Imports Child handler children)
open HayateRustUllbcResult
open HayateRustUllbcTargets (index)
open HayateRustUllbcInput (Input call)
open HayateRustUllbcProjection (regular)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n u : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ev : Option Receipt}
variable {op : ResultOp} {f : Payload} {lib : Imports S} {cleanup : Dispose}
    {fuel depth id : Nat}
def name : ResultOp → String
  | .branch .. => "core::result::impl::branch"
  | .residual .. => "core::result::impl::from_residual"
  | .mapErr .. => "core::result::impl::map_err"
  | .map .. => "core::result::impl::map"
  | .expect _ => "core::result::impl::expect"
def fn : Target → Option (Nat × ResultOp)
  | .direct id _ => (resultImplementation id).map fun op => (id,op)
  | _ => none

def matchesName (p : String) : Bool :=
  p == "core::result::impl::branch" || p == "core::result::impl::from_residual" ||
  p == "core::result::impl::map_err" || p == "core::result::impl::map" ||
  p == "core::result::impl::expect" || p == "core::result::impl::unwrap" ||
  p == "core::result::impl::inspect"

def external : Option Input → Bool
  | some (.external _) => true
  | _ => false

def checkedCall (inv : Invocation) :=
  match fn inv.func with
  | none => !matchesName inv.func.path
  | some (id,op) =>
    inv.func.path == name op && (index id).isNone && external (call inv) &&
    releaseLayout.resultDecl (receiver op) && inv.dest.direct.isSome &&
    (inv.args.head?.bind Operand.direct).isSome

def check (b : BasicBlock) :=
  match b.exit with
  | .call inv .. => checkedCall inv
  | _ => true

def sites :=
  (List.range count).flatMap fun i => (sourceBody i).blocks.filterMap fun b =>
    match b.exit with
    | .call inv .. => fn inv.func
    | _ => none

set_option maxHeartbeats 650000000 in
set_option maxRecDepth 150000 in
theorem verified :
    (List.range count).all (fun i => (sourceBody i).blocks.all check) = true ∧
    sites.length = 987 ∧
    (sites.filter fun (_,op) => match op with | .residual _ _ true => true | _ => false).length
      = 1 := by decide +kernel
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcResultSites
