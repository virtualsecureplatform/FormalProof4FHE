module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPrivatePoll
public import FormalProof4FHE.HasteBoots.HayateRustSource.UllbcResults

@[expose] public section
/-!
# Execute Result and Try operations on the moved Rust values
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcResult

open HayateRustSource (sourceBody siteHooks releaseLayout count resultImplementation ResultOp)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Function Request Reply prepare)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcExit (checked success Dispose)
open HayateRustUllbcDriver (Handler Receipt invoke answer)
open HayateRustUllbcStack (Imports Child handler children)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n u : Nat} {bb : BasicBlock} {inv : Invocation}
    {req : Request} {mem after out : Heap} {s t : S} {ev : Option Receipt}
def receiver : ResultOp → Nat
  | .branch src .. | .mapErr src .. | .map src .. | .residual src .. | .expect src => src
def failed : Datum → Bool
  | .data _ (some 1) _ => true
  | _ => false

def unpack (src : Nat) : Datum → Option (Except Datum Datum)
  | .data decl (some 0) [x] =>
    if decl = src ∧ releaseLayout.resultDecl decl then x.present.map Except.ok else none
  | .data decl (some 1) [e] =>
    if decl = src ∧ releaseLayout.resultDecl decl then e.present.map Except.error else none
  | _ => none

/-- Mapping functions and nonidentity From implementations can
    compute the new payload. They cannot select the return variant,
    change the caller's locals or run on the skipped arm. -/
abbrev Payload := Nat → Heap → Option Datum → Datum → Option Datum

def transform (f : Payload) (id : Nat) (mem : Heap) (op : ResultOp)
    (extra : List Datum) (r : Except Datum Datum) : Option Datum :=
  match op, extra, r with
  | .branch _ flow _, [], .ok x => some (.data flow (some 0) [x])
  | .branch _ flow residual, [], .error e =>
    some (.data flow (some 1) [.data residual (some 1) [e]])
  | .residual _ dst convert, [], .error e => do
    let v ← if convert then (f id mem none e).bind Datum.present else some e
    return .data dst (some 1) [v]
  | .mapErr _ dst, [_], .ok x => some (.data dst (some 0) [x])
  | .mapErr _ dst, [fn], .error e => do
    return .data dst (some 1) [← (f id mem (some fn) e).bind Datum.present]
  | .map _ dst, [fn], .ok x => do
    return .data dst (some 0) [← (f id mem (some fn) x).bind Datum.present]
  | .map _ dst, [_], .error e => some (.data dst (some 1) [e])
  | .expect _, [_], .ok x => some x
  | _, _, _ => none
def eval (f : Payload) (id : Nat) (op : ResultOp) (mem : Heap) :
    List Datum → Option Datum
  | x :: rest => (unpack (receiver op) x).bind (transform f id mem op rest)
  | [] => none

def imports (f : Payload) (other : Imports S) : Imports S :=
  fun child i j s mem req =>
    match req.func with
    | .direct id =>
      match resultImplementation id with
      | some op => (eval f id op mem req.values).map fun v => (⟨v,[]⟩,s)
      | none => other child i j s mem req
    | _ => other child i j s mem req
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcResult
