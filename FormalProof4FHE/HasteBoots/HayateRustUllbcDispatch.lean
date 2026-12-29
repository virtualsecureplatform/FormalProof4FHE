module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPublic

@[expose] public section
/-!
# Dispatch the prepared gate check and return Result values at the public ABI
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcDispatch

open HayateRustUllbc HayateRustUllbcHeap
open HayateRustUllbcCall (Service)
open HayateRustUllbcExit (Dispose)
open HayateRustUllbcConditions (source)
open HayateRustUllbcFrame (Image enter)
open HayateRustCalls (Call)
open HayateRustAccepted (Surface)
open HayateRustPrepared (demo prepared)
open HayateRustSource (sourceBody)
open HayateRustUllbcPublic
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcExecute (invoke)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {α : Type} {s : Surface} {a : Call α} {i fuel : Nat}
variable {x : Input} {mem : Heap} {v : Datum}
/-- The child returns a unit success, a Rust error or no normal result.
    Its inputs are the resolved declaration and dereferenced arguments. -/
inductive Answer
  | accepted
  | rejected (error : Datum)
  | failed

abbrev Check := Nat → List Datum → Answer

def unitResult : Datum := .data 10 (some 0) [.tuple []]

def Answer.value : Answer → Option Datum
  | .accepted => some unitResult
  | .rejected e => some (.data 10 (some 1) [e])
  | .failed => none

def Answer.normal : Answer → Option Datum
  | .accepted => some unitResult
  | _ => none

def gate (args : List Datum) : Option Datum :=
  match args with
  | [.bits n,.bits 0] => some (.bits (gateCount n false).toNat)
  | [.bits n,.bits 1] => some (.bits (gateCount n true).toNat)
  | _ => none

def dispatch (next : Check) (mem : Heap) (decl : Nat) (args : List Datum) : Option Datum :=
  match decl with
  | 34 => gate args
  | 24 => match args with
    | [message] => some (.data 11 none [message])
    | _ => none
  | _ => do
    let values ← args.mapM (deref mem)
    (next decl values).value

def service (next : Check) : Service := fun mem req => do
  let .direct fn := req.func | none
  return ⟨← dispatch next mem fn req.values,[]⟩

def cleanup : Dispose := fun _ _ _ => none

def execute (next : Check) (s : Surface) (wrapper : Bool) (fuel : Nat)
    (a : Call α) (x : Input) :=
  invoke (service next) cleanup (HayateRustPrepared.entry s wrapper) fuel a (x.image s)

def forward (next : Check) (s : Surface) (x : Input) :=
  next (sourceBody (prepared s)).decl (x.publicArgs s)

def verify (next : Check) (s : Surface) (x : Input) :=
  next (sourceBody s.id).decl (x.verifierArgs s)
variable {next : Check} {reply : Answer} {b : Bool}

theorem answer (ok : reply.normal = some v) : reply = .accepted ∧ v = unitResult := by
  cases reply <;> cases ok
  exact ⟨rfl,rfl⟩

theorem bound (ok : execute next s b fuel a x = some v) (le : fuel ≤ i) :
    execute next s b i a x = some v :=
  HayateRustUllbcExecute.extend ok le

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcDispatch
