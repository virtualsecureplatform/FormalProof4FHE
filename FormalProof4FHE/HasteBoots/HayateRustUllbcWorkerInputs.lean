module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcReport
public import FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerPosition

@[expose] public section
/-!
# Decode the Rayon iterators and construct the actual closure arguments
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerInputs

open HayateRustSource (sourceBody siteHooks count resultImplementation workerImplementation
  workerRange workerResult workerProducer Producer releaseLayout)
open HayateRustUllbc (BasicBlock Invocation Target Operand)
open HayateRustUllbcCall (Request Reply Service Function prepare)
open HayateRustUllbcHeap (Datum Heap Address Root)
open HayateRustUllbcStore (replace)
open HayateRustUllbcStack (Child Imports Frame handler children)
open HayateRustUllbcExit (Dispose success)
open HayateRustUllbcLocalLibrary (Local library observer)
open HayateRustUllbcWorkerTargets (resolve)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcTargets (implementation)
open HayateRustMir (SiteRef)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d u n c fuel depth : Nat} {bb : BasicBlock} {inv : Invocation}
    {mem after out : Heap} {s t : S} {req : Request} {ans : Reply}
    {lib : Imports S} {cleanup : Dispose} {child : Child S} {ref job : SiteRef}
    {enumerated : Bool} {p : Local} {op : Producer}
variable {xs : List Datum}
inductive Source
  | range (start stop : Nat)
  | vector (base : Address) (xs : List Datum)

def Source.length : Source → Nat
  | .range a b => b - a
  | .vector _ xs => xs.length

def Source.item : Source → Nat → Datum
  | .range a _, i => .bits (a+i)
  | .vector base _, i => .tuple [.bits i, .pointer (.element base i) none]

def sequence (mem : Heap) : Bool → Datum → Option Source
  | false, .data decl none [.bits start,.bits stop] =>
    if decl = workerRange then some (.range start stop) else none
  | true, .pointer a none => do
    let .vector xs ← a.load mem | none
    return .vector a xs
  | _, _ => none
/-- The iterator adapters preserve the underlying range or shared
    vector address. The worker reads its domain from that value. -/
def producer (op : Producer) (mem : Heap) : List Datum → Option Reply
  | [x] => do
    let _ ← sequence mem (op != .range) x
    return ⟨x,[]⟩
  | _ => none

def producing (p : Local) : Local :=
  { p with functions := fun i j mem req =>
    match req.func with
    | .direct d =>
      match workerProducer d with
      | some op => producer op mem req.values
      | none => p.functions i j mem req
    | _ => p.functions i j mem req }

theorem producer_iff :
    producer op mem xs = some ans ↔
      ∃ x a, xs = [x] ∧ sequence mem (op != .range) x = some a ∧ ans = ⟨x,[]⟩ := by
  constructor
  · intro h
    unfold producer at h
    split at h
    · obtain ⟨a,ok,eq⟩ := Option.bind_eq_some_iff.mp h
      cases eq
      exact ⟨_,a,rfl,ok,rfl⟩
    · contradiction
  · rintro ⟨x,a,rfl,ok,rfl⟩
    simp [producer,ok]
/-- Reuse the moved-out slot as the shared environment of Fn::call.
    The caller sees no write here. The new binding is scoped to the
    calls in this batch. -/
structure Plan where
  slot : Nat
  closure : Datum
  items : Source

def Plan.heap (plan : Plan) (mem : Heap) :=
  replace mem (.localSlot plan.slot) plan.closure

def Plan.values (plan : Plan) (index : Nat) : List Datum :=
  [.pointer (.root (.localSlot plan.slot)) none, .tuple [plan.items.item index]]

def plan (mem : Heap) (req : Request) (c : Nat) (enumerated : Bool) : Option Plan := do
  let [_,.move (.slot slot _)] := req.invocation.args | none
  let .vacant := mem (.localSlot slot) | none
  let [iter,.data decl none fields] := req.values | none
  if c = decl then
    return ⟨slot, .data decl none fields, ← sequence mem enumerated iter⟩
  else none

theorem receiver (a : Plan) (mem : Heap) :
    a.heap mem (.localSlot a.slot) = a.closure := by
  simp [Plan.heap,replace]

theorem other (a : Plan) (mem : Heap) (r : Root) (off : r ≠ .localSlot a.slot) :
    a.heap mem r = mem r := by simp [Plan.heap,replace,off]

theorem arity (a : Plan) (j : Nat) : (a.values j).length = 2 := rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcWorkerInputs
