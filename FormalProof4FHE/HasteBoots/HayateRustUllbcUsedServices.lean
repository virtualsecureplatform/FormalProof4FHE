module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryServices

@[expose] public section
/-!
# Source selection, first matching commitment and canonical field equality
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedServices

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End Step Place Operand)
open HayateRustUllbcHeap (Heap Datum Address Root)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcDriver (Handler Receipt Next block invoke answer call run)
open HayateRustUllbcCall (Service Request Reply prepare)
open HayateRustUllbcExit (Dispose leave checked)
open HayateRustUllbcHashState (Bytes Output encode digest owner update Read)
open HayateRustUllbcHashCall (executed)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcLocalLibrary (Local library local_call replay)
open HayateRustUllbcTableServices (helpers)
open HayateRustUllbcWorkerInputs (producing)
open HayateRustUllbcWorkerLibrary (libraryFor)
open HayateRustUllbcParallel (Order)
open HayateRustUllbcStack (handler Imports)
open HayateRustUllbcEffects (effects)
open HayateRustUllbcStore (write replace store load_store root_eq)
open HayateRustUllbcGroupFields (edit)
open HayateRustUllbcRvalue (step)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcResultCall (assigned)
open HayateRustUllbcRelocate (value address push map_eq)
open HayateRustUllbcMirror (enter Mirror mirror)
open HayateRustUllbcCallbackFrame (overwrite)
open HayateRustUllbcCallSites (primary)
open HayateRustUllbcFixedServices (Codec Buffers standard owned range writeBytes lengthResult)
open NativeTranscript (utf8)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k d n t u l fuel gas depth : Nat}
    {mem after post out base cur changed : Heap} {r : Next S} {s s' : S}
    {bb : BasicBlock} {inv : Invocation} {req : Request} {ans : Reply}
    {h env : Handler S} {read : Read} {p : Local} {orders : Order S} {cleanup : Dispose}
    {lib : Imports S} {eval : HayateRustUllbcTableServices.Eval}
    {ev : Option Receipt} {vs xs : List Datum} {v y : Datum} {a b : Address}
    {msg data : Bytes} {pc : Option Nat}
variable {codec full : Codec} {buf : Buffers} {len : Option Nat} {z : Output}

open HayateRustUllbcBulkServices (cursor)
open HayateRustUllbcVectors (items)

def nextRow (layout : Nat) (a : Address) (n k : Nat) : Reply :=
  if k < n then
    ⟨.data layout (some 1) [.tuple [.bits k,.pointer (.element (.slice a n) k) none]],
      [.update (.arg 0) (cursor a n (k+1))]⟩
  else ⟨.data layout (some 0) [],[]⟩

def advance (layout : Nat) (mem : Heap) : List Datum → Option Reply
  | [.pointer q none] => do
    let .tuple [.pointer a (some n),.bits k] ← q.load mem | none
    return nextRow layout a n k
  | _ => none

def rootAt (mem : Heap) (src : Address) (size i : Nat) : Option Datum := do
  let .data _ none [_,.pointer a none] ← (Address.element (.slice src size) i).load mem | none
  let .data 74 none [root] ← a.load mem | none
  return root

def index : Option Nat → Datum
  | none => .data 194 (some 0) []
  | some i => .data 194 (some 1) [.bits i]

/-- Search just the existing representatives, in order. A failed borrow
    cannot be mistaken for an absent root. -/
def scan (read : Nat → Option Datum) (root : Datum) : List Datum → Option (Option Nat)
  | [] => some none
  | .bits i :: xs => do
    let found ← read i
    if found = root then some (some i) else scan read root xs
  | _ => none

def representative (mem : Heap) : List Datum → Option Reply
  | [.pointer src (some size),.pointer a (some n),root] => do
    let .array xs ← (Address.slice a n).load mem | none
    let found ← scan (rootAt mem src size) root xs
    return ⟨index found,[]⟩
  | _ => none

/-- The Goldilocks PartialEq instance compares canonical representatives. -/
def canonical (word : Nat) :=
  if 0xffffffff00000001 ≤ word then word - 0xffffffff00000001 else word

def scalar : Datum → Option Nat
  | .data 2 none [.bits word] => some (canonical word)
  | _ => none

def consistent (mem : Heap) : List Datum → Option Reply
  | [.pointer a (some n),.pointer b (some m)] => do
    let .array xs ← (Address.slice a n).load mem | none
    let .array ys ← (Address.slice b m).load mem | none
    let u ← xs.mapM scalar
    let v ← ys.mapM scalar
    return ⟨.bits (decide (u = v)).toNat,[]⟩
  | _ => none

def service (p : Local) (i j : Nat) : Service := fun mem req =>
  match i,j,req.func,req.values with
  | 92,2,.direct 723,[.pointer a (some n)]
  | 102,2,.direct 1957,[.pointer a (some n)] => some ⟨cursor a n 0,[]⟩
  | 92,4,.direct 1727,[v] | 102,4,.direct 1960,[v]
  | 92,7,.direct 1728,[v] | 102,7,.direct 1961,[v] => some ⟨v,[]⟩
  | 92,9,.direct 1729,vs => advance 936 mem vs
  | 102,9,.direct 1962,vs => advance 1007 mem vs
  | 92,39,.direct 1731,vs | 102,39,.direct 1964,vs => representative mem vs
  | _,49,.direct 1732,vs => consistent mem vs
  | _,_,_,_ => p.functions i j mem req

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedServices
