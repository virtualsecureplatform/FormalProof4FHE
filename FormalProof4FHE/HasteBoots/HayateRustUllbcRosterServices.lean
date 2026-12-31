module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkServices
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeExecution
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedExecution
public import FormalProof4FHE.HasteBoots.NativeTranscript

@[expose] public section
/-!
# Shared slice iterators for parameter and oracle contexts
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterServices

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
set_option maxHeartbeats 2000000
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

/-- The translated iterator borrows the indexed element. The caller
    subsequently reads either a reference or the first field of a source. -/
def advance (layout : Nat) (a : Address) (n k : Nat) : Reply :=
  if k < n then
    ⟨.data layout (some 1) [.pointer (.element (.slice a n) k) none],
      [.update (.arg 0) (cursor a n (k+1))]⟩
  else ⟨.data layout (some 0) [],[]⟩

def stepIter (layout : Nat) (mem : Heap) : List Datum → Option Reply
  | [.pointer q none] => do
    let .tuple [.pointer a (some n),.bits k] ← q.load mem | none
    return advance layout a n k
  | _ => none

def service (p : Local) (i j : Nat) : Service := fun mem req =>
  match i,j,req.func,req.values with
  | 65,4,.direct 703,[.pointer a (some n)]
  | 76,4,.direct 1154,[.pointer a (some n)]
  | 153,4,.direct 2955,[.pointer a (some n)] => some ⟨cursor a n 0,[]⟩
  | 65,9,.direct 704,vs => stepIter 507 mem vs
  | 76,9,.direct 1155,vs => stepIter 700 mem vs
  | 153,9,.direct 2956,vs => stepIter 880 mem vs
  | _,_,_,_ => p.functions i j mem req

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterServices
