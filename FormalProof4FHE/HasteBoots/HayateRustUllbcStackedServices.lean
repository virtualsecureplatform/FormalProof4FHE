module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeExecution
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedExecution
public import FormalProof4FHE.HasteBoots.NativeTranscript

@[expose] public section
/-!
# Little-endian dimension words and ranges for the stacked virtual PCS
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedServices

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

open TranscriptFrame (littleEndian)

def bytes (k : Nat) := Datum.array (encode (littleEndian 8 k))

def span (k n : Nat) := Datum.data 169 none [.bits k,.bits n]

def advance (k n : Nat) : Reply :=
  if k < n then
    ⟨.data 194 (some 1) [.bits k],[.update (.arg 0) (span (k+1) n)]⟩
  else ⟨.data 194 (some 0) [],[]⟩

def increment (mem : Heap) : List Datum → Option Reply
  | [.pointer q none] => do
    let .data 169 none [.bits k,.bits n] ← q.load mem | none
    return advance k n
  | _ => none

def service (p : Local) (i j : Nat) : Service := fun mem req =>
  match i,j,req.func,req.values with
  | 81,19,.direct 1098,[.bits k] | 81,21,.direct 1098,[.bits k]
  | 82,17,.direct 1098,[.bits k] => some ⟨bytes k,[]⟩
  | 81,16,.direct 1486,vs | 82,14,.direct 1486,vs =>
    (HayateRustUllbcDigestAdapters.view mem vs).map fun x => ⟨x,[]⟩
  | 82,2,.direct 167,[v] => some ⟨v,[]⟩
  | 82,7,.direct 168,vs => increment mem vs
  | _,_,_,_ => p.functions i j mem req

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedServices
