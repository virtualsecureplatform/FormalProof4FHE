module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeExecution
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedExecution
public import FormalProof4FHE.HasteBoots.NativeTranscript

@[expose] public section
/-!
# Imported operations for grouped Goldilocks leaves
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkServices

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

open HayateRustUllbcHashState (decode)
open HayateRustUllbcFixedServices (fixed)
open TranscriptFrame (littleEndian)

/-- The iterator retains a slice and the position of the next element. -/
def cursor (a : Address) (n k : Nat) := Datum.tuple [.pointer a (some n),.bits k]

def lengths (mem : Heap) : List Datum → Option Reply
  | [.tuple [.pointer a (some n),.bits 0]] => do
    let .array xs ← (Address.slice a n).load mem | none
    let sizes ← xs.mapM Datum.metadata
    return ⟨.bits (sizes.sum % 2^64),[]⟩
  | _ => none

def advance (a : Address) (n k : Nat) : Reply :=
  if k < n then
    ⟨.data 1323 (some 1) [.pointer (.element (.slice a n) k) none],
      [.update (.arg 0) (cursor a n (k+1))]⟩
  else ⟨.data 1323 (some 0) [],[]⟩

def stepIter (mem : Heap) : List Datum → Option Reply
  | [.pointer q none] => do
    let .tuple [.pointer a (some n),.bits k] ← q.load mem | none
    return advance a n k
  | _ => none

/-- Fixed integer encoding of the four tuple fields, reading the borrowed
    arrays at the addresses actually supplied by the caller. -/
def header (tag ctx : Bytes) (idx total : Nat) :=
  tag ++ ctx ++ littleEndian 8 idx ++ littleEndian 8 total

def serialize (mem : Heap) : List Datum → Option Reply
  | [.pointer q none,.data 1289 none []] => do
    let .tuple [.pointer t none,.pointer c none,.bits idx,.bits total] ← q.load mem | none
    let .array tag ← t.load mem | none
    let .data 5 none [.array ctx] ← c.load mem | none
    return ⟨owned (header (← tag.mapM decode) (← ctx.mapM decode) idx total),[]⟩
  | _ => none

/-- The selected FIXED_LE_BYTES callback reborrows the same allocation.
    Its byte extent is eight times the source slice length. -/
def bytesView (mem : Heap) (cb : Nat) : List Datum → Option Reply
  | [.pointer a (some n)] => do
    let .data 1324 (some 1) [.function f] := mem (.global 385) | none
    if f = cb ∧ n * 8 < 2^64 then some ⟨.pointer a (some (n*8)),[]⟩ else none
  | _ => none

def word : Datum → Option Bytes
  | .data 2 none [.bits n] => some (littleEndian 8 n)
  | _ => none

/-- Interpret the borrowed Goldilocks allocation at the byte-view use
    site. The update only touches the destination vector. -/
def extend (mem : Heap) : List Datum → Option Reply
  | [.pointer q none,.pointer a (some n)] => do
    let .vector prev ← q.load mem | none
    let .array xs ← (Address.slice a (n/8)).load mem | none
    let ys ← xs.mapM word
    let buf := prev ++ encode ys.flatten
    if n % 8 = 0 ∧ buf.length < 2^64 then some (HayateRustUllbcVectors.update buf) else none
  | _ => none

def service (p : Local) (j : Nat) : Service := fun mem req =>
  match j,req.func,req.values with
  | 4,.direct 3054,[.pointer a (some n)]
  | 34,.direct 3060,[.pointer a (some n)] => some ⟨cursor a n 0,[]⟩
  | 8,.direct 3056,[it,.data 1321 none []] => some ⟨it,[]⟩
  | 12,.direct 3057,vs => lengths mem vs
  | 14,.direct 53,[] => some ⟨standard,[]⟩
  | 16,.direct 2931,[.data 123 none []] => some ⟨fixed,[]⟩
  | 19,.direct 3058,[] => some ⟨.bits 8,[]⟩
  | 22,.direct 3059,vs => serialize mem vs
  | 42,.direct 3062,vs => stepIter mem vs
  | 50,.indirect cb,vs => bytesView mem cb vs
  | 52,.direct 2014,vs => extend mem vs
  | _,_,_ => p.functions 159 j mem req

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkServices
