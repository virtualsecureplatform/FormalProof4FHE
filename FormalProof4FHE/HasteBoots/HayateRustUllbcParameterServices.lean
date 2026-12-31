module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyServices
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedServices
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryServices
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterServices
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkServices
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedServices
public import FormalProof4FHE.HasteBoots.HayateRustUllbcNodeExecution
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedExecution
public import FormalProof4FHE.HasteBoots.NativeTranscript

@[expose] public section
/-!
# Bincode, parameter labels and borrowed root separators in release calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterServices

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

def stringValue (s : String) :=
  Datum.data 18 none [.vector ((utf8 s).map fun b => .bits b.val)]

def decimal (mem : Heap) : List Datum → Option Reply
  | [.pointer a none] => do
    let .bits n ← a.load mem | none
    return ⟨stringValue (toString n),[]⟩
  | _ => none

def arrayView (n : Nat) : List Datum → Option Reply
  | [.pointer a none] => some ⟨.pointer a (some n),[]⟩
  | _ => none

def stack (codec : Codec) (i : Nat) (mem : Heap) : List Datum → Option Reply
  | [.pointer a none,.pointer _ (some 2048),.data 123 none []] => do
    let (len,data) ← (← codec i mem a).stack
    return writeBytes len data
  | _ => none

def vector (codec : Codec) (i : Nat) (mem : Heap) : List Datum → Option Reply
  | [.pointer a none,.data 123 none []] => do
    return ⟨owned (← (← codec i mem a).vector),[]⟩
  | _ => none

/-- PartialEq::ne negates the comparison of the two borrowed digests. -/
def unequal (mem : Heap) (vs : List Datum) : Option Reply := do
  let .bits x ← HayateRustUllbcDigestAdapters.equal mem vs | none
  return ⟨.bits (x == 0).toNat,[]⟩

/-- A by-value array iterator owns the suffix which has not been emitted. -/
def remaining (xs : List Datum) : Datum := .tuple [.array xs]

def takeOne : List Datum → Reply
  | [] => ⟨.data 302 (some 0) [],[]⟩
  | x :: xs => ⟨.data 302 (some 1) [x],[.update (.arg 0) (remaining xs)]⟩

def iterStep (mem : Heap) : List Datum → Option Reply
  | [.pointer a none] => do
    let .tuple [.array xs] ← a.load mem | none
    return takeOne xs
  | _ => none

/-- The two WHIR parameter formats take different encoder configurations.
    Only the ordinary format and the matrix context use these standard calls. -/
def service (codec : Codec) (p : Local) (i j : Nat) : Service := fun mem req =>
  match i,j,req.func,req.values with
  | 60,6,.direct 23,vs | 80,6,.direct 23,vs
  | 92,31,.direct 23,vs | 102,31,.direct 23,vs => unequal mem vs
  | 92,_,_,_ | 102,_,_,_ => HayateRustUllbcUsedServices.service p i j mem req
  | 72,_,_,_ => HayateRustUllbcGeometryServices.service p j mem req
  | 65,_,_,_ | 76,_,_,_ | 153,_,_,_ => HayateRustUllbcRosterServices.service p i j mem req
  | 81,_,_,_ | 82,_,_,_ => HayateRustUllbcStackedServices.service p i j mem req
  | 159,_,_,_ => HayateRustUllbcBulkServices.service p j mem req
  | 58,21,.direct 305,[.array xs] | 77,9,.direct 300,[.array xs] => some ⟨remaining xs,[]⟩
  | 58,24,.direct 306,vs | 77,15,.direct 301,vs => iterStep mem vs
  | 58,34,.direct 23,vs | 77,26,.direct 23,vs
  | 126,22,.direct 23,vs => unequal mem vs
  | 147,5,.direct 2873,vs => arrayView 35 vs
  | 160,3,.direct 3097,vs => arrayView 33 vs
  | 160,5,.direct 3098,vs => arrayView 39 vs
  | 123,0,.direct 2576,vs => arrayView 29 vs
  | 71,0,.direct 1102,vs => arrayView 34 vs
  | 123,2,.direct 46,vs | 133,0,.direct 46,vs => decimal mem vs
  | 71,2,.direct 53,[] | 142,2,.direct 53,[] | 142,12,.direct 53,[] => some ⟨standard,[]⟩
  | 71,4,.direct 1103,vs | 142,15,.direct 2839,vs => vector codec i mem vs
  | 142,4,.direct 2837,vs => stack codec i mem vs
  | 142,8,.direct 2838,vs => range vs
  | _,_,_,_ => p.functions i j mem req

def install (codec : Codec) (p : Local) : Local := {p with functions := service codec p}

def libraryAt (codec full : Codec) (eval : HayateRustUllbcTableServices.Eval) (p : Local)
    (orders : Order S) (read : Read) (env : Handler S) :=
  HayateRustUllbcNodeServices.libraryAt full eval (install codec p) orders read env
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterServices
