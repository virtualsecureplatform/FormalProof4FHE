module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterServices

@[expose] public section
/-!
# Local operations of the trusted PCS geometry validator
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryServices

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

open HayateRustUllbcEval (unsigned power nextPower)

/-- Config::variables on release usize words. Keep the source and helper
    dimensions distinct. An ilog2 of zero cannot return normally. -/
def short (n width : Nat) := unsigned .usize (2*n) / width

def dimensions (n lwe width : Nat) : List Nat :=
  let last := (short n width).log2
  let first := last + (nextPower lwe).log2
  let lanes := width.log2
  [first,first + lanes,last,last + lanes]

def validWidth (n width : Nat) := power width && decide (width ≤ n)
def defined (n lwe width : Nat) := short n width ≠ 0 ∧ nextPower lwe ≠ 0

def dims (ns : List Nat) := Datum.array (ns.map Datum.bits)
def successDims (ns : List Nat) := Datum.data 298 (some 0) [dims ns]

/-- The payload of the invalid-width error is not inspected by validate. -/
def badWidth := Datum.data 298 (some 1) [.tuple []]

def variablesFor (n lwe width : Nat) : Option Reply :=
  if validWidth n width then
    if defined n lwe width then some ⟨successDims (dimensions n lwe width),[]⟩
    else none
  else some ⟨badWidth,[]⟩

def configVars (mem : Heap) : List Datum → Option Reply
  | [.pointer a none,.bits w] => do
    let .data 53 none [.bits n,.bits lwe,_,_,_,_] ← a.load mem | none
    variablesFor n lwe w
  | _ => none

def matrixField (mem : Heap) (i : Nat) : List Datum → Option Reply
  | [.pointer a none] => do
    let .data 1 none xs ← a.load mem | none
    let .bits v ← xs[i]? | none
    return ⟨.bits v,[]⟩
  | _ => none

def ownedArray (xs : List Datum) := Datum.tuple [.array xs]
def pair (x y : Datum) := Datum.tuple [x,y]
def enumerated (k : Nat) (xs : List Datum) := Datum.tuple [.bits k,.array xs]
def someItem (k : Nat) (x : Datum) := Datum.data 673 (some 1) [.tuple [.bits k,x]]
def noItem := Datum.data 673 (some 0) []

def advance (k : Nat) : List Datum → Reply
  | [] => ⟨noItem,[]⟩
  | x :: xs => ⟨someItem k x,[.update (.arg 0) (enumerated (k+1) xs)]⟩

def iterate (mem : Heap) : List Datum → Option Reply
  | [.pointer a none] => do
    let .tuple [.bits k,.array xs] ← a.load mem | none
    return advance k xs
  | _ => none

def service (p : Local) (j : Nat) : Service := fun mem req =>
  match j,req.func,req.values with
  | _,.direct 88,vs => matrixField mem 1 vs
  | 35,.direct 120,vs => matrixField mem 0 vs
  | 2,.direct 284,vs => configVars mem vs
  | 10,.direct 300,[.array xs] => some ⟨ownedArray xs,[]⟩
  | 14,.direct 1104,[.tuple [.array xs],.array ys] =>
    some ⟨ownedArray (List.zipWith pair xs ys),[]⟩
  | 16,.direct 1105,[.tuple [.array xs]] => some ⟨enumerated 0 xs,[]⟩
  | 18,.direct 1106,[v] => some ⟨v,[]⟩
  | 20,.direct 1107,vs => iterate mem vs
  | _,_,_ => p.functions 72 j mem req

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryServices
