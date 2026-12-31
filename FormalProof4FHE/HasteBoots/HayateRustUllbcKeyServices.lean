module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedServices

@[expose] public section
/-!
# Read-only construction of public key columns from borrowed roots
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyServices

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

/-- A column borrows both its matrix parameters and one commitment.
    The root address is indexed in the slice passed to key_columns. -/
def column (a b : Address) (n k : Nat) :=
  Datum.data 161 none [.pointer a none,.pointer (.element (.slice b n) k) none]

def columns (a b : Address) (n : Nat) :=
  Datum.vector ((List.range n).map (column a b n))

def service : Service := fun _ req =>
  match req.func,req.values with
  | .direct 359,[.pointer a none,.pointer b (some n)] =>
    some ⟨columns a b n,[]⟩
  | _,_ => none

def site (i j : Nat) : Bool := (i == 60 || i == 80) && j == 21

/-- The monitored key_columns import is read-only, including the
    canonical empty list. Its frame contains no mutable argument. -/
def install (env : Handler S) : Handler S := fun i j s mem req =>
  if site i j then (service mem req).map fun r => (r,s)
  else env i j s mem req

theorem shifted_columns (a b : Address) (n : Nat) :
    value push (columns a b n) = columns (address push a) (address push b) n := by
  simp only [columns,value,map_eq,List.map_map]
  congr 1

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyServices
