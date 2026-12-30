module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcForwardAdapters

@[expose] public section
/-!
# Route the seven fixed-integer hash serializers to stack, vector and range operations
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedServices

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
def methods := [150,152,161,162,167,171,172]
def Selected (i : Nat) := i ∈ methods

theorem cases_of (sel : Selected i) :
    i = 150 ∨ i = 152 ∨ i = 161 ∨ i = 162 ∨ i = 167 ∨ i = 171 ∨ i = 172 := by
  simpa only [Selected,methods,List.mem_cons,List.not_mem_nil,or_false] using sel

theorem top (sel : Selected i) : i < count := by
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem returns (sel : Selected i) :
    i ∈ HayateRustUllbcDigestReturns.methods := by
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

/-- The two calls to the serializer are separate. The stack call
    returns the modified slice even if it runs out of space. -/
structure Buffers where
  stack : Option (Option Nat × Bytes)
  vector : Option Bytes

abbrev Codec := Nat → Heap → Address → Option Buffers

def lengthResult : Option Nat → Datum
  | some n => .data 1270 (some 0) [.bits n]
  | none => .data 1270 (some 1) [.data 122 (some 0) []]

def owned (msg : Bytes) := Datum.data 121 (some 0) [.vector (encode msg)]

def writeBytes (len : Option Nat) (data : Bytes) : Reply :=
  ⟨lengthResult len,[.update (.arg 1) (.array (encode data))]⟩

def stack (codec : Codec) (i : Nat) (mem : Heap) : List Datum → Option Reply
  | [.pointer a none,.pointer _ (some 2048),.data 1289 none []] => do
    let (len,data) ← (← codec i mem a).stack
    return writeBytes len data
  | _ => none

def vector (codec : Codec) (i : Nat) (mem : Heap) : List Datum → Option Reply
  | [.pointer a none,.data 1289 none []] => do
    return ⟨owned (← (← codec i mem a).vector),[]⟩
  | _ => none
def standard : Datum := .data 123 none []
def fixed : Datum := .data 1289 none []

def range : List Datum → Option Reply
  | [.pointer a none,.data 616 none [.bits n]] =>
    if n ≤ 2048 then some ⟨.pointer a (some n),[]⟩ else none
  | _ => none

def declarations : Nat → Nat × Nat
  | 150 => (2932,2933)
  | 152 => (2939,2940)
  | 161 => (3099,3100)
  | 162 => (3109,3110)
  | 167 => (3219,3220)
  | 171 => (3330,3331)
  | 172 => (3336,3337)
  | _ => (0,0)

def service (codec : Codec) (p : Local) (i j : Nat) : Service := fun mem req =>
  if methods.contains i then
    match j,req.func,req.values with
    | 2,.direct 53,[] => some ⟨standard,[]⟩
    | 4,.direct 2931,[.data 123 none []] => some ⟨fixed,[]⟩
    | 7,.direct decl,vs =>
      if decl = (declarations i).1 then stack codec i mem vs else none
    | 9,.direct 2838,vs => range vs
    | 13,.direct decl,vs =>
      if decl = (declarations i).2 then vector codec i mem vs else none
    | _,_,_ => p.functions i j mem req
  else p.functions i j mem req

def install (codec : Codec) (p : Local) : Local := {p with functions := service codec p}

def libraryAt (codec : Codec) (eval : HayateRustUllbcTableServices.Eval) (p : Local)
    (orders : Order S) (read : Read) (env : Handler S) :=
  libraryFor (helpers eval (HayateRustUllbcSliceServices.install (install codec p))) orders
    (HayateRustUllbcDigestSites.separate (HayateRustUllbcHashState.service read) env)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedServices
