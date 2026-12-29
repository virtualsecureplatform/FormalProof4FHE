module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedServices

@[expose] public section
/-!
# Evaluate every external call in the fixed-width digest routines
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedCalls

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
open HayateRustUllbcFixedServices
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
def raw (i j : Nat) := (source i j).getD ⟨j,[],.ret⟩

def site (i j : Nat) : Invocation :=
  match (raw i j).exit with
  | .call inv .. => inv
  | _ => ⟨.slot 0 0,.direct 0 "",[]⟩

def calls : List Nat := [0,2,4,7,9,12,13,16,18,19,21]

def decl (i : Nat) : Nat → Nat
  | 0 => 57
  | 2 => 53
  | 4 => 2931
  | 7 => (declarations i).1
  | 9 => 2838
  | 12 | 21 => 62
  | 13 => (declarations i).2
  | 16 => 55
  | 18 => 60
  | 19 => 64
  | _ => 0

def request (i j : Nat) (vs : List Datum) : Request :=
  ⟨site i j,.direct (decl i j),vs⟩

/-- Locally executed library calls, including the existing Vec,
    Result and SHAKE implementations. -/
def response (codec : Codec) (p : Local) (read : Read) (s : S)
    (i j : Nat) (mem : Heap) (vs : List Datum) : Option (Reply × S) :=
  match j with
  | 0 => (HayateRustUllbcHashState.eval read mem .shake .new vs).map fun x => (x,s)
  | 12 | 21 => (HayateRustUllbcHashState.eval read mem .shake .update vs).map fun x => (x,s)
  | 19 => (HayateRustUllbcHashState.eval read mem .shake .reset vs).map fun x => (x,s)
  | 16 => (HayateRustUllbcResult.eval p.payload 55 (.expect 121) mem vs).map fun x => (⟨x,[]⟩,s)
  | 18 => (HayateRustUllbcVectors.eval mem .deref vs).map fun x => (x,s)
  | _ => (service codec p i j mem (request i j vs)).map fun x => (x,s)
set_option maxHeartbeats 18000000 in
theorem answering (sel : Selected i) (loc : j ∈ calls) :
    answer (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      i j s mem (request i j vs) =
      (do let (r,u) ← response codec p read s i j mem vs
          return (r,u,some ⟨mem,request i j vs,r⟩)) := by
  simp only [calls,List.mem_cons,List.not_mem_nil,or_false] at loc
  rcases loc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedCalls
