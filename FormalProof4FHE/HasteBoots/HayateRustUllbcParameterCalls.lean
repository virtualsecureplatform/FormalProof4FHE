module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterServices

@[expose] public section
/-!
# Evaluate the external parameter and root-label calls
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterCalls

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

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)

def sites : List (Nat × Nat) :=
  [(71,0),(71,2),(71,4),(71,6),(71,8),(71,10),(71,13),(71,15),
    (123,0),(123,2),(133,0),(142,0),(142,2),(142,4),(142,8),(142,11),
    (142,12),(142,15),(142,17),(142,18),(142,19),(142,22),
    (147,5),(160,3),(160,5),(126,2),(126,22),(126,25),
    (159,4),(159,8),(159,12),(159,14),(159,16),(159,19),(159,22),(159,26),
    (159,30),(159,34),(159,42),(159,49),(159,51),(159,52),(159,54),(159,57),
    (131,11),(131,19),(131,28),(131,29),(131,35),
    (81,2),(81,4),(81,9),(81,13),(81,16),(81,18),
    (81,19),(81,20),(81,21),(81,22),(81,23),(82,0),
    (82,2),(82,7),(82,10),(82,12),(82,14),(82,16),
    (82,17),(82,18),(82,19),(82,20),
    (65,2),(65,4),(65,9),(65,14),(65,16),
    (76,2),(76,4),(76,9),(76,14),(76,16),
    (153,2),(153,4),(153,9),(153,14),(153,16),
    (58,21),(58,24),(58,34),(77,9),(77,15),(77,26),
    (72,0),(72,2),(72,28),(72,29),(72,33),(72,35),
    (92,0),(92,2),(92,4),(92,7),(92,9),(92,21),(92,23),(92,31),(92,35),
    (92,39),(92,43),(92,44),(92,48),(92,49),(102,0),(102,2),(102,4),(102,7),(102,9),
    (102,21),(102,23),(102,31),(102,35),(102,39),(102,43),(102,44),(102,48),(102,49),
    (60,2),(60,4),(60,6),(60,16),(80,2),(80,4),(80,6),(80,16),(73,2),(74,2),(64,2),(64,6),(64,12),(64,16),(64,23),(64,26)]

def decl (i j : Nat) : Nat :=
  match (site i j).func with
  | .direct d _ => d
  | _ => 0

def request (i j : Nat) (vs : List Datum) : Request :=
  ⟨site i j,.direct (decl i j),vs⟩

def response (codec : Codec) (p : Local) (read : Read) (s : S)
    (i j : Nat) (mem : Heap) (vs : List Datum) : Option (Reply × S) :=
  match decl i j with
  | 57 => (HayateRustUllbcHashState.eval read mem .shake .new vs).map fun x => (x,s)
  | 62 => (HayateRustUllbcHashState.eval read mem .shake .update vs).map fun x => (x,s)
  | 64 => (HayateRustUllbcHashState.eval read mem .shake .reset vs).map fun x => (x,s)
  | 55 => (HayateRustUllbcResult.eval p.payload 55 (.expect 121) mem vs).map fun x => (⟨x,[]⟩,s)
  | 1484 => (HayateRustUllbcResult.eval p.payload 1484 (.mapErr 305 629) mem vs).map fun x => (⟨x,[]⟩,s)
  | 705 => (HayateRustUllbcResult.eval p.payload 705 (.branch 305 508 509) mem vs).map fun x => (⟨x,[]⟩,s)
  | 952 => (HayateRustUllbcResult.eval p.payload 952 (.branch 629 628 542) mem vs).map fun x => (⟨x,[]⟩,s)
  | 702 | 1164 | 1487 => (HayateRustUllbcVectors.eval mem .withCapacity vs).map fun x => (x,s)
  | 3061 => (HayateRustUllbcVectors.eval mem .reserve vs).map fun x => (x,s)
  | 706 | 1165 | 1488 => (HayateRustUllbcVectors.eval mem .push vs).map fun x => (x,s)
  | 1410 => (HayateRustUllbcVectors.eval mem .index vs).map fun x => (x,s)
  | 1344 | 512 | 60 => (HayateRustUllbcVectors.eval mem .deref vs).map fun x => (x,s)
  | 1963 => (HayateRustUllbcResult.eval p.payload 1963 (.mapErr 629 629) mem vs).map fun x => (⟨x,[]⟩,s)
  | 983 => (HayateRustUllbcVectors.eval mem .new vs).map fun x => (x,s)
  | 678 => (HayateRustUllbcVectors.eval mem .push vs).map fun x => (x,s)
  | 836 | 84 => (HayateRustUllbcVectors.eval mem .deref vs).map fun x => (x,s)
  | 355 => (HayateRustUllbcResult.eval p.payload 355 (.mapErr 305 332) mem vs).map fun x => (⟨x,[]⟩,s)
  | 357 => (HayateRustUllbcResult.eval p.payload 357 (.branch 332 330 331) mem vs).map fun x => (⟨x,[]⟩,s)
  | 1428 => (HayateRustUllbcResult.eval p.payload 1428 (.mapErr 305 863) mem vs).map fun x => (⟨x,[]⟩,s)
  | 1429 => (HayateRustUllbcResult.eval p.payload 1429 (.branch 863 862 582) mem vs).map fun x => (⟨x,[]⟩,s)
  | 111 => (HayateRustUllbcResult.eval p.payload 111 (.mapErr 164 163) mem vs).map fun x => (⟨x,[]⟩,s)
  | 1108 => (HayateRustUllbcResult.eval p.payload 1108 (.mapErr 593 163) mem vs).map fun x => (⟨x,[]⟩,s)
  | 20 => (HayateRustUllbcResult.eval p.payload 20 (.branch 10 40 41) mem vs).map fun x => (⟨x,[]⟩,s)
  | 21 => (HayateRustUllbcResult.eval p.payload 21 (.residual 41 10 false) mem vs).map fun x => (⟨x,[]⟩,s)
  | 113 => (HayateRustUllbcResult.eval p.payload 113 (.branch 163 162 41) mem vs).map fun x => (⟨x,[]⟩,s)
  | 108 => (HayateRustUllbcVectors.eval mem .deref vs).map fun x => (x,s)
  | _ => (service codec p i j mem (request i j vs)).map fun x => (x,s)

set_option maxHeartbeats 62000000 in
theorem answering (loc : (i,j) ∈ sites) :
    answer (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      i j s mem (request i j vs) =
      (do let (r,u) ← response codec p read s i j mem vs
          return (r,u,some ⟨mem,request i j vs,r⟩)) := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at loc
  rcases loc with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterCalls
