module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixInput

@[expose] public section
/-!
# Unwrap the matrix bytes and borrow the entire vector for SHAKE
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixVector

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
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcMatrixFrame (method Frame Serializes tag pair Advanced afterMoves marked)

def message := HayateRustUllbcHeap.literal (.text "WHIR context serialization")

theorem unwrap
    (res : mem (.localSlot 3) = owned msg)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 6 mem s r) :
    Advanced base a msg read 6 r := by
  let m := afterMoves 6 (replace mem (.localSlot 3) (owned msg))
  have moved : moves method 6 mem = some (request method 6 [owned msg,message],m) := by
    conv => lhs; rw [← overwrite res]
    rfl
  have ok : response codec p read s method 6 m [owned msg,message] =
      some (⟨.vector (encode msg),[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.vector rfl

theorem create (vec : mem (.localSlot 2) = .vector (encode msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 8 mem s r) :
    Advanced base a msg read 8 r := by
  let m := afterMoves 8 mem
  have moved : moves method 8 mem = some (request method 8 [],m) := rfl
  have ok : response codec p read s method 8 m [] = some (⟨owner .shake [],[]⟩,s) := rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,⟨m,event⟩⟩
  rw [pos,heap]
  exact Frame.new vec rfl

theorem deref
    (three : mem (.localSlot 13) = owner .shake [])
    (vec : mem (.localSlot 2) = .vector (encode msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 10 mem s r) :
    Advanced base a msg read 10 r := by
  let m := afterMoves 10 mem
  have moved : moves method 10 mem = some (request method 10 [ptr 2],m) := by
    rfl
  have slot : m (.localSlot 2) = .vector (encode msg) := vec
  obtain ⟨ans,changed,used,eff,heap,pos,_⟩ := replied (by decide +kernel) ran moved
  change (HayateRustUllbcVectors.eval m .deref [ptr 2]).map (fun x => (x,s)) =
    some (ans,r.state) at used
  simp only [ptr,rootAt,HayateRustUllbcVectors.eval,HayateRustUllbcVectors.borrowed,
    HayateRustUllbcVectors.items,Address.load,slot,Datum.present,Option.bind_eq_bind,
    Option.bind_some,encode,List.length_map] at used
  split at used <;> try contradiction
  cases (Prod.mk.inj (Option.some.inj used)).1
  cases eff
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.borrow vec three rfl ?_
  rw [List.length_map]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixVector
