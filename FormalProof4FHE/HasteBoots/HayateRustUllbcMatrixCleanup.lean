module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixHash

@[expose] public section
/-!
# Keep the matrix digest through both owned drops and the final return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixCleanup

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
open HayateRustUllbcFixedBorrows (cleared)
open HayateRustUllbcPlainDestructors (dropped)

theorem release_hash (safe : SafeDrop cleanup)
    (zero : mem (.localSlot 0) = digest (read .shake msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 16 mem s r) :
    Advanced base a msg read 16 r := by
  let m := replace mem (.localSlot 20) .vacant
  have term : (raw method 16).exit = .drop (.slot 13 1664) 1591 17 9 := rfl
  have body : (raw method 16).body.foldlM step mem = some m := rfl
  obtain ⟨pc,_,glue,eff⟩ := dropped ran term body rfl
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.release ((safe glue eff).trans zero)

theorem release_bytes (safe : SafeDrop cleanup)
    (zero : mem (.localSlot 0) = digest (read .shake msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 17 mem s r) :
    Advanced base a msg read 17 r := by
  let m := replace mem (.localSlot 13) .vacant
  have term : (raw method 17).exit = .drop (.slot 2 6361) 255 18 7 := rfl
  have body : (raw method 17).body.foldlM step mem = some m := rfl
  obtain ⟨pc,_,glue,eff⟩ := dropped ran term body rfl
  refine ⟨?_,trivial⟩
  rw [pc]
  exact Frame.last ((safe glue eff).trans zero)

theorem result (zero : mem (.localSlot 0) = digest (read .shake msg))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 18 mem s r) :
    Advanced base a msg read 18 r := by
  let m := replace mem (.localSlot 0) (digest (read .shake msg))
  have eq : r = ⟨none,cleared (cleared m 2 1) 22 21,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite zero]
    rfl
  rw [eq]
  exact ⟨Frame.done rfl,trivial⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixCleanup
