module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixFrame

@[expose] public section
/-!
# Track the matrix label, parameter pointer and standard bincode vector
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixInput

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

theorem label (h : Start base a mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 0 mem s r) :
    Advanced base a msg read 0 r := by
  let m := afterMoves 0 mem
  have moved : moves method 0 mem = some (request method 0 [ptr 21],m) := rfl
  have ok : response codec p read s method 0 m [ptr 21] = some (⟨view 21 34,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.label ⟨h.vis.change ?_,h.one⟩ rfl rfl
  intro q
  cases q <;> rfl

theorem config (h : Start base a mem) (t : mem (.localSlot 21) = tag)
    (slice : mem (.localSlot 6) = view 21 34)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 2 mem s r) :
    Advanced base a msg read 2 r := by
  let m := afterMoves 2 (edit mem [(1,.pointer (address push a) none),(6,view 21 34)])
  have moved : moves method 2 mem = some (request method 2 [],m) := by
    conv => lhs; rw [← overwrite slice,← overwrite h.one]
    rfl
  have ok : response codec p read s method 2 m [] = some (⟨standard,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  refine Frame.input (h.vis.change ?_) t rfl rfl rfl
  intro q
  cases q <;> rfl

theorem serialized (same : Serializes codec base a msg)
    (vis : Visible base mem) (t : mem (.localSlot 21) = tag)
    (fields : mem (.localSlot 5) = pair a) (ptr₀ : mem (.localSlot 4) = ptr 5)
    (cfg : mem (.localSlot 10) = standard)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 4 mem s r) :
    Advanced base a msg read 4 r := by
  let m := afterMoves 4 (edit mem [(4,ptr 5),(10,standard)])
  have moved : moves method 4 mem = some (request method 4 [ptr 5,standard],m) := by
    conv => lhs; rw [← overwrite cfg,← overwrite ptr₀]
    rfl
  have im : Visible base m := vis.change (by intro q; cases q <;> rfl)
  obtain ⟨buf,found,vector⟩ := same im t fields
  have ok : response codec p read s method 4 m [ptr 5,standard] = some (⟨owned msg,[]⟩,s) := by
    change ((do let bs ← (← codec method m (rootAt 5)).vector
                pure (⟨owned bs,[]⟩ : Reply)) : Option Reply).map (fun x => (x,s)) = _
    simp only [found,Option.bind_eq_bind,Option.bind_some,vector]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨?_,trivial⟩
  rw [pos,heap]
  exact Frame.encoded rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcMatrixInput
