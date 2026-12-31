module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainPrefix

@[expose] public section
/-!
# Recover the prefix and vector borrows sent to the SHAKE receiver
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainBorrows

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
open HayateRustUllbcPlainFrame (method Frame Advanced Written Retry afterMoves marked)
open HayateRustUllbcFixedBorrows (sliceRef cleared)
def head (mem : Heap) := edit mem [(18,.vacant),(17,.vacant)]

def fast (mem : Heap) (n : Nat) :=
  edit (head mem) [(15,view 2 n),(14,view 2 n)]

def slow (mem : Heap) (n : Nat) :=
  edit mem [(28,view 20 n),(30,.vacant)]

theorem stack_refs (got : mem (.localSlot 16) = view 2 n) :
    (raw method 11).body.foldlM step mem = some (fast mem n) := by
  obtain ⟨x,y,z,body⟩ : ∃ x y z, (raw method 11).body =
      [.dead 18,.dead 17,sliceRef 15 y 16 z,sliceRef 14 x 15 y] := ⟨6518,17391,17392,rfl⟩
  rw [body]
  have f : step (head mem) (sliceRef 15 y 16 z) =
      some (replace (head mem) (.localSlot 15) (view 2 n)) := reborrow got
  have g : step (replace (head mem) (.localSlot 15) (view 2 n)) (sliceRef 14 x 15 y) =
      some (fast mem n) :=
    reborrow (src := 15) (show replace (head mem) (.localSlot 15) (view 2 n) (.localSlot 15) =
      view 2 n from rfl)
  change (step (head mem) (sliceRef 15 y 16 z)).bind _ = _
  rw [f,Option.bind_some]
  change (step _ (sliceRef 14 x 15 y)).bind _ = _
  rw [g]
  rfl

theorem vec_ref (got : mem (.localSlot 29) = view 20 n) :
    (raw method 22).body.foldlM step mem = some (slow mem n) := by
  obtain ⟨x,y,body⟩ : ∃ x y, (raw method 22).body = [sliceRef 28 x 29 y,.dead 30] := ⟨7859,7673,rfl⟩
  have f : step mem (sliceRef 28 x 29 y) =
      some (replace mem (.localSlot 28) (view 20 n)) := reborrow got
  rw [body,List.foldlM_cons,f]
  rfl

theorem stack_moves (borrow : mem (.localSlot 13) = ptr 3)
    (got : mem (.localSlot 16) = view 2 n) :
    moves method 11 mem =
      some (request method 11 [ptr 3,view 2 n],cleared (fast mem n) 13 14) := by
  rw [moves,stack_refs got,Option.bind_eq_bind,Option.bind_some]
  rw [← overwrite borrow]
  rfl

theorem vec_moves (borrow : mem (.localSlot 27) = ptr 3)
    (got : mem (.localSlot 29) = view 20 n) :
    moves method 22 mem =
      some (request method 22 [ptr 3,view 20 n],cleared (slow mem n) 27 28) := by
  rw [moves,vec_ref got,Option.bind_eq_bind,Option.bind_some]
  rw [← overwrite borrow]
  rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainBorrows
