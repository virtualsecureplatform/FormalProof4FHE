module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedPrefix

@[expose] public section
/-!
# Recover the slice references at both calls to update_hash_value
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedBorrows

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
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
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
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
def sliceRef (d dst src ty : Nat) : Step :=
  .assign (.slot d dst) (.ref .shared (.deref (.slot src ty) 3196)
    (.copy (.metadata (.slot src ty) 827)))

def head (mem : Heap) := edit mem [(20,.vacant),(19,.vacant)]

def fast (mem : Heap) (n : Nat) :=
  edit (head mem) [(17,view 2 n),(16,view 2 n)]

def slow (mem : Heap) (n : Nat) :=
  edit mem [(30,view 22 n),(32,.vacant)]

theorem stack_refs (sel : Selected i) (got : mem (.localSlot 18) = view 2 n) :
    (raw i 12).body.foldlM step mem = some (fast mem n) := by
  obtain ⟨x,y,z,body⟩ : ∃ x y z, (raw i 12).body =
      [.dead 20,.dead 19,sliceRef 17 y 18 z,sliceRef 16 x 17 y] := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact ⟨17391,17392,17450,rfl⟩ | exact ⟨7853,7854,7855,rfl⟩ |
        exact ⟨17450,7853,7854,rfl⟩
  rw [body]
  have f : step (head mem) (sliceRef 17 y 18 z) =
      some (replace (head mem) (.localSlot 17) (view 2 n)) := reborrow got
  have g : step (replace (head mem) (.localSlot 17) (view 2 n)) (sliceRef 16 x 17 y) =
      some (fast mem n) :=
    reborrow (src := 17) (show replace (head mem) (.localSlot 17) (view 2 n) (.localSlot 17) =
      view 2 n from rfl)
  change (step (head mem) (sliceRef 17 y 18 z)).bind _ = _
  rw [f,Option.bind_some]
  change (step _ (sliceRef 16 x 17 y)).bind _ = _
  rw [g]
  rfl

theorem vec_ref (sel : Selected i) (got : mem (.localSlot 31) = view 22 n) :
    (raw i 21).body.foldlM step mem = some (slow mem n) := by
  obtain ⟨x,y,body⟩ : ∃ x y, (raw i 21).body = [sliceRef 30 x 31 y,.dead 32] := by
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | exact ⟨7673,7674,rfl⟩ | exact ⟨19380,17421,rfl⟩ | exact ⟨17660,19380,rfl⟩
  have f : step mem (sliceRef 30 x 31 y) =
      some (replace mem (.localSlot 30) (view 22 n)) := reborrow got
  rw [body,List.foldlM_cons,f]
  rfl
def cleared (mem : Heap) (x y : Nat) := edit mem [(x,.vacant),(y,.vacant)]

theorem stack_moves (sel : Selected i) (borrow : mem (.localSlot 15) = ptr 3)
    (got : mem (.localSlot 18) = view 2 n) :
    moves i 12 mem =
      some (request i 12 [ptr 3,view 2 n],cleared (fast mem n) 15 16) := by
  rw [moves,stack_refs sel got,Option.bind_eq_bind,Option.bind_some]
  rw [← overwrite borrow]
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem vec_moves (sel : Selected i) (borrow : mem (.localSlot 29) = ptr 3)
    (got : mem (.localSlot 31) = view 22 n) :
    moves i 21 mem =
      some (request i 21 [ptr 3,view 22 n],cleared (slow mem n) 29 30) := by
  rw [moves,vec_ref sel got,Option.bind_eq_bind,Option.bind_some]
  rw [← overwrite borrow]
  rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedBorrows
