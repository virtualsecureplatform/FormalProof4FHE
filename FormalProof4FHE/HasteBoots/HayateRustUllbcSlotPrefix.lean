module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFrame

@[expose] public section
/-!
# Replay the slot domain and borrowed context at every index
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotPrefix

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

open HayateRustUllbcFixedCalls (site raw)
open HayateRustUllbcFixedSteps (moves)
open HayateRustUllbcParameterServices (service libraryAt)
open HayateRustUllbcParameterCalls (request response sites decl)
open HayateRustUllbcParameterSteps (Ran replied assigned_result dst next)
open HayateRustUllbcFixedVisible (Visible visible Encoded)
open HayateRustUllbcFixedFrame (Start Ready Captured ptr view zeros rootAt)
open HayateRustUllbcHashState (update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcStackedServices renaming bytes → wordArray
open HayateRustUllbcDigestAdapters (field as_ref)
open TranscriptFrame (littleEndian)
open HayateRustUllbcTargets (implementation)
open HayateRustUllbcWriteback (reply reply_iff)

open HayateRustUllbcStackedServices (span)
open HayateRustUllbcSlotFrame
variable {x : Input}
open HayateRustUllbcStackedHash (absorb reset local_slice digest_slice)
theorem create (fr : Active x base read mem n)
    (index : mem (.localSlot 9) = .data 194 (some 1) [.bits n])
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 10 mem s r) :
    Advanced x base read n 10 r := by
  let m := movedHeap 10 (replace mem (.localSlot 9) (.data 194 (some 1) [.bits n]))
  have moved : moves method 10 mem = some (request method 10 [],m) := by
    conv => lhs; rw [← overwrite index]
    rfl
  have ok : response codec p read s method 10 m [] = some (⟨owner .shake [],[]⟩,s) := rfl
  obtain ⟨heap,pos,event⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.new ⟨⟨?_,fr.arg⟩,fr.seen,fr.iter,fr.lt⟩ rfl rfl
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

theorem label (fr : Active x base read mem n)
    (index : mem (.localSlot 13) = .bits n)
    (hash : mem (.localSlot 14) = owner .shake [])
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 12 mem s r) :
    Advanced x base read n 12 r := by
  let m := movedHeap 12 mem
  have moved : moves method 12 mem = some (request method 12 [ptr 14,view 38 37],m) := rfl
  have buf : m (.localSlot 38) = .array (encode tag) := rfl
  obtain ⟨heap,pos,event⟩ := absorb (by decide +kernel) rfl ran moved
    (show m (.localSlot 14) = _ from hash) (local_slice buf rfl)
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.tagged ⟨⟨?_,fr.arg⟩,fr.seen,fr.iter,fr.lt⟩ index rfl
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

theorem borrow (fr : Active x base read mem n)
    (index : mem (.localSlot 13) = .bits n)
    (hash : mem (.localSlot 14) = owner .shake tag)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 14 mem s r) :
    Advanced x base read n 14 r := by
  let m := movedHeap 14 (replace mem (.localSlot 1) (.pointer x.target none))
  have moved : moves method 14 mem = some (request method 14 [.pointer x.target none],m) := by
    conv => lhs; rw [← overwrite fr.arg]
    rfl
  have ok : response codec p read s method 14 m [.pointer x.target none] =
      some (⟨x.slice,[]⟩,s) := by
    change ((HayateRustUllbcDigestAdapters.view m [.pointer x.target none]).map
      (fun v => (⟨v,[]⟩ : Reply))).map (fun v => (v,s)) = _
    rw [as_ref]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved ok (changed := m) rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  refine Phase.borrowed ⟨⟨?_,rfl⟩,fr.seen,fr.iter,fr.lt⟩ index hash rfl rfl
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

theorem context (fr : Active x base read mem n)
    (st : Stored x base)
    (index : mem (.localSlot 13) = .bits n)
    (hash : mem (.localSlot 14) = owner .shake tag)
    (ref₀ : mem (.localSlot 21) = ptr 14) (v : mem (.localSlot 23) = x.slice)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 16 mem s r) :
    Advanced x base read n 16 r := by
  let m := movedHeap 16 (replace (replace mem (.localSlot 21) (ptr 14)) (.localSlot 23) x.slice)
  have moved : moves method 16 mem = some (request method 16 [ptr 14,x.slice],m) := by
    conv => lhs; rw [← overwrite v,← overwrite ref₀]
    rfl
  have same : Live x base m := by
    refine ⟨?_,fr.arg⟩
    intro q inuse
    refine Eq.trans ?_ (fr.im q inuse)
    cases q <;> rfl
  obtain ⟨heap,pos,event⟩ := absorb (by decide +kernel) rfl ran moved
    (show m (.localSlot 14) = _ from hash) (digest_slice (load st same))
  refine ⟨pos,?_,⟨m,event⟩⟩
  rw [pos,heap]
  refine Phase.chained ⟨⟨?_,fr.arg⟩,fr.seen,fr.iter,fr.lt⟩ index rfl
  intro q inuse
  refine Eq.trans ?_ (fr.im q inuse)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotPrefix
