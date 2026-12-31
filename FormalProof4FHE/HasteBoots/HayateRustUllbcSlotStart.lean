module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFrame

@[expose] public section
/-!
# Allocate the commitments vector and initialize the slot range
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotStart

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

theorem allocate (st : Stored x base) (alive : Live x base mem)
    (count : mem (.localSlot 2) = .bits x.count)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 0 mem s r) :
    Advanced x base read 0 0 r := by
  let m := movedHeap 0 (replace mem (.localSlot 2) (.bits x.count))
  have moved : moves method 0 mem = some (request method 0 [.bits x.count],m) := by
    conv => lhs; rw [← overwrite count]
    rfl
  have got : response codec p read s method 0 m [.bits x.count] =
      some (⟨.vector [],[]⟩,s) := by
    change (HayateRustUllbcVectors.eval m .withCapacity [.bits x.count]).map _ = _
    rw [HayateRustUllbcVectors.eval,ite_eq_left st.fits]
    rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  refine Phase.allocated ⟨?_,alive.arg⟩ rfl rfl rfl
  intro q inuse
  refine Eq.trans ?_ (alive.im q inuse)
  cases q <;> rfl

theorem iterator (alive : Live x base mem)
    (count : mem (.localSlot 2) = .bits x.count) (empty : mem (.localSlot 3) = .vector [])
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 2 mem s r) :
    Advanced x base read 0 2 r := by
  let m := movedHeap 2 (replace mem (.localSlot 2) (.bits x.count))
  have moved : moves method 2 mem = some (request method 2 [span 0 x.count],m) := by
    conv => lhs; rw [← overwrite count]
    rfl
  have got : response codec p read s method 2 m [span 0 x.count] =
      some (⟨span 0 x.count,[]⟩,s) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by decide +kernel) ran moved got (changed := m) rfl
  refine ⟨pos,?_,trivial⟩
  rw [pos,heap]
  refine Phase.range ⟨?_,alive.arg⟩ empty rfl rfl
  intro q inuse
  refine Eq.trans ?_ (alive.im q inuse)
  cases q <;> rfl

theorem initial (alive : Live x base mem)
    (empty : mem (.localSlot 3) = .vector []) (iter : mem (.localSlot 5) = span 0 x.count)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 4 mem s r) :
    Advanced x base read 0 4 r := by
  let m := replace mem (.localSlot 5) (span 0 x.count)
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 4) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite iter]
    rfl
  rw [ex]
  refine ⟨rfl,?_,trivial⟩
  refine Phase.loop ⟨⟨?_,alive.arg⟩,empty,rfl,Nat.zero_le _⟩
  intro q inuse
  refine Eq.trans ?_ (alive.im q inuse)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotStart
