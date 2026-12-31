module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedBorrow

@[expose] public section
/-!
# Follow the successful map_err and ControlFlow branches of the stack context
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedSuccess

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
open HayateRustUllbcStackedFrame
variable {x : Input}

theorem mapped_ok (alive : Live x base mem)
    (val : mem (.localSlot 5) = HayateRustUllbcMatrixWrapper.wrapped z)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 2 mem s r) :
    Advanced x base z read 2 r := by
  let m := replace mem (.localSlot 5) (HayateRustUllbcMatrixWrapper.wrapped z)
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 2) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    rfl
  rw [ex]
  refine ⟨rfl,?_,trivial⟩
  change Phase x base z read _ (some 4)
  refine Phase.mapped ⟨?_,alive.arg⟩ rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

theorem flow (alive : Live x base mem)
    (val : mem (.localSlot 4) = mapped z)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 4 mem s r) :
    Advanced x base z read 4 r := by
  let m := replace mem (.localSlot 4) (mapped z)
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 4) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    rfl
  rw [ex]
  refine ⟨rfl,?_,trivial⟩
  change Phase x base z read _ (some 5)
  refine Phase.branched ⟨?_,alive.arg⟩ rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

theorem success_edge (alive : Live x base mem)
    (val : mem (.localSlot 3) = branched z)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 5 mem s r) :
    Advanced x base z read 5 r := by
  let m := replace mem (.localSlot 3) (branched z)
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 5) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    rfl
  rw [ex]
  refine ⟨rfl,?_,trivial⟩
  change Phase x base z read _ (some 6)
  refine Phase.passed ⟨?_,alive.arg⟩ rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

theorem extract (alive : Live x base mem)
    (val : mem (.localSlot 3) = branched z)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 6 mem s r) :
    Advanced x base z read 6 r := by
  let m := replace mem (.localSlot 3) (branched z)
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 6) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    rfl
  rw [ex]
  refine ⟨rfl,?_,trivial⟩
  change Phase x base z read _ (some 9)
  refine Phase.ready ⟨?_,alive.arg⟩ rfl
  intro q
  refine Eq.trans ?_ (alive.im q)
  cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedSuccess
