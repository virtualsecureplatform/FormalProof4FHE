module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotSites

@[expose] public section
/-!
# Read the exact slot iterator discriminant at the loop guard
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotGuards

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
open HayateRustUllbcSlotSites (located)
open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcCapture (capture Segment captured)
variable {reg tags : HayateRustMir.Register} {svc : Service} {seg : Segment}

def Required (x : Input) (n j : Nat) (tags : HayateRustMir.Register) :=
  j = 8 → tags 12 = if n < x.count then 1 else 0

theorem observed_some (slot : mem (.localSlot 9) = .data 194 (some 1) [.bits n])
    (reads : capture svc cleanup method (raw method 8) mem = some seg) :
    beforeExit method (raw method 8) seg.last (.localSlot 12) = .bits 1 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem observed_none (slot : mem (.localSlot 9) = .data 194 (some 0) [])
    (reads : capture svc cleanup method (raw method 8) mem = some seg) :
    beforeExit method (raw method 8) seg.last (.localSlot 12) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem agree (hit : source method bb.number = some bb)
    (stage : Phase x base read mem n (some bb.number))
    (ran : capture svc cleanup method bb mem = some seg)
    (ready : Required x n bb.number tags) :
    Agrees method (beforeExit method bb seg.last) reg tags bb.exit := by
  rcases located hit (live stage) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    try trivial
  · change Phase x base read mem n (some 8) at stage
    intro d k addr bits
    cases addr
    specialize ready rfl
    cases stage with
    | someIndex fr index =>
      rw [observed_some index ran] at bits
      cases bits
      rwa [ite_eq_left fr.lt] at ready
    | noIndex _ index final =>
      rw [observed_none index ran] at bits
      cases bits
      simpa [final] using ready
  intro check
  contradiction

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotGuards
