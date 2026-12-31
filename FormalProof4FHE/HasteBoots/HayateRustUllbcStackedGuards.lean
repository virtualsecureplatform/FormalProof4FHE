module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedSites

@[expose] public section
/-!
# Match the projected branches to the two observed ControlFlow tags
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedGuards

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
open HayateRustUllbcStackedSites (located)
open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcCapture (capture Segment captured)
variable {reg tags : HayateRustMir.Register} {svc : Service} {seg : Segment}

def Required (j : Nat) (tags : HayateRustMir.Register) :=
  match j with
  | 5 => tags 7 = 0
  | 6 => tags 41 = 0
  | 25 => tags 0 = 0
  | _ => True

theorem observed5 (slot : mem (.localSlot 3) = branched z)
    (reads : capture svc cleanup method (raw method 5) mem = some seg) :
    beforeExit method (raw method 5) seg.last (.localSlot 7) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem observed6 (slot : mem (.localSlot 3) = branched z)
    (reads : capture svc cleanup method (raw method 6) mem = some seg) :
    beforeExit method (raw method 6) seg.last (.localSlot 41) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem agree (hit : source method bb.number = some bb)
    (stage : Phase x base z read mem (some bb.number))
    (ran : capture svc cleanup method bb mem = some seg)
    (ready : Required bb.number tags) :
    Agrees method (beforeExit method bb seg.last) reg tags bb.exit := by
  rcases located hit (live stage) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    try trivial
  · change Phase x base z read mem (some 5) at stage
    cases stage with
    | branched _ three =>
      intro d n addr bits
      cases addr
      rw [observed5 three ran] at bits
      cases bits
      exact ready
  · change Phase x base z read mem (some 6) at stage
    cases stage with
    | passed _ three =>
      intro d n addr bits
      cases addr
      rw [observed6 three ran] at bits
      cases bits
      exact ready
  · have term : (raw method 25).exit = .ret := rfl
    have go := (captured ran).2
    rw [term] at go ⊢
    intro check n tag
    rw [check] at go
    rw [HayateRustUllbcBranchReads.return_tag go] at tag
    cases tag
    exact ready

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedGuards
