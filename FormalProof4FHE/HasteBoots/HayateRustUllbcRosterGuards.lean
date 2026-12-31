module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterSites

@[expose] public section
/-!
# Match the iterator, result and cleanup discriminants
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterGuards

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

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}
open HayateRustUllbcRosterState
open HayateRustUllbcRosterSites (located)
open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcCapture (capture Segment captured)
variable {reg tags : HayateRustMir.Register} {svc : Service} {seg : Segment}

def Required (f : Kind) (x : Batch) (n : Nat) (j : Nat) (tags : HayateRustMir.Register) :=
  match j with
  | 10 => tags 11 = if n < x.rows.length then 1 else 0
  | 11 => tags 0 = 0
  | 15 => tags (discriminant f) = 0
  | 19 => tags (later f) = 0
  | _ => True

theorem observed_some (slot : mem (.localSlot 8) = yielded f x n)
    (reads : capture svc cleanup (method f) (raw (method f) 10) mem = some seg) :
    beforeExit (method f) (raw (method f) 10) seg.last (.localSlot 11) = .bits 1 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_none (slot : mem (.localSlot 8) = exhausted f)
    (reads : capture svc cleanup (method f) (raw (method f) 10) mem = some seg) :
    beforeExit (method f) (raw (method f) 10) seg.last (.localSlot 11) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_first (slot : mem (.localSlot (flowSlot f)) = tested f z)
    (reads : capture svc cleanup (method f) (raw (method f) 15) mem = some seg) :
    beforeExit (method f) (raw (method f) 15) seg.last (.localSlot (discriminant f)) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_last (slot : mem (.localSlot (flowSlot f)) = tested f z)
    (reads : capture svc cleanup (method f) (raw (method f) 19) mem = some seg) :
    beforeExit (method f) (raw (method f) 19) seg.last (.localSlot (later f)) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem agree (hit : source (method f) bb.number = some bb)
    (stage : Phase f x base mem n (some bb.number))
    (ran : capture svc cleanup (method f) bb mem = some seg)
    (ready : Required f x n bb.number tags) :
    Agrees (method f) (beforeExit (method f) bb seg.last) reg tags bb.exit := by
  rcases located hit (live stage) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    try solve | cases f <;> trivial
  · have now : Phase f x base mem n (some 10) := by cases f <;> exact stage
    have req : tags 11 = if n < x.rows.length then 1 else 0 := by cases f <;> exact ready
    have h : beforeExit (method f) (raw (method f) 10) seg.last (.localSlot 11) =
        .bits (if n < x.rows.length then 1 else 0) := by
      cases now with
      | someIndex fr index =>
        rw [ite_eq_left (List.getElem?_eq_some_iff.mp fr.row).choose]
        exact observed_some index ran
      | noIndex _ index done =>
        rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq done.symm))]
        exact observed_none index ran
    cases f <;> intro d k addr bits <;> cases addr <;> rw [h] at bits <;> cases bits <;> exact req
  · have term : (raw (method f) 11).exit = .ret := by cases f <;> rfl
    have go := (captured ran).2
    rw [term] at go ⊢
    intro check k seen
    rw [check] at go
    rw [HayateRustUllbcBranchReads.return_tag go] at seen
    cases seen
    cases f <;> exact ready
  · have now : Phase f x base mem n (some 15) := by cases f <;> exact stage
    cases now with
    | branch _ val =>
      have h := observed_first val ran
      cases f <;> dsimp only [discriminant] at h <;> intro d k addr bits <;>
      cases addr <;> rw [h] at bits <;> cases bits <;> exact ready
  have now : Phase f x base mem n (some 19) := by cases f <;> exact stage
  cases now with
  | pushed _ val =>
    have h := observed_last val ran
    cases f <;> dsimp only [later] at h <;> intro d k addr bits <;>
      cases addr <;> rw [h] at bits <;> cases bits <;> exact ready

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterGuards
