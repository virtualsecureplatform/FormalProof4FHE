module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometrySites

@[expose] public section
/-!
# Observed release tags for the source and helper cases
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryTags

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


open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)
open HayateRustUllbcGeometryFrame
variable {x : Input}
open HayateRustUllbcGeometryState

open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcBranchReads (read_slot return_tag)
open HayateRustUllbcCapture (capture Segment captured)
open HayateRustUllbc (Panic)
open HayateRustMir (Register)
variable {reg tags : Register} {svc : Service} {seg : Segment}

local notation "Aligned" => HayateRustUllbcBranchReads.Agrees

open HayateRustUllbcGeometryWords (aboveWord differentWord pos_flag ne_flag)

def Required (n j : Nat) (reg tags : Register) :=
  match j with
  | 6 => tags 10 = 0
  | 7 => tags 68 = 0
  | 22 => tags 28 = if n < 4 then 1 else 0
  | 25 => reg 36 = 0
  | 26 => tags 0 = 0
  | 27 => tags 33 = if n % 2 = 0 then 1 else 0
  | 31 => tags 40 = 1
  | 32 => tags 46 = 1
  | 39 => tags 47 = 0
  | 47 => tags 59 = 0
  | 48 => tags 69 = 0
  | _ => True

theorem assertion {test : Operand} {reason : Panic} (direct : test.direct = some d)
    (go : leave cleanup (checked i) mem (.check test false reason j k) = some (pc,out))
    (ok : reg d = 0) :
    Aligned i mem reg tags (.check test false reason j k) := by
  intro e n eq found
  have same := read_slot direct (HayateRustUllbcExit.asserted go).2
  cases Option.some.inj (direct.symm.trans eq)
  cases found.symm.trans same
  exact ok

theorem at_end (go : leave cleanup (checked i) mem .ret = some (pc,out))
    (ok : tags 0 = 0) :
    Aligned i mem reg tags .ret := by
  intro verified n tag
  rw [verified] at go
  rw [return_tag go] at tag
  cases tag
  exact ok

theorem observed_dims (pos₀ : mem (.localSlot 6) = tested x)
    (reads : capture svc cleanup method (raw method 6) mem = some seg) :
    beforeExit method (raw method 6) seg.last (.localSlot 10) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem observed_take_dims (pos₀ : mem (.localSlot 6) = tested x)
    (reads : capture svc cleanup method (raw method 7) mem = some seg) :
    beforeExit method (raw method 7) seg.last (.localSlot 68) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem observed_some (pos₀ : mem (.localSlot 25) = slot x n)
    (reads : capture svc cleanup method (raw method 22) mem = some seg) :
    beforeExit method (raw method 22) seg.last (.localSlot 28) = .bits 1 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem observed_none (pos₀ : mem (.localSlot 25) = noItem)
    (reads : capture svc cleanup method (raw method 22) mem = some seg) :
    beforeExit method (raw method 22) seg.last (.localSlot 28) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem observed_even (lt : n < 4)
    (pos₀ : mem (.localSlot 35) = .bits n)
    (reads : capture svc cleanup method (raw method 27) mem = some seg) :
    beforeExit method (raw method 27) seg.last (.localSlot 33) = .bits (if n % 2 = 0 then 1 else 0) := by
  have seen := (captured reads).1
  rw [← overwrite pos₀] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  have small : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases small with rfl|rfl|rfl|rfl <;> rfl

theorem observed_positive (st : Stored x base) (lt : n < 4) (pos : 0 < (x.rows n).width)
    (pos₀ : mem (.localSlot 41) = .bits (x.rows n).width)
    (reads : capture svc cleanup method (raw method 31) mem = some seg) :
    beforeExit method (raw method 31) seg.last (.localSlot 40) = .bits 1 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  change Datum.bits (aboveWord (x.rows n).width) = _
  rw [pos_flag st lt,ite_eq_left pos]

theorem observed_valid (wide : Wide x n)
    (pos₀ : mem (.localSlot 32) = widthFlag x n)
    (reads : capture svc cleanup method (raw method 32) mem = some seg) :
    beforeExit method (raw method 32) seg.last (.localSlot 46) = .bits 1 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀,widthFlag,ite_eq_left wide] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem observed_count (st : Stored x base) (lt : n < 4) (eq : (x.rows n).vars = x.dimAt n)
    (src : mem (.localSlot 31) = .bits (x.dimAt n))
    (pos₀ : mem (.localSlot 48) = .bits (x.rows n).vars)
    (reads : capture svc cleanup method (raw method 39) mem = some seg) :
    beforeExit method (raw method 39) seg.last (.localSlot 47) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀,← overwrite src] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  change Datum.bits (differentWord (x.rows n).vars (x.dimAt n)) = _
  rw [ne_flag st lt,ite_eq_left eq]

theorem observed_map (pos₀ : mem (.localSlot 55) = branched z)
    (reads : capture svc cleanup method (raw method 47) mem = some seg) :
    beforeExit method (raw method 47) seg.last (.localSlot 59) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

theorem observed_read (pos₀ : mem (.localSlot 55) = branched z)
    (reads : capture svc cleanup method (raw method 48) mem = some seg) :
    beforeExit method (raw method 48) seg.last (.localSlot 69) = .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite pos₀] at seen
  have last := (Prod.mk.inj (Option.some.inj seen)).2
  rw [← last]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryTags
