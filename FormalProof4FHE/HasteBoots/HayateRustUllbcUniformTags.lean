module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformSites

@[expose] public section
/-!
# Branch and result observations of the uniform context loops
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformTags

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


open HayateRustUllbcUniformFrame
open HayateRustUllbcParameterServices (remaining takeOne)
variable {x : Test} {f : Side}
open HayateRustUllbcUniformState

open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcBranchReads (read_slot return_tag)
open HayateRustUllbcCapture (capture Segment captured)
open HayateRustUllbc (Panic)
open HayateRustMir (Register)
variable {reg tags : Register} {svc : Service} {seg : Segment}

local notation "Aligned" => HayateRustUllbcBranchReads.Agrees

def Required (f : Side) (n j : Nat) (reg tags : Register) :=
  match f,j with
  | .role0,5 => tags 7 = 0
  | .role0,6 => tags 62 = 0
  | .role0,9 => reg 20 = 1
  | .role0,13 => reg 23 = 1
  | .role0,16 => reg 26 = 1
  | .role0,19 => reg 29 = 1
  | .role0,26 => tags 34 = if n < f.order.length then 1 else 0
  | .role0,30 => tags 0 = 0
  | .role0,33 => tags 43 = 0
  | .role0,37 => tags 36 = 0
  | .role0,40 => tags 64 = 0
  | .role2,5 => tags 7 = 0
  | .role2,6 => tags 44 = 0
  | .role2,18 => tags 21 = if n < f.order.length then 1 else 0
  | .role2,22 => tags 0 = 0
  | .role2,25 => tags 30 = 0
  | .role2,29 => tags 23 = 0
  | .role2,32 => tags 46 = 0
  | _,_ => True

theorem assertion {test : Operand} {reason : Panic} (direct : test.direct = some d)
    (go : leave cleanup (checked i) mem (.check test true reason j k) = some (pc,out))
    (ok : reg d = 1) :
    Aligned i mem reg tags (.check test true reason j k) := by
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

theorem observed_first (slot : mem (.localSlot 3) = tested f z)
    (reads : capture svc cleanup (method f) (raw (method f) 5) mem = some seg) :
    beforeExit (method f) (raw (method f) 5) seg.last (.localSlot 7) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_second (slot : mem (.localSlot 3) = tested f z)
    (reads : capture svc cleanup (method f) (raw (method f) 6) mem = some seg) :
    beforeExit (method f) (raw (method f) 6) seg.last (.localSlot (f.pick 62 44)) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_some (slot : mem (.localSlot (f.pick 31 18)) = yielded f x n)
    (reads : capture svc cleanup (method f) (raw (method f) (f.pick 26 18)) mem = some seg) :
    beforeExit (method f) (raw (method f) (f.pick 26 18)) seg.last (.localSlot (f.pick 34 21)) =
      .bits 1 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_none (slot : mem (.localSlot (f.pick 31 18)) = exhausted)
    (reads : capture svc cleanup (method f) (raw (method f) (f.pick 26 18)) mem = some seg) :
    beforeExit (method f) (raw (method f) (f.pick 26 18)) seg.last (.localSlot (f.pick 34 21)) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_branch (slot : mem (.localSlot (f.pick 39 26)) = tested f z)
    (reads : capture svc cleanup (method f) (raw (method f) (f.pick 33 25)) mem = some seg) :
    beforeExit (method f) (raw (method f) (f.pick 33 25)) seg.last (.localSlot (f.pick 43 30)) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_ne (slot : mem (.localSlot (f.pick 36 23)) = .bits 0)
    (reads : capture svc cleanup (method f) (raw (method f) (f.pick 37 29)) mem = some seg) :
    beforeExit (method f) (raw (method f) (f.pick 37 29)) seg.last (.localSlot (f.pick 36 23)) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_next (slot : mem (.localSlot (f.pick 39 26)) = tested f z)
    (reads : capture svc cleanup (method f) (raw (method f) (f.pick 40 32)) mem = some seg) :
    beforeExit (method f) (raw (method f) (f.pick 40 32)) seg.last (.localSlot (f.pick 64 46)) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformTags
