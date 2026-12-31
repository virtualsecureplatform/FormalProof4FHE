module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedSites

@[expose] public section
/-!
# Reading the selector loop tags from captured intermediate heaps
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedTags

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
variable {idx : Nat} {expected dg : Output}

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


open HayateRustUllbcRosterFrame (Entry Batch answerOf)
open HayateRustUllbcUsedServices (canonical)

open HayateRustUllbcUsedModel
variable {f : Backend} {x : Data} {e : Entry} {use : Bool} {js : List Nat}
    {as₀ bs : List Nat} {prior : Output}

open HayateRustUllbcUsedFrame
open HayateRustUllbcUsedProperties (lookup_valid checked_valid skip more fresh found)
open HayateRustUllbcUsedServices (scan nextRow)
local notation "pick" => HayateRustUllbcUsedServices.index
variable {m : Nat}

open HayateRustUllbcUsedState
open HayateRustUllbcUsedReject (Accept)

open HayateRustUllbcBlock (beforeExit)
open HayateRustUllbcBranchReads (read_slot return_tag)
open HayateRustUllbcCapture (capture Segment captured)
open HayateRustUllbc (Panic)
open HayateRustMir (Register)
variable {reg tags : Register} {svc : Service} {seg : Segment}

local notation "Aligned" => HayateRustUllbcBranchReads.Agrees

def flag (x : Data) (n : Nat) := if n < x.size then 1 else 0
def active (x : Data) (n : Nat) := if x.used[n]? = some true then 1 else 0
def present (x : Data) (n : Nat) := if x.anchor n = none then 0 else 1
def previous (x : Data) (n : Nat) := if x.previous n = none then 0 else 1

def Required (x : Data) (n j : Nat) (reg tags : Register) :=
  match j with
  | 10 => tags 14 = flag x n
  | 12 => reg 20 = 1
  | 14 => tags 70 = 0
  | 15 => tags 17 = active x n
  | 17 => tags 0 = 0
  | 25 => tags 26 = 0
  | 26 => tags 79 = 0
  | 28 => tags 30 = present x n
  | 34 => tags 32 = 0
  | 41 => tags 47 = previous x n
  | 42 => reg 56 = 1
  | 46 => reg 63 = 1
  | 50 => tags 49 = 1
  | _ => True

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

theorem observed_more (slot : mem (.localSlot 11) = yielded f x n)
    (reads : capture svc cleanup (method f) (raw (method f) 10) mem = some seg) :
    beforeExit (method f) (raw (method f) 10) seg.last (.localSlot 14) =
      .bits 1 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_empty (slot : mem (.localSlot 11) = exhausted f)
    (reads : capture svc cleanup (method f) (raw (method f) 10) mem = some seg) :
    beforeExit (method f) (raw (method f) 10) seg.last (.localSlot 14) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_size (st : Stored f x base) (all : Valid x)
    (slot : mem (.localSlot 71) = .bits x.indices.length)
    (reads : capture svc cleanup (method f) (raw (method f) 14) mem = some seg) :
    beforeExit (method f) (raw (method f) 14) seg.last (.localSlot 70) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    change Datum.bits (HayateRustUllbcGeometryWords.equalWord x.indices.length 0) = _
    rw [HayateRustUllbcUsedExit.nonzero st,ite_eq_right all.1]

theorem observed_map (slot : mem (.localSlot 22) = branched z)
    (reads : capture svc cleanup (method f) (raw (method f) 25) mem = some seg) :
    beforeExit (method f) (raw (method f) 25) seg.last (.localSlot 26) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_test (slot : mem (.localSlot 22) = branched z)
    (reads : capture svc cleanup (method f) (raw (method f) 26) mem = some seg) :
    beforeExit (method f) (raw (method f) 26) seg.last (.localSlot 79) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_base (slot : mem (.localSlot 5) = baseValue (x.anchor n))
    (reads : capture svc cleanup (method f) (raw (method f) 28) mem = some seg) :
    beforeExit (method f) (raw (method f) 28) seg.last (.localSlot 30) =
      .bits (present x n) := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases h : x.anchor n <;> rw [h] at seen <;> cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    simp [present,h]; rfl

theorem observed_compare (slot : mem (.localSlot 32) = .bits 0)
    (reads : capture svc cleanup (method f) (raw (method f) 34) mem = some seg) :
    beforeExit (method f) (raw (method f) 34) seg.last (.localSlot 32) =
      .bits 0 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_prev (slot : mem (.localSlot 40) = pick (x.previous n))
    (reads : capture svc cleanup (method f) (raw (method f) 41) mem = some seg) :
    beforeExit (method f) (raw (method f) 41) seg.last (.localSlot 47) =
      .bits (previous x n) := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases h : x.previous n <;> rw [h] at seen <;> cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    simp [previous,h]; rfl

theorem observed_equal (slot : mem (.localSlot 49) = .bits 1)
    (reads : capture svc cleanup (method f) (raw (method f) 50) mem = some seg) :
    beforeExit (method f) (raw (method f) 50) seg.last (.localSlot 49) =
      .bits 1 := by
  have seen := (captured reads).1
  rw [← overwrite slot] at seen
  cases f
  all_goals
    have last := (Prod.mk.inj (Option.some.inj seen)).2
    rw [← last]
    rfl

theorem observed_mask (st : Stored f x base) (fr : Focus x base mem n e)
    (val : mem (.localSlot 18) = .bits n) (lt : n < x.used.length)
    (reads : capture svc cleanup (method f) (raw (method f) 15) mem = some seg) :
    beforeExit (method f) (raw (method f) 15) seg.last (.localSlot 17) =
      .bits (active x n) := by
  have seen := (captured reads).1
  have last := congrArg (Option.map Prod.snd) seen
  rw [HayateRustUllbcCapture.result,Option.map_some] at last
  have eq : (raw (method f) 15).body.foldlM step mem = some seg.last := by
    cases f <;> exact last
  have hit := List.getElem?_eq_getElem lt
  rw [HayateRustUllbcUsedMask.mask st fr val hit] at eq
  rw [← Option.some.inj eq,active,hit]
  cases f <;> cases x.used[n] <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedTags
