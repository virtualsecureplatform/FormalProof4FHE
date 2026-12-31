module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedTags

@[expose] public section
/-!
# Branch correspondence on every successful source selector execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedGuards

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

open HayateRustUllbcUsedTags

theorem agree_at (st : Stored f x base) (all : Valid x)
    (hit : source (method f) j = some bb) (stage : Phase f x base mem n (some j))
    (ran : capture svc cleanup (method f) bb mem = some seg)
    (ready : Required x n j reg tags) :
    Aligned (method f) (beforeExit (method f) bb seg.last) reg tags bb.exit := by
  have eq : bb = raw (method f) j := by rw [raw,hit]; rfl
  subst bb
  have go := (captured ran).2
  cases stage with
  | init => cases f <;> trivial
  | empty => cases f <;> trivial
  | slice => cases f <;> trivial
  | number => cases f <;> trivial
  | iter => cases f <;> trivial
  | loop => cases f <;> trivial
  | more fr val =>
    rw [Required,flag,ite_eq_left (bound fr.row)] at ready
    have h₀ := observed_more val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | stop _ val last =>
    rw [Required,flag,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq last.symm))] at ready
    have h₀ := observed_empty val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | len => cases f <;> trivial
  | test _ val last =>
    subst n
    have h₀ := observed_size st all val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | exit => cases f <;> exact at_end go ready
  | row => cases f <;> exact assertion (d := 20) rfl go ready
  | mask fr val lt =>
    have h₀ := observed_mask st fr val lt ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | unused => cases f <;> trivial
  | item => cases f <;> trivial
  | received => cases f <;> trivial
  | mapped₁ => cases f <;> trivial
  | branch _ val =>
    have h₀ := observed_map val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | checked _ val =>
    have h₀ := observed_test val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | compare fr =>
    have h₀ := observed_base fr.prev ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | first => cases f <;> trivial
  | prior => cases f <;> trivial
  | different fr val priorHit =>
    have same := (checked_valid all fr.row fr.active).1 _ priorHit
    simp [HayateRustUllbcRootCompare.different,same,bit] at val
    have h₀ := observed_compare val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | same => cases f <;> trivial
  | search => cases f <;> trivial
  | call => cases f <;> trivial
  | decide _ val =>
    have h₀ := observed_prev val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | push => cases f <;> trivial
  | pushed => cases f <;> trivial
  | «alias» => cases f <;> exact assertion (d := 56) rfl go ready
  | left => cases f <;> trivial
  | right => cases f <;> exact assertion (d := 63) rfl go ready
  | thisRow => cases f <;> trivial
  | equal => cases f <;> trivial
  | answer fr val lhs rhs =>
    obtain ⟨a,b,h₁,h₂,h⟩ := (checked_valid all fr.row fr.active).2 _ fr.matchRoot
    cases lhs.symm.trans h₁
    cases rhs.symm.trans h₂
    rw [decide_eq_true h] at val
    have h₀ := observed_equal val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h₀.symm.trans bits <;> exact ready
  | good => cases f <;> trivial
  | back => cases f <;> trivial

theorem agree (st : Stored f x base) (all : Valid x)
    (hit : source (method f) bb.number = some bb)
    (stage : Phase f x base mem n (some bb.number))
    (ran : capture svc cleanup (method f) bb mem = some seg)
    (ready : Required x n bb.number reg tags) :
    Aligned (method f) (beforeExit (method f) bb seg.last) reg tags bb.exit :=
  agree_at st all hit stage ran ready

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedGuards
