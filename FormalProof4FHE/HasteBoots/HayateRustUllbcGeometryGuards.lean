module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryTags

@[expose] public section
/-!
# Branch correspondence along every accepted geometry execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryGuards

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

open HayateRustUllbcGeometryTags

theorem agree_at (st : Stored x base) (all : Valid x)
    (hit : source method j = some bb) (stage : Phase x base mem n (some j))
    (ran : capture svc cleanup method bb mem = some seg)
    (ready : Required n j reg tags) :
    Aligned method (beforeExit method bb seg.last) reg tags bb.exit := by
  have eq : bb = raw method j := by rw [raw,hit]; rfl
  subst bb
  have go := (captured ran).2
  cases stage with
  | init => trivial
  | width => trivial
  | counts => trivial
  | branch _ _ _ val =>
    have h := observed_dims val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | tested₀ _ _ _ val =>
    have h := observed_take_dims val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | gather => trivial
  | zip => trivial
  | number => trivial
  | iter => trivial
  | start => trivial
  | loop => trivial
  | more fr val =>
    rw [Required,ite_eq_left fr.bound] at ready
    have h := observed_some val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | empty val stop _ =>
    rw [Required,ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq stop.symm))] at ready
    have h := observed_none val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | drop => trivial
  | exit => exact at_end go ready
  | row => exact assertion (d := 36) rfl go ready
  | parity fr val =>
    have h := observed_even fr.bound val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | even => trivial
  | odd => trivial
  | source => trivial
  | helper fr val ne =>
    have wide := (all.2 n fr.bound).1
    rw [Wide,ite_eq_right ne] at wide
    have h := observed_positive st fr.bound wide.1 val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | decision fr val =>
    have h := observed_valid (all.2 n fr.bound).1 val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | upper => trivial
  | vars => trivial
  | limit => trivial
  | pending => trivial
  | count fr val _ =>
    have h := observed_count st fr.bound (all.2 n fr.bound).2 fr.count₀ val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | item => trivial
  | received => trivial
  | converted => trivial
  | flow _ val _ =>
    have h := observed_map val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | checked _ val _ =>
    have h := observed_read val ran
    intro d k addr bits
    cases addr
    cases h.symm.trans bits
    exact ready
  | back => trivial

theorem agree (st : Stored x base) (all : Valid x)
    (hit : source method bb.number = some bb) (stage : Phase x base mem n (some bb.number))
    (ran : capture svc cleanup method bb mem = some seg)
    (ready : Required n bb.number reg tags) :
    Aligned method (beforeExit method bb seg.last) reg tags bb.exit :=
  agree_at st all hit stage ran ready

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryGuards
