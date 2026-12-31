module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformTags

@[expose] public section
/-!
# Alignment for every reached bound, discriminant and equality branch
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformGuards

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

open HayateRustUllbcUniformTags

theorem agree_at (hit : source (method f) j = some bb) (all : Agrees f x)
    (stage : Phase f x base mem n (some j))
    (ran : capture svc cleanup (method f) bb mem = some seg)
    (ready : Required f n j reg tags) :
    Aligned (method f) (beforeExit (method f) bb seg.last) reg tags bb.exit := by
  have eq : bb = raw (method f) j := by rw [raw,hit]; rfl
  subst bb
  have go := (captured ran).2
  cases stage with
  | init => cases f <;> trivial
  | first => cases f <;> trivial
  | converted => cases f <;> trivial
  | branch _ _ val =>
    have h := observed_first val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact ready
  | checked _ _ val =>
    have h := observed_second val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact ready
  | gather =>
    cases f
    · exact assertion (d := 20) rfl go ready
    trivial
  | picked main =>
    subst f
    exact assertion (d := 23) rfl go ready
  | six main =>
    subst f
    exact assertion (d := 26) rfl go ready
  | seven main =>
    subst f
    exact assertion (d := 29) rfl go ready
  | eight => cases f <;> trivial
  | iter => cases f <;> trivial
  | loop => cases f <;> trivial
  | more fr val =>
    have req : tags (f.pick 34 21) = if n < f.order.length then 1 else 0 := by
      cases f <;> exact ready
    rw [ite_eq_left fr.bound] at req
    have h := observed_some val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact req
  | empty val stop _ =>
    have req : tags (f.pick 34 21) = if n < f.order.length then 1 else 0 := by
      cases f <;> exact ready
    rw [ite_eq_right (Nat.not_lt.mpr (Nat.le_of_eq stop.symm))] at req
    have h := observed_none val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact req
  | drop => cases f <;> trivial
  | exit => cases f <;> exact at_end go ready
  | item => cases f <;> trivial
  | received => cases f <;> trivial
  | mapped₁ => cases f <;> trivial
  | branch₁ fr val =>
    have h := observed_branch val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact ready
  | test => cases f <;> trivial
  | decide fr _ val =>
    simp [differs,HayateRustUllbcRootCompare.different,all n fr.bound] at val
    have h := observed_ne val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact ready
  | same _ val _ =>
    have h := observed_next val ran
    cases f <;> intro d k addr bits <;> cases addr <;> cases h.symm.trans bits <;> exact ready
  | back => cases f <;> trivial

theorem agree (hit : source (method f) bb.number = some bb) (all : Agrees f x)
    (stage : Phase f x base mem n (some bb.number))
    (ran : capture svc cleanup (method f) bb mem = some seg)
    (ready : Required f n bb.number reg tags) :
    Aligned (method f) (beforeExit (method f) bb seg.last) reg tags bb.exit :=
  agree_at hit all stage ran ready

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformGuards
