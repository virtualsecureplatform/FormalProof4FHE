module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedLength

@[expose] public section
/-!
# A successful return requires nonempty representatives and packs their indices
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedExit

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

open HayateRustUllbcGeometryWords (equalWord eq_iff)
open HayateRustWordEval (flag_eq)

theorem nonzero (st : Stored f x base) :
    equalWord x.indices.length 0 = if x.indices = [] then 1 else 0 := by
  have lt : x.indices.length < 2^64 :=
    lt_of_le_of_lt (HayateRustUllbcUsedProperties.count x x.size) st.sources.fits
  have iff₀ := eq_iff lt (by decide : 0 < 2^64)
  rw [equalWord,flag_eq]
  by_cases h : x.indices = []
  · rw [ite_eq_left h,beq_iff_eq.mpr (iff₀.mpr (List.length_eq_zero_iff.mpr h))]
    rfl
  have ne : x.indices.length ≠ 0 := fun e => h (List.length_eq_zero_iff.mp e)
  rw [ite_eq_right h,beq_eq_false_iff_ne.mpr (mt iff₀.mp ne)]
  rfl

theorem test (safe : SafeDrop cleanup) (st : Stored f x base)
    (fr : Carry x base mem x.size)
    (val : mem (.localSlot 71) = .bits x.indices.length)
    (ran : block h cleanup (method f) (raw (method f) 14) mem s = some r)
    (ok : Valid x ∨ Accept f h cleanup r.pc r.heap r.state) :
    Advanced f x base x.size 14 r := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq : cur = out := by cases f <;> exact (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [← overwrite val] at body
  have flag : cur (.localSlot 70) = .bits (equalWord x.indices.length 0) := by
    cases f <;> cases body <;> rfl
  rw [nonzero st] at flag
  rw [← overwrite flag] at go
  split at go
  · rename_i empty
    rcases ok with all|tail
    · exact (all.1 empty).elim
    have next : r.pc = some 16 := by cases f <;> exact (Prod.mk.inj (Option.some.inj go)).1.symm
    rw [next] at tail
    exact (HayateRustUllbcUsedReject.empty safe tail).elim
  rename_i ne
  have all : Valid x := ⟨ne,fr.checked⟩
  cases r
  cases f <;> cases go <;> cases body <;>
    refine ⟨rfl,.exit ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩ rfl all⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem finish (fr : Carry x base mem x.size) (all : Valid x)
    (ran : block h cleanup (method f) (raw (method f) 17) mem s = some r) :
    Advanced f x base x.size 17 r := by
  rw [← overwrite fr.seen] at ran
  cases f <;> cases ran <;> exact ⟨rfl,.done rfl all⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedExit
