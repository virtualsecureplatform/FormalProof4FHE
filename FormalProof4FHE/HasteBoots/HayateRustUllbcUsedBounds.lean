module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedExit

@[expose] public section
/-!
# Deriving mask and prior row bounds from the actual usize assertions
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedBounds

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

open HayateRustUllbcRootLoads (less less_eq)

theorem old_index (matchRoot : x.previous n = some m) : m < n :=
  HayateRustUllbcUsedProperties.earlier
    (x := x) (List.mem_of_find?_eq_some matchRoot)

theorem checked_mask (st : Stored f x base) (fr : Active x base mem n e)
    (val : mem (.localSlot 11) = yielded f x n)
    (ran : block h cleanup (method f) (raw (method f) 12) mem s = some r) :
    Advanced f x base n 12 r := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq : cur = out := by cases f <;> exact (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [← overwrite val,← overwrite fr.used] at body
  have flag : cur (.localSlot 20) = .bits (less n x.used.length) := by
    cases f <;> cases body <;> rfl
  rw [less_eq (lt_trans (bound fr.row) st.sources.fits) st.flags] at flag
  rw [← overwrite flag] at go
  by_cases lt : n < x.used.length
  · rw [decide_eq_true lt] at go
    cases r
    cases f <;> cases go <;> cases body <;>
      refine ⟨rfl,.mask ⟨⟨⟨⟨?_,fr.src,rfl,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,
        fr.iter,fr.row⟩,rfl,rfl⟩ rfl lt⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  rw [decide_eq_false lt] at go
  cases f <;> cases go

theorem checked_old (st : Stored f x base) (fr : Alias x base mem n e m)
    (val : mem (.localSlot 40) = pick (some m))
    (ran : block h cleanup (method f) (raw (method f) 42) mem s = some r) :
    Advanced f x base n 42 r := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq : cur = out := by cases f <;> exact (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [← overwrite val,← overwrite fr.vals] at body
  have flag : cur (.localSlot 56) = .bits (less m x.rows.length) := by
    cases f <;> cases body <;> rfl
  have lt₀ := lt_trans (old_index fr.matchRoot) (bound fr.row)
  rw [less_eq (lt_trans lt₀ st.sources.fits) st.count] at flag
  rw [← overwrite flag] at go
  by_cases lt : m < x.rows.length
  · rw [decide_eq_true lt] at go
    cases r
    cases f <;> cases go <;> cases body <;>
      refine ⟨rfl,.left ⟨⟨⟨?_,fr.src,fr.used,rfl⟩,fr.seen,fr.prev,fr.checked,
        fr.iter,fr.row,fr.number,fr.elem,fr.active,fr.pass⟩,fr.matchRoot⟩ rfl lt⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  rw [decide_eq_false lt] at go
  cases f <;> cases go

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedBounds
