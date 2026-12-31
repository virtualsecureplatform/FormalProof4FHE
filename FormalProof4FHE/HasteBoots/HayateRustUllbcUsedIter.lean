module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedInit

@[expose] public section
/-!
# Forward and exhausted branches of the enumerated slice iterator
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedIter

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

open HayateRustUllbcUsedServices (advance)

theorem iterate (fr : Loop x base mem n)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 9 mem s r) :
    Advanced f x base n 9 r := by
  let mid := edit mem [(11,.vacant),(12,.vacant),(13,.vacant),
    (13,ptr 10),(12,ptr 10),(12,.vacant)]
  have args : moves (method f) 9 mem = some (request (method f) 9 [ptr 10],mid) := by
    cases f <;> rfl
  have eq : response codec p read s (method f) 9 mid [ptr 10] =
      some (nextRow (optionId f) x.columns.target x.size n,s) := by
    have slot : mid (.localSlot 10) = x.columns.iterator n := fr.iter
    rw [← overwrite slot]
    cases f <;> rfl
  by_cases lt : n < x.size
  · have hit := List.getElem?_eq_getElem (l := x.columns.rows) lt
    rw [nextRow,ite_eq_left lt] at eq
    obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran args eq
      (changed := replace mid (.localSlot 10) (x.columns.iterator (n+1))) rfl
    unfold Advanced
    rw [heap,pos]
    cases f <;> refine ⟨rfl,.more ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,
      rfl,hit⟩ rfl⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  rw [nextRow,ite_eq_right lt] at eq
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran args eq (changed := mid) rfl
  unfold Advanced
  rw [heap,pos]
  cases f <;> refine ⟨rfl,.stop ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩
    rfl (Nat.le_antisymm fr.le (Nat.le_of_not_lt lt))⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem next (fr : Active x base mem n e)
    (val : mem (.localSlot 11) = yielded f x n)
    (ran : block h cleanup (method f) (raw (method f) 10) mem s = some r) :
    Advanced f x base n 10 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨(ite_eq_left (bound fr.row)).symm,.row ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.row⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem stop (fr : Carry x base mem x.size)
    (val : mem (.localSlot 11) = exhausted f)
    (ran : block h cleanup (method f) (raw (method f) 10) mem s = some r) :
    Advanced f x base x.size 10 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨(ite_eq_right (Nat.lt_irrefl _)).symm,.len ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedIter
