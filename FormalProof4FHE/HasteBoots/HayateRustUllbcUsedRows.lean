module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedPush

@[expose] public section
/-!
# Borrowing the representative and current rows at their checked indices
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedRows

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

theorem previous (st : Stored f x base) (fr : Alias x base mem n e m)
    (val : mem (.localSlot 54) = .bits m)
    (lt : m < x.rows.length)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 44 mem s r) :
    Advanced f x base n 44 r := by
  let row := Datum.pointer (x.component m) none
  let mid := replace (replace mem (.localSlot 54) (.bits m)) (.localSlot 3)
    (.pointer x.vptr (some x.rows.length))
  let after := edit mid [(53,row),(52,row),(52,.vacant)]
  have im : Mirror base after := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have args : moves (method f) 44 mem = some (request (method f) 44 [row],after) := by
    conv => lhs; rw [← overwrite fr.vals,← overwrite val]
    cases f <;> rfl
  have hit := List.getElem?_eq_getElem lt
  have get := HayateRustUllbcUsedLoads.borrowed st im hit
  have resp : response codec p read s (method f) 44 after [row] =
      some (⟨.pointer (x.component m) (some x.rows[m].length),[]⟩,s) := by
    cases f <;> change (HayateRustUllbcVectors.borrowed after (x.component m)).map _ = _ <;>
      rw [get] <;> rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran args resp
    (changed := after) rfl
  unfold Advanced
  rw [heap,pos]
  cases f <;> refine ⟨rfl,.right ⟨⟨⟨?_,fr.src,fr.used,rfl⟩,fr.seen,fr.prev,fr.checked,
    fr.iter,fr.row,fr.number,fr.elem,fr.active,fr.pass⟩,fr.matchRoot⟩ rfl hit⟩
  all_goals
    intro q
    refine Eq.trans ?_ (im q)
    cases q <;> rfl

theorem current (st : Stored f x base) (fr : Alias x base mem n e m)
    (val : mem (.localSlot 61) = .bits n) (lhs : x.rows[m]? = some as₀)
    (lt : n < x.rows.length) (old : mem (.localSlot 50) = .pointer (x.component m) (some as₀.length))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 48 mem s r) :
    Advanced f x base n 48 r := by
  let row := Datum.pointer (x.component n) none
  let mid := replace (replace mem (.localSlot 61) (.bits n)) (.localSlot 3)
    (.pointer x.vptr (some x.rows.length))
  let after := edit mid [(60,row),(59,row),(59,.vacant)]
  have im : Mirror base after := by
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl
  have args : moves (method f) 48 mem = some (request (method f) 48 [row],after) := by
    conv => lhs; rw [← overwrite fr.vals,← overwrite val]
    cases f <;> rfl
  have hit := List.getElem?_eq_getElem lt
  have get := HayateRustUllbcUsedLoads.borrowed st im hit
  have resp : response codec p read s (method f) 48 after [row] =
      some (⟨.pointer (x.component n) (some x.rows[n].length),[]⟩,s) := by
    cases f <;> change (HayateRustUllbcVectors.borrowed after (x.component n)).map _ = _ <;>
      rw [get] <;> rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran args resp
    (changed := after) rfl
  unfold Advanced
  rw [heap,pos]
  cases f <;> refine ⟨rfl,.equal ⟨⟨⟨?_,fr.src,fr.used,rfl⟩,fr.seen,fr.prev,fr.checked,
    fr.iter,fr.row,fr.number,fr.elem,fr.active,fr.pass⟩,fr.matchRoot⟩ rfl lhs hit old⟩
  all_goals
    intro q
    refine Eq.trans ?_ (im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedRows
