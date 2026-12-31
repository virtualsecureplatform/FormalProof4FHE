module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedSearch

@[expose] public section
/-!
# Keep the earlier representative or append the first occurrence
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedPush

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

theorem decide_next (fr : Searching x base mem n e)
    (val : mem (.localSlot 40) = pick (x.previous n))
    (ran : block h cleanup (method f) (raw (method f) 41) mem s = some r) :
    Advanced f x base n 41 r := by
  rw [← overwrite val] at ran
  cases same : x.previous n with
  | none =>
    rw [same] at ran
    cases f <;> cases ran <;> refine ⟨(ite_eq_left same).symm,.push
      ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked,fr.iter,fr.row,fr.number,
        fr.elem,fr.active,fr.pass⟩ same⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  | some j =>
    rw [same] at ran
    have ne : x.previous n ≠ none := by rw [same]; simp
    cases f <;> cases ran <;> refine ⟨(ite_eq_right ne).symm,.alias
      ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked,fr.iter,fr.row,fr.number,
        fr.elem,fr.active,fr.pass⟩,same⟩ rfl⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl

theorem append (st : Stored f x base) (fr : Searching x base mem n e) (miss : x.previous n = none)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 43 mem s r) :
    Advanced f x base n 43 r := by
  let m := edit (replace mem (.localSlot 15) (.bits n))
    [(45,.vacant),(43,.vacant),(40,.vacant),(67,.vacant),(68,.vacant),(68,ptr 4),
     (69,.vacant),(69,.bits n),(68,.vacant),(69,.vacant)]
  have args : moves (method f) 43 mem = some (request (method f) 43 [ptr 4,.bits n],m) := by
    conv => lhs; rw [← overwrite fr.number]
    cases f <;> rfl
  have read₀ : (rootAt 4).load m = some (bits (x.reps n)) := by
    change (mem (.localSlot 4)).present = _
    rw [fr.seen]
    rfl
  have room := pushable st fr.row
  have items₀ : items m (rootAt 4) = some ((x.reps n).map Datum.bits) := by
    rw [items,read₀]
    simp only [bits,Option.bind_eq_bind,Option.bind_some,List.length_map,
      ite_eq_left (Nat.lt_of_succ_lt room)]
  let answer := HayateRustUllbcVectors.update ((x.reps n).map Datum.bits ++ [.bits n])
  have resp : response codec p read s (method f) 43 m [ptr 4,.bits n] = some (answer,s) := by
    have ok : (HayateRustUllbcVectors.eval m .push [.pointer (rootAt 4) none,.bits n]).map
        (fun x => (x,s)) = some (answer,s) := by
      rw [HayateRustUllbcVectors.eval,items₀]
      change (if ((x.reps n).map Datum.bits).length + 1 < 2^64
        then some answer else none).map _ = _
      rw [List.length_map,ite_eq_left room]
      rfl
    cases f <;> exact ok
  let v := Datum.vector ((x.reps n).map Datum.bits ++ [.bits n])
  have eff : effects m [ptr 4,.bits n] answer.changes = some (replace m (.localSlot 4) v) := rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel) ran args resp eff
  have same : v = bits (x.reps (n+1)) := by
    rw [fresh fr.active miss,bits,List.map_append]
    rfl
  have checked : Checked x n := by
    refine ⟨e,true,fr.row,fr.active,fun _ => ⟨fr.pass,?_⟩⟩
    intro j eq
    rw [miss] at eq
    contradiction
  unfold Advanced
  rw [heap,pos]
  cases f <;> refine ⟨rfl,.pushed ⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,same,fr.prev,
    extend fr.checked checked⟩,fr.iter,bound fr.row⟩ checked⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedPush
