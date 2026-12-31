module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedModel

@[expose] public section
/-!
# Order and bounds for used rows and first-occurrence representatives
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedProperties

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

theorem zip_step {es : List Entry} {mask : List Bool}
    (src : es[n]? = some e) (bit : mask[n]? = some use) :
    (es.take (n+1)).zip mask = (es.take n).zip mask ++ [(e,use)] := by
  induction n generalizing es mask with
  | zero =>
    cases es <;> cases mask <;> try contradiction
    cases src
    cases bit
    rfl
  | succ n ih =>
    cases es <;> cases mask <;> try contradiction
    simp only [List.take_succ_cons,List.zip_cons_cons,ih src bit,List.cons_append]

theorem step_chosen (src : x.columns.rows[n]? = some e) (mask : x.used[n]? = some use) :
    x.chosen (n+1) = x.chosen n ++ if use then [e] else [] := by
  rw [Data.chosen,Data.chosen,zip_step src mask,List.filter_append,List.map_append]
  cases use <;> rfl

theorem skip (src : x.columns.rows[n]? = some e) (mask : x.used[n]? = some false) :
    x.anchor (n+1) = x.anchor n ∧ x.reps (n+1) = x.reps n := by
  simp [Data.anchor,step_chosen src mask,Data.reps,mask]

theorem more (src : x.columns.rows[n]? = some e) (mask : x.used[n]? = some true)
    (pass : Compared x n e) : x.anchor (n+1) = some e.result := by
  unfold Data.anchor
  rw [step_chosen src mask]
  unfold Compared Data.anchor at pass
  cases h : x.chosen n with
  | nil => rfl
  | cons hd tl =>
    rw [h] at pass
    exact congrArg some (pass hd.result rfl)

theorem found (mask : x.used[n]? = some true) (hit : x.previous n = some j) :
    x.reps (n+1) = x.reps n := by
  unfold Data.previous at hit
  simp [Data.reps,mask,hit]

theorem fresh (mask : x.used[n]? = some true) (miss : x.previous n = none) :
    x.reps (n+1) = x.reps n ++ [n] := by
  unfold Data.previous at miss
  simp [Data.reps,mask,miss]

theorem count (x : Data) (n : Nat) : (x.reps n).length ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [Data.reps]
    split
    · rw [List.length_append]
      exact Nat.add_le_add_right ih 1
    omega

theorem earlier (h : j ∈ x.reps n) : j < n := by
  induction n with
  | zero => simp [Data.reps] at h
  | succ n ih =>
    rw [Data.reps] at h
    split at h
    · rcases List.mem_append.mp h with old | last
      · exact Nat.lt_succ_of_lt (ih old)
      rw [List.mem_singleton.mp last]
      exact Nat.lt_succ_self _
    exact Nat.lt_succ_of_lt (ih h)

theorem lookup_valid (ok : Valid x) (src : x.columns.rows[n]? = some e) :
    ∃ b, x.used[n]? = some b ∧ (b = true → Compared x n e ∧
      ∀ j, x.previous n = some j → EqualRows x j n) := by
  obtain ⟨e',b,hit,mask,h⟩ := ok.2 n (List.getElem?_eq_some_iff.mp src).choose
  cases hit.symm.trans src
  exact ⟨b,mask,h⟩

theorem checked_valid (ok : Valid x) (src : x.columns.rows[n]? = some e)
    (mask : x.used[n]? = some true) :
    Compared x n e ∧ ∀ j, x.previous n = some j → EqualRows x j n := by
  obtain ⟨b,hit,h⟩ := lookup_valid ok src
  exact h (Option.some.inj (hit.symm.trans mask))

theorem finish (lt : n ≤ x.size) (done : x.columns.rows[n]? = none) :
    n = x.size := Nat.le_antisymm lt (List.getElem?_eq_none_iff.mp done)

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedProperties
