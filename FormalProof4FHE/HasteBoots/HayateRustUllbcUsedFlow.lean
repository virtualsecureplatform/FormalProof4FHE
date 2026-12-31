module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedBorrow

@[expose] public section
/-!
# Installing the first successful context and continuing to later comparisons
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedFlow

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

theorem step21 (fr : Chosen x base mem n e)
    (val : mem (.localSlot 24) = answerOf (kind f) e.result)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 21 mem s r) :
    Advanced f x base n 21 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.mapped₁ ⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.row⟩,fr.number,fr.elem⟩,fr.active⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem step23 (fr : Chosen x base mem n e)
    (val : mem (.localSlot 23) = mapped e.result)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 23 mem s r) :
    Advanced f x base n 23 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.branch ⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.row⟩,fr.number,fr.elem⟩,fr.active⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem step25 (fr : Chosen x base mem n e)
    (val : mem (.localSlot 22) = branched e.result)
    (ran : block h cleanup (method f) (raw (method f) 25) mem s = some r) :
    Advanced f x base n 25 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.checked ⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.row⟩,fr.number,fr.elem⟩,fr.active⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem step26 (fr : Chosen x base mem n e)
    (val : mem (.localSlot 22) = branched e.result)
    (ran : block h cleanup (method f) (raw (method f) 26) mem s = some r) :
    Advanced f x base n 26 r := by
  rw [← overwrite val] at ran
  cases f <;> cases ran <;>
    refine ⟨rfl,.compare ⟨⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,fr.prev,fr.checked⟩,fr.iter,fr.row⟩,fr.number,fr.elem⟩,fr.active⟩,rfl⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem split_base (fr : Current x base mem n e)
    (ran : block h cleanup (method f) (raw (method f) 28) mem s = some r) :
    Advanced f x base n 28 r := by
  have prev := fr.prev
  rw [← overwrite prev] at ran
  cases hit : x.anchor n with
  | none =>
    rw [hit] at ran
    have eq : baseValue none = baseValue (x.anchor n) := by rw [hit]
    cases f <;> cases ran <;> refine ⟨(ite_eq_left hit).symm,.first
      ⟨⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,eq,fr.checked⟩,fr.iter,fr.row⟩,
        fr.number,fr.elem⟩,fr.active⟩,fr.context⟩ hit⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl
  | some z =>
    rw [hit] at ran
    have eq : baseValue (some z) = baseValue (x.anchor n) := by rw [hit]
    have ne : x.anchor n ≠ none := by rw [hit]; simp
    cases f <;> cases ran <;> refine ⟨(ite_eq_right ne).symm,.prior
      ⟨⟨⟨⟨⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,eq,fr.checked⟩,fr.iter,fr.row⟩,
        fr.number,fr.elem⟩,fr.active⟩,fr.context⟩ hit⟩
    all_goals
      intro q
      refine Eq.trans ?_ (fr.im q)
      cases q <;> rfl

theorem start (fr : Current x base mem n e) (miss : x.anchor n = none)
    (ran : block h cleanup (method f) (raw (method f) 32) mem s = some r) :
    Advanced f x base n 32 r := by
  have pass : Compared x n e := by
    intro z eq
    rw [miss] at eq
    contradiction
  have eq : baseValue (some e.result) = baseValue (x.anchor (n+1)) := by
    rw [more fr.row fr.active pass]
  rw [← overwrite fr.context] at ran
  cases f <;> cases ran <;> refine ⟨rfl,.search
    ⟨⟨?_,fr.src,fr.used,fr.vals⟩,fr.seen,eq,fr.checked,fr.iter,fr.row,fr.number,
      fr.elem,fr.active,pass⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedFlow
