module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterStart
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterRange
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterBorrow
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterBranch
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterAppend

@[expose] public section
/-!
# Execute all three context collectors on arbitrary slices
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterExecution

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

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}
open HayateRustUllbcRosterState

theorem advance (st : Stored f x base)
    (children : Children (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem n (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) j mem s r) :
    Advanced f x base n j r := by
  cases start with
  | init im src zero => subst n; exact HayateRustUllbcRosterStart.measure im src ran
  | measured im src zero count => subst n; exact HayateRustUllbcRosterStart.allocate st im src count ran
  | allocated im src zero empty => subst n; exact HayateRustUllbcRosterStart.iterator im src empty ran
  | range im zero empty iter => subst n; exact HayateRustUllbcRosterStart.initial im empty iter ran
  | loop fr => exact HayateRustUllbcRosterRange.step_range fr ran
  | someIndex fr idx => exact HayateRustUllbcRosterRange.next_row fr idx ran
  | noIndex seen idx done => exact HayateRustUllbcRosterRange.stop seen idx done ran
  | returning seen done => exact HayateRustUllbcRosterRange.returned seen done ran
  | chosen fr idx => exact HayateRustUllbcRosterBorrow.receive st fr idx children ran
  | received fr ret => exact HayateRustUllbcRosterBranch.branch fr ret ran
  | branch fr val => exact HayateRustUllbcRosterBranch.success fr val ran
  | checked fr val => exact HayateRustUllbcRosterAppend.append st fr val ran
  | pushed fr val => exact HayateRustUllbcRosterBranch.clean fr val ran
  | clean fr => exact HayateRustUllbcRosterBranch.again fr ran

theorem step_frame (st : Stored f x base)
    (children : Children (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem n (some j))
    (hit : source (method f) j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) bb mem s = some r) :
    Advanced f x base n j r := by
  apply advance st children start (depth := depth) (s := s)
  rw [Ran,raw,hit]
  exact ran

theorem finished (st : Stored f x base)
    (children : Children (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem n pc)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) gas pc mem s = some (post,s')) :
    post (.localSlot 0) = output f x := by
  induction gas generalizing pc mem s n with
  | zero =>
    cases pc <;> cases ok
    cases start
    assumption
  | succ gas ih =>
    cases pc with
    | none => cases ok; cases start; assumption
    | some j =>
      rw [run] at ok
      obtain ⟨bb,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r,ran,tail⟩ := Option.bind_eq_some_iff.mp ok
      exact ih (step_frame st children start hit ran).2 tail

/-- The three bodies preserve the order of the borrowed slice. For both
    oracle specializations, every returned reference is the original root
    paired with the context computed at that position. -/
theorem returned (st : Stored f x base)
    (children : Children (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) gas (some 0) (enter (method f) base x.args) s = some (post,s')) :
    post (.localSlot 0) = output f x :=
  finished st children (first f x base) ok

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterExecution
