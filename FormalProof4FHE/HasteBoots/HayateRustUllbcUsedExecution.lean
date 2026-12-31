module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUsedAlias

@[expose] public section
/-!
# Successful selection certifies the masks, contexts, alias data and exact return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUsedExecution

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

theorem advance (safe : SafeDrop cleanup) (st : Stored f x base)
    (fixed : Children (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem n (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) j mem s r)
    (ok : Valid x ∨ Accept f (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup r.pc r.heap r.state) :
    Advanced f x base n j r := by
  cases start with
  | init fr endPos => subst n; exact HayateRustUllbcUsedInit.initial fr ran
  | empty fr endPos vec => subst n; exact HayateRustUllbcUsedInit.begin_iter fr vec ran
  | slice fr val endPos => subst n; exact HayateRustUllbcUsedInit.enumerate fr val ran
  | number fr val endPos => subst n; exact HayateRustUllbcUsedInit.take_iter fr val ran
  | iter fr val endPos => subst n; exact HayateRustUllbcUsedInit.loop fr val ran
  | loop fr => exact HayateRustUllbcUsedIter.iterate fr ran
  | more fr val => exact HayateRustUllbcUsedIter.next fr val ran
  | stop fr val endPos => subst n; exact HayateRustUllbcUsedIter.stop fr val ran
  | len fr endPos => subst n; exact HayateRustUllbcUsedLength.measure fr ran
  | test fr val endPos => subst n; exact HayateRustUllbcUsedExit.test safe st fr val ran ok
  | exit fr endPos all => subst n; exact HayateRustUllbcUsedExit.finish fr all ran
  | row fr val => exact HayateRustUllbcUsedBounds.checked_mask st fr val ran
  | mask fr val lt => exact HayateRustUllbcUsedMask.branch st fr val lt ran
  | unused fr _ => exact HayateRustUllbcUsedMask.unused fr ran
  | item fr => exact HayateRustUllbcUsedBorrow.receive st fr fixed ran
  | received fr val => exact HayateRustUllbcUsedFlow.step21 fr val ran
  | mapped₁ fr val => exact HayateRustUllbcUsedFlow.step23 fr val ran
  | branch fr val => exact HayateRustUllbcUsedFlow.step25 fr val ran
  | checked fr val => exact HayateRustUllbcUsedFlow.step26 fr val ran
  | compare fr => exact HayateRustUllbcUsedFlow.split_base fr ran
  | first fr miss => exact HayateRustUllbcUsedFlow.start fr miss ran
  | prior fr hit => exact HayateRustUllbcUsedCompare.compare fr hit ran
  | different fr val hit => exact HayateRustUllbcUsedCompare.choose safe fr val hit ran ok
  | same fr => exact HayateRustUllbcUsedCompare.continue_loop fr ran
  | search fr => exact HayateRustUllbcUsedReferences.borrow st fr ran
  | call fr val ptr₀ => exact HayateRustUllbcUsedSearch.call st fr val ptr₀ ran
  | decide fr val => exact HayateRustUllbcUsedPush.decide_next fr val ran
  | push fr miss => exact HayateRustUllbcUsedPush.append st fr miss ran
  | pushed fr good => exact HayateRustUllbcUsedMask.pushed fr good ran
  | «alias» fr val => exact HayateRustUllbcUsedBounds.checked_old st fr val ran
  | left fr val lt => exact HayateRustUllbcUsedRows.previous st fr val lt ran
  | right fr val lhs => exact HayateRustUllbcUsedAlias.bounds st fr val lhs ran
  | thisRow fr val lhs lt old => exact HayateRustUllbcUsedRows.current st fr val lhs lt old ran
  | equal fr val lhs rhs old => exact HayateRustUllbcUsedAlias.check st fr val lhs rhs old ran
  | answer fr val lhs rhs => exact HayateRustUllbcUsedAlias.same safe fr val lhs rhs ran ok
  | good fr ok => exact HayateRustUllbcUsedMask.same fr ok ran
  | back fr _ => exact HayateRustUllbcUsedMask.back fr ran

theorem step_frame (safe : SafeDrop cleanup) (st : Stored f x base)
    (fixed : Children (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (all : Valid x)
    (start : Phase f x base mem n (some j))
    (hit : source (method f) j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) bb mem s = some r) :
    Advanced f x base n j r := by
  refine advance safe st fixed start (depth := depth) (s := s) ?_ (.inl all)
  rw [Ran,raw,hit]
  exact ran

theorem finished (safe : SafeDrop cleanup) (st : Stored f x base)
    (fixed : Children (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem n pc)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) gas pc mem s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = packed x.indices ∧ Valid x := by
  induction gas generalizing pc mem s n with
  | zero =>
    cases pc <;> cases ok
    cases start
    exact ⟨by assumption,by assumption⟩
  | succ gas ih =>
    cases pc with
    | none =>
      cases ok
      cases start
      exact ⟨by assumption,by assumption⟩
    | some j =>
      rw [run] at ok
      obtain ⟨bb,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r,one,tail⟩ := Option.bind_eq_some_iff.mp ok
      have ran : Ran codec full eval p orders read env cleanup fuel depth (method f) j mem s r := by
        rw [Ran,raw,hit]
        exact one
      have adv := advance safe st fixed start ran (.inr ⟨gas,post,s',tail,good⟩)
      exact ih adv.2 tail

theorem valid (safe : SafeDrop cleanup) (st : Stored f x base)
    (fixed : Children (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) gas (some 0) (enter (method f) base x.args) s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = packed x.indices ∧ Valid x :=
  finished safe st fixed (start _ _ _) ok good

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUsedExecution
