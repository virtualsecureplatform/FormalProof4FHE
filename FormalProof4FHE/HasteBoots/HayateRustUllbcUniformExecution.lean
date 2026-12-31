module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcUniformCompare

@[expose] public section
/-!
# Recover all context equalities from a successful translated run
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcUniformExecution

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

open HayateRustUllbcUniformReject (Accept)

theorem advance (safe : SafeDrop cleanup) (st : Stored f x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem n (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) j mem s r)
    (ok : Agrees f x ∨ Accept (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup f r.pc r.heap r.state) :
    Advanced f x base n j r := by
  cases start with
  | init fr zero => subst n; exact HayateRustUllbcUniformBorrow.anchor st fr fixed ran
  | first fr zero val => subst n; exact HayateRustUllbcUniformResults.map_anchor fr val ran
  | converted fr zero val => subst n; exact HayateRustUllbcUniformResults.try_anchor fr val ran
  | branch fr zero val => subst n; exact HayateRustUllbcUniformResults.test_anchor fr val ran
  | checked fr zero val => subst n; exact HayateRustUllbcUniformResults.anchor_ok fr val ran
  | gather fr zero =>
    subst n
    cases f
    · exact HayateRustUllbcUniformCollect.select0 st fr ran
    exact HayateRustUllbcUniformCollect.final_iter st fr ran
  | picked main fr zero ix =>
    subst f n
    exact HayateRustUllbcUniformCollect.select1 st fr ix ran
  | six main fr zero ix =>
    subst f n
    exact HayateRustUllbcUniformCollect.select2 st fr ix ran
  | seven main fr zero ix =>
    subst f n
    exact HayateRustUllbcUniformCollect.select3 st fr ix ran
  | eight main fr zero ix =>
    subst f n
    exact HayateRustUllbcUniformCollect.main_iter st fr ix ran
  | iter fr zero ready =>
    subst n
    exact HayateRustUllbcUniformCollect.begin_loop fr ready ran
  | loop fr => exact HayateRustUllbcUniformIterator.step_range fr ran
  | more fr val => exact HayateRustUllbcUniformIterator.found fr val ran
  | empty val stop all => exact HayateRustUllbcUniformIterator.drained val stop all ran
  | drop stop all => exact HayateRustUllbcUniformIterator.cleared stop all ran
  | exit _ all => exact HayateRustUllbcUniformIterator.finish all ran
  | item fr val => exact HayateRustUllbcUniformBorrow.item fr val fixed ran
  | received fr val => exact HayateRustUllbcUniformResults.map_item fr val ran
  | mapped₁ fr val => exact HayateRustUllbcUniformResults.try_item fr val ran
  | branch₁ fr val => exact HayateRustUllbcUniformResults.test_item fr val ran
  | test fr val => exact HayateRustUllbcUniformCompare.compare fr val ran
  | decide fr val neq => exact HayateRustUllbcUniformCompare.choose safe fr val neq ran ok
  | same fr val eq => exact HayateRustUllbcUniformCompare.extend fr eq val ran
  | back fr => exact HayateRustUllbcUniformCompare.repeat_loop fr ran

theorem step_frame (safe : SafeDrop cleanup) (st : Stored f x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (all : Agrees f x)
    (start : Phase f x base mem n (some j))
    (hit : source (method f) j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) bb mem s = some r) :
    Advanced f x base n j r := by
  refine advance safe st fixed start (depth := depth) (s := s) ?_ (.inl all)
  rw [Ran,raw,hit]
  exact ran

theorem finished (safe : SafeDrop cleanup) (st : Stored f x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (start : Phase f x base mem n pc)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) gas pc mem s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = result f ∧ Agrees f x := by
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

theorem uniform (safe : SafeDrop cleanup) (st : Stored f x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel f x base)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup (method f) gas (some 0) (enter (method f) base x.args) s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = result f ∧ Agrees f x :=
  finished safe st fixed (first _ _ _) ok good

theorem exported (slot : post (.localSlot 0) = result f) :
    reply (method f) mem vs post = some ⟨result f,[]⟩ := by
  rw [reply_iff,slot]
  cases f <;> exact ⟨rfl,.nil⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcUniformExecution
