module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootProgress

@[expose] public section
/-!
# Project every successful Rust commitment scan onto all indexed roots
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootExecution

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
set_option maxHeartbeats 2000000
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
variable {n₀ d₀ : Nat} {bytes words : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {tree expected dg : Output}
open HayateRustUllbcRootFrame (method commitment Batch element acc result Stored Frame Cursor Active)
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
variable {x : Batch}
open HayateRustUllbcRootLoads (load_root load_tree load_index load_count load_context preserve less lower upper)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcRootSelect (treePtr Pick Choice)
open HayateRustUllbcRootIndex (Index Count)

open HayateRustUllbcRootChild (Called child)
open HayateRustUllbcRootMoves (values)
open HayateRustUllbcRootBound (Bound Checked)
open HayateRustUllbcRootCompare (Compared)
open HayateRustUllbcRootPush (Added)
open HayateRustUllbcRootTest (Test)
open HayateRustUllbcRootRows (Compute Inputs Row Prefix extend binder Binders step_row)
variable {f : Compute}
open HayateRustUllbcRootStage (At nextIndex Reached)
variable {state : S}

theorem reached (safe : SafeDrop cleanup) (ok : Stored x base)
    (bind : Binders (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (start : Reached x f base mem n pc)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas pc mem s = some (post,state)) :
    ∃ m, Reached x f base post m none := by
  induction gas generalizing n pc mem s with
  | zero => cases pc <;> cases ran; exact ⟨_,start⟩
  | succ gas ih =>
    cases pc with
    | none => cases ran; exact ⟨_,start⟩
    | some j =>
      obtain ⟨_,r,hit,step,tail⟩ := HayateRustUllbcDriver.split ran
      have moved : Ran codec full eval p orders read env cleanup fuel depth method j mem s r :=
        by unfold Ran raw; rw [hit]; exact step
      exact ih (HayateRustUllbcRootProgress.progress safe ok bind start moved) tail

/-- No relation between the four slice lengths is assumed. Successful execution
    supplies a tree, index, and count at every position of the returned vector. -/
theorem scan (safe : SafeDrop cleanup) (ok : Stored x base)
    (bind : Binders (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (ran : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base x.args) s = some (post,state))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = result x.cs ∧ Prefix x f x.cs.length := by
  obtain ⟨m,end₀⟩ := reached safe ok bind (HayateRustUllbcRootStage.begin₀ _ _ _) ran
  exact HayateRustUllbcRootStage.complete end₀ good

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootExecution
