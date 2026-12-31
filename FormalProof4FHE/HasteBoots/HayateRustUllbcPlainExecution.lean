module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcPlainReset

@[expose] public section
/-!
# Identify the returned digest for any successful ordinary WHIR hash execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcPlainExecution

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
open HayateRustUllbcPlainFrame (method Frame Advanced Written Retry afterMoves marked)
theorem initial :
    Frame base a buf read (some 0) (enter method base [.pointer a none]) := by
  refine .start ⟨visible (mirror method base _),?_⟩
  have arity : [Datum.pointer a none].length = (sourceBody method).arity := rfl
  exact HayateRustUllbcMirror.argument (k := 0) (v := .pointer a none) arity rfl

theorem advance (safe : SafeDrop cleanup)
    (same : Encoded codec method base a buf) (start : Frame base a buf read (some j) mem)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    Advanced base a buf read j r := by
  cases start with
  | start h => exact HayateRustUllbcPlainSetup.create h ran
  | init h => exact HayateRustUllbcPlainSetup.config h ran
  | config h five six nine => exact HayateRustUllbcPlainSetup.write_stack same h five six nine ran
  | branch h => exact HayateRustUllbcPlainPrefix.test h ran
  | «prefix» h => exact HayateRustUllbcPlainPrefix.index h ran
  | error h => exact HayateRustUllbcPlainDestructors.fallback h ran
  | slice h fits borrow bytes =>
    exact HayateRustUllbcPlainAbsorb.from_stack h fits borrow bytes ran
  | retry h error => exact HayateRustUllbcPlainVector.retry h error ran
  | again h error input cfg => exact HayateRustUllbcPlainVector.vector same h error input cfg ran
  | fast got three four => exact HayateRustUllbcPlainDestructors.free_result got three four ran
  | unwrap got three res => exact HayateRustUllbcPlainVector.unwrap got three res ran
  | freed got three => exact HayateRustUllbcPlainReset.joined (.inl rfl) got three ran
  | vector got three vec => exact HayateRustUllbcPlainVector.deref got three vec ran
  | reset got three => exact HayateRustUllbcPlainReset.reset got three ran
  | borrow got three vec owner bytes =>
    exact HayateRustUllbcPlainAbsorb.from_vec got three vec owner bytes ran
  | drop got zero => exact HayateRustUllbcPlainReset.cleanup_hash safe got zero ran
  | slow got three vec =>
    exact HayateRustUllbcPlainDestructors.free_vector got three vec ran
  | released got three => exact HayateRustUllbcPlainReset.joined (.inr rfl) got three ran
  | last got zero => exact HayateRustUllbcPlainReset.result got zero ran

theorem step_frame (safe : SafeDrop cleanup)
    (same : Encoded codec method base a buf) (start : Frame base a buf read (some j) mem)
    (hit : source method j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method bb mem s = some r) :
    Advanced base a buf read j r := by
  apply advance safe same start (full := full) (eval := eval) (p := p) (orders := orders)
    (env := env) (fuel := fuel) (depth := depth) (s := s)
  rw [Ran,raw,hit]
  exact ran
theorem finished (safe : SafeDrop cleanup)
    (same : Encoded codec method base a buf) (start : Frame base a buf read pc mem)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas pc mem s = some (post,s')) :
    Frame base a buf read none post := by
  induction gas generalizing pc mem s with
  | zero =>
    cases pc <;> cases ok
    exact start
  | succ gas ih =>
    cases pc with
    | none => cases ok; exact start
    | some j =>
      rw [run] at ok
      obtain ⟨bb,hit,ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨r,ran,tail⟩ := Option.bind_eq_some_iff.mp ok
      exact ih (step_frame safe same start hit ran).1 tail

/-- At arbitrary budgets, the digest in slot zero is SHAKE of the
    bytes selected by the executed encoder calls on the input tuple. -/
theorem returned (safe : SafeDrop cleanup)
    (same : Encoded codec method base a buf)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base [.pointer a none]) s = some (post,s')) :
    ∃ msg, Captured buf msg ∧ post (.localSlot 0) = digest (read .shake msg) := by
  have last := finished safe same initial ok
  cases last with
  | done got zero => exact ⟨_,got,zero⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcPlainExecution
