module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedReset

@[expose] public section
/-!
# Fixed-width digest execution at arbitrary fuel and depth
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedExecution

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
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
open HayateRustUllbcFixedBorrows (stack_moves vec_moves fast slow cleared)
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
/-- Every successful normal step is covered. The result includes
    the exact receipt at all four monitored hash calls. -/
theorem advance (safe : SafeDrop cleanup) (sel : Selected i)
    (same : Encoded codec i base a buf) (start : Frame base a buf read (some j) mem)
    (ran : Ran codec eval p orders read env cleanup fuel depth i j mem s r) :
    Advanced base a buf read i j r := by
  cases start with
  | start h => exact HayateRustUllbcFixedSetup.create sel h ran
  | init h => exact HayateRustUllbcFixedSetup.config sel h ran
  | config h five => exact HayateRustUllbcFixedSetup.configure sel h five ran
  | encode h four => exact HayateRustUllbcFixedStack.write_stack sel same h four ran
  | branch h => exact HayateRustUllbcFixedPrefix.test sel h ran
  | «prefix» h => exact HayateRustUllbcFixedPrefix.index sel h ran
  | error h => exact HayateRustUllbcFixedDestructors.fallback sel h ran
  | slice h fits borrow bytes =>
    exact HayateRustUllbcFixedAbsorb.from_stack sel h fits borrow bytes ran
  | retry h error => exact HayateRustUllbcFixedVector.retry sel same h error ran
  | fast got three six => exact HayateRustUllbcFixedDestructors.free_result sel got three six ran
  | unwrap got three res => exact HayateRustUllbcFixedVector.unwrap sel got three res ran
  | freed got three => exact HayateRustUllbcFixedReset.joined sel (.inl rfl) got three ran
  | vector got three vec => exact HayateRustUllbcFixedVector.deref sel got three vec ran
  | reset got three => exact HayateRustUllbcFixedReset.reset sel got three ran
  | borrow got three vec owner bytes =>
    exact HayateRustUllbcFixedAbsorb.from_vec sel got three vec owner bytes ran
  | drop got zero => exact HayateRustUllbcFixedReset.cleanup_hash safe sel got zero ran
  | slow got three vec =>
    exact HayateRustUllbcFixedDestructors.free_vector sel got three vec ran
  | released got three => exact HayateRustUllbcFixedReset.joined sel (.inr rfl) got three ran
  | last got zero => exact HayateRustUllbcFixedReset.result sel got zero ran

theorem step_frame (safe : SafeDrop cleanup) (sel : Selected i)
    (same : Encoded codec i base a buf) (start : Frame base a buf read (some j) mem)
    (hit : source i j = some bb)
    (ran : block (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      cleanup i bb mem s = some r) :
    Advanced base a buf read i j r := by
  apply advance safe sel same start (eval := eval) (p := p) (orders := orders)
    (env := env) (fuel := fuel) (depth := depth) (s := s)
  rw [Ran,raw,hit]
  exact ran
theorem finished (safe : SafeDrop cleanup) (sel : Selected i)
    (same : Encoded codec i base a buf) (start : Frame base a buf read pc mem)
    (ok : run (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      cleanup i gas pc mem s = some (post,s')) :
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
      exact ih (step_frame safe sel same start hit ran).1 tail

/-- At arbitrary budgets, the digest in slot zero is SHAKE of the
    bytes selected by the executed encoder calls on the input tuple. -/
theorem returned (safe : SafeDrop cleanup) (sel : Selected i)
    (same : Encoded codec i base a buf)
    (ok : run (handler (libraryAt codec eval p orders read env) cleanup fuel depth)
      cleanup i gas (some 0) (enter i base [.pointer a none]) s = some (post,s')) :
    ∃ msg, Captured buf msg ∧ post (.localSlot 0) = digest (read .shake msg) := by
  have last := finished safe sel same (HayateRustUllbcFixedResponses.initial sel) ok
  cases last with
  | done got zero => exact ⟨_,got,zero⟩
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedExecution
