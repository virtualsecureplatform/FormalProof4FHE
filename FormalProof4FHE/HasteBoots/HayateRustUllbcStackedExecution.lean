module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcStackedFinish

@[expose] public section
/-!
# Successful executions hash the represented stacked context
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcStackedExecution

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
open HayateRustUllbcStackedFrame
variable {x : Input}

theorem advance (safe : SafeDrop cleanup) (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel base x z)
    (start : Phase x base z read mem (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    Advanced x base z read j r := by
  cases start with
  | init a => exact HayateRustUllbcStackedBorrow.receive st a fixed ran
  | received a val => exact HayateRustUllbcStackedSuccess.mapped_ok a val ran
  | mapped a val => exact HayateRustUllbcStackedSuccess.flow a val ran
  | branched a val => exact HayateRustUllbcStackedSuccess.success_edge a val ran
  | passed a val => exact HayateRustUllbcStackedSuccess.extract a val ran
  | ready a two => exact HayateRustUllbcStackedPrefix.create a two ran
  | new a two h => exact HayateRustUllbcStackedPrefix.label a two h ran
  | tagged a two h => exact HayateRustUllbcStackedPrefix.digest_view a two h ran
  | borrowed a two h r v => exact HayateRustUllbcStackedPrefix.digest_bytes a two h r v ran
  | chained a h => exact HayateRustUllbcStackedDimensions.read_vars st a h ran
  | count a h r v => exact HayateRustUllbcStackedFinish.absorb_vars a h r v ran
  | sized a h => exact HayateRustUllbcStackedDimensions.read_width st a h ran
  | width h r v => exact HayateRustUllbcStackedFinish.absorb_width h r v ran
  | full h => exact HayateRustUllbcStackedFinish.finish h ran
  | reset out => exact HayateRustUllbcStackedFinish.release safe out ran
  | dropped out => exact HayateRustUllbcStackedFinish.returned out ran

theorem step_frame (safe : SafeDrop cleanup)
    (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel base x z) (start : Phase x base z read mem (some j))
    (hit : source method j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method bb mem s = some r) :
    Advanced x base z read j r := by
  apply advance safe st fixed start (full := full) (eval := eval) (p := p) (orders := orders)
    (env := env) (fuel := fuel) (depth := depth) (s := s)
  rw [Ran,raw,hit]
  exact ran

theorem finished (safe : SafeDrop cleanup)
    (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel base x z) (start : Phase x base z read mem pc)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas pc mem s = some (post,s')) :
    Phase x base z read post none := by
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
      exact ih (step_frame safe st fixed start hit ran).2.1 tail

/-- For any finite budget, a return commits to the matrix child output
    and to the two dimensions stored in the same stacked object. -/
theorem returned (safe : SafeDrop cleanup) (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel base x z)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base x.args) s = some (post,s')) :
    post (.localSlot 0) = mapped (result read z x) := by
  have last := finished safe st fixed (.init (first x)) ok
  cases last with
  | done zero => exact zero

theorem exported (slot : post (.localSlot 0) = mapped z) :
    reply method mem vs post = some ⟨mapped z,[]⟩ := by
  rw [reply_iff,slot]
  refine ⟨?_,.nil⟩
  change (mapped z).present = some (value push (mapped z))
  simp only [mapped,value,map_eq,List.map_cons,List.map_nil,relocated]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcStackedExecution
