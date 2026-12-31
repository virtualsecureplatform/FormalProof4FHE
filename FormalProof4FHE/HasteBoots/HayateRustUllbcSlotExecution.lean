module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotStart
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotRange
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotPrefix
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotFinish
public import FormalProof4FHE.HasteBoots.HayateRustUllbcSlotCommit

@[expose] public section
/-!
# Slot commitments for arbitrary successful executions and range lengths
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcSlotExecution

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

open HayateRustUllbcStackedServices (span)
open HayateRustUllbcSlotFrame
variable {x : Input}

theorem advance (st : Stored x base) (start : Phase x base read mem n (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    Advanced x base read n j r := by
  cases start with
  | init a count zero => subst n; exact HayateRustUllbcSlotStart.allocate st a count ran
  | allocated a count empty zero => subst n; exact HayateRustUllbcSlotStart.iterator a count empty ran
  | range a empty iter zero => subst n; exact HayateRustUllbcSlotStart.initial a empty iter ran
  | loop fr => exact HayateRustUllbcSlotRange.request_index fr ran
  | someIndex fr index => exact HayateRustUllbcSlotRange.continue_loop fr index ran
  | noIndex seen index done => exact HayateRustUllbcSlotRange.stop seen index done ran
  | returning seen done => exact HayateRustUllbcSlotCommit.returned seen done ran
  | chosen fr index => exact HayateRustUllbcSlotPrefix.create fr index ran
  | new fr index h => exact HayateRustUllbcSlotPrefix.label fr index h ran
  | tagged fr index h => exact HayateRustUllbcSlotPrefix.borrow fr index h ran
  | borrowed fr index h b v => exact HayateRustUllbcSlotPrefix.context fr st index h b v ran
  | chained fr index h => exact HayateRustUllbcSlotFinish.encode_index fr st index h ran
  | encoded fr h b v => exact HayateRustUllbcSlotFinish.update_index fr h b v ran
  | full fr h => exact HayateRustUllbcSlotFinish.finalize fr h ran
  | reset fr b h v => exact HayateRustUllbcSlotCommit.append st fr b h v ran
  | appended fr h => exact HayateRustUllbcSlotCommit.release fr h ran
  | dropped fr => exact HayateRustUllbcSlotCommit.again fr ran

theorem step_frame (st : Stored x base) (start : Phase x base read mem n (some j))
    (hit : source method j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method bb mem s = some r) :
    Advanced x base read n j r := by
  apply advance st start (full := full) (eval := eval) (p := p) (orders := orders)
    (env := env) (fuel := fuel) (depth := depth) (s := s)
  rw [Ran,raw,hit]
  exact ran

theorem finished (st : Stored x base) (start : Phase x base read mem n pc)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas pc mem s = some (post,s')) :
    post (.localSlot 0) = .vector (vector read x x.count) := by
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
      exact ih (step_frame st start hit ran).2.1 tail

/-- Arbitrary terminating executions return the full ordered vector, including
    the empty result at count zero. No cleanup or hash correctness premise is used. -/
theorem returned (st : Stored x base)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base x.args) s = some (post,s')) :
    post (.localSlot 0) = .vector (vector read x x.count) :=
  finished st (n := 0) (.init (first x) rfl rfl) ok

theorem relocated_vector (ds : List Output) :
    value push (.vector (ds.map wrap)) = .vector (ds.map wrap) := by
  rw [value,map_eq,List.map_map]
  congr 1

theorem exported (slot : post (.localSlot 0) = .vector (ds.map wrap)) :
    reply method mem vs post = some ⟨.vector (ds.map wrap),[]⟩ := by
  rw [reply_iff,slot]
  refine ⟨?_,.nil⟩
  change (Datum.vector _).present = some (value push (.vector (ds.map wrap)))
  rw [relocated_vector]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcSlotExecution
