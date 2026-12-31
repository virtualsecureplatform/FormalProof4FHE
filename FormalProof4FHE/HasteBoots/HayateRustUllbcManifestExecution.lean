module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcManifestBorrow

@[expose] public section
/-!
# Recover the complete parent manifest from a successful execution
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcManifestExecution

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

open HayateRustUllbcManifestFrame
variable {x : Input}

theorem mapped (val : mem (.localSlot 2) = collected ds)
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 10 mem s r) :
    Advanced x base ds 10 r := by
  let m := replace mem (.localSlot 2) (collected ds)
  let f := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block f cleanup method (raw method 10) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    rfl
  rw [ex]
  exact ⟨rfl,.mapped rfl⟩

theorem last (val : mem (.localSlot 0) = returned ds)
    (ran : block h cleanup method (raw method 12) mem s = some r) :
    Advanced x base ds 12 r := by
  rw [← overwrite val] at ran
  cases ran
  exact ⟨rfl,.done rfl⟩

theorem advance (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel x base ds)
    (start : Phase x base mem ds (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    Advanced x base ds j r := by
  cases start with
  | init alive => exact HayateRustUllbcManifestDirect.initial st alive ran
  | six fr ix => exact HayateRustUllbcManifestArray.index0 st fr ix ran
  | seven fr ix => exact HayateRustUllbcManifestArray.index1 st fr ix ran
  | eight fr ix => exact HayateRustUllbcManifestArray.index2 st fr ix ran
  | nine fr ix => exact HayateRustUllbcManifestBorrow.receive st fr ix fixed ran
  | received val => exact mapped val ran
  | mapped val => exact last val ran

theorem step_frame (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel x base ds)
    (start : Phase x base mem ds (some j))
    (hit : source method j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method bb mem s = some r) :
    Advanced x base ds j r := by
  apply advance st fixed start (depth := depth) (s := s)
  rw [Ran,raw,hit]
  exact ran

theorem finished (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel x base ds)
    (start : Phase x base mem ds pc)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas pc mem s = some (post,s')) :
    post (.localSlot 0) = returned ds := by
  induction gas generalizing pc mem s with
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
      exact ih (step_frame st fixed start hit ran).2 tail

theorem collected_all (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel x base ds)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base x.args) s = some (post,s')) :
    post (.localSlot 0) = returned ds :=
  finished st fixed (.init (first _ _)) ok

theorem exported (val : post (.localSlot 0) = returned ds) :
    reply method mem vs post = some ⟨returned ds,[]⟩ := by
  rw [reply_iff,val]
  refine ⟨?_,.nil⟩
  change (returned ds).present = some (value push (returned ds))
  simp only [returned,vectorOf,value,map_eq,List.map_cons,List.map_nil,List.map_map]
  have same : value push ∘ digest = digest := funext fun d => relocated push d
  rw [same]
  rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcManifestExecution
