module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyColumns
public import FormalProof4FHE.HasteBoots.HayateRustUllbcKeyReceiver

@[expose] public section
/-!
# Success fixes both the context equality and the exact list of columns
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcKeyExecution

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


open HayateRustUllbcKeyServices (columns shifted_columns)
open HayateRustUllbcKeyFrame
variable {x : Input} {f : Side}
open HayateRustUllbcKeyState

open HayateRustUllbcKeyServices (install)
open HayateRustUllbcKeyReject (Accept)

theorem advance (st : Stored f x base)
    (fixed : Child (libraryAt codec full eval p orders read (install env)) cleanup fuel x base)
    (start : Phase f x base mem (some j))
    (ran : Ran codec full eval p orders read (install env) cleanup fuel depth (method f) j mem s r)
    (ok : x.expected = x.context ∨ Accept (handler (libraryAt codec full eval p orders read (install env))
      cleanup fuel depth) cleanup f r.pc r.heap r.state) :
    Advanced f x base j r := by
  cases start with
  | init fr => exact HayateRustUllbcKeyContext.anchor fr fixed ran
  | received fr val => exact HayateRustUllbcKeyContext.map_anchor fr val ran
  | converted fr val => exact HayateRustUllbcKeyContext.try_anchor fr val ran
  | branch fr val => exact HayateRustUllbcKeyContext.test_anchor fr val ran
  | checked fr val => exact HayateRustUllbcKeyCompare.compare st fr val ran
  | decide fr val neq => exact HayateRustUllbcKeyCompare.choose fr val neq ran ok
  | same fr val eq => exact HayateRustUllbcKeyCompare.extend fr eq val ran
  | ready fr eq => exact HayateRustUllbcKeyColumns.narrow fr st eq ran
  | slice arg roots eq => exact HayateRustUllbcKeyColumns.build arg roots eq ran
  | batched val eq => exact HayateRustUllbcKeyColumns.finish val eq ran

theorem step_frame (st : Stored f x base)
    (fixed : Child (libraryAt codec full eval p orders read (install env)) cleanup fuel x base)
    (all : x.expected = x.context)
    (start : Phase f x base mem (some j))
    (hit : source (method f) j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read (install env)) cleanup fuel depth)
      cleanup (method f) bb mem s = some r) :
    Advanced f x base j r := by
  refine advance st fixed start (depth := depth) (s := s) ?_ (.inl all)
  rw [Ran,raw,hit]
  exact ran

theorem finished (st : Stored f x base)
    (fixed : Child (libraryAt codec full eval p orders read (install env)) cleanup fuel x base)
    (start : Phase f x base mem pc)
    (ok : run (handler (libraryAt codec full eval p orders read (install env)) cleanup fuel depth)
      cleanup (method f) gas pc mem s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = packed f (x.batch f) ∧ x.expected = x.context := by
  induction gas generalizing pc mem s with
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
      have ran : Ran codec full eval p orders read (install env) cleanup fuel depth (method f) j mem s r := by
        rw [Ran,raw,hit]
        exact one
      have adv := advance st fixed start ran (.inr ⟨gas,post,s',tail,good⟩)
      exact ih adv.2 tail

theorem validate (st : Stored f x base)
    (fixed : Child (libraryAt codec full eval p orders read (install env)) cleanup fuel x base)
    (ok : run (handler (libraryAt codec full eval p orders read (install env)) cleanup fuel depth)
      cleanup (method f) gas (some 0) (enter (method f) base x.args) s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = packed f (x.batch f) ∧ x.expected = x.context :=
  finished st fixed (start _ _ _) ok good

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcKeyExecution
