module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryBorrow

@[expose] public section
/-!
# Derive the four geometry checks and successful context calls from acceptance
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryExecution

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


open HayateRustUllbcGeometryServices (dimensions dims validWidth defined short variablesFor
  ownedArray successDims badWidth enumerated someItem noItem pair)
open HayateRustUllbcGeometryFrame
variable {x : Input}
open HayateRustUllbcGeometryState

open HayateRustUllbcGeometryReject (Accept)

theorem advance (safe : SafeDrop cleanup) (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel x base)
    (start : Phase x base mem n (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r)
    (ok : Valid x ∨ Accept (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup r.pc r.heap r.state) :
    Advanced x base n j r := by
  cases start with
  | init fr zero => subst n; exact HayateRustUllbcGeometryStart.first st fr ran
  | width fr zero => subst n; exact HayateRustUllbcGeometryStart.config st fr ran ok
  | counts fr zero good val => subst n; exact HayateRustUllbcGeometryStart.branch fr good val ran
  | branch fr zero good val => subst n; exact HayateRustUllbcGeometryStart.tested_dims fr good val ran
  | tested₀ fr zero good val => subst n; exact HayateRustUllbcGeometryStart.extracted fr good val ran
  | gather fr zero good val => subst n; exact HayateRustUllbcGeometryIter.collect st fr good val ran
  | zip fr zero val counts => subst n; exact HayateRustUllbcGeometryIter.prepare14 fr val counts ran
  | number fr zero val => subst n; exact HayateRustUllbcGeometryIter.prepare16 fr val ran
  | iter fr zero val => subst n; exact HayateRustUllbcGeometryIter.prepare18 fr val ran
  | start fr zero val => subst n; exact HayateRustUllbcGeometryIter.prepare19 fr val ran
  | loop fr => exact HayateRustUllbcGeometryIter.iterate fr ran
  | more fr val => exact HayateRustUllbcGeometryIter.more fr val ran
  | empty val stop all => subst n; exact HayateRustUllbcGeometryIter.empty all val ran
  | drop stop all => subst n; exact HayateRustUllbcGeometryIter.cleared all ran
  | exit _ all => exact HayateRustUllbcGeometryIter.finish all ran
  | row fr val => exact HayateRustUllbcGeometryIter.unpack fr val ran
  | parity fr val => exact HayateRustUllbcGeometrySelect.parity fr val ran
  | even fr eq => exact HayateRustUllbcGeometrySelect.read28 st fr eq ran
  | odd fr ne => exact HayateRustUllbcGeometrySelect.read29 st fr ne ran
  | source fr val eq => exact HayateRustUllbcGeometryCompare.source_eq st fr val eq ran
  | helper fr val ne => exact HayateRustUllbcGeometryCompare.positive safe st fr val ne ran ok
  | decision fr val => exact HayateRustUllbcGeometryCompare.choice safe fr val ran ok
  | upper fr ne pos => exact HayateRustUllbcGeometrySelect.read33 st fr ne pos ran
  | vars fr wide => exact HayateRustUllbcGeometrySelect.read35 st fr wide ran
  | limit fr val ne pos => exact HayateRustUllbcGeometryCompare.helper_le st fr val ne pos ran
  | pending fr val => exact HayateRustUllbcGeometryCompare.join fr val ran
  | count fr val wide => exact HayateRustUllbcGeometryCompare.match_count safe st fr val wide ran ok
  | item fr valid => exact HayateRustUllbcGeometryBorrow.receive fr valid fixed ran
  | received fr val valid => exact HayateRustUllbcGeometryBorrow.check44 fr val valid ran
  | converted fr val valid => exact HayateRustUllbcGeometryBorrow.check46 fr val valid ran
  | flow fr val valid => exact HayateRustUllbcGeometryBorrow.check47 fr val valid ran
  | checked fr val valid => exact HayateRustUllbcGeometryBorrow.extend fr val valid ran
  | back fr _ => exact HayateRustUllbcGeometryBorrow.back fr ran

theorem step_frame (safe : SafeDrop cleanup) (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel x base)
    (all : Valid x)
    (start : Phase x base mem n (some j))
    (hit : source method j = some bb)
    (ran : block (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method bb mem s = some r) :
    Advanced x base n j r := by
  refine advance safe st fixed start (depth := depth) (s := s) ?_ (.inl all)
  rw [Ran,raw,hit]
  exact ran

theorem finished (safe : SafeDrop cleanup) (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel x base)
    (start : Phase x base mem n pc)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas pc mem s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = result ∧ Valid x := by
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
      have ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r := by
        rw [Ran,raw,hit]
        exact one
      have adv := advance safe st fixed start ran (.inr ⟨gas,post,s',tail,good⟩)
      exact ih adv.2 tail

theorem valid (safe : SafeDrop cleanup) (st : Stored x base)
    (fixed : Child (libraryAt codec full eval p orders read env) cleanup fuel x base)
    (ok : run (handler (libraryAt codec full eval p orders read env) cleanup fuel depth)
      cleanup method gas (some 0) (enter method base x.args) s = some (post,s'))
    (good : success (post (.localSlot 0)) = true) :
    post (.localSlot 0) = result ∧ Valid x :=
  finished safe st fixed (start _ _) ok good

theorem exported (slot : post (.localSlot 0) = result) :
    reply method mem vs post = some ⟨result,[]⟩ := by
  rw [reply_iff,slot]
  exact ⟨rfl,.nil⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcGeometryExecution
