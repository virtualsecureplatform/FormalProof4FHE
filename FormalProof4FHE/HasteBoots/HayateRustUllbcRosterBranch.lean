module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRosterState

@[expose] public section
/-!
# Follow only the successful child branch and return to the range
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRosterBranch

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

open HayateRustUllbcRosterFrame
variable {f : Kind} {x : Batch} {e : Entry}
open HayateRustUllbcRosterState

theorem branch (fr : Pending f x base mem n e)
    (val : mem (.localSlot (resultSlot f)) = answerOf f e.result)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 14 mem s r) :
    Advanced f x base n 14 r := by
  let m := movedHeap f 14 (replace mem (.localSlot (resultSlot f)) (answerOf f e.result))
  have moved : moves (method f) 14 mem =
      some (request (method f) 14 [answerOf f e.result],m) := by
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  have got : response codec p read s (method f) 14 m [answerOf f e.result] =
      some (⟨tested f e.result,[]⟩,s) := by
    cases f <;> rfl
  obtain ⟨heap,pos,_⟩ := assigned_result (by cases f <;> decide +kernel)
    ran moved got (changed := m) rfl
  unfold Advanced
  rw [heap,pos]
  cases f <;> refine ⟨rfl,Phase.branch ⟨⟨⟨?_⟩,fr.seen,fr.iter,fr.row⟩,fr.pointer,fr.dst⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem success (fr : Pending f x base mem n e)
    (val : mem (.localSlot (flowSlot f)) = tested f e.result)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 15 mem s r) :
    Advanced f x base n 15 r := by
  let m := replace mem (.localSlot (flowSlot f)) (tested f e.result)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 15) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.checked ⟨⟨⟨?_⟩,fr.seen,fr.iter,fr.row⟩,fr.pointer,fr.dst⟩ rfl⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem clean (fr : Loop f x base mem (n+1))
    (val : mem (.localSlot (flowSlot f)) = tested f e.result)
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 19 mem s r) :
    Advanced f x base n 19 r := by
  let m := replace mem (.localSlot (flowSlot f)) (tested f e.result)
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 19) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    conv => lhs; rw [← overwrite val]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.clean ⟨⟨?_⟩,fr.seen,fr.iter,fr.le⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

theorem again (fr : Loop f x base mem (n+1))
    (ran : Ran codec full eval p orders read env cleanup fuel depth (method f) 21 mem s r) :
    Advanced f x base n 21 r := by
  let m := mem
  let h := handler (libraryAt codec full eval p orders read env) cleanup fuel depth
  let b := block h cleanup (method f) (raw (method f) 21) m s
  have ex : r = b.getD ⟨none,mem,s,none⟩ := by
    apply Option.some.inj
    rw [← ran]
    cases f <;> rfl
  rw [ex]
  cases f <;> refine ⟨rfl,Phase.loop ⟨⟨?_⟩,fr.seen,fr.iter,fr.le⟩⟩
  all_goals
    intro q
    refine Eq.trans ?_ (fr.im q)
    cases q <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRosterBranch
