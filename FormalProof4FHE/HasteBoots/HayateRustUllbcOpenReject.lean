module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenVote

@[expose] public section
/-!
# Show that every rejected extension opening constructs the error variant
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenReject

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
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}

theorem missing
    (ran : block h cleanup method (raw method 2) mem s = some r) :
    r.pc = none ∧ success (r.heap (.localSlot 0)) = false := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  rw [show (raw method 2).exit = .ret from rfl,leave] at go
  obtain ⟨_,_,eq₀⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj eq₀)
  rw [← heap]
  refine ⟨pc.symm,?_⟩
  change (step (edit mem [(9,.vacant)])
    (.assign (.slot 9 8007) (.use (.move (.field (.slot 8 65497) (.tuple 4) 0 8007)) true)) >>=
      [Step.assign (.slot 0 65481) (.aggregate (.data 1115 (some 1)) [(.move (.slot 9 8007))]),.dead 9,.dead 42,.dead 41,.dead 11,.dead 8,.dead 7,.dead 6,.dead 5,.dead 4,.dead 3,.dead 2,.dead 1].foldlM step) = some cur at body
  obtain ⟨mid,_,put⟩ := Option.bind_eq_some_iff.mp body
  cases val : mid (.localSlot 9) <;> rw [← overwrite val] at put <;> cases put <;> rfl

theorem count_mismatch
    (ran : block h cleanup method (raw method 7) mem s = some r) :
    r.pc = some 9 ∧ success (r.heap (.localSlot 0)) = false := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← heap]
  refine ⟨pc.symm,?_⟩
  change (step (edit mem [(15,.vacant),(13,.vacant),(17,.vacant)])
    (.assign (.slot 17 8007) (.use (.move (.field (.slot 8 65497) (.tuple 4) 1 8007)) true)) >>=
      [Step.assign (.slot 0 65481) (.aggregate (.data 1115 (some 1)) [(.move (.slot 17 8007))]),.dead 17,.dead 12].foldlM step) = some cur at body
  obtain ⟨mid,_,put⟩ := Option.bind_eq_some_iff.mp body
  cases val : mid (.localSlot 17) <;> rw [← overwrite val] at put <;> cases put <;> rfl

theorem incomplete
    (ran : block h cleanup method (raw method 27) mem s = some r) :
    r.pc = some 30 ∧ success (r.heap (.localSlot 0)) = false := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← heap]
  refine ⟨pc.symm,?_⟩
  change (step (edit mem [(48,.vacant),(47,.vacant),(50,.vacant)])
    (.assign (.slot 50 8007) (.use (.move (.field (.slot 8 65497) (.tuple 4) 2 8007)) true)) >>=
      [Step.assign (.slot 0 65481) (.aggregate (.data 1115 (some 1)) [(.move (.slot 50 8007))]),.dead 50,.dead 46].foldlM step) = some cur at body
  obtain ⟨mid,_,put⟩ := Option.bind_eq_some_iff.mp body
  cases val : mid (.localSlot 50) <;> rw [← overwrite val] at put <;> cases put <;> rfl

theorem invalid
    (ran : block h cleanup method (raw method 37) mem s = some r) :
    r.pc = some 30 ∧ success (r.heap (.localSlot 0)) = false := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj go)
  rw [← heap]
  refine ⟨pc.symm,?_⟩
  change (step (edit mem [(59,.vacant),(55,.vacant),(54,.vacant),(53,.vacant),(52,.vacant),(60,.vacant),(58,.vacant),(56,.vacant),(61,.vacant)])
    (.assign (.slot 61 8007) (.use (.move (.field (.slot 8 65497) (.tuple 4) 3 8007)) true)) >>=
      [Step.assign (.slot 0 65481) (.aggregate (.data 1115 (some 1)) [(.move (.slot 61 8007))]),.dead 61,.dead 51].foldlM step) = some cur at body
  obtain ⟨mid,_,put⟩ := Option.bind_eq_some_iff.mp body
  cases val : mid (.localSlot 61) <;> rw [← overwrite val] at put <;> cases put <;> rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenReject
