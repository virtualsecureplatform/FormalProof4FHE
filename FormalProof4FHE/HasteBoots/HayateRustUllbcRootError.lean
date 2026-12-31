module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootCompare

@[expose] public section
/-!
# A mismatched root cannot pass through the drop and return path
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootError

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
theorem reject (safe : SafeDrop cleanup)
    (ran : block h cleanup method (raw method 24) mem s = some r) :
    r.pc = some 26 ∧ success (r.heap (.localSlot 0)) = false := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 24).exit = .drop (.slot 8 4687) 1129 26 8 := rfl
  rw [term,leave] at go
  obtain ⟨out,dropped,e⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj e)
  refine ⟨pc.symm,?_⟩
  rw [← heap,HayateRustUllbcGuardTail.dropped safe (by decide) dropped]
  cases val : mem (.localSlot 7) <;> rw [← overwrite val] at body <;> cases body <;> rfl

theorem rejected (bad : success (mem (.localSlot 0)) = false)
    (ran : block h cleanup method (raw method 26) mem s = some r) :
    r.pc = none ∧ success (r.heap (.localSlot 0)) = false := by
  obtain ⟨cur,out,body,called,go⟩ := completed ran
  have eq := (Prod.mk.inj (Option.some.inj called)).1
  subst out
  have term : (raw method 26).exit = .ret := rfl
  rw [term,leave] at go
  obtain ⟨_,_,e⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨pc,heap⟩ := Prod.mk.inj (Option.some.inj e)
  rw [← heap]
  cases body
  exact ⟨pc.symm,bad⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootError
