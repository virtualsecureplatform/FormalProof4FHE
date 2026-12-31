module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootFlow

@[expose] public section
/-!
# Recover the actual successor including the mode and comparison branches
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootDestination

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
open HayateRustUllbcRootCompare (Compared)
open HayateRustUllbcRootPush (Added)
open HayateRustUllbcRootTest (Test)
open HayateRustUllbcRootRows (Compute Inputs Row Prefix extend binder Binders step_row)
variable {f : Compute}
open HayateRustUllbcRootStage (At nextIndex Reached)
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcCapture (collect Write)
open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcBranchReads (Agrees)
variable {last : Heap} {reg tags : HayateRustMir.Register} {e : End} {svc : Service}
    {writes : List Write} {ph : Phase} {ps : List Phase} {rhs : HayateRustMir.Rhs}
open HayateRustUllbcRootStable (stable preserve_prefix)
open HayateRustUllbcRootMetadata (metaSites metadata wordAt load_meta)
open HayateRustUllbcRootFlow (Live route located)
open HayateRustUllbcRootFlow (target)
theorem moves_to (ok : Stored x base) (all₀ : Prefix x f x.cs.length)
    (stage : At x f base mem n (some j)) (live : j ∈ route)
    (ran : block h cleanup method (raw method j) mem s = some r) :
    r.pc = target x n j := by
  obtain ⟨cur,out,_,_,go⟩ := completed ran
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · cases stage with
    | test fr => exact HayateRustUllbcRootFlow.test ok fr ran
  · have term : (raw method 10).exit = .check (.move (.slot 19 2098)) true
        (.bounds (.move (.slot 20 827)) (.copy (.slot 19 827))) 12 6 := rfl
    rw [term] at go
    exact (asserted go).1
  · cases stage with
    | exit fr eq =>
      subst n
      exact (HayateRustUllbcRootTest.finish fr ran).1
  · cases stage with
    | pick fr => exact (HayateRustUllbcRootSelect.choose fr ran).2
  · have term : (raw method 13).exit = .check (.move (.slot 27 2098)) true
        (.bounds (.move (.slot 28 827)) (.copy (.slot 27 827))) 15 6 := rfl
    rw [term] at go
    exact (asserted go).1
  · have term : (raw method 14).exit = .check (.move (.slot 37 2098)) true
        (.bounds (.move (.slot 38 827)) (.copy (.slot 37 827))) 16 6 := rfl
    rw [term] at go
    exact (asserted go).1
  · have term : (raw method 15).exit = .check (.move (.slot 31 2098)) true
        (.bounds (.move (.slot 32 827)) (.copy (.slot 31 827))) 17 6 := rfl
    rw [term] at go
    exact (asserted go).1
  · have term : (raw method 16).exit = .check (.move (.slot 41 2098)) true
        (.bounds (.move (.slot 42 827)) (.copy (.slot 41 827))) 18 6 := rfl
    rw [term] at go
    exact (asserted go).1
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · have term : (raw method 21).exit = .check (.move (.slot 45 2098)) true
        (.bounds (.move (.slot 46 827)) (.copy (.slot 45 827))) 22 6 := rfl
    rw [term] at go
    exact (asserted go).1
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · exact HayateRustUllbcRootFlow.good all₀ stage ran
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm
  · exact (Prod.mk.inj (Option.some.inj go)).1.symm

theorem along (safe : SafeDrop cleanup) (ok : Stored x base)
    (bind : Binders (libraryAt codec full eval p orders read env) cleanup fuel x base f)
    (all₀ : Prefix x f x.cs.length) (live : j ∈ route)
    (stage : Reached x f base mem n (some j))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method j mem s r) :
    r.pc = target x n j ∧ Live r.pc ∧ Reached x f base r.heap (nextIndex j n) r.pc := by
  have pos := moves_to ok all₀ stage.2 live ran
  exact ⟨pos,by rw [pos]; exact HayateRustUllbcRootFlow.stays live,
    HayateRustUllbcRootProgress.progress safe ok bind stage ran⟩

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootDestination
