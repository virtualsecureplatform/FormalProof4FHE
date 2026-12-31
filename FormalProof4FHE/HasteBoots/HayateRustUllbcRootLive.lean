module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootMatch

@[expose] public section
/-!
# All eight machine-word observations agree with the running verifier
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootLive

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
def watches (j k : Nat) := (j = 5 ∧ k = 6) ∨ (j = 22 ∧ k = 6) ∨ metaSites j k

theorem value (ok : Stored x base) (all₀ : Prefix x f x.cs.length)
    (hit : source method bb.number = some bb)
    (stage : At x f base mem n (some bb.number))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method bb.number mem s r)
    (prior : ((phases method bb).take k).foldlM (tick svc) mem = some cur)
    (ticked : tick svc cur ph = some post)
    (phase : (phases method bb)[k]? = some ph)
    (tail : collect svc ((phases method bb).drop (k+1)) post = some (writes,last))
    (go : leave cleanup (checked method) (beforeExit method bb last) bb.exit = some (pc,r.heap))
    (pos : (instructions method bb)[k]? = some (.put d rhs))
    (loc : watches bb.number k) :
    tagOrBits (post (.localSlot d)) = some (wordAt x bb.number k) := by
  rcases loc with ⟨eq,rfl⟩|⟨eq,rfl⟩|slot
  · rw [eq] at hit
    have located : source method 5 = some (raw method 5) := rfl
    cases located.symm.trans hit
    have here : (instructions method (raw method 5))[6]? = some (.put 14 .any) := rfl
    cases here.symm.trans pos
    have nil : (phases method (raw method 5)).drop 7 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap,HayateRustUllbcRootMatch.measured stage ran]
    rfl
  · rw [eq] at hit
    have located : source method 22 = some (raw method 22) := rfl
    cases located.symm.trans hit
    have here : (instructions method (raw method 22))[6]? = some (.put 46 .any) := rfl
    cases here.symm.trans pos
    have nil : (phases method (raw method 22)).drop 7 = [] := rfl
    rw [nil] at tail
    cases tail
    have heap : post = r.heap := (Prod.mk.inj (Option.some.inj go)).2
    rw [heap,HayateRustUllbcRootMatch.compared ok all₀ stage ran]
    rfl
  exact HayateRustUllbcRootCaptured.read_meta hit stage prior ticked phase pos slot

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootLive
