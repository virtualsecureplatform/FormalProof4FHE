module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootMetadata

@[expose] public section
/-!
# Recover each slice length from its executed register write
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootCaptured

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
theorem captured {src ty dst len₀ : Nat}
    (ptr₀ : mem (.localSlot src) = .pointer a (some len₀))
    (safe : ((phases method bb).take k).all (stable src) = true)
    (prior : ((phases method bb).take k).foldlM (tick svc) mem = some cur)
    (ticked : tick svc cur ph = some post)
    (phase : (phases method bb)[k]? = some ph)
    (pos : (instructions method bb)[k]? = some (.put d rhs))
    (get : (phases method bb)[k]? = some (metadata src ty dst))
    (op : (instructions method bb)[k]? = some (.put dst .any)) :
    tagOrBits (post (.localSlot d)) = some len₀ := by
  cases get.symm.trans phase
  cases op.symm.trans pos
  rw [load_meta ((preserve_prefix safe prior).trans ptr₀) ticked]
  rfl

theorem read_meta (hit : source method bb.number = some bb)
    (stage : At x f base mem n (some bb.number))
    (prior : ((phases method bb).take k).foldlM (tick svc) mem = some cur)
    (ticked : tick svc cur ph = some post)
    (phase : (phases method bb)[k]? = some ph)
    (pos : (instructions method bb)[k]? = some (.put d rhs))
    (loc : metaSites bb.number k) :
    tagOrBits (post (.localSlot d)) = some (wordAt x bb.number k) := by
  rcases loc with ⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩|⟨j,rfl⟩
  · rw [j] at hit stage
    have eq : source method 10 = some (raw method 10) := rfl
    cases eq.symm.trans hit
    cases stage with
    | active fr =>
      exact captured (dst := 18) (ty := 55703) fr.ts (by decide +kernel)
        prior ticked phase pos rfl rfl
  · rw [j] at hit stage
    have eq : source method 13 = some (raw method 13) := rfl
    cases eq.symm.trans hit
    cases stage with
    | liftChoice _ fr =>
      exact captured (dst := 26) (ty := 55705) fr.ix (by decide +kernel)
        prior ticked phase pos rfl rfl
  · rw [j] at hit stage
    have eq : source method 14 = some (raw method 14) := rfl
    cases eq.symm.trans hit
    cases stage with
    | plainChoice _ fr =>
      exact captured (dst := 36) (ty := 55705) fr.ix (by decide +kernel)
        prior ticked phase pos rfl rfl
  · rw [j] at hit stage
    have eq : source method 15 = some (raw method 15) := rfl
    cases eq.symm.trans hit
    cases stage with
    | liftIndex _ fr =>
      exact captured (dst := 30) (ty := 73139) fr.sz (by decide +kernel)
        prior ticked phase pos rfl rfl
  · rw [j] at hit stage
    have eq : source method 16 = some (raw method 16) := rfl
    cases eq.symm.trans hit
    cases stage with
    | plainIndex _ fr =>
      exact captured (dst := 40) (ty := 73139) fr.sz (by decide +kernel)
        prior ticked phase pos rfl rfl
  · rw [j] at hit stage
    have eq : source method 21 = some (raw method 21) := rfl
    cases eq.symm.trans hit
    cases stage with
    | bound _ fr =>
      exact captured (dst := 44) (ty := 73138) fr.cs (by decide +kernel)
        prior ticked phase pos rfl rfl

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootCaptured
