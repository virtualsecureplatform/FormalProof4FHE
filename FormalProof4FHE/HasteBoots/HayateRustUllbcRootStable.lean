module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootExecution
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafWords
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindReads

@[expose] public section
/-!
# Identify borrowed slices before each live metadata load
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootStable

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
open HayateRustUllbcSchedule (clear release)
open HayateRustUllbcSlotEffects (instruction)

def stable (d : Nat) (ph : Phase) : Bool :=
  !(d ∈ ph.dead) && match ph.action with
    | .localStep st => HayateRustUllbcSlotEffects.check d st
    | .inspect _ | .emit => true
    | _ => false

theorem unchanged (mem : Heap) {ds : List Nat} (sep : d ∉ ds) :
    clear mem ds (.localSlot d) = mem (.localSlot d) := by
  induction ds generalizing mem with
  | nil => rfl
  | cons k ks ih =>
    simp only [List.mem_cons,not_or] at sep
    have result := ih (release mem k) sep.2
    exact result.trans (by simp [release,replace,sep.1])

theorem preserve_tick (ok : stable d ph = true) (ran : tick svc mem ph = some out) :
    out (.localSlot d) = mem (.localSlot d) := by
  obtain ⟨dead,action⟩ := Bool.and_eq_true_iff.mp ok
  have kept := unchanged mem (d := d) (ds := ph.dead) (by simpa using dead)
  unfold tick at ran
  cases a₀ : ph.action <;> rw [a₀] at ran action
  · exact (instruction action ran).trans kept
  · cases ran; exact kept
  · contradiction
  · cases ran; exact kept

theorem preserve_prefix (ok : ps.all (stable d) = true)
    (ran : ps.foldlM (tick svc) mem = some out) : out (.localSlot d) = mem (.localSlot d) := by
  induction ps generalizing mem with
  | nil => cases ran; rfl
  | cons head tail ih =>
    rw [List.foldlM_cons] at ran
    obtain ⟨cur,first,rest⟩ := Option.bind_eq_some_iff.mp ran
    rw [List.all_cons] at ok
    obtain ⟨safe,more⟩ := Bool.and_eq_true_iff.mp ok
    exact (ih more rest).trans (preserve_tick safe first)

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootStable
