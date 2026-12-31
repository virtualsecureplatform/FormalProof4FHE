module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootStable

@[expose] public section
/-!
# Reconstruct slice metadata before the six bounds checks
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootMetadata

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
def metadata (src ty dst : Nat) : Phase :=
  ⟨[],.localStep (.assign (.slot dst 827)
    (.use (.copy (.metadata (.slot src ty) 827)) false))⟩

theorem load_meta {src ty dst len₀ : Nat}
    (ptr₀ : mem (.localSlot src) = .pointer a (some len₀))
    (ran : tick svc mem (metadata src ty dst) = some post) :
    post (.localSlot dst) = .bits len₀ := by
  change step mem (.assign (.slot dst 827)
    (.use (.copy (.metadata (.slot src ty) 827)) false)) = _ at ran
  have rd : HayateRustUllbcHeap.read mem (.metadata (.slot src ty) 827) = some (.bits len₀) := by
    change ((mem (.localSlot src)).present.bind _) = _
    rw [ptr₀]
    rfl
  rw [step,HayateRustUllbcRvalue.assign,HayateRustUllbcRvalue.evaluate,
    HayateRustUllbcMove.take,HayateRustUllbcHeap.operand,rd] at ran
  cases ran
  simp [replace]

def metaSites (j k : Nat) :=
  j = 10 ∧ k = 3 ∨
  j = 13 ∧ k = 7 ∨
  j = 14 ∧ k = 7 ∨
  j = 15 ∧ k = 4 ∨
  j = 16 ∧ k = 4 ∨
  j = 21 ∧ k = 3

def wordAt (x : Batch) (j k : Nat) : Nat :=
  match j,k with
  | 5,6 | 21,3 => x.cs.length
  | 10,3 => x.ts.length
  | 13,7 | 14,7 => x.slots.length
  | 15,4 | 16,4 => x.counts.length
  | _,_ => 0

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootMetadata
