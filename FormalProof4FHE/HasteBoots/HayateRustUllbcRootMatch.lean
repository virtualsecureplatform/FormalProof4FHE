module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootCaptured

@[expose] public section
/-!
# Use completed rows to rule out a mismatching candidate at any earlier comparison
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootMatch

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
open HayateRustUllbcRootCompare (different)

theorem deterministic (one : Row x f n z) (two : Row x f n expected) : z = expected := by
  obtain ⟨tree,idx,size,i,rfl⟩ := one
  obtain ⟨tree',idx',size',i',rfl⟩ := two
  rw [Option.some.inj (i.treeAt.symm.trans i'.treeAt),
    Option.some.inj (i.slotAt.symm.trans i'.slotAt),
    Option.some.inj (i.sizeAt.symm.trans i'.sizeAt)]

theorem same (all₀ : Prefix x f x.cs.length) (live : n < x.cs.length)
    (row : Row x f n expected) (got : x.cs[n]? = some z) : expected = z := by
  obtain ⟨other,at₀,done⟩ := all₀ n live
  exact (deterministic row done).trans (Option.some.inj (at₀.symm.trans got))

theorem bit (all₀ : Prefix x f x.cs.length) (live : n < x.cs.length)
    (row : Row x f n expected) (got : x.cs[n]? = some z) :
    (different expected z).toNat = 0 := by
  simp [different,same all₀ live row got]

theorem measured (stage : At x f base mem n (some 5))
    (ran : block h cleanup method (raw method 5) mem s = some r) :
    r.heap (.localSlot 14) = .bits x.cs.length := by
  cases stage with
  | head fr => exact (HayateRustUllbcRootTest.measured fr ran).1.rhs

theorem compared (stored : Stored x base) (all₀ : Prefix x f x.cs.length)
    (stage : At x f base mem n (some 22))
    (ran : Ran codec full eval p orders read env cleanup fuel depth method 22 mem s r) :
    r.heap (.localSlot 46) = .bits 0 := by
  cases stage with
  | checked row fr =>
    obtain ⟨z,got,_⟩ := all₀ n fr.live
    have eq := (HayateRustUllbcRootCompare.compare stored fr got ran).1.flag₀
    rw [bit all₀ fr.live row got] at eq
    exact eq

theorem accepted (all₀ : Prefix x f x.cs.length) (stage : At x f base mem n (some 23)) :
    mem (.localSlot 46) = .bits 0 := by
  cases stage with
  | compared row got fr =>
    exact fr.flag₀.trans (congrArg Datum.bits (bit all₀ fr.live row got))

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootMatch
