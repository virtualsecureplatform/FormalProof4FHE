module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootLive
public import FormalProof4FHE.HasteBoots.HayateRustUllbcLeafTests

@[expose] public section
/-!
# Determine the control flow for every successful root check
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootFlow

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
def route : List Nat := [0,2,4,5,7,10,11,12,13,14,15,16,17,18,19,20,21,22,23,25,27]

def target (x : Batch) (n : Nat) : Nat → Option Nat
  | 0 => some 2
  | 2 => some 4
  | 4 => some 5
  | 5 => some 7
  | 7 => some (if n < x.cs.length then 10 else 11)
  | 10 => some 12
  | 12 => some (if x.lift then 13 else 14)
  | 13 => some 15
  | 14 => some 16
  | 15 => some 17
  | 16 => some 18
  | 17 => some 19
  | 18 => some 20
  | 19 => some 21
  | 20 => some 21
  | 21 => some 22
  | 22 => some 23
  | 23 => some 25
  | 25 => some 27
  | 27 => some 5
  | _ => none

def Live : Option Nat → Prop
  | some j => j ∈ route
  | none => True

theorem stays (live : j ∈ route) : Live (target x n j) := by
  simp only [route,List.mem_cons,List.not_mem_nil,or_false] at live
  rcases live with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [target] <;>
    (try split) <;> simp [Live,route]

theorem located (hit : source method bb.number = some bb) (live : bb.number ∈ route) :
    bb = raw method 0 ∨
    bb = raw method 2 ∨
    bb = raw method 4 ∨
    bb = raw method 5 ∨
    bb = raw method 7 ∨
    bb = raw method 10 ∨
    bb = raw method 11 ∨
    bb = raw method 12 ∨
    bb = raw method 13 ∨
    bb = raw method 14 ∨
    bb = raw method 15 ∨
    bb = raw method 16 ∨
    bb = raw method 17 ∨
    bb = raw method 18 ∨
    bb = raw method 19 ∨
    bb = raw method 20 ∨
    bb = raw method 21 ∨
    bb = raw method 22 ∨
    bb = raw method 23 ∨
    bb = raw method 25 ∨
    bb = raw method 27 := by
  have h := List.mem_map_of_mem (f := source method) live
  rw [hit] at h
  have eq : route.map (source method) =
      [raw method 0,
        raw method 2,
        raw method 4,
        raw method 5,
        raw method 7,
        raw method 10,
        raw method 11,
        raw method 12,
        raw method 13,
        raw method 14,
        raw method 15,
        raw method 16,
        raw method 17,
        raw method 18,
        raw method 19,
        raw method 20,
        raw method 21,
        raw method 22,
        raw method 23,
        raw method 25,
        raw method 27].map some := rfl
  rw [eq] at h
  simpa only [List.map_cons,List.map_nil,List.mem_cons,Option.some.injEq,
    List.not_mem_nil,or_false] using h

theorem test (ok : Stored x base) (fr : Test x base mem n)
    (ran : block h cleanup method (raw method 7) mem s = some r) :
    r.pc = target x n 7 := by
  rcases HayateRustUllbcRootTest.test ok fr ran with ⟨pos,act⟩|⟨pos,eq,_⟩
  · rw [target,ite_eq_left act.live,pos]
  rw [target,eq,ite_eq_right (Nat.lt_irrefl _),pos]

theorem good (all₀ : Prefix x f x.cs.length)
    (stage : At x f base mem n (some 23))
    (ran : block h cleanup method (raw method 23) mem s = some r) : r.pc = some 25 := by
  cases stage with
  | compared row got fr =>
    rcases HayateRustUllbcRootCompare.choose fr ran with ⟨pos,_⟩|⟨_,bad⟩
    · exact pos
    exact (bad (HayateRustUllbcRootMatch.same all₀ fr.live row got)).elim

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootFlow
