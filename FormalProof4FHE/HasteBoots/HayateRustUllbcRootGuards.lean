module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcRootDestination

@[expose] public section
/-!
# Read the same register as the executed assertion, branch or return
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcRootGuards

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
open HayateRustUllbcLeafTests (matches_slot)
open HayateRustUllbcBranchReads (read_slot return_tag)
open HayateRustUllbcCapture (capture Segment captured)

def Required (x : Batch) (n j : Nat) (reg tags : HayateRustMir.Register) : Prop :=
  match j with
  | 7 => tags 12 = if n < x.cs.length then 1 else 0
  | 10 => reg 19 = 1
  | 11 => tags 0 = 0
  | 12 => tags 21 = x.lift.toNat
  | 13 => reg 27 = 1
  | 14 => reg 37 = 1
  | 15 => reg 31 = 1
  | 16 => reg 41 = 1
  | 21 => reg 45 = 1
  | 23 => tags 46 = 0
  | _ => True

theorem bool_reg {test : Operand} {b : Bool} (sep : i ≠ j) (direct : test.direct = some d)
    (go : leave cleanup (checked method) mem (.bool test i j) = some (pc,out))
    (dest : pc = some (if b then i else j)) (tag : tags d = b.toNat) :
    Agrees method mem reg tags (.bool test i j) := by
  rw [Agrees,direct]
  rcases branch go with ⟨read,pos⟩|⟨read,pos⟩
  · cases b with
    | false => exact matches_slot (read_slot direct read) tag
    | true => exact (sep (Option.some.inj (dest.symm.trans pos))).elim
  cases b with
  | false => exact (sep (Option.some.inj (pos.symm.trans dest))).elim
  | true => exact matches_slot (read_slot direct read) tag

theorem agree {seg : Segment} (hit : source method bb.number = some bb) (live : bb.number ∈ route)
    (ran : capture svc cleanup method bb mem = some seg)
    (dest : seg.next = target x n bb.number)
    (ready : Required x n bb.number reg tags) :
    Agrees method (beforeExit method bb seg.last) reg tags bb.exit := by
  have go := (captured ran).2
  rcases located hit live with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> try trivial
  · have term : (raw method 7).exit = .bool (.move (.slot 12 2098)) 10 11 := rfl
    rw [term] at go ⊢
    refine bool_reg (b := decide (n < x.cs.length)) (d := 12) (by decide) rfl go ?_ ?_
    · change seg.next = some (if n < x.cs.length then 10 else 11) at dest
      simpa only [decide_eq_true_eq] using dest
    change tags 12 = if n < x.cs.length then 1 else 0 at ready
    rw [ready]
    by_cases q : n < x.cs.length <;> simp [q]
  · have term : (raw method 10).exit = .check (.move (.slot 19 2098)) true
        (.bounds (.move (.slot 20 827)) (.copy (.slot 19 827))) 12 6 := rfl
    rw [term] at go
    exact matches_slot (read_slot (d := 19) rfl (asserted go).2) (tags := reg) ready
  · intro _ val value
    have got : (beforeExit method (raw method 11) seg.last (.localSlot 0)).tag = some 0 :=
      return_tag (cleanup := cleanup) (pc := seg.next) (out := seg.out) go
    exact Eq.trans (show tags 0 = 0 from ready) (Option.some.inj (got.symm.trans value))
  · have term : (raw method 12).exit = .bool (.move (.slot 21 2098)) 13 14 := rfl
    rw [term] at go ⊢
    exact bool_reg (b := x.lift) (d := 21) (by decide) rfl go dest ready
  · have term : (raw method 13).exit = .check (.move (.slot 27 2098)) true
        (.bounds (.move (.slot 28 827)) (.copy (.slot 27 827))) 15 6 := rfl
    rw [term] at go
    exact matches_slot (read_slot (d := 27) rfl (asserted go).2) (tags := reg) ready
  · have term : (raw method 14).exit = .check (.move (.slot 37 2098)) true
        (.bounds (.move (.slot 38 827)) (.copy (.slot 37 827))) 16 6 := rfl
    rw [term] at go
    exact matches_slot (read_slot (d := 37) rfl (asserted go).2) (tags := reg) ready
  · have term : (raw method 15).exit = .check (.move (.slot 31 2098)) true
        (.bounds (.move (.slot 32 827)) (.copy (.slot 31 827))) 17 6 := rfl
    rw [term] at go
    exact matches_slot (read_slot (d := 31) rfl (asserted go).2) (tags := reg) ready
  · have term : (raw method 16).exit = .check (.move (.slot 41 2098)) true
        (.bounds (.move (.slot 42 827)) (.copy (.slot 41 827))) 18 6 := rfl
    rw [term] at go
    exact matches_slot (read_slot (d := 41) rfl (asserted go).2) (tags := reg) ready
  · have term : (raw method 21).exit = .check (.move (.slot 45 2098)) true
        (.bounds (.move (.slot 46 827)) (.copy (.slot 45 827))) 22 6 := rfl
    rw [term] at go
    exact matches_slot (read_slot (d := 45) rfl (asserted go).2) (tags := reg) ready
  · have term : (raw method 23).exit = .bool (.move (.slot 46 2098)) 24 25 := rfl
    rw [term] at go ⊢
    exact bool_reg (b := false) (d := 46) (by decide) rfl go dest ready

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcRootGuards
