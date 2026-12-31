module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBulkLive

@[expose] public section
/-!
# Recorded Boolean, assertion and switch registers agree with the source exits
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBulkGuards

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
open HayateRustUllbcExit (asserted readBits success)
open HayateRustUllbcBindFrame (equal equal_eq)
open HayateRustUllbcRootLoads (preserve less less_eq)
open HayateRustUllbcBulkServices
open HayateRustUllbcFixedServices (fixed)
open HayateRustUllbcStatic (image)
open TranscriptFrame (littleEndian)
variable {cb : Nat}
open HayateRustUllbcBulkFrame (Scalar gold Row Group method serializeWords Stored Frame Loop)
variable {x : Group} {row : Row}
open HayateRustUllbcBulkLoads (load_context load_callback load_rows load_row load_vals)
open HayateRustUllbcForwardFrames (pop_flag)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcMove (take)
open HayateRustUllbcRvalue (assign evaluate)
open HayateRustUllbcBulkConfig (Header)
open HayateRustUllbcHashState (decode bytes_iff)
open HayateRustUllbcBulkHeader (Writing)
open HayateRustUllbcBulkNext (More Done item)
open HayateRustUllbcBulkIndirect (indirect)
open HayateRustUllbcBulkBorrow (current)
open HayateRustUllbcFixedResponses (local_write)
open HayateRustUllbcBulkView (bytePtr Mapped)
variable {state : S}
open HayateRustUllbcBulkSingle (Pick)
open HayateRustUllbcBulkConfig (Selected)
open HayateRustUllbcBulkReserve (ReadyIter)
open HayateRustUllbcBulkForward (Child)
open HayateRustUllbcBulkExecution (output bytesOf)
open HayateRustUllbcParameterFrame (Recorded)
variable {f : List Scalar → Output}
open HayateRustUllbcBulkStage (At Reached Advanced target nextIndex route mode marked live)
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcCapture (collect Write)
open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcBranchReads (Agrees)
variable {last : Heap} {reg tags : HayateRustMir.Register} {e : End} {svc : Service}
    {writes : List Write} {ph : Phase} {ps : List Phase} {rhs : HayateRustMir.Rhs}
open HayateRustUllbcRootStable (stable preserve_prefix)
open HayateRustUllbcRootMetadata (metadata load_meta)
open HayateRustUllbcBulkControl (located)

open HayateRustUllbcLeafTests (matches_slot)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcCapture (capture Segment captured)
open HayateRustUllbcExit (choose)

def Required (x : Group) (n j : Nat) (reg tags : HayateRustMir.Register) : Prop :=
  match j with
  | 2 => tags 4 = if x.rows.length = 1 then 1 else 0
  | 3 => reg 12 = 1
  | 18 => tags 21 = 1
  | 46 => tags 47 = if n < x.rows.length then 1 else 0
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

theorem agree {seg : Segment} (hit : source method bb.number = some bb) (here : bb.number ∈ route)
    (ran : capture svc cleanup method bb mem = some seg)
    (dest : seg.next = target x n bb.number)
    (ready : Required x n bb.number reg tags) :
    Agrees method (beforeExit method bb seg.last) reg tags bb.exit := by
  have go := (captured ran).2
  rcases located hit here with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    try first | trivial | (intro bad; contradiction)
  · have term : (raw method 2).exit = .bool (.move (.slot 4 2098)) 3 4 := rfl
    rw [term] at go ⊢
    refine bool_reg (b := decide (x.rows.length = 1)) (d := 4) (by decide) rfl go ?_ ?_
    · change seg.next = some (if x.rows.length = 1 then 3 else 4) at dest
      simpa only [decide_eq_true_eq] using dest
    change tags 4 = if x.rows.length = 1 then 1 else 0 at ready
    rw [ready]
    by_cases q : x.rows.length = 1 <;> simp [q]
  · have term : (raw method 3).exit = .check (.move (.slot 12 2098)) true
        (.bounds (.move (.slot 13 827)) (.copy (.slot 12 827))) 6 5 := rfl
    rw [term] at go ⊢
    exact matches_slot (read_slot (d := 12) rfl (asserted go).2) (tags := reg) ready
  · have term : (raw method 18).exit = .switchInt (.move (.slot 21 2140)) [(1,19)] 20 := rfl
    rw [term,leave] at go
    obtain ⟨⟨v,m⟩,read,eq⟩ := Option.bind_eq_some_iff.mp go
    have pc₀ : some (choose v 20 [(1,19)]) = some 19 :=
      (Prod.mk.inj (Option.some.inj eq)).1.trans dest
    have hv : v = 1 := by
      by_contra bad
      rw [choose,ite_eq_right bad,choose] at pc₀
      contradiction
    subst v
    rw [term,Agrees]
    exact matches_slot (read_slot (d := 21) rfl read) (tags := tags) ready
  have term : (raw method 46).exit =
      .switchInt (.move (.slot 47 2140)) [(0,49),(1,50)] 41 := rfl
  rw [term,leave] at go
  obtain ⟨⟨v,m⟩,read,eq⟩ := Option.bind_eq_some_iff.mp go
  have pc₀ : some (choose v 41 [(0,49),(1,50)]) =
      some (if n < x.rows.length then 50 else 49) :=
    (Prod.mk.inj (Option.some.inj eq)).1.trans dest
  change tags 47 = if n < x.rows.length then 1 else 0 at ready
  have hv : tags 47 = v := by
    rw [choose,choose,choose] at pc₀
    rw [ready]
    split_ifs at pc₀ ⊢ <;> first | contradiction | omega
  rw [term,Agrees]
  exact matches_slot (read_slot (d := 47) rfl read) (tags := tags) hv

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBulkGuards
