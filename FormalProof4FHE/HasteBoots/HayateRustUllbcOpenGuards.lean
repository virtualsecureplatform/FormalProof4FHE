module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcOpenLive

@[expose] public section
/-!
# Prove agreement at the option, length, width, bounds and authentication exits
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcOpenGuards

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
set_option maxHeartbeats 3200000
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
variable {n₀ d₀ : Nat} {bytes : Bytes}
open HayateRustUllbcParameterServices (stringValue)
open HayateRustUllbcExit (branch)
open HayateRustUllbcForwardArguments (AtCall)
open HayateRustUllbcContextFrame (afterMoves)
open HayateRustUllbcDigestReturns (relocated)
open HayateRustUllbcForwardChoice (proceed)
variable {idx size : Nat} {expected dg : Output}

open HayateRustUllbcFixedDrops (Owned)
open HayateRustUllbcPathData (Tree path path_owned owned_value)
open HayateRustUllbcExit (success)
open HayateRustUllbcVectors (items)
variable {row : List Datum} {ds : List Output}
open HayateRustUllbcOpenFrame
variable {x : Packet} {f : Nat → Output}
open HayateRustUllbcOpenStage (Pre Prefix At Advanced Reached nextIndex leaves route)
open HayateRustUllbcOpenSuccess (Accept)
open HayateRustUllbcOpenLeaf (Hashes)
open HayateRustUllbcOpenVote (Authenticated)
local notation "nextPC" => HayateRustUllbcOpenStage.target
open HayateRustUllbcPhases (Phase phases instructions)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcCapture (collect Write)
open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcBranchReads (Agrees)
variable {last : Heap} {reg tags : HayateRustMir.Register} {e : End} {svc : Service}
    {writes : List Write} {ph : Phase} {ps : List Phase} {rhs : HayateRustMir.Rhs}
open HayateRustUllbcRootStable (stable preserve_prefix)
open HayateRustUllbcRootMetadata (metadata load_meta)
open HayateRustUllbcOpenStage (target live)
open HayateRustUllbcOpenLive (located)
open HayateRustUllbcExit (asserted)
open HayateRustUllbcLeafTests (matches_slot)
open HayateRustUllbcBranchReads (read_slot)
open HayateRustUllbcCapture (capture Segment captured)
open HayateRustUllbcExit (choose)


def Required (x : Packet) (n j : Nat) (reg tags : HayateRustMir.Register) : Prop :=
  match j with
  | 0 => tags 11 = 1
  | 6 => tags 12 = 0
  | 16 => tags 22 = if n < x.ids.length then 1 else 0
  | 23 => tags 30 = 0
  | 24 => tags 46 = 0
  | 26 => reg 42 = 1
  | 34 => tags 51 = 1
  | 39 => tags 0 = 0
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
  rcases located hit here with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    try trivial
  · have term : (raw method 0).exit = .switchInt (.move (.slot 11 2140)) [(1,1)] 2 := rfl
    rw [term,leave] at go
    obtain ⟨⟨v,m⟩,read,eq⟩ := Option.bind_eq_some_iff.mp go
    have pc₀ : some (choose v 2 [(1,1)]) = some 1 :=
      (Prod.mk.inj (Option.some.inj eq)).1.trans dest
    have hv : v = 1 := by
      by_contra bad
      rw [choose,ite_eq_right bad,choose] at pc₀
      contradiction
    subst v
    rw [term,Agrees]
    exact matches_slot (read_slot (d := 11) rfl read) (tags := tags) ready
  · have term : (raw method 6).exit = .bool (.move (.slot 12 2098)) 7 8 := rfl
    rw [term] at go ⊢
    exact bool_reg (b := false) (d := 12) (by decide) rfl go dest ready
  · have term : (raw method 16).exit = .bool (.move (.slot 22 2098)) 19 20 := rfl
    rw [term] at go ⊢
    refine bool_reg (b := decide (n < x.ids.length)) (d := 22) (by decide) rfl go ?_ ?_
    · change seg.next = some (if n < x.ids.length then 19 else 20) at dest
      simpa only [decide_eq_true_eq] using dest
    change tags 22 = if n < x.ids.length then 1 else 0 at ready
    rw [ready]
    by_cases q : n < x.ids.length <;> simp [q]
  · have term : (raw method 23).exit = .bool (.move (.slot 30 2098)) 25 26 := rfl
    rw [term] at go ⊢
    exact bool_reg (b := false) (d := 30) (by decide) rfl go dest ready
  · have term : (raw method 24).exit = .bool (.move (.slot 46 2098)) 27 28 := rfl
    rw [term] at go ⊢
    exact bool_reg (b := false) (d := 46) (by decide) rfl go dest ready
  · have term : (raw method 26).exit = .check (.move (.slot 42 2098)) true
        (.bounds (.move (.slot 48 827)) (.copy (.slot 47 827))) 29 15 := rfl
    rw [term] at go ⊢
    exact matches_slot (read_slot (d := 42) rfl (asserted go).2) (tags := reg) ready
  · have term : (raw method 34).exit = .bool (.move (.slot 51 2098)) 36 37 := rfl
    rw [term] at go ⊢
    exact bool_reg (b := true) (d := 51) (by decide) rfl go dest ready
  · have term : (raw method 39).exit = .ret := rfl
    rw [term] at go ⊢
    intro check n tag
    rw [check] at go
    rw [HayateRustUllbcBranchReads.return_tag go] at tag
    cases tag
    exact ready

end
end FormalProof4FHE.HasteBoots.HayateRustUllbcOpenGuards
