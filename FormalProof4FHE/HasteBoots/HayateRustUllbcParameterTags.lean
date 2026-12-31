module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterProgress

@[expose] public section
/-!
# Follow the two result discriminants from encoder replies to expect
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterTags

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
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll Register Rhs)
open HayateRustUllbcForwardSites (emit)

open HayateRustUllbcEval (tagOrBits)
open HayateRustUllbcCapture (collect capture captured Segment Write)
open HayateRustUllbcBlock (beforeExit tick)
open HayateRustUllbcBranchReads (Agrees)
open HayateRustUllbcSchedule (clear)
open HayateRustUllbcFixedSites (Stage Watch passing external)
variable {reg : Register} {ref : SiteRef} {op : Instruction} {ph : Phase}
open HayateRustUllbcParameterSites
open HayateRustUllbcParameterControl (checks instruction observed_at)
open HayateRustUllbcFixedTags (same_block)
open HayateRustUllbcLeafTests (matches_slot)
variable {svc : Service} {writes : List Write} {seg : Segment} {rhs : Rhs}
open HayateRustUllbcParameterFrame (Input Frame slot Recorded marked Advanced)

theorem written_at (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.put d rhs)) :
    during i bb.number k = during i bb.number (k+1) ∧
    ((watch i bb.number k = .off ∧ watch i bb.number (k+1) = .off ∧
      resultTag i bb.number k = false) ∨
      (unwrapSite i bb.number = true ∧ k < 4 ∧ d ≠ resultSlot i) ∨
      (i = 142 ∧ bb.number = 4 ∧ k = 0 ∧ d = 4) ∨
      (i = 142 ∧ bb.number = 15 ∧ k = 0 ∧ d = 21) ∨
      (i = 71 ∧ bb.number = 4 ∧ k = 0 ∧ d = 3) ∨
      (i = 142 ∧ bb.number = 7 ∧ k = 0 ∧ d = 10 ∧ rhs = .read 4)) := by
  have h := instruction sel hit pos
  have copy : copyFour rhs = true ↔ rhs = .read 4 := by
    constructor
    · intro ok
      unfold copyFour at ok
      split at ok <;> first | contradiction | rfl
    rintro rfl
    rfl
  simp only [siteOK,putOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,beq_eq_false_iff_ne,copy,and_assoc,or_assoc] at h
  exact ⟨h.2,h.1⟩

theorem tag_at (sel : Selected i) (yes : resultTag i j k = true) :
    (i = 142 ∧ j = 4 ∧ k = 0) ∨ (i = 142 ∧ j = 15 ∧ k = 0) ∨
      (i = 71 ∧ j = 4 ∧ k = 0) := by
  simp only [resultTag,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
  rcases cases_of sel with rfl|rfl <;> omega

theorem post_call (sel : Selected i) (hit : source i bb.number = some bb)
    (yes : resultTag i bb.number k = true)
    (rest : collect svc ((phases i bb).drop (k+1)) post = some (writes,seg.last))
    (go : leave cleanup (checked i) (beforeExit i bb seg.last) bb.exit = some (seg.next,seg.out)) :
    post = seg.out := by
  have atEnd : (phases i bb).drop (k+1) = [] := by
    rcases tag_at sel yes with ⟨rfl,x,rfl⟩|⟨rfl,x,rfl⟩|⟨rfl,x,rfl⟩ <;>
      rw [same_block hit x] <;> rfl
  rw [atEnd] at rest
  have eq := (Prod.mk.inj (Option.some.inj rest)).2
  refine eq.trans ?_
  suffices r : leave cleanup (checked i) (beforeExit i bb seg.last) bb.exit =
      some (seg.next,seg.out) → seg.last = seg.out from r go
  rcases tag_at sel yes with ⟨rfl,x,rfl⟩|⟨rfl,x,rfl⟩|⟨rfl,x,rfl⟩ <;>
    rw [same_block hit x] <;>
      intro g <;> exact (Prod.mk.inj (Option.some.inj g)).2


theorem unwrap_tag (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.unwrap d))
    (frame : Frame i base a buf msg read (some bb.number) mem)
    (phase : (phases i bb)[k]? = some ph)
    (prior : ((phases i bb).take k).foldlM (tick svc) mem = some cur)
    (step : tick svc cur ph = some post) :
    tagOrBits (post (.localSlot d)) = some 0 := by
  obtain ⟨here,rfl,rfl⟩ := HayateRustUllbcParameterControl.unwrap sel hit pos
  simp only [unwrapSite,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at here
  rcases here with ⟨rfl,eq⟩|⟨rfl,eq⟩ <;> rw [eq] at frame <;>
    rw [same_block hit eq] at phase prior <;> cases phase <;> cases prior <;> cases step
  · change HayateRustUllbcPlainFrame.Frame base a buf read (some 17) mem at frame
    cases frame with
    | unwrap _ _ res =>
      change tagOrBits (mem (.localSlot 21)) = some 0
      rw [res]
      rfl
  change HayateRustUllbcMatrixFrame.Frame base a msg read (some 6) mem at frame
  cases frame with
  | encoded res =>
    change tagOrBits (mem (.localSlot 3)) = some 0
    rw [res]
    rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterTags
