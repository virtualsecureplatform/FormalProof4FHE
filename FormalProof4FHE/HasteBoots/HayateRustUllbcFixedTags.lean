module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedControl

@[expose] public section
/-!
# Check the two live results at the exact instruction offsets
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedTags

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
open HayateRustUllbcFixedServices
open HayateRustUllbcFixedCalls (raw site calls request response answering)
open HayateRustUllbcFixedSteps (next dst Ran shape called moves)
open HayateRustUllbcEffects (Path Change follow destination)
open HayateRustUllbcBranchReads (present)
open HayateRustUllbcFixedVisible (Visible Encoded visible live_value)
open HayateRustUllbcEffects (local_unchanged)
open HayateRustUllbcFixedDrops (Owned result_owned vector_owned)
open HayateRustUllbcHashState (history_iff message_iff update_iff reset_iff effect_iff)
open HayateRustUllbcTableBorrows (reborrow)
open HayateRustUllbcFixedFrame (Frame Captured Ready Start Retry Written ptr view zeros rootAt)
open HayateRustUllbcFixedResponses (replied assigned_result plain enabled Recorded marked Advanced afterMoves)
open HayateRustUllbcFixedBorrows (stack_moves vec_moves fast slow cleared)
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
open HayateRustUllbcFixedSites
open HayateRustUllbcFixedControl (instruction observed_at checks)
open HayateRustUllbcLeafTests (matches_slot)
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
variable {codec : Codec} {buf : Buffers} {len : Option Nat}
variable {used : Nat} {reply : Reply} {cap : Nat} {xs₀ : List Datum}
variable {changes : List Change} {path : Path} {root : Root} {form : HayateRustUllbc.Field}
variable {n₀ d₀ : Nat} {bytes words : Bytes} {z : Output}
variable {ph : Phase} {ref job : SiteRef} {op : Instruction} {how : Poll} {fn : String}
    {rhs : Rhs} {svc svc₀ : Service} {seg : Segment} {writes : List Write}
    {reg tags : Register} {e : End}
theorem written_at (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.put d rhs)) :
    during bb.number k = during bb.number (k+1) ∧
    ((watch bb.number k = .off ∧ watch bb.number (k+1) = .off ∧ resultTag bb.number k = false) ∨
      (bb.number = 16 ∧ k < 4 ∧ d ≠ 23) ∨
      (bb.number = 7 ∧ k = 11 ∧ d = 6) ∨
      (bb.number = 13 ∧ k = 6 ∧ d = 23) ∨
      (bb.number = 8 ∧ k = 0 ∧ d = 12 ∧ rhs = .read 6)) := by
  have h := instruction sel hit pos
  simp only [siteOK,putOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true',decide_eq_true_eq,beq_eq_false_iff_ne] at h
  refine ⟨h.2,?_⟩
  rcases h.1 with (((⟨⟨x,y⟩,z⟩|⟨⟨x,y⟩,z⟩)|⟨⟨x,y⟩,z⟩)|⟨⟨x,y⟩,z⟩)|⟨⟨⟨x,y⟩,z⟩,copy⟩
  · exact .inl ⟨x,y,z⟩
  · exact .inr (.inl ⟨x,y,z⟩)
  · exact .inr (.inr (.inl ⟨x,y,z⟩))
  · exact .inr (.inr (.inr (.inl ⟨x,y,z⟩)))
  refine .inr (.inr (.inr (.inr ⟨x,y,z,?_⟩)))
  unfold copySix at copy
  split at copy <;> first | contradiction | rfl

theorem same_block (hit : source i bb.number = some bb) (eq : bb.number = j) :
    bb = raw i j := by rw [raw,← eq,hit]; rfl
theorem post_call (sel : Selected i) (hit : source i bb.number = some bb)
    (yes : resultTag bb.number k = true)
    (rest : collect svc ((phases i bb).drop (k+1)) post = some (writes,seg.last))
    (go : leave cleanup (checked i) (beforeExit i bb seg.last) bb.exit = some (seg.next,seg.out)) :
    post = seg.out := by
  have atEnd : (phases i bb).drop (k+1) = [] := by
    simp only [resultTag,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
    rcases yes with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rw [same_block hit x] <;>
      rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [atEnd] at rest
  have eq := (Prod.mk.inj (Option.some.inj rest)).2
  refine eq.trans ?_
  suffices r : leave cleanup (checked i) (beforeExit i bb seg.last) bb.exit =
      some (seg.next,seg.out) → seg.last = seg.out from r go
  simp only [resultTag,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at yes
  rcases yes with ⟨x,rfl⟩|⟨x,rfl⟩ <;> rw [same_block hit x] <;>
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      intro g <;> exact (Prod.mk.inj (Option.some.inj g)).2

theorem unwrap_tag (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.unwrap d))
    (frame : Frame base a buf read (some bb.number) mem)
    (phase : (phases i bb)[k]? = some ph)
    (prior : ((phases i bb).take k).foldlM (tick svc) mem = some cur)
    (step : tick svc cur ph = some post) :
    tagOrBits (post (.localSlot d)) = some 0 := by
  obtain ⟨eq,rfl,rfl⟩ := HayateRustUllbcFixedControl.unwrap sel hit pos
  rw [eq] at frame
  rw [same_block hit eq] at phase prior
  cases frame with
  | unwrap _ _ res =>
    rcases cases_of sel with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      cases phase <;> cases prior <;> cases step <;>
      change tagOrBits (mem (.localSlot 23)) = some 0 <;> rw [res] <;> rfl
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedTags
