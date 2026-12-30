module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcFixedSites

@[expose] public section
/-!
# Transport the projected owner and live tags along normal edges
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcFixedControl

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
theorem checks (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks) :
    noTrailer (siteHooks i bb.number) = true ∧
    (bb.number = 8 ∨ HayateRustUllbcForwardFrames.plain bb.exit = true) ∧
    during bb.number 0 = entering (some bb.number) ∧
    (sourceSlot bb.number = false ∨ watch bb.number 0 = .off) ∧
    (∀ pc ∈ targets bb.exit,
      entering pc = during bb.number (instructions i bb).length ∧
      needed pc = passing (watch bb.number (instructions i bb).length) ∧
      (sourceSlot bb.number = true ∨ needed pc = .off)) ∧
    (∀ k op, (instructions i bb)[k]? = some op → siteOK i bb k op = true) := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp verified i sel) bb hit
  simp only [valid,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',
    List.all_eq_true] at cert
  refine ⟨cert.1.1.1.1.1,cert.1.1.1.1.2,cert.1.1.1.2,cert.1.1.2,?_,?_⟩
  · intro pc edge
    obtain ⟨⟨s,w⟩,v⟩ := cert.1.2 pc edge
    exact ⟨s,w,v⟩
  intro k op pos
  have h := cert.2 k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at h
  exact h

theorem instruction (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some op) : siteOK i bb k op = true :=
  (checks sel (source_mem hit)).2.2.2.2.2 k op pos

theorem no_trailer (sel : Selected i) (hit : source i bb.number = some bb)
    (here : siteHooks i bb.number = .trailer ref) : False := by
  have off := (checks sel (source_mem hit)).1
  rw [here] at off
  contradiction

theorem start (sel : Selected i) (hit : source i bb.number = some bb)
    (entry : Tracked mem reg (needed (some bb.number))) :
    during bb.number 0 = entering (some bb.number) ∧ Guard mem post reg bb.number 0 := by
  obtain ⟨_,_,s,v,_⟩ := checks sel (source_mem hit)
  refine ⟨s,?_⟩
  rcases v with off | no
  · rw [Guard,viewOf,off]
    exact entry
  · rw [Guard,no]
    trivial
theorem finish (sel : Selected i) (hit : source i bb.number = some bb)
    (ran : block h cleanup i bb mem s = some r)
    (last : Guard mem r.heap reg bb.number (instructions i bb).length) :
    entering r.pc = during bb.number (instructions i bb).length ∧
      Tracked r.heap reg (needed r.pc) := by
  obtain ⟨_,_,_,_,edges,_⟩ := checks sel (source_mem hit)
  obtain ⟨_,_,_,_,go⟩ := completed ran
  obtain ⟨st,need,which⟩ := edges _ (destination go)
  refine ⟨st,?_⟩
  rcases which with atSlot|off
  · rw [need]
    rw [Guard,viewOf,ite_eq_left atSlot] at last
    cases eq : watch bb.number (instructions i bb).length <;> rw [eq] at last
    all_goals first | trivial | exact last
  rw [off]
  trivial

theorem unwrap (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.unwrap d)) :
    bb.number = 16 ∧ k = 4 ∧ d = 23 := by
  have h := instruction sel hit pos
  simp only [siteOK,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem observed_at (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.visit ref)) :
    Observed bb.number k ref ∧ (∀ n, target i ref ≠ .body n) ∧
      (bb.number = 26 → (phases i bb)[k]? = some ph → ph.action = .emit) := by
  have h := instruction sel hit pos
  simp only [siteOK,HayateRustUllbcFixedSites.observed,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro n eq
    have ext := h.1.2
    rw [external,eq] at ext
    contradiction
  intro last phase
  have e := h.2
  simp only [last,phase,bne_self_eq_false,Bool.false_or,Option.any_some] at e
  unfold emit at e
  split at e <;> first | contradiction | assumption
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcFixedControl
