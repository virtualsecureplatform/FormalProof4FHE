module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcParameterSites

@[expose] public section
/-!
# Preserve receiver progress and branch tags along each projected edge
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcParameterControl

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

theorem checks (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks) :
    noTrailer (siteHooks i bb.number) = true ∧
    (bb.number = 7 ∨ HayateRustUllbcForwardFrames.plain bb.exit = true) ∧
    during i bb.number 0 = entering i (some bb.number) ∧
    (sourceSlot bb.number = false ∨ watch i bb.number 0 = .off) ∧
    (∀ pc ∈ targets bb.exit,
      entering i pc = during i bb.number (instructions i bb).length ∧
      needed i pc = passing (watch i bb.number (instructions i bb).length) ∧
      (sourceSlot bb.number = true ∨ needed i pc = .off)) ∧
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
    (entry : Tracked i mem reg (needed i (some bb.number))) :
    during i bb.number 0 = entering i (some bb.number) ∧ Guard i mem post reg bb.number 0 := by
  obtain ⟨_,_,s,v,_⟩ := checks sel (source_mem hit)
  refine ⟨s,?_⟩
  rcases v with off | no
  · rw [Guard,viewOf,off]
    exact entry
  · rw [Guard,no]
    trivial
theorem finish (sel : Selected i) (hit : source i bb.number = some bb)
    (ran : block h cleanup i bb mem s = some r)
    (last : Guard i mem r.heap reg bb.number (instructions i bb).length) :
    entering i r.pc = during i bb.number (instructions i bb).length ∧
      Tracked i r.heap reg (needed i r.pc) := by
  obtain ⟨_,_,_,_,edges,_⟩ := checks sel (source_mem hit)
  obtain ⟨_,_,_,_,go⟩ := completed ran
  obtain ⟨st,need,which⟩ := edges _ (destination go)
  refine ⟨st,?_⟩
  rcases which with atSlot|off
  · rw [need]
    rw [Guard,viewOf,ite_eq_left atSlot] at last
    cases eq : watch i bb.number (instructions i bb).length <;> rw [eq] at last
    all_goals trivial
  rw [off]
  trivial

theorem unwrap (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.unwrap d)) :
    unwrapSite i bb.number = true ∧ k = 4 ∧ d = resultSlot i := by
  have h := instruction sel hit pos
  simp only [siteOK,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem observed_at (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.visit ref)) :
    Observed i bb.number k ref ∧ (∀ n, target i ref ≠ .body n) ∧
      (returning i bb.number = true → (phases i bb)[k]? = some ph → ph.action = .emit) := by
  have h := instruction sel hit pos
  simp only [siteOK,HayateRustUllbcParameterSites.observed,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,?_,?_⟩
  · intro n eq
    have ext := h.1.2
    rw [external,eq] at ext
    contradiction
  intro last phase
  have e := h.2
  simp only [last,phase,Bool.not_true,Bool.false_or,Option.any_some] at e
  unfold emit at e
  split at e <;> first | contradiction | assumption
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcParameterControl
