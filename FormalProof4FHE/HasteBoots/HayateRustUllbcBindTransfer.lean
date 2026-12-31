module
public import FormalProof4FHE.HasteBoots.HayateRustUllbcBindSites

@[expose] public section
/-!
# Recover all visits and the cleanup edges after a root binding
-/
namespace FormalProof4FHE.HasteBoots.HayateRustUllbcBindTransfer

open HayateRustSource
open HayateRustUllbc (BasicBlock Invocation End)
open HayateRustUllbcHeap (Heap Datum)
open HayateRustUllbcLength (targets destination)
open HayateRustUllbcConditions (source source_mem source_number)
open HayateRustUllbcGuards (keeps)
open HayateRustUllbcSeparate (preserved)
open HayateRustUllbcGuardTail (SafeDrop)
open HayateRustUllbcDigestReturns (ready preserves unchanged at_method)
open HayateRustUllbcReplay (completed)
open HayateRustUllbcDriver (Handler Receipt call block Next)
open HayateRustUllbcExit (checked Dispose leave)
open HayateRustUllbcPhases (instructions phases Phase)
open HayateRustUllbcTableState (noTrailer)
open HayateRustReturnValues (target)
open HayateRustMir (SiteRef Instruction Poll)
open HayateRustUllbcForwardSites (emit slotZero sends)
open HayateRustUllbcBindSites
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 24500
set_option exponentiation.threshold 1024

variable {S : Type} {i j k n d u g z : Nat} {bb : BasicBlock} {inv : Invocation}
    {s t : S} {mem post after out : Heap} {r : Next S} {pc : Option Nat}
    {cleanup : Dispose} {h : Handler S} {ref job : SiteRef} {ph : Phase}
    {how : Poll} {op : Instruction} {name : String}
theorem checked_sites (sel : Selected i) (hit : bb ∈ (sourceBody i).blocks) :
    noTrailer (siteHooks i bb.number) = true ∧
    sends i bb 0 = ready i (some bb.number) ∧
    (warm i (some bb.number) = true → bb.body.all (keeps 0) = true ∧ preserves bb.exit = true) ∧
    (∀ pc ∈ targets bb.exit, warm i pc = sends i bb (instructions i bb).length) ∧
    (∀ k op, (instructions i bb)[k]? = some op → site i bb k op = true) := by
  have cert := List.all_eq_true.mp (List.all_eq_true.mp verified i sel) bb hit
  simp only [valid,Bool.and_eq_true,beq_iff_eq,Bool.or_eq_true,Bool.not_eq_true',
    List.all_eq_true] at cert
  refine ⟨cert.1.1.1.1,cert.1.1.1.2,fun h => ?_,cert.1.2,?_⟩
  · rw [List.all_eq_true]
    exact cert.1.1.2.resolve_left (by rw [h]; decide)
  intro k op pos
  have h := cert.2 k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp pos).choose)
  rw [pos] at h
  exact h

theorem instruction (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some op) : site i bb k op = true :=
  (checked_sites sel (source_mem hit)).2.2.2.2 k op pos

theorem scalar (sel : Selected i) (hit : source i bb.number = some bb)
    {rhs : HayateRustMir.Rhs} (pos : (instructions i bb)[k]? = some (.put d rhs)) :
    sends i bb (k+1) = sends i bb k := by
  have h := instruction sel hit pos
  rwa [site,beq_iff_eq] at h

theorem no_trailer (sel : Selected i) (hit : source i bb.number = some bb)
    (here : siteHooks i bb.number = .trailer ref) : False := by
  have off := (checked_sites sel (source_mem hit)).1
  rw [here] at off
  contradiction
theorem child (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.visit ref))
    (body : target i ref = .body z) :
    Planned i bb.number k ref z ∧ z ∈ HayateRustUllbcDigestReturns.methods ∧
    slotZero bb.exit = true ∧ forwardsDigest i ref.letter = true ∧
    sends i bb k = false ∧ sends i bb (k+1) = true := by
  have h := instruction sel hit pos
  simp only [site,body,accepts,Bool.and_eq_true,Bool.not_eq_true',List.contains_iff_mem,
    decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

theorem marker (sel : Selected i) (hit : source i bb.number = some bb)
    (pos : (instructions i bb)[k]? = some (.visit ref))
    (phase : (phases i bb)[k]? = some ph) (label : target i ref = .foreign name) :
    name = "mir::return" ∧ sends i bb k = true ∧ sends i bb (k+1) = true ∧
    ph.action = .emit ∧ Marker i ref := by
  have h := instruction sel hit pos
  simp only [site,label,phase,Option.any_some,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2,?_,h.2⟩
  have e := h.1.2
  unfold emit at e
  split at e <;> first | contradiction | assumption
theorem transition (safe : SafeDrop cleanup) (sel : Selected i)
    (hit : source i bb.number = some bb)
    (ran : block h cleanup i bb mem s = some r) :
    warm i r.pc = sends i bb (instructions i bb).length ∧
      (warm i (some bb.number) = true → r.heap (.localSlot 0) = mem (.localSlot 0)) := by
  obtain ⟨_,_,body,called,exit⟩ := completed ran
  obtain ⟨_,_,stable,edges,_⟩ := checked_sites sel (source_mem hit)
  refine ⟨edges _ (destination exit),?_⟩
  intro sent
  obtain ⟨kept,end₀⟩ := stable sent
  exact (unchanged safe end₀ called exit).trans (preserved kept body)
end
end FormalProof4FHE.HasteBoots.HayateRustUllbcBindTransfer
