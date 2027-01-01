module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootMethods

@[expose] public section
/-! Use the complete public-oracle call order to locate both key-column constructions in the recorded frames. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open HayateRustVerifiers (role)
open Loop (overwrite)
open Loop.Wiring.Prelude (observedSlot)
variable {b : Bool} {last mid : Heap}
variable {site : BatchSite} {refs : List Datum} {output err : Datum}
variable {ad : StatementAdapters}
open HayateRustFlow (Follows Event Accepts Plan)
open HayateRustMir (events)
open HayateRustSimulation (accepting)
variable {plan : HayateRustFlow.Plan} {r : RosterMethods} {f : PureFn} {fn : Nat}

theorem frame_plan (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (cert : ∀ {t : List (Event (HayateRustRun.Span α S))},
      Accepts (library i).code t → Follows plan t) :
    Follows plan (events (journal i (markAt pick i a) ps)) := by
  obtain ⟨_,frame,ret,trace⟩ := visit
  have steps := frame.walk boundary.cleanup.safe ret trace (by
    intro p member
    obtain ⟨before,rest,eq⟩ := List.append_of_mem member
    exact boundary.changes.safe (Loop.at_tail trace eq).1) (markAt pick i a)
  have path := accepting ⟨a,x,x⟩ (compiled_methods i).clean steps
    (onGuard := fun _ => true) (fun _ _ => rfl)
  unfold HayateRustSimulation.active at path
  rw [(compiled_methods i).control] at path
  exact cert (HayateRustCalls.accepts_widen (fun _ mem => (List.mem_filter.mp mem).1) path)

theorem planned_visit
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (order : Follows plan (events (journal i (markAt pick i a) ps)))
    (need : (plan.any fun p => p.must == [l]) = true) (loc : Located i l j) :
    ∃ p, Occurs ps j p := by
  obtain ⟨e,seen,letter,yes⟩ := required_event order need
  obtain ⟨_,frame,_,run⟩ := visit
  obtain ⟨p,member,ref,hit,same,_⟩ := raw_source frame.top run seen
  rw [yes] at hit
  obtain ⟨init,tail,eq⟩ := List.mem_iff_append.mp member
  have valid := (Loop.at_tail run eq).1
  have info := List.all_eq_true.mp loc p.code (List.mem_of_find?_eq_some valid.project)
  have aligned := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have tag : label i p.number = some ref := marked valid frame.top hit
  refine ⟨p,member,?_⟩
  simpa only [←aligned,tag,Option.map_some,same.symm.trans letter,bne_self_eq_false,Bool.false_or,
    beq_iff_eq] using info

theorem columns_visit (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth (columnMethod b) x mem xs post ans y a ps) :
    ∃ p, Occurs ps 21 p := by
  cases b
  · have exactOrder := frame_plan (plan := switchOracles.transcript) boundary visit
      (fun h => switchOracles.order h)
    exact planned_visit (l := 2) visit exactOrder rfl (by decide +kernel)
  · have exactOrder := frame_plan (plan := mainOracles.transcript) boundary visit
      (fun h => mainOracles.order h)
    exact planned_visit (l := 2) visit exactOrder rfl (by decide +kernel)

theorem entered_columns (boundary : Cells.Boundary lib)
    (rot : Entered lib pick entry (role b v)) : Entered lib pick entry (columnMethod b) := by
  cases b <;> cases v
  · exact rot.child (l := 8) boundary rfl rfl
  · exact rot.child (l := 2) boundary rfl rfl
  · exact rot.child (l := 2) boundary rfl rfl
  · exact rot.child (l := 12) boundary rfl rfl
  · exact rot.child (l := 6) boundary rfl rfl
  · exact rot.child (l := 7) boundary rfl rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
