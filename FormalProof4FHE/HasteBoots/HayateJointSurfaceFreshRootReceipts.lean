module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootColumns

@[expose] public section
/-! Read collection operands from the original post-move heap and identify the reply and its destination local. -/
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
variable {ev : Receipt}

structure ReadMethod (lib : Imports S) (p : Passage S) (ev : Receipt)
    (i j slot fn : Nat) (f : PureFn) : Prop where
  event : p.event = some ev
  decl : ev.request.func = .direct fn
  sent : lib.foreign i j p.start ev.taken ev.request = some (ev.answer,p.stop)
  value : f ev.taken ev.request.values = some ev.answer.value
  stored : p.after (.localSlot slot) = ev.answer.value

theorem Occurs.read (seen : Occurs ps j p)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (provided : Provides lib i j f) (signature : Loop.producer i j = some (slot,fn)) :
    ∃ ev, ReadMethod lib p ev i j slot fn f := by
  obtain ⟨ev,hit,decl,sent,_,ret⟩ :=
    Loop.produced signature (seen.valid visit.2.2.2) seen.pc
  exact ⟨ev,hit,decl,sent,provided _ _ _ _ _ sent,ret⟩

theorem column_read (boundary : Cells.Boundary lib) (services : Collects lib r)
    (visit : VisitedFrame lib pick entry fuel depth (columnMethod b) x mem xs post ans y a ps) :
    ∃ p ev, Occurs ps 21 p ∧
      ReadMethod lib p ev (columnMethod b) 21 (columnSlot b) 353 r.columns := by
  obtain ⟨p,seen⟩ := columns_visit (b := b) boundary visit
  obtain ⟨ev,read⟩ := seen.read visit (services.columns b) (slot := columnSlot b) (fn := 353)
    (by cases b <;> decide +kernel)
  exact ⟨p,ev,seen,read⟩

theorem direct_read (boundary : Cells.Boundary lib) (services : Collects lib r)
    (visit : VisitedFrame lib pick entry fuel depth (directMethod b) x mem xs post ans y a ps) :
    ∃ p ev, Occurs ps (directPc b) p ∧
      ReadMethod lib p ev (directMethod b) (directPc b) (directSlot b) 135 r.single := by
  obtain ⟨p,seen⟩ := direct_path (b := b) boundary visit
  obtain ⟨ev,read⟩ := seen.read visit (services.single b) (slot := directSlot b) (fn := 135)
    (by cases b <;> decide +kernel)
  exact ⟨p,ev,seen,read⟩

theorem batch_read (boundary : Cells.Boundary lib) (services : Collects lib r)
    (visit : VisitedFrame lib pick entry fuel depth site.path.method x mem xs post ans y a ps) :
    ∃ p q ev, Occurs ps site.path.collect p ∧ Occurs ps site.path.extract q ∧
      ReadMethod lib p ev site.path.method site.path.collect site.path.slot 195 r.batch ∧
      ∃ w m, site.Stages lib (enter site.path.method mem xs) p.mem p.after w m q.mem q.after := by
  obtain ⟨p,q,first,second,rest⟩ := batch_stages (site := site) boundary visit
  obtain ⟨ev,read⟩ := first.read visit (services.batch site) (slot := site.path.slot) (fn := 195)
    (by cases site <;> decide +kernel)
  exact ⟨p,q,ev,first,second,read,rest⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
