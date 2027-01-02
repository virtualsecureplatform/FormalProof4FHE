module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshTraceWindow

@[expose] public section
/-! Compute a named window from the journal and recover a reached child with precisely its body. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller

open HayateRustCalls (Call Value Target)
open HayateRustMir (events Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustFlow (Follows Event Plan Stage)
open HayateRustRun (Line Across Effects)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustTokens (Token)

noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Erasure (Base State watch written)
open Logged (Router)
variable {α T : Type} {i j n k l fuel depth : Nat} {a c : Call α}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {table : Router α T} {start stop mid : State α T}
    {target : Target} {name : String} {em : Emission α (Base T)}
    {ts es : List (Line α (State α T))} {q : Line α (State α T)}
    {machine : Imports (State α T)} {us vs : List Token}
variable {point : Decode α (State α T)} {input : Input α (State α T)}
    {path : List (Passage (State α T))} {p : Passage (State α T)} {ref : SiteRef}
    {mem post : Heap} {xs : List Datum} {ans : Reply} {ev : Receipt}
open HayateRustSeries (flatten)
variable {plan : HayateRustFlow.Plan} {g : Visitor}
    {total transcript : Nat} {tail : List Datum}
    {select : Nat → Bool}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open HayateRustVerifiers (role)
open HayateRustEntry (Entry)
variable {v : Entry} {b : Bool} {packet : Datum} {radix : Radix} {other : Other}
    {pin : Nat} {parts : RoleTokens} {sites : RoleSites}
variable {f : Focus} {sectionAt inner outer : Window}
structure Focus.Read (machine : Imports (State α T)) (point : Decode α (State α T))
    (input : Input α (State α T)) (f : Focus) (n : Nat) (z : Window) : Prop where
  parentFrame : ∃ fuel depth start mem xs post ans stop a path,
    VisitedFrame machine point input fuel depth f.parent start mem xs post ans stop a path ∧
    let es := frameEvents point f.parent a path
    let cut := cutCall f.letter es
    cut.Valid f.letter ∧ z = cut.window n ∧ z.all = issued n start stop
  childFrame : FrameTape machine point input f.child n z.body

theorem Focus.at_visit (f : Focus)
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (visit : VisitedFrame (monitored table obj setup w device) (decode table point)
      input fuel depth f.parent start mem xs post ans stop a path) (n : Nat) :
    ∃ z p ev d m c ps, issued n start stop = z.all ∧
      Read (monitored table obj setup w device) (decode table point) input f n z ∧
      Occurs path f.block p ∧ p.event = some ev ∧
      (∃ q ∈ frameEvents (decode table point) f.parent a path, q.data.start = p.start) ∧
      VisitedFrame (monitored table obj setup w device) (decode table point)
        input fuel d f.child p.start ev.taken ev.request.values m ev.answer p.stop c ps ∧
      z.body = issued n p.start p.stop := by
  let es := frameEvents (decode table point) f.parent a path
  let cut := cutCall f.letter es
  obtain ⟨loc,link,present,nz⟩ := f.certified
  have labels := calls_present (f.order (frame_control boundary visit)) present
  have valid : cut.Valid f.letter := by
    apply (cut_call (ids := []) (es := es) (l := f.letter) ?_).1
    rw [ite_eq_right nz]
    exact labels
  have eq : issued n start stop = (cut.window n).all :=
    (frame_output boundary ok routing visit n).trans (split_call n f.letter es)
  obtain ⟨q,seen,num,part⟩ := valid.event (cut_inside _ _) nz n
  rw [←num] at loc link
  obtain ⟨p,ev,d,m,ps,hit,event,_,data,child⟩ := child_at_event boundary visit seen loc link
  rw [data] at part
  exact ⟨_,_,_,_,_,_,_,eq,⟨⟨_,_,_,_,_,_,_,_,_,_,visit,valid,rfl,eq.symm⟩,
    ⟨_,_,_,_,_,_,_,_,_,_,child,part⟩⟩,hit,event,⟨q,seen,by rw [data]; rfl⟩,child,part⟩

theorem Focus.read (f : Focus)
    (boundary : Cells.Boundary (monitored table obj setup w device))
    (ok : table.Handles obj setup w device)
    (routing : ∀ i j x mem req, Routed i j (table.select i j x mem req))
    (parent : FrameTape (monitored table obj setup w device) (decode table point)
      input f.parent n us) :
    ∃ z, us = z.all ∧ Read (monitored table obj setup w device) (decode table point)
      input f n z := by
  obtain ⟨_,_,start,_,_,_,_,stop,a,path,visit,rfl⟩ := parent
  obtain ⟨_,_,_,_,_,_,_,eq,seen,_⟩ := f.at_visit boundary ok routing visit n
  exact ⟨_,eq,seen⟩

theorem Focus.Read.initial
    (boundary : Cells.Boundary machine) (run : Focus.Read machine point input f n sectionAt)
    (first : ∃ rest, f.orderPlan = ⟨[],[f.letter]⟩ :: rest) :
    sectionAt.before = [] := by
  obtain ⟨_,_,_,_,_,_,_,_,a,path,visit,_,rfl,_⟩ := run.parentFrame
  have order := f.order (frame_control boundary visit)
  obtain ⟨rest,eq⟩ := first
  rw [eq] at order
  generalize frameEvents point f.parent a path = es at order ⊢
  unfold Cut.window cutCall
  rw [ite_eq_right f.certified.2.2.2]
  cases order with
  | repeatCall _ here => cases here
  | advance _ here =>
    rw [List.mem_singleton] at here
    rw [findCall,ite_eq_left here]
    rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
