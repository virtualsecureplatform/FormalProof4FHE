module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperSites

@[expose] public section
/-! Recover a visited parent frame and physical request for each deferred read. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}

structure FromCaller (lift : Bool) (cells : PortCells) (p : Passage S) (ev : Receipt)
    (i : Nat) (middle : Heap) : Prop where
  site : parentPort i p.number lift = true
  event : p.event = some ev
  sent : PreparedAt i p.number p.mem middle ev
  size : ev.request.values.length = (sourceBody (deferredEntry lift)).arity
  read : CallerReads lift ev.taken ev.request.values cells

def SourceRead (lib : Imports S) (pick : Decode α S) (entry : Input α S)
    (lift : Bool) (start : S) (cells : PortCells) :=
  ∃ i fuel depth x mem xs post ans y a ps p ev m,
    VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps ∧
    p ∈ ps ∧ p.start = start ∧ FromCaller lift cells p ev i m ∧
    ∃ ref : SiteRef, Tick.call ref true (markAt pick i a p) ∈ p.notes i (markAt pick i a p) ∧
      (site i ref).target = .body (deferredEntry lift)

theorem caller_read (reach : Reach lib pick entry k x mem xs ans y a)
    (wrapper : k = deferredEntry lift) (arity : xs.length = (sourceBody k).arity)
    (read : CallerReads lift mem xs cells) :
    SourceRead lib pick entry lift x cells := by
  cases reach with
  | first =>
    cases h : entry.api <;> rw [h] at wrapper <;> cases lift <;> contradiction
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame pass path seen
      called link event =>
    subst k
    have hit : Occurs ps p.number p := ⟨seen,rfl⟩
    have valid := hit.valid path
    obtain ⟨m,sent⟩ := prepared_at valid rfl event
    refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨parent,frame,pass,path⟩,seen,rfl,
      ⟨?_,event,sent,arity,read⟩,ref,called,link⟩
    obtain ⟨ev',found,recorded,_⟩ := valid.real frame.top link called
    cases Option.some.inj (found.symm.trans event)
    have invocation := valid.called
    rw [found] at invocation
    obtain ⟨⟨dest,unwind,term⟩,inv⟩ := invocation.visible
    have coded := coherent frame.top valid.hit term
    obtain ⟨result,_⟩ := private_call coded inv.prepared (reports coded recorded) link
    exact parent_port frame.top valid.hit term ((resolved i p.number inv.prepared).symm.trans result)

open Erasure (State)
variable {T : Type} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}

theorem PortAt.caller (origin : PortAt machine point input n ev)
    (read : portCells ev.taken ev.request.values = some cells) :
    ∃ start, (portsOf start).length = n ∧
      SourceRead machine point input cells.layouts.isSome start cells := by
  obtain ⟨i,_,_,x,mem,xs,_,_,_,_,_,p,visit,member,here,event,_,idx⟩ := origin
  obtain ⟨lift,rfl,zero⟩ := wrapper_port here
  have seen : Occurs _ 0 p := ⟨member,zero⟩
  obtain ⟨m,sent⟩ := wrapper_call visit seen event
  rw [wrapper_tag sent read]
  rw [(wrapper_entry visit seen).2] at idx
  exact ⟨x,idx,caller_read visit.1 rfl visit.2.1.size (wrapper_reads sent visit.2.1.size read)⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
