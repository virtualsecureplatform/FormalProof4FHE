module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshVersionGuard

@[expose] public section
/-! Recover a concrete predecessor edge of a required program point. -/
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
def Located (i l j : Nat) := (methods i).blocks.all fun b =>
  (label i b.number).map SiteRef.letter != some l || b.number == j

theorem required_pc (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (need : Required i l) (loc : Located i l j) :
    ∃ m, Before lib i j (enter i mem xs) m := by
  obtain ⟨p,member,ref,num,hit⟩ := required_step boundary visit need
  obtain ⟨init,tail,eq⟩ := List.mem_iff_append.mp member
  obtain ⟨_,frame,_,run⟩ := visit
  have valid := (Loop.at_tail run eq).1
  have info := List.all_eq_true.mp loc p.code (List.mem_of_find?_eq_some valid.project)
  have aligned := (MachineCode.number valid.hit).symm.trans valid.aligned.number
  have tag : label i p.number = some ref := marked valid frame.top hit
  have pos : p.number = j := by
    simpa only [←aligned,tag,Option.map_some,num,bne_self_eq_false,Bool.false_or,
      beq_iff_eq] using info
  exact ⟨p.mem,_,_,_,_,_,_,_,run,init,p,tail,eq,pos,rfl,rfl⟩

def EdgeAt (lib : Imports S) (i j dst : Nat) (mem after : Heap) :=
  ∃ (p : Passage S), ∃ fuel depth, p.Valid (handler lib fuel depth) lib.cleanup i ∧
    p.number = j ∧ p.next = some dst ∧ p.mem = mem ∧ p.after = after

theorem EdgeAt.transition (e : EdgeAt lib i j dst mem after) :
    Transition lib i j mem after := by
  obtain ⟨p,d,t,ok,rfl,_,rfl,rfl⟩ := e
  exact ⟨p,d,t,ok,rfl,rfl,rfl⟩

theorem step_back (prior : Before lib i dst first after)
    (cert : uniqueFrom i back = true) (top : i < count)
    (nz : dst ≠ 0) (pos : back dst = some j) :
    ∃ mid, Before lib i j first mid ∧ EdgeAt lib i j dst mid after := by
  obtain ⟨_,_,_,_,_,_,_,run,init,p,tail,eq,num,_,rfl⟩ := prior
  obtain ⟨front,q,rfl,ok,step,heap,_⟩ := Loop.previous run eq (by rwa [num])
  rw [num] at step
  have numberAt := Loop.uniqueFrom_source cert ok top step pos
  rw [List.append_assoc] at eq
  exact ⟨q.mem,⟨_,_,_,_,_,_,_,run,front,q,p::tail,eq,numberAt,rfl,rfl⟩,
    q,_,_,ok,numberAt,step,rfl,heap⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
