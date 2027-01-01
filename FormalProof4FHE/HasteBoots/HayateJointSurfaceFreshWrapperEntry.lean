module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPortCompare

@[expose] public section
/-! A deferred receipt always uses the newly entered wrapper frame. -/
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

def deferredEntry (lift : Bool) := if lift then liftEntry.id else plainEntry.id

theorem wrapper_port (hit : port i j = true) : ∃ lift, i = deferredEntry lift ∧ j = 0 := by
  simp only [port,Cells.deferred,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at hit
  rcases hit with ⟨one|one,two⟩
  · exact ⟨false,one,two⟩
  exact ⟨true,one,two⟩

def noReentry (i : Nat) :=
  (methods i).blocks.all fun b => !(Loop.outgoing (methods i) b).contains (nextPC (some 0))

theorem Occurs.entered (here : Occurs ps 0 p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) mem x ps)
    (top : i < count) (limit : noReentry i = true) :
    p.mem = mem ∧ p.start = x := by
  obtain ⟨pre,rest,eq⟩ := List.mem_iff_append.mp here.member
  rcases List.eq_nil_or_concat' pre with rfl | ⟨init,q,rfl⟩
  · subst ps
    have h := Loop.begins run
    exact ⟨h.2.1.symm,h.2.2.symm⟩
  rw [List.append_assoc] at eq
  obtain ⟨valid,tail⟩ := Loop.at_tail (pre := init) run eq
  have edges := (Loop.begins tail).1.trans (congrArg some here.pc)
  have moved := Loop.outgoing_step valid top (by rw [edges];simp)
  rw [edges] at moved
  have no := List.all_eq_true.mp limit q.code (List.mem_of_find?_eq_some valid.project)
  simp only [List.contains_iff_mem.mpr moved,Bool.not_true] at no
  contradiction

theorem wrapper_entry (visit : VisitedFrame lib pick entry fuel depth
      (deferredEntry lift) x mem xs post ans y a ps)
    (seen : Occurs ps 0 p) :
    p.mem = enter (deferredEntry lift) mem xs ∧ p.start = x :=
  seen.entered visit.2.2.2 visit.2.1.top (by cases lift <;> decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
