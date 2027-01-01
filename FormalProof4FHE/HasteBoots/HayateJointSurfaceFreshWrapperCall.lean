module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperEntry

@[expose] public section
/-! Link a visible call to the exact argument moves and the unmodified parts of its source heap. -/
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

structure PreparedAt (i j : Nat) (mem middle : Heap) (ev : Receipt) : Prop where
  ops : Locals i j mem middle
  saved : ∀ keep, keeps keep i j = true → Loop.Wiring.Kept keep mem ev.taken
  moved : ∀ n d, carries i j n d = true →
    ev.request.values[n]? = some (middle (.localSlot d))

theorem prepared_at (valid : p.Valid (handler lib fuel depth) lib.cleanup i)
    (pc : p.number = j) (event : p.event = some ev) :
    ∃ m, PreparedAt i j p.mem m ev := by
  subst j
  have call := valid.called
  rw [event] at call
  obtain ⟨⟨_,_,exit⟩,inv⟩ := call.visible
  refine ⟨_,⟨_,valid.hit,valid.localRun⟩,?_,?_⟩
  · intro keep safe
    simp only [Parents.keeps,valid.hit,Option.any_some,exit,Bool.and_eq_true] at safe
    exact (locals_kept valid.localRun safe.1).trans
      (prepared_kept inv.prepared safe.2.1 safe.2.2)
  intro n slot came
  simp only [carries,valid.hit,Option.any_some,exit,Bool.and_eq_true] at came
  obtain ⟨_,_,_,resolved,moved⟩ := HayateRustUllbcCall.prepared inv.prepared
  have direct := came.1
  cases eq : ev.inv.func <;> rw [eq] at resolved direct <;> try contradiction
  rw [←(Prod.mk.inj (Option.some.inj resolved)).2] at moved
  exact moved_slot moved came.2

theorem wrapper_call (visit : VisitedFrame lib pick entry fuel depth
      (deferredEntry lift) x mem xs post ans y a ps)
    (seen : Occurs ps 0 p) (event : p.event = some ev) :
    ∃ m, PreparedAt (deferredEntry lift) 0 (enter (deferredEntry lift) mem xs) m ev := by
  rw [← (wrapper_entry visit seen).1]
  exact prepared_at (seen.valid visit.2.2.2) seen.pc event

theorem PreparedAt.argument (sent : PreparedAt i j mem middle ev)
    (arity : ev.request.values.length = (sourceBody k).arity)
    (fromSlot : carries i j n d = true) :
    enter k ev.taken ev.request.values (.localSlot (n+1)) =
      value push (middle (.localSlot d)) :=
  MachineCode.arg arity (sent.moved n d fromSlot)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
