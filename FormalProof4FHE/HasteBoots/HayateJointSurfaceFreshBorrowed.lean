module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBorrowTrail

@[expose] public section
/-! Identify the root slice, including its base slot and exact length, at the next Rust call. -/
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
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
open Parents (apart reborrow)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum} {f : PureFn}
variable {bs : BorrowSite} {s : ScheduleSite} {fn : Nat} {rows : List Datum}
theorem BorrowSite.Trail.borrowed (trail : bs.Trail lib mem m₁ m₂ after)
    (ad : Scheduling lib f) :
    Loop.Wiring.Kept bs.region mem after ∧
      ∃ rows, mem (.localSlot bs.path.vector) = .vector rows ∧
        after (.localSlot bs.argument) = (bs.rootRef rows).arg := by
  obtain ⟨first,rows,src,view⟩ := bs.viewed ad trail.roots
  obtain ⟨next,slot⟩ := bs.reborrowed ad trail.stages view
  rcases trail.layouts with ⟨_,rfl⟩ | ⟨j,layout,step⟩
  · exact ⟨first.trans next,rows,src,slot⟩
  have last := bs.layout_kept ad layout step
  exact ⟨(first.trans next).trans (last.thin (List.subset_cons_of_subset _ (by exact fun _ h => h))),
    rows,src,(last.slot_eq List.mem_cons_self).trans slot⟩

def BorrowSite.index : BorrowSite → Nat
  | .plainDirect | .plainFused | .plainPrefixed => 2
  | _ => 9

theorem BorrowSite.consumed (sent : PreparedAt bs.path.method bs.path.consume mem middle ev)
    (slot : mem (.localSlot bs.argument) = (bs.rootRef rows).arg) :
    ev.request.values[bs.index]? = some (bs.rootRef rows).arg := by
  have saved := sent.ops.kept (keep := [bs.argument]) (by cases bs <;> rfl)
  rw [sent.moved bs.index bs.argument (by cases bs <;> rfl),
    saved.slot_eq (List.mem_singleton_self _),slot]

theorem BorrowSite.read
    (run : Execution (handler lib fuel depth) lib.cleanup bs.path.method post y (some 0) mem x ps)
    (ad : Scheduling lib f) (seen : Occurs ps bs.path.consume p)
    (sent : PreparedAt bs.path.method bs.path.consume p.mem middle ev) :
    ∃ q rows, Occurs ps bs.path.borrow q ∧ Loop.Wiring.Kept bs.region q.mem p.mem ∧
      q.mem (.localSlot bs.path.vector) = .vector rows ∧
      ev.request.values[bs.index]? = some (bs.rootRef rows).arg := by
  obtain ⟨q,root,_,trail⟩ := bs.trail run seen
  obtain ⟨kept,rows,src,slot⟩ := trail.borrowed ad
  exact ⟨q,rows,root,kept,src,bs.consumed sent slot⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
