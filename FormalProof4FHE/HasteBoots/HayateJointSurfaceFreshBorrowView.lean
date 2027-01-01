module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPureStep

@[expose] public section
/-! Recover the reference and full slice length from each root Vec dereference in the trace. -/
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
def BorrowSite.rootRef (bs : BorrowSite) (rs : List Datum) : SliceRef :=
  ⟨.root (.localSlot bs.path.vector),rs.length⟩

theorem BorrowSite.receiver (sent : PreparedAt bs.path.method bs.path.borrow mem middle ev) :
    ev.request.values[0]? = some (.pointer (.root (.localSlot bs.path.vector)) none) := by
  rw [sent.moved 0 (bs.path.view+1) (by cases bs <;> rfl)]
  congr 1
  refine sent.ops.extract (lo := bs.path.init) (len := 2) (src := bs.path.vector)
    rfl (by cases bs <;> rfl) ?_
  intro m _
  cases bs <;> rfl

set_option maxHeartbeats 12000000 in
theorem BorrowSite.viewed (ad : Scheduling lib f)
    (step : Transition lib bs.path.method bs.path.borrow mem after) :
    Loop.Wiring.Kept bs.region mem after ∧
      ∃ rows, mem (.localSlot bs.path.vector) = .vector rows ∧
        after (.localSlot bs.path.view) = (bs.rootRef rows).arg := by
  obtain ⟨m,e,send⟩ := pure_step step (ad.roots bs)
    (d := bs.path.view) (fn := 137) (by cases bs <;> decide +kernel)
  have safe : keeps bs.region bs.path.method bs.path.borrow = true := by
    cases bs <;> rfl
  obtain ⟨rs,atCall,ret⟩ := deref_local send.answer (bs.receiver send.toPreparedAt)
  exact ⟨send.kept safe (by cases bs <;> decide +kernel),rs,
    ((send.saved _ safe).slot_eq (d := bs.path.vector)
      (by cases bs <;> decide +kernel)).symm.trans atCall,send.stored.trans ret⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
