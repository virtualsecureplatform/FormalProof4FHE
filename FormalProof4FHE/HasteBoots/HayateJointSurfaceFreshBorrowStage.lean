module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBorrowEdges

@[expose] public section
/-! Show the stage Vec borrow keeps both the root vector and its reborrowed slice. -/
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
theorem PureStep.saves (step : PureStep i j d f mem after middle ev)
    (safe : keepsArgs keep i j = true) (diff : d ∉ keep) :
    Loop.Wiring.Kept keep middle after := by
  rw [step.post]
  exact (step.arguments _ safe).write _ diff

def BorrowSite.argument (bs : BorrowSite) := bs.path.view - 1

set_option maxHeartbeats 12000000 in
theorem BorrowSite.reborrowed (ad : Scheduling lib f)
    (step : Transition lib bs.path.method bs.path.stages mem after)
    (view : mem (.localSlot bs.path.view) = (bs.rootRef rows).arg) :
    Loop.Wiring.Kept bs.region mem after ∧
      after (.localSlot bs.argument) = (bs.rootRef rows).arg := by
  obtain ⟨m,e,send⟩ := pure_step step (ad.stages bs)
    (d := bs.path.view+4) (fn := 139) (by cases bs <;> decide +kernel)
  refine ⟨send.kept (by cases bs <;> rfl) (by cases bs <;> decide +kernel),?_⟩
  have keep := send.saves (keep := [bs.argument]) (by cases bs <;> rfl)
    (by cases bs <;> decide +kernel)
  rw [keep.slot_eq (List.mem_singleton_self _)]
  exact send.ops.slice (lo := 0) (a := bs.path.sourceTy) (b := bs.path.sliceTy)
    (c := 533) (e := bs.path.targetTy) view (by cases bs <;> rfl) (by cases bs <;> rfl)

theorem BorrowSite.layout_kept (ad : Scheduling lib f) (layout : bs.path.layouts = some j)
    (step : Transition lib bs.path.method j mem after) :
    Loop.Wiring.Kept (bs.argument :: bs.region) mem after := by
  obtain ⟨m,e,send⟩ := pure_step step (ad.layouts bs j layout)
    (d := bs.path.view+8) (fn := 141) (by cases bs <;> cases layout <;> decide +kernel)
  exact send.kept (by cases bs <;> cases layout <;> rfl) (by cases bs <;> decide +kernel)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
