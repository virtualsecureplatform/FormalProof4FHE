module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStageView

@[expose] public section
/-! Prove that checker argument ten uses the full stage vector despite the intervening layout borrow. -/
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
open Loop.Wiring.Prelude (ReadOnly clear)
variable {q : Passage S} {m₇ : Heap}
variable {e : Receipt} {z : Heap} {rs : ScheduleRefs}
open HayateRustVerifiers (role)
variable {b : Bool} {v : Entry} {r : Passage S}
variable {idx : Nat} {w : Heap}
theorem ScheduleSite.stage_argument (ad : Scheduling lib f)
    (layouts : s.borrow.Last lib mem after)
    (sent : PreparedAt s.path.method s.path.check after middle ev)
    (src : mem (.localSlot s.stages.vector) = .vector rows)
    (view : mem (.localSlot s.stageView) = (s.stageRef rows).arg) :
    after (.localSlot s.stages.vector) = .vector rows ∧
      ev.request.values[10]? = some (s.stageRef rows).arg := by
  rw [sent.moved 10 s.stageArg (by cases s <;> rfl)]
  rcases layouts with ⟨none,rfl⟩ | ⟨j,yes,step⟩
  · refine ⟨src,congrArg some ?_⟩
    exact sent.ops.slice (lo := 6) (a := s.stages.viewTy) (b := 7923) (c := 533)
      (e := s.stages.argTy) view (by cases s <;> cases none <;> rfl)
      (by cases s <;> cases none <;> rfl)
  obtain ⟨m,e,send⟩ := pure_step step (ad.layouts s.borrow j yes)
    (d := s.borrow.path.view+8) (fn := 141) (by cases s <;> cases yes <;> decide +kernel)
  have kept := send.kept (keep := [s.stages.vector]) (by cases s <;> cases yes <;> rfl)
    (by cases s <;> decide +kernel)
  have post := send.saves (keep := [s.stageArg]) (by cases s <;> cases yes <;> rfl)
    (by cases s <;> decide +kernel)
  have last := sent.ops.kept (keep := [s.stageArg]) (by cases s <;> cases yes <;> rfl)
  refine ⟨(kept.slot_eq (List.mem_singleton_self _)).trans src,congrArg some ?_⟩
  rw [(post.trans last).slot_eq (List.mem_singleton_self _)]
  exact send.ops.slice (lo := 0) (a := s.stages.viewTy) (b := 7923) (c := 533)
    (e := s.stages.argTy) view (by cases s <;> cases yes <;> rfl)
    (by cases s <;> cases yes <;> rfl)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
