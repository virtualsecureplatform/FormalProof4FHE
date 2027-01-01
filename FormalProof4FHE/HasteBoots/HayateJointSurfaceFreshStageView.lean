module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStageSites

@[expose] public section
/-! Prove both visits to the stage vector return precisely the current full slice. -/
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
theorem ScheduleSite.stage_receiver
    (send : PreparedAt s.borrow.path.method s.borrow.path.stages mem middle ev) :
    ev.request.values[0]? = some (.pointer (.root (.localSlot s.stages.vector)) none) := by
  rw [send.moved 0 (s.stageView+1) (by cases s <;> rfl)]
  congr 1
  refine send.ops.extract (lo := 6) (len := 2) (src := s.stages.vector)
    rfl (by cases s <;> rfl) ?_
  intro m _
  cases s <;> rfl

theorem ScheduleSite.stage_view (ad : Scheduling lib f)
    (step : Transition lib s.borrow.path.method s.borrow.path.stages mem after) :
    ∃ rows, mem (.localSlot s.stages.vector) = .vector rows ∧
      after (.localSlot s.stages.vector) = .vector rows ∧
      after (.localSlot s.stageView) = (s.stageRef rows).arg := by
  obtain ⟨m,e,send⟩ := pure_step step (ad.stages s.borrow)
    (d := s.stageView) (fn := 139) (by cases s <;> decide +kernel)
  exact stage_borrow send (s.stage_receiver send.toPreparedAt)
    (by cases s <;> rfl) (by cases s <;> decide +kernel)

def ScheduleSite.extraIndex : ScheduleSite → Nat
  | .direct => 24
  | _ => 19

theorem ScheduleSite.stage_again (ad : Scheduling lib f)
    (extra : s.extra = some j) (step : Transition lib s.path.method j mem after)
    (src : mem (.localSlot s.stages.vector) = .vector rows) :
    after (.localSlot s.stages.vector) = .vector rows ∧
      after (.localSlot s.stageFrom) = (s.stageRef rows).arg := by
  obtain ⟨m,e,send⟩ := pure_step step (ad.extra s j extra)
    (d := s.stageFrom) (fn := 139) (by cases s <;> cases extra <;> decide +kernel)
  have seen : e.request.values[0]? = some (.pointer (.root (.localSlot s.stages.vector)) none) := by
    rw [send.moved 0 (s.stageFrom+1) (by cases s <;> cases extra <;> rfl)]
    congr 1
    refine send.ops.extract (lo := s.extraIndex) (len := 2) (src := s.stages.vector)
      rfl (by cases s <;> cases extra <;> rfl) ?_
    intro m _
    cases s <;> cases extra <;> rfl
  obtain ⟨ys,start,last,ref⟩ := stage_borrow send seen (by cases s <;> cases extra <;> rfl)
    (by cases s <;> decide +kernel)
  have same := Datum.vector.inj (src.symm.trans start)
  subst ys
  exact ⟨last,ref⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
