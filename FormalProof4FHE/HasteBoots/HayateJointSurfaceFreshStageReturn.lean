module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStageChecked

@[expose] public section
/-! Track the projected stage reference in the tuple and read it from wrapper argument three. -/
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
set_option maxHeartbeats 24000000 in
theorem ScheduleSite.Steps.stage_return
    (path : s.Steps lib m₁ m₂ m₃ m₄ m₅ m₆)
    (skip : s.extra = none)
    (good : m₂ (.localSlot s.path.slot) = rs.success) :
    m₆ (.localSlot s.stageFrom) = rs.stages.arg := by
  have mapped : m₃ (.localSlot (s.path.slot - 1)) =
      .data s.mapped (some 0) [rs.tuple] := by
    apply path.adjust.observed
    intro x fuel depth
    rw [←overwrite good]
    cases s <;> rfl
  have branch : m₄ (.localSlot (s.path.slot - 2)) =
      .data s.flow (some 0) [rs.tuple] := by
    apply path.branch.observed
    intro x fuel depth
    rw [←overwrite mapped]
    cases s <;> rfl
  have hold : m₅ (.localSlot (s.path.slot - 2)) =
      .data s.flow (some 0) [rs.tuple] := by
    apply path.inspect.observed
    intro x fuel depth
    rw [←overwrite branch]
    cases s <;> rfl
  apply path.extract.observed
  intro x fuel depth
  rw [←overwrite hold]
  cases s <;> cases skip <;> rfl

theorem ScheduleSite.stage_sent
    (sent : PreparedAt s.path.method s.path.forward mem middle ev)
    (slot : mem (.localSlot s.stageFrom) = (s.stageRef rows).arg)
    (src : mem (.localSlot s.stages.vector) = .vector rows) :
    ev.request.values[3]?.bind (borrowSlice ev.taken) = some rows := by
  have ref : middle (.localSlot s.stageSlot) = (s.stageRef rows).arg :=
    sent.ops.slice (lo := s.stages.last) (a := s.stages.lastTy) (b := 7923)
      (c := 533) (e := s.stages.wrapperTy) slot (by cases s <;> rfl) (by cases s <;> rfl)
  rw [sent.moved 3 s.stageSlot (by cases s <;> rfl),ref,Option.bind_some]
  have keep := sent.saved [s.stages.vector] (by cases s <;> rfl)
  exact local_slice ((keep.slot_eq (List.mem_singleton_self _)).trans src)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
