module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshStageArgument

@[expose] public section
/-! Relate the physical stage loads at scheduler entry to the vector still live after tuple extraction. -/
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
theorem ScheduleSite.Checked.stage_input
    (cert : s.Checked lib f ps q e z rs ev)
    (run : Execution (handler lib fuel depth) lib.cleanup s.path.method post y (some 0) mem x ps)
    (ad : Scheduling lib f) :
    ∃ rows, q.mem (.localSlot s.stages.vector) = .vector rows ∧
      rs.stages.arg = (s.stageRef rows).arg ∧
      borrowSlice e.taken rs.stages.arg = some rows := by
  have method : s.borrow.path.method = s.path.method := by cases s <;> rfl
  have pc : s.borrow.path.consume = s.path.check := by cases s <;> rfl
  rw [←method] at run
  obtain ⟨r,_,m,trail⟩ := s.borrow.trail (p := q) run (by rw [pc]; exact cert.seen)
  obtain ⟨rows,_,src,view⟩ := s.stage_view ad trail.stages
  obtain ⟨kept,arg⟩ := s.stage_argument ad trail.layouts cert.send src view
  have same := Option.some.inj (cert.args.stages.symm.trans arg)
  have saved := cert.send.saved [s.stages.vector] (by cases s <;> rfl)
  refine ⟨rows,kept,same,?_⟩
  rw [same]
  exact local_slice ((saved.slot_eq (List.mem_singleton_self _)).trans kept)

theorem ScheduleSite.Steps.stage_kept
    (path : s.Steps lib m₁ m₂ m₃ m₄ m₅ m₆)
    (ad : Scheduling lib f) (safe : ReadOnly lib) :
    Loop.Wiring.Kept [s.stages.vector] m₁ m₆ := by
  obtain ⟨m,e,send⟩ := pure_step path.call (ad.checks s)
    (d := s.path.slot) (fn := 142) (by cases s <;> decide +kernel)
  have first := send.kept (keep := [s.stages.vector]) (by cases s <;> rfl) (by cases s <;> decide +kernel)
  have a := path.adjust.kept safe (keep := [s.stages.vector]) (by cases s <;> decide +kernel)
  have b := path.branch.kept safe (keep := [s.stages.vector]) (by cases s <;> decide +kernel)
  have c := path.inspect.kept safe (keep := [s.stages.vector]) (by cases s <;> decide +kernel)
  have d := path.extract.kept safe (keep := [s.stages.vector]) (by cases s <;> decide +kernel)
  exact (((first.trans a).trans b).trans c).trans d

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
