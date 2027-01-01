module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshScheduleTrail

@[expose] public section
/-! Preserve the root vector and input slots through the checked result, branch and tuple projections. -/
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
set_option maxHeartbeats 16000000 in
theorem ScheduleSite.Steps.retained (path : s.Steps lib m₁ m₂ m₃ m₄ m₅ m₆)
    (safe : ReadOnly lib) :
    Loop.Wiring.Kept s.borrow.region m₂ m₆ := by
  have a := path.adjust.kept safe (keep := s.borrow.region) (by cases s <;> decide +kernel)
  have b := path.branch.kept safe (keep := s.borrow.region) (by cases s <;> decide +kernel)
  have c := path.inspect.kept safe (keep := s.borrow.region) (by cases s <;> decide +kernel)
  have d := path.extract.kept safe (keep := s.borrow.region) (by cases s <;> decide +kernel)
  exact ((a.trans b).trans c).trans d

theorem ScheduleSite.call_kept (ad : Scheduling lib f)
    (step : Transition lib s.path.method s.path.check mem after) :
    Loop.Wiring.Kept s.borrow.region mem after := by
  obtain ⟨m,e,send⟩ := pure_step step (ad.checks s)
    (d := s.path.slot) (fn := 142) (by cases s <;> decide +kernel)
  exact send.kept (by cases s <;> decide +kernel) (by cases s <;> decide +kernel)

theorem ScheduleSite.Steps.kept (path : s.Steps lib m₁ m₂ m₃ m₄ m₅ m₆)
    (ad : Scheduling lib f) (safe : ReadOnly lib) :
    Loop.Wiring.Kept s.borrow.region m₁ m₆ :=
  (s.call_kept ad path.call).trans (path.retained safe)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
