module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLiftGeometry

@[expose] public section
/-! Trace an observed global scalar or tag back to its initialization through every visited frame. -/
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
open HayateRustUllbcEval (tagOrBits)
variable {pc : Option Nat} {idx : Nat}
theorem prefix_preserves (bound : Cells.Boundary lib) (top : i < count)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y pc mem x ps)
    (seen : p ∈ ps) : Cells.Preserves mem p.mem := by
  induction run with
  | done => contradiction
  | cons valid _ ih =>
    rcases List.mem_cons.mp seen with rfl | later
    · exact .refl _
    exact (Cells.body (Cells.dispatched bound.foreign (bound.children fuel depth))
      bound.cleanup top valid.hit valid.executed).trans (ih later)

theorem global_enter (i idx : Nat) (mem : Heap) (xs : List Datum) :
    tagOrBits (enter i mem xs (.global idx)) = tagOrBits (mem (.global idx)) :=
  Cells.relocate _

theorem reached_global (bound : Cells.Boundary lib)
    (reach : Reach lib pick entry i x mem xs ans y a)
    (got : tagOrBits (enter i mem xs (.global idx)) = some n) :
    tagOrBits (entry.heap (.global idx)) = some n := by
  induction reach with
  | first =>
    rw [global_enter,Port.initial,global_enter] at got
    exact got
  | @child fuel depth i k x y mem post xs ans a ps p ref ev parent frame pass path seen
      called link event ih =>
    have valid := (Occurs.valid (p := p) ⟨seen,rfl⟩ path)
    have observed := valid.called
    rw [event] at observed
    obtain ⟨_,call⟩ := observed.visible
    have start := prefix_preserves bound frame.top path seen
    have prep := (Cells.local_body frame.top valid.hit valid.localRun).trans
      (Cells.prepared call.prepared)
    rw [global_enter] at got
    exact ih ((start.trans prep) (.global idx) rfl n got)

theorem visited_global (bound : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth i x mem xs post ans y a ps)
    (seen : p ∈ ps) (got : p.mem (.global idx) = .bits n) :
    tagOrBits (entry.heap (.global idx)) = some n := by
  apply reached_global bound visit.1
  apply prefix_preserves bound visit.2.1.top visit.2.2.2 seen (.global idx) rfl n
  rw [got]
  rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
