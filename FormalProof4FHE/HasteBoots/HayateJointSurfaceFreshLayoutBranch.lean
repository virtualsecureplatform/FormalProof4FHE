module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLayoutIntervals

@[expose] public section
/-! Match the taken Rust branch to the actual None or Some result of lift_logical_rows. -/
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
variable {rosters : RosterMethods} {site : BatchSite} {base : Heap}
open Loop.Wiring.Scratch (unchanged)
variable {zone : Nat → Bool} {dst : Nat} {pcs : List Nat}
def liftEdge (v : Entry) (enabled : Bool) :=
  if enabled then (rotationPath v).build.headD 0 else (rootBorrow true v false).path.borrow

def observedNext (lib : Imports S) (i j : Nat) (mem : Heap) (x : S)
    (fuel depth : Nat) : Option (Option Nat) := do
  let raw ← source i j
  let (pc,_,_) ← block (handler lib fuel depth) lib.cleanup i raw mem x
  return pc

theorem examined_rows {num : Option Nat}
    (valid : p.Valid (handler lib fuel depth) lib.cleanup (role true v))
    (pc : p.number = (rotationPath v).examine)
    (live : p.mem (.localSlot (rotationPath v).slot) = rowsReply num) :
    p.next = some (liftEdge v num.isSome) := by
  have observed : observedNext lib (role true v) (rotationPath v).examine
      p.mem p.start fuel depth = some p.next := by
    rw [←pc]
    simp only [observedNext,valid.hit,Option.bind_eq_bind,Option.bind_some,
      valid.executed,pure]
  rw [←overwrite live] at observed
  apply Option.some.inj
  rw [←observed]
  cases v <;> cases num <;> rfl

theorem matched_branch {enabled : Bool}
    (inside : inInterval (layoutBlocks v lift) (rootBorrow true v lift).path.borrow
      (liftEdge v enabled) = true) : lift = enabled := by
  cases v <;> cases lift <;> cases enabled <;> first | rfl | contradiction

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
