module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorPassage

@[expose] public section
/-! Identify the exact single or batch switching collector whose vector is borrowed by this call. -/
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
def switchPrior : Nat → Incoming
  | 19 => fun
    | 284 => some 282
    | _ => none
  | 20 => fun
    | 371 => some 369
    | _ => none
  | _ => fun _ => none

theorem single_collected
    (run : Execution (handler lib fuel depth) lib.cleanup (directMethod false) post y
      (some 0) base x ps)
    (root : Occurs ps BorrowSite.singleKey.path.borrow r) :
    ∃ q, Occurs ps (directPc false) q ∧ q.after = r.mem := by
  obtain ⟨q,collected,same,_⟩ := root.previous run (back := switchPrior 19)
    (j := directPc false) (by decide +kernel) (by decide) (by decide) rfl
  exact ⟨q,collected,same⟩

theorem batch_collected
    (run : Execution (handler lib fuel depth) lib.cleanup BatchSite.switching.path.method post y
      (some 0) base x ps)
    (root : Occurs ps BorrowSite.batchKey.path.borrow r) :
    ∃ q, Occurs ps BatchSite.switching.path.extract q ∧ q.after = r.mem := by
  obtain ⟨q,collected,same,_⟩ := root.previous run (back := switchPrior 20)
    (j := BatchSite.switching.path.extract) (by decide +kernel) (by decide) (by decide) rfl
  exact ⟨q,collected,same⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
