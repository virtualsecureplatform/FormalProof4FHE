module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshPureCollectors

@[expose] public section
/-! Retain all outer storage and caller input slots after collection and through batch result extraction. -/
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
def inputSlots := [1,2,4,7]

theorem ReadMethod.retains (read : ReadMethod lib p ev i j d fn f)
    (seen : Occurs ps j p)
    (run : Execution (handler lib fuel depth) lib.cleanup i post y (some 0) mem x ps)
    (ad : ReadOnlyAt lib i j f) (pc : Loop.producer i j = some (d,fn))
    (untouched : d ∉ keep) : Loop.Wiring.Kept keep ev.taken p.after := by
  obtain ⟨e,step,placed⟩ := read_only_call ad (seen.valid run) seen.pc pc
  have same := Option.some.inj (step.event.symm.trans read.event)
  subst e
  rw [placed]
  exact (Loop.Wiring.Scratch.unchanged ..).write _ untouched

theorem BatchSite.Stages.preserved (path : site.Stages lib base m₁ m₂ m₃ m₄ m₅ m₆)
    (safe : ReadOnly lib) :
    Loop.Wiring.Kept inputSlots m₂ m₆ := by
  have a := path.adjust.kept safe (keep := inputSlots) (by cases site <;> decide +kernel)
  have b := path.branch.kept safe (keep := inputSlots) (by cases site <;> decide +kernel)
  have c := path.inspect.kept safe (keep := inputSlots) (by cases site <;> decide +kernel)
  have d := path.extract.kept safe (keep := inputSlots) (by cases site <;> decide +kernel)
  exact ((a.trans b).trans c).trans d

theorem BorrowSite.inputs (bs : BorrowSite) : inputSlots ⊆ bs.region := by
  cases bs <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
