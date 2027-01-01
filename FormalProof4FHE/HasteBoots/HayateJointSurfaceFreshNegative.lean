module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBackstep

@[expose] public section
/-! Read the Boolean consumed on the false edge of a Rust branch. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply)
open HayateRustEntry (Entry)
open HayateRustAccepted (Surface)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
variable {α S : Type} {i j n k l dst fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S} {s : Surface}
    {x y : S} {mem post first after : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {v : Entry}
open Parents (Before)
open Loop (Incoming uniqueFrom)
open Loop.Wiring.Prelude (Transition)
variable {back : Incoming}
open HayateRustUllbc (BasicBlock)
open HayateRustUllbcExit (readBits)
open HayateRustUllbcHeap renaming Address → Addr
open Loop.Wiring.Prelude (Walk)
open Parents (batchPrior walk_kept Foreign)
open Loop.Wiring (Kept Outer)
variable {slot ty yes : Nat}

theorem EdgeAt.negative (e : EdgeAt lib i j dst mem after)
    (code : source i j = some ⟨j,[],.bool (.move (.slot slot ty)) yes dst⟩)
    (different : dst ≠ yes) : mem (.localSlot slot) = .bits 0 := by
  obtain ⟨p,_,_,valid,pc,step,rfl,_⟩ := e
  have hit := valid.hit
  rw [pc,code] at hit
  have raw := Option.some.inj hit
  have localRun := valid.localRun
  rw [←raw] at localRun
  have mid : p.mem = p.middle := Option.some.inj localRun
  have silent : quiet p.raw.exit = true := by rw [←raw]; rfl
  have finish := valid.leaves
  rw [Loop.quiet_frame valid.called silent,←mid,←raw,step] at finish
  rcases HayateRustUllbcExit.branch finish with got | other
  · obtain ⟨val,load,bits,_⟩ := HayateRustUllbcExit.bits got.1
    change (p.mem (.localSlot slot)).present = some val at load
    cases val <;> try contradiction
    cases Option.some.inj bits
    cases atSlot : p.mem (.localSlot slot) <;> rw [atSlot] at load <;>
      first | contradiction | exact Option.some.inj load
  exact (different (Option.some.inj other.2)).elim

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
