module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDominates

@[expose] public section
/-! Successful batch and prefix paths must have taken the row equality branch. -/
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
open Loop.Wiring.Prelude (Walk rotPrior rotPath_ok prePrior prePath_ok Methods Radix Other)
open Loop (outgoing Word signal same_value unequal)
open Parents (VectorAt finalRows)
open Loop.Wiring (Wired)
open HayateRustUllbcHeap renaming Address → Addr
variable {radix : Radix} {other : Other} {zone : Nat → Bool} {prev : Nat}
    {ty d slot : Nat} {ptr : Addr} {keep : List Nat}

def rowsZone (j : Nat) := (87 ≤ j && j ≤ 136 && j != 109) || j == 142 || j == 146 || j == 149

set_option maxHeartbeats 100000000 in
theorem prefix_row_path (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth prefixed.id x mem xs post ans y a ps) :
    ∃ m, Before lib prefixed.id 85 (enter prefixed.id mem xs) m := by
  obtain ⟨_,later⟩ := required_pc (j := 149) (l := 6) boundary visit rfl (by decide +kernel)
  exact checkpoint later (zone := rowsZone) (by decide +kernel) (by decide) rfl rfl

set_option maxHeartbeats 75000000 in
theorem fused_row_path (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth fused.id x mem xs post ans y a ps) :
    ∃ m, Before lib fused.id 24 (enter fused.id mem xs) m := by
  obtain ⟨_,later⟩ := required_pc (j := 33) (l := 2) boundary visit rfl (by decide +kernel)
  exact checkpoint later (zone := fun j => 25 ≤ j && j ≤ 33)
    (by decide +kernel) (by decide) rfl rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
