module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshDominates

@[expose] public section
/-! Read an equality test from the raw instructions and the exact outgoing edge. -/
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

def acceptsZero (i j dst slot : Nat) :=
  (control i j).any fun b =>
    Loop.refers slot (dst+1) (b.endOp.exits (methods i).checked)

theorem EdgeAt.zero (edge : EdgeAt lib i j dst mem after)
    (top : i < count) (rule : acceptsZero i j dst slot = true)
    (computed : signal i j slot mem = some n) : n = 0 := by
  obtain ⟨p,_,_,valid,rfl,step,rfl,_⟩ := edge
  rw [acceptsZero,valid.project,Option.any_some] at rule
  have jp := jump (MachineCode.start p.current) (exitOK valid.hit).1 valid.leaves
    (by rw [step]; simp) () (siteHooks i p.raw.number)
  dsimp only at jp
  rw [valid.aligned.exit,result top,step] at jp
  have exit : HayateRustMir.Exit (methods i) p.code (observe p.current)
      (p.code.endOp.exits (methods i).checked) _ (dst+1) := precise jp ()
  exact (Loop.actual valid rfl computed).symm.trans (Loop.references exit rule)

theorem EdgeAt.compare (edge : EdgeAt lib i j dst mem after)
    (top : i < count) (rule : acceptsZero i j dst slot = true)
    (left : n < 2^64) (right : k < 2^64)
    (computed : signal i j slot mem = some (unequal n k)) : n = k :=
  same_value left right (edge.zero top rule computed)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
