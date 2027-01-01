module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshInterval

@[expose] public section
/-! Certify the control-flow intervals for the direct, fused and prefixed layout builders. -/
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
structure RotationPath where
  collect : Nat
  query : Nat
  examine : Nat
  slot : Nat
  build : List Nat

def rotationPath : Entry → RotationPath
  | .direct16 => ⟨254,256,258,346,[260,262]⟩
  | .batch => ⟨330,332,336,461,
      [339,342,345,350,354,356,358,359,362,363,368,372,376,379,383,387,391]⟩
  | .general17 => ⟨441,445,452,617,
      [458,464,471,481,489,495,501,502,509,510,518,523,527,530,534]⟩

def layoutBlocks (v : Entry) (lift : Bool) :=
  if lift then (rotationPath v).build else []

def rotationPrior : Nat → Incoming
  | 5 => fun
    | 256 => some 254
    | 258 => some 256
    | _ => none
  | 6 => fun
    | 332 => some 330
    | 336 => some 332
    | _ => none
  | 7 => fun
    | 445 => some 441
    | 452 => some 445
    | _ => none
  | _ => fun _ => none

set_option maxHeartbeats 100000000 in
theorem rotation_unique (v : Entry) :
    uniqueFrom (role true v) (rotationPrior (role true v)) = true := by
  cases v <;> decide +kernel

set_option maxHeartbeats 100000000 in
theorem layout_interval (v : Entry) (lift : Bool) :
    tracedInterval (role true v) (rotationPath v).examine
      (rootBorrow true v lift).path.borrow (layoutBlocks v lift) = true := by
  cases v <;> cases lift <;> decide +kernel

set_option maxHeartbeats 100000000 in
theorem layout_retains (v : Entry) (lift : Bool) :
    (layoutBlocks v lift).all (layoutClear (rootBorrow true v lift).region (role true v)) = true := by
  cases v <;> cases lift <;> decide +kernel

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
