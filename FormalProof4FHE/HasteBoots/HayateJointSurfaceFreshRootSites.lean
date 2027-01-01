module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRootVisits

@[expose] public section
/-! Locate each collection call before the next opening or handoff on all successful paths. -/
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
open Parents (Front atCell Seed)
open HayateRustUllbcRelocate (value push)
variable {packet ident : Datum} {idx : Nat}
open Loop.Wiring (Wired)
open HayateRustUllbcCall (Request)
variable {ptr : Addr} {req : Request}
open Cells (Services Choice)
open Erasure (State Base instrument)
open HayateRustCalls (Value)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open Loop.Wiring.Prelude (Radix Other)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {w : World}
    {device : Imports (Base T)} {svc : Services α T}
    {radix : Radix} {other : Other} {start stop : State α T}
variable {note : Erasure.Annotation α T} {func : PureFn}
open HayateRustVerifiers (role)
open Loop (overwrite)
open Loop.Wiring.Prelude (observedSlot)
variable {b : Bool} {last mid : Heap}

inductive BatchSite where
  | fused | prefixed | switching

/-- Blocks from the collection call to the extraction of its vector.
The final column gives the local that receives the Result. -/
structure BatchPath where
  method : Nat
  collect : Nat
  adjust : Nat
  branch : Nat
  inspect : Nat
  extract : Nat
  slot : Nat

def BatchSite.path : BatchSite → BatchPath
  | .fused => ⟨fused.id,325,327,328,329,330,436⟩
  | .prefixed => ⟨prefixed.id,428,432,436,438,441,596⟩
  | .switching => ⟨keyBatch.id,365,366,367,368,369,503⟩

def BatchSite.prior (site : BatchSite) : Incoming := fun j =>
  let a := site.path
  if j = a.extract then some a.inspect else
  if j = a.inspect then some a.branch else
  if j = a.branch then some a.adjust else
  if j = a.adjust then some a.collect else none

def BatchSite.region : BatchSite → Nat → Bool
  | .fused, j => 332 ≤ j && j ≤ 424 && !([334,337,341].contains j)
  | .prefixed, j => 445 ≤ j && j ≤ 573 &&
      !([447,448,450,453,454,456,460,462,463,468,469,475,476,477,483,485,486,
        492,493,494,498,499,500,507,508,516].contains j)
  | .switching, j => 371 ≤ j && j ≤ 385 && !([373,376,379].contains j)

def directMethod (rotation : Bool) := if rotation then direct.id else key.id
def directPc (rotation : Bool) := if rotation then 254 else 282
def directSlot (rotation : Bool) := if rotation then 330 else 329

set_option maxHeartbeats 130000000 in
theorem direct_path (boundary : Cells.Boundary lib)
    (visit : VisitedFrame lib pick entry fuel depth (directMethod b) x mem xs post ans y a ps) :
    ∃ p, Occurs ps (directPc b) p := by
  cases b
  · obtain ⟨_,later⟩ := required_visit (j := 297) (l := 16) boundary visit rfl (by decide +kernel)
    exact later.cross visit.2.2.2 (zone := fun j => 284 ≤ j && j ≤ 297)
      (by decide +kernel) (by decide) rfl rfl
  · obtain ⟨_,later⟩ := required_visit (j := 290) (l := 22) boundary visit rfl (by decide +kernel)
    exact later.cross visit.2.2.2 (zone := fun j => 256 ≤ j && j ≤ 322)
      (by decide +kernel) (by decide) rfl rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
