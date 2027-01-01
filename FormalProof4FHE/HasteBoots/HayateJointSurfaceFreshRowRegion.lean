module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowLoans

@[expose] public section
/-! Certify every incoming edge and all mutable private call sites before the lookup borrows. -/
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

open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
open HayateRustUllbc (Invocation End BasicBlock Place)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt Nested)
open Loop.Wiring.Prelude (Walk)
open HayateRustVerifiers (role)
variable {cs : List Change} {c : Change} {loans : List Path} {loc : Root}
    {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
    {pc : Option Nat} {ℓ src dst off len idx tag slot fn tmp : Nat} {origin : Heap}
    {pcs more : List Nat} {back : Incoming} {api : Surface} {b : Bool} {v : Entry}
open Parents (readPart)
variable {tx m : Nat} {F : Heap → Prop} {raw₀ : Datum}
def rowEnd : Nat → Nat
  | 13 => 69
  | 14 => 122
  | 15 => 56
  | 16 => 104
  | 22 => 34
  | 23 | 24 => 86
  | _ => 0

def rowMutable : Nat → List Nat
  | 13 => [12]
  | 15 => [0]
  | 23 | 24 => [29]
  | _ => []

def rowFrames : List Nat := [13,14,15,16,22,23,24]

def rowValid (i : Nat) :=
  decide (i < count) && (rowLocals i).all (rowSlots i).contains && rowRegion i (rowEnd i) &&
    (rowPrior i).all (guarded (rowLocals i) (rowMutable i) i)

set_option maxRecDepth 92000 in
set_option maxHeartbeats 55000000 in
theorem row_regions : rowFrames.all rowValid = true := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 14000000 in
theorem RowLive.borrowed (start : RowLive i ℓ tx mem)
    (safe : RowStorage lib) (prior : Parents.History lib i j origin mem F)
    (hold : ∀ m, F m → RowLive i ℓ tx m) (active : i ∈ rowFrames)
    (pc : j ∈ rowMutable i) :
    RowLoans i j ℓ keep mem := by
  simp only [rowFrames,List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [rowMutable,List.mem_singleton] at pc <;> try contradiction
  all_goals subst j
  · refine start.earlier (d := 17) (src := 7) (pcs := []) (off := 5) safe prior hold
      rfl rfl (by decide +kernel) rfl ?_
    intro m ref
    rw [←overwrite ref]
    rfl
  · refine start.immediate (d := 9) (off := 21) rfl rfl rfl ?_
    intro m ref
    rw [←overwrite ref]
    rfl
  all_goals
    refine start.immediate (d := 80) (off := 5) rfl rfl rfl ?_
    intro m ref
    rw [←overwrite ref]
    rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
