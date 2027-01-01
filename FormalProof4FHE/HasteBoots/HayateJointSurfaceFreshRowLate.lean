module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowPrefix

@[expose] public section
/-! Recover the delayed transcript argument for each direct and batched decomposition call. -/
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
def rowTransmit : Nat → Nat
  | 13 => 80
  | 14 => 177
  | 15 => 68
  | 16 => 151
  | 22 => 57
  | _ => 0

def rowWrappers : List Nat := [13,14,15,16,22]

def transmitFrom : Nat → Nat
  | 13 => 58
  | 14 => 110
  | 15 => 45
  | 16 => 92
  | 22 => 32
  | _ => 0

def transmitSteps : Nat → List Nat
  | 13 => [62,66]
  | 14 => [116]
  | 15 => [49,53]
  | 16 => [98]
  | _ => []

def transmitOffset : Nat → Nat
  | 13 | 15 => 7
  | 14 | 16 => 8
  | _ => 9

set_option maxRecDepth 72000 in
set_option maxHeartbeats 27000000 in
theorem RowStorage.forwarded (safe : RowStorage lib)
    (start : RowLive i ℓ tx origin) (active : i ∈ rowWrappers)
    (prior : Before lib i (rowEnd i) origin mem)
    (ops : Locals i (rowEnd i) mem middle) :
    middle (.localSlot (rowTransmit i)) = txCell tx := by
  have valid : i ∈ rowFrames := by
    simp only [rowWrappers,List.mem_cons,List.not_mem_nil,or_false] at active
    rcases active with rfl | rfl | rfl | rfl | rfl <;> decide
  have history := safe.prefix_history start valid prior
  refine safe.relay (ℓ := ℓ) (src := transmitFrom i) (pcs := transmitSteps i)
    (off := transmitOffset i) ops history (fun _ h =>
    ⟨(start.kept h).proof,(start.kept h).transcript⟩) ?_ ?_ ?_
  · simp only [rowWrappers,List.mem_cons,List.not_mem_nil,or_false] at active
    rcases active with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
  · simp only [rowWrappers,List.mem_cons,List.not_mem_nil,or_false] at active
    rcases active with rfl | rfl | rfl | rfl | rfl <;> rfl
  intro m live
  rw [←overwrite live]
  simp only [rowWrappers,List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
