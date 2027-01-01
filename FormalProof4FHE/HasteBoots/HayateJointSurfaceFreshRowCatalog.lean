module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowBorrow

@[expose] public section
/-! Classify all private calls into the twelve lookup argument transfers. -/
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
open Parents (localPointer atCell Existing)
open WhirProofBytes (Vec Index)
variable {packet : Datum} {path₀ path₁ : Nat → Addr} {matrix : Vec (Vec Index)}
open Loop.Wiring.Prelude (Radix Other)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
variable {radix : Radix} {other : Other} {solo : Bool} {ℓ₀ : Nat}
def rowAllowed (i j : Nat) : Nat → Bool
  | 13 => i == 5 && j == 168
  | 14 => (i == 6 && j == 227) || (i == 7 && j == 251)
  | 15 => i == 19 && j == 175
  | 16 => i == 20 && j == 278
  | 21 => (i == 13 && j == 69) || (i == 15 && j == 56)
  | 22 => (i == 14 && j == 122) || (i == 16 && j == 104)
  | 23 => i == 21 && j == 0
  | 24 => i == 22 && j == 34
  | 67 => (i == 23 || i == 24) && j == 88
  | _ => true

def checkRowCaller (i : Nat) (raw : BasicBlock) :=
  match raw.exit with
  | .call inv .. => (route i raw.number inv.func).all (rowAllowed i raw.number)
  | _ => true

set_option maxHeartbeats 182000000 in
set_option maxRecDepth 74000 in
theorem row_catalog :
    (List.range count).all (fun i => (sourceBody i).blocks.all (checkRowCaller i)) = true := by
  decide +kernel

theorem row_allowed (top : i < count) (hit : source i j = some bb)
    (last : bb.exit = .call inv d n) (target : route i j inv.func = some k) :
    rowAllowed i j k = true := by
  have chosen := List.all_eq_true.mp (List.all_eq_true.mp row_catalog i (List.mem_range.mpr top))
    bb (List.mem_of_find?_eq_some hit)
  simp only [checkRowCaller,last,number hit,target] at chosen
  exact chosen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
