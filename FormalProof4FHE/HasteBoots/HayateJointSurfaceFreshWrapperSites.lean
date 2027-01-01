module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshWrapperReads

@[expose] public section
/-! Enumerate all eight possible private calls to the two deferred verification wrappers. -/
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

def parentPort (i j : Nat) (lift : Bool) :=
  if lift then
    (i == 5 && j == 297) || (i == 6 && j == 397) || (i == 7 && j == 546)
  else
    (i == 5 && j == 266) || (i == 6 && j == 346) || (i == 7 && j == 472) ||
    (i == 19 && j == 297) || (i == 20 && j == 385)

def sendsPort (i j k : Nat) :=
  if k == plainEntry.id then parentPort i j false else
  if k == liftEntry.id then parentPort i j true else true

def verifyPort (i : Nat) (block : HayateRustUllbc.BasicBlock) :=
  match block.exit with
  | .call inv .. => (route i block.number inv.func).all (sendsPort i block.number)
  | _ => true

set_option maxHeartbeats 155000000 in
set_option maxRecDepth 74000 in
theorem port_catalog :
    (List.range count).all (fun i => (sourceBody i).blocks.all (verifyPort i)) = true := by
  decide +kernel

theorem parent_port {block : HayateRustUllbc.BasicBlock} {inv : HayateRustUllbc.Invocation}
    {normal failure : Nat} (top : i < count) (hit : source i j = some block)
    (last : block.exit = .call inv normal failure)
    (target : route i j inv.func = some (deferredEntry lift)) :
    parentPort i j lift = true := by
  have found := List.all_eq_true.mp (List.all_eq_true.mp port_catalog i (List.mem_range.mpr top))
    block (List.mem_of_find?_eq_some hit)
  simp only [verifyPort,last,number hit,target] at found
  cases lift <;> exact found

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
