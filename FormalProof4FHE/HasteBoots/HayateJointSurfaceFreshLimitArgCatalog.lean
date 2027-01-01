module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitReqArguments

@[expose] public section
/-! Check the complete set of private callers reaching the stacked loop arguments. -/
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

open HayateRustMir (events)
open HayateRustSimulation (events_append)
open HayateRustUllbcHeap (Root)
open Loop (outgoing outgoing_step)
open Erasure (State)
variable {T : Type} {l limit remaining : Nat} {D : Type} {mark : D} {pc : Option Nat}
    {ps₀ : List (Passage S)} {rule : Nat → Heap → Nat → Prop}
    {origin : Heap} {machine : Imports (State α T)} {point : Decode α (State α T)}
    {input : Input α (State α T)}
variable {start stop : State α T} {path : List (Passage (State α T))}
    {dst src : Nat}
variable {g : DigestLoop} {part part' : LoopPart}
variable {v₀ : LoopBound} {s₀ : Nat}
open Parents (mutableAt)
open Loop.Wiring.Scratch (plainStep resultMem)
open Loop.Wiring (Wired)
open Loop (quiet_frame producer)
open HayateRustUllbcEffects (Change effects)
open HayateRustUllbcStore (away replace root_eq)
variable {r : Nat} {cs : List Change} {w : Datum}

open Loop.Wiring.Prelude (Walk)
open Parents (readPart)
variable {ℓ tx size : Nat}
open HayateRustUllbcEffects (base)
variable {f : PureFn}
open Parents (Nested)
open HayateRustUllbc (BasicBlock Invocation)
open HayateRustVerifiers (role)
variable {inv : Invocation} {bb : BasicBlock} {it : DigestIter}
    {b : Bool} {v : Entry} {api : Surface} {a₀ a₁ : Addr}

def countFrames : List Nat := [22,24,62,76,77,86,90,91]

def countCaller (i j : Nat) : Nat → Bool
  | 22 => (i == 14 && j == 122) || (i == 16 && j == 104)
  | 24 => i == 22 && j == 34
  | 62 => i == 22 && j == 22
  | 76 => i == 24 && j == 29
  | 77 => i == 24 && j == 228
  | 86 => i == 76 && j == 27
  | 90 => i == 86 && j == 15
  | 91 => i == 90 && j == 90
  | _ => true

def checkCountCaller (i : Nat) (raw : BasicBlock) :=
  match raw.exit with
  | .call inv .. => (route i raw.number inv.func).all (countCaller i raw.number)
  | _ => true

set_option maxHeartbeats 182000000 in
set_option maxRecDepth 74000 in
theorem count_catalog :
    (List.range count).all (fun i => (sourceBody i).blocks.all (checkCountCaller i)) = true := by
  decide +kernel

theorem count_caller (top : i < count) (hit : source i j = some bb)
    (last : bb.exit = .call inv d n) (target : route i j inv.func = some k) :
    countCaller i j k = true := by
  have chosen := List.all_eq_true.mp (List.all_eq_true.mp count_catalog i (List.mem_range.mpr top))
    bb (List.mem_of_find?_eq_some hit)
  simp only [checkCountCaller,last,number hit,target] at chosen
  exact chosen

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
