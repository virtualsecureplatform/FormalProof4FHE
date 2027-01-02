module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRowTransition

@[expose] public section
/-! Slots and imported steps that can precede the last use of the submitted lookup object. -/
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
def rowSlot : Nat → Nat
  | 16 => 5
  | 22 => 7
  | _ => 6

def rowSlots : Nat → List Nat
  -- Retain the original digit slices in slot 5 for ordered_sources after the binding calls.
  | 13 => [1,5,6,17,80]
  | 14 => [1,6,177]
  | 15 => [1,5,6,68]
  | 16 => [1,5,151]
  | 22 => [1,7,57]
  -- Preserve the helper, registry and requests, unmasked mode, preflight results,
  -- used-slot vector, and the integer multiplicity budget through the shape checks.
  | 23 | 24 => [1,2,3,4,5,6,7,8,11,27,74,75,76,88,93]
  | _ => []

def rowPrior : Nat → List Nat
  | 13 =>
    [0,2,3,5,6,7,10,12,14,16,17,19,20,23,26,28,32,36,37,40,44,47,49,51,53,55,56,58,62,66]
  | 14 =>
    [0,2,5,9,11,13,15,17,18,21,25,27,28,30,32,34,36,38,40,42,43,46,49,53,56,58,59,61,62,
     63,65,67,69,71,73,75,77,80,81,85,86,90,91,96,98,101,102,105,106,109,110,114,116,119,
     124,127,130,132,133,137,142,146,150,154,160]
  | 15 => [0,2,4,5,8,12,14,15,17,21,24,27,28,31,35,38,40,42,43,45,49,53]
  | 16 =>
    [0,2,5,9,11,13,15,17,18,21,25,27,28,30,32,34,36,38,40,41,43,44,45,47,49,51,53,55,57,59,
     62,63,67,68,72,73,78,80,83,84,87,88,91,92,96,98,101,106,109,112,114,115,119,124,128,132,
     136,142]
  | 22 => [0,2,4,6,8,9,12,16,18,20,22,26,29,32]
  | 23 | 24 =>
    [0,2,4,6,7,11,13,15,18,22,24,26,27,28,29,30,31,32,33,35,36,39,40,44,45,48,49,50,52,53,
     56,57,58,60,61,62,64,65,66,69,71,73,75,76,78,80,81,82,84,85]
  | _ => []

theorem row_thin (sub : keep.all more.contains = true)
    (ok : rowWrite more d mem xs c = true) : rowWrite keep d mem xs c = true := by
  unfold rowWrite staysOff at *
  cases found : (destination mem xs c).bind base with
  | none => rfl
  | some r =>
    rw [found] at ok
    cases r with
    | localSlot a =>
      simp only [Option.all_some,rowTarget,Bool.not_eq_true'] at ok ⊢
      by_contra bad
      have live := List.all_eq_true.mp sub a (by simpa using bad)
      rw [live] at ok
      contradiction
    | _ => exact ok

structure RowStorage (lib : Imports S) : Prop where
  clean : lib.cleanup = Parents.discard
  scope : ∀ i j, j ∈ rowPrior i → RowImport lib i j (rowSlot i) (rowSlots i)
  slice : ∀ v, ReadOnlyAt lib (algebraFor v) 86 derefVec

theorem RowStorage.protects (safe : RowStorage lib) (inZone : j ∈ rowPrior i)
    (ok : keep.all (rowSlots i).contains = true) : RowImport lib i j (rowSlot i) keep := by
  intro x m req ans y issue call
  have all := safe.scope i j inZone _ _ _ _ _ issue call
  exact List.all_eq_true.mpr fun c h => row_thin ok (List.all_eq_true.mp all c h)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
