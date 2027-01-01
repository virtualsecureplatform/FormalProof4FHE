module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshRotationPositions

@[expose] public section
/-! Read the Some payload of lift_logical_rows and keep it across construction of the layout vector. -/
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
variable {idx : Nat} {w : Heap}
open Parents (Nested ambient outer_push Foreign Existing walk_kept retain)
open Loop.Wiring.Prelude (Walk Other)
open HayateRustUllbcEffects (base)
variable {a₀ a₁ : Addr} {origin : Heap} {api : Surface} {ℓ : Nat} {num : Option Nat}
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open HayateRustUllbcStore (replace root_eq)
variable {src dst tmp off ty ty' : Nat} {place : Place}
open Loop.Wiring.Prelude (Radix GateSlice)
open Loop (indexAt countWith)
open Parents (Main rotation switching Front)
variable {solo : Bool} {packet : Datum} {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (mainConfig rotationConfig rotPath prePath rotPrior prePrior
  rotPath_ok prePath_ok rotEntryPCs preEntryPCs rotCfgPCs preCfgPCs rotEntry_ok preEntry_ok
  rotCfg_ok preCfg_ok)
variable {ad : StatementAdapters}
open Parents (Prepared)
open HayateRustUllbcStore (away)
def heightSlot : Entry → Nat
  | .direct16 => 349
  | .batch => 464
  | .general17 => 620

def heightPrior (v : Entry) : Incoming := fun pc =>
  if pc = liftEdge v true then some (rotationPath v).examine else none

def watchHeight (v : Entry) := heightSlot v :: watchRotation v

set_option maxHeartbeats 120000000 in
theorem height_paths (v : Entry) :
    uniqueFrom (role true v) (heightPrior v) = true ∧
    tracedInterval (role true v) (liftEdge v true) (rootBorrow true v true).path.borrow
      (rotationPath v).build.tail = true ∧
    (rotationPath v).build.tail.all (layoutClear (watchHeight v) (role true v)) = true := by
  cases v <;> decide +kernel

theorem height_written
    (prep : Prepared (role true v) (liftEdge v true) mem middle taken xs)
    (set : mem (.localSlot (rotationPath v).slot) = rowsReply (some n)) :
    taken (.localSlot (heightSlot v)) = .bits n := by
  rw [(prep.hold [heightSlot v] (by cases v <;> rfl)).slot_eq List.mem_cons_self]
  apply prep.body.extract (lo := 1) (len := 1) set (by cases v <;> rfl)
  intro m live
  rw [←overwrite live]
  cases v <;> rfl

theorem layout_height (adapters : LayoutMethods lib)
    (step : Transition lib (role true v) (liftEdge v true) mem after)
    (set : mem (.localSlot (rotationPath v).slot) = rowsReply (some n)) :
    after (.localSlot (heightSlot v)) = .bits n := by
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := step
  have pair : Loop.producer (role true v) p.number =
      some (heightSlot v + 3,136) := by rw [here]; cases v <;> rfl
  obtain ⟨e,event,_,reply,stored,_⟩ := Loop.produced pair valid rfl
  have obs := valid.called
  rw [event] at obs
  obtain ⟨⟨_,_,last⟩,call⟩ := obs.visible
  have args := Parents.prepared valid.hit last valid.localRun call.prepared
  have build : buildsLayouts (role true v) p.number = true := by rw [here];cases v <;> rfl
  have writes := adapters.writes _ _ _ _ _ _ _ build reply
  have post : Loop.Wiring.Kept [heightSlot v] e.taken e.written :=
    Parents.local_effects call.changed writes (by rw [here];cases v <;> rfl)
  rw [here] at args
  rw [stored,away (by simp),post.slot_eq List.mem_cons_self]
  exact height_written args set

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
