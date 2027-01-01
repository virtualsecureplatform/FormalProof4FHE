module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshCollectorCounters

@[expose] public section
/-! Recover gate counts, digits and both setup dimensions at the end of the rotation prologues. -/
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
def cfgSlot : Entry → Nat
  | .direct16 => 38
  | .batch => 57
  | .general17 => 37

def dSlot : Entry → Nat
  | .direct16 => 49
  | .batch => 68
  | .general17 => 48

def watchRotation (v : Entry) := [cfgSlot v,dSlot v] ++ (match v with | .direct16 => [] | _ => [11])

structure RotationReady (v : Entry) (k : Nat) (origin mem : Heap) : Prop where
  setup : ∃ a, mem (.localSlot (cfgSlot v)) = .pointer a none ∧
    Loop.Wiring.Outer a ∧ a.load origin = some mainConfig
  digits : mem (.localSlot (dSlot v)) = .bits 8
  single : v = .direct16 → k = 1
  gates : v ≠ .direct16 → mem (.localSlot 11) = .bits k

theorem RotationReady.slots (start : RotationReady v k origin mem)
    (same : ∀ d ∈ watchRotation v, after (.localSlot d) = mem (.localSlot d)) :
    RotationReady v k origin after := by
  obtain ⟨a,ref,out,read⟩ := start.setup
  refine ⟨⟨a,(same _ (by cases v <;> decide)).trans ref,out,read⟩,
    (same _ (by cases v <;> decide)).trans start.digits,start.single,?_⟩
  intro many
  exact (same _ (by cases v <;> first | contradiction | decide)).trans (start.gates many)

theorem RotationReady.existing (start : RotationReady v k origin mem)
    (held : Existing origin mem) : RotationReady v k mem mem := by
  obtain ⟨a,ref,out,read⟩ := start.setup
  exact ⟨⟨a,ref,out,held.load out read⟩,start.digits,start.single,start.gates⟩

theorem RotationReady.kept (start : RotationReady v k mem mem)
    (held : Loop.Wiring.Kept (watchRotation v) mem after) : RotationReady v k after after := by
  have step := start.slots (after := after) fun _ h => held.slot_eq h
  obtain ⟨a,ref,out,read⟩ := step.setup
  exact ⟨⟨a,ref,out,(held.load out).trans read⟩,step.digits,step.single,step.gates⟩

theorem fused_ready (start : Main packet api mem) (gates : GateSlice k mem 3)
    (std : PreludeMethods lib radix other) (walk : Walk lib fused.id rotPath mem after) :
    RotationReady .batch k mem after := by
  have count := walk.rot_count std gates
  obtain ⟨a,ptr,cfg⟩ := start.setup
  rw [show rotPath = rotEntryPCs ++ 47 :: rotCfgPCs from rfl] at walk
  obtain ⟨_,entry,rest⟩ := walk.split
  obtain ⟨mid,set,tail⟩ := rest.uncons
  have prior := entry.kept std.safe rotEntry_ok
  have slot := set.rotConfig std.safe ((prior.slot_eq (by decide)).trans ptr)
  have kept := (prior.thin (other := []) (by simp)).trans (set.kept std.safe rfl)
  have current : (rotationConfig a).load mid = some mainConfig :=
    (kept.load (a₀ := rotationConfig a) cfg.outside).trans cfg.main
  have held := tail.kept std.safe rotCfg_ok
  exact ⟨⟨rotationConfig a,(held.slot_eq (by decide)).trans slot,cfg.outside,
    cfg.main⟩,
    tail.rot_digits std (cfg := rotationConfig a) cfg.outside slot current,
    by intro h; contradiction,fun _ => count⟩

set_option maxHeartbeats 36000000 in
theorem prefix_gate_slot (walk : Walk lib prefixed.id prePath mem after)
    (std : PreludeMethods lib radix other) (gates : GateSlice k mem 3) :
    after (.localSlot 11) = .bits k := by
  change Walk lib prefixed.id (0 :: 2 :: prePath.tail.tail) mem after at walk
  obtain ⟨_,first,rest⟩ := walk.uncons
  obtain ⟨_,second,tail⟩ := rest.uncons
  obtain ⟨a,input⟩ := gates
  have count := prefix_slice_length second std (first.retained std.safe input rfl)
  exact ((tail.kept (keep := [11]) std.safe (by decide +kernel)).slot_eq
    List.mem_cons_self).trans count

theorem prefix_ready (start : Main packet api mem) (gates : GateSlice k mem 3)
    (std : PreludeMethods lib radix other) (walk : Walk lib prefixed.id prePath mem after) :
    RotationReady .general17 k mem after := by
  have count := prefix_gate_slot walk std gates
  obtain ⟨a,ptr,cfg⟩ := start.setup
  rw [show prePath = preEntryPCs ++ 31 :: preCfgPCs from rfl] at walk
  obtain ⟨_,entry,rest⟩ := walk.split
  obtain ⟨mid,set,tail⟩ := rest.uncons
  have prior := entry.kept std.safe preEntry_ok
  have slot := set.preConfig std.safe ((prior.slot_eq (by decide)).trans ptr)
  have kept := (prior.thin (other := []) (by simp)).trans (set.kept std.safe rfl)
  have current : (rotationConfig a).load mid = some mainConfig :=
    (kept.load (a₀ := rotationConfig a) cfg.outside).trans cfg.main
  have held := tail.kept std.safe preCfg_ok
  exact ⟨⟨rotationConfig a,(held.slot_eq (by decide)).trans slot,cfg.outside,
    cfg.main⟩,
    tail.pre_digits std (cfg := rotationConfig a) cfg.outside slot current,
    by intro h; contradiction,fun _ => count⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
