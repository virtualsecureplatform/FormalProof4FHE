module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBinderPaths

@[expose] public section
/-! Preserve the submitted packet and key setup through the two direct input dereferences. -/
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
open Loop.Wiring.Prelude (okValue decomp)
open Loop.Wiring (Wired)
variable {u : Nat}
open Loop (signal unequal Word)
open Loop.Wiring (taken)
open HayateRustUllbcEval (vectorLen)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {l : Nat}
def BinderSetup (d : Nat) (mem : Heap) : Prop :=
  ∃ a, mem (.localSlot d) = .pointer a none ∧ Loop.Wiring.Outer a ∧
    (switchingConfig a).load mem = some keyConfig

set_option maxHeartbeats 12000000 in
theorem Storage.binder_setup (safe : Storage lib)
    (frame : KeyFrame true k origin) (proof : KeyPacket api packet origin)
    (prior : Before lib 19 28 origin after) :
    BinderSetup 36 after ∧ KeyPacket api packet after := by
  obtain ⟨m,init,rest⟩ := (prior.walk
    (pcs := [0,2,4,5,8,12,16,20] ++ [23,26]) to_binder.1 (by decide) rfl).split
  obtain ⟨_,first,last⟩ := rest.uncons
  have keep := safe.walk (keep := [3,7]) (by decide) init (by decide +kernel)
  obtain ⟨mid,ops,held⟩ := safe.transfer (keep := [7,36]) (by decide) first (by decide +kernel)
  have active := held.trans (safe.step (keep := [7,36]) (by decide) last.single (by decide +kernel))
  obtain ⟨a,ref,secure,read⟩ := frame.setup
  have loaded : mid (.localSlot 36) = .pointer a none := by
    refine ops.extract (lo := 8) (len := 1) ((keep.slot (by decide)).trans ref)
      (by decide +kernel) ?_
    intro before live
    rw [←overwrite live]
    rfl
  have inputs := ops.kept (keep := [7]) (by decide +kernel)
  have saved : Shielded true [7] origin after :=
    (keep.thin (by simp)).trans ((shielded_of_kept inputs).trans (active.thin (by simp)))
  obtain ⟨ℓ,ok,cell,source⟩ := proof
  exact ⟨⟨a,(active.slot (by decide)).trans loaded,secure.outer,
    (saved.load (ptr := switchingConfig a) secure).trans read⟩,ℓ,ok,
    (saved.thin (more := []) (by simp) _ ok).trans cell,(saved.slot (by decide)).trans source⟩

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
