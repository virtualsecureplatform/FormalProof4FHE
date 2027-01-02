module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshHeaderKeyFront

@[expose] public section
/-! Follow the switching subkey as each rotation body prepares its handoff. -/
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
open Parents (mainAddress switchAddress atCell Pass)
open NativeRootMessage (Digest)
open HayateRustUllbcHeap (Root)
open HayateSetupBytes (Roots Switching)
variable {front : Bool} {pub : HayateSetupBytes.Setup} {sw : Switching}
    {ren : Root → Root} {bucket : Heap} {fields₀ : HeaderData}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}

def RelaySetup (mem : Heap) (sw : Switching) :=
  ∃ a, Loop.Wiring.Outer a ∧ mem (.localSlot 3) = .pointer (migrate push a) none ∧
    (migrate push a).load mem = some (switchCell sw)

theorem FullSetup.relay (key : FullSetup mem ptr pub) (copy : ambient i mem after)
    (ref : after (.localSlot 3) = .pointer (migrate push (switchAddress ptr)) none) :
    RelaySetup after pub.2.2 := by
  have moved := copy.load (a₀ := switchAddress ptr) key.out (switch_loaded key.load)
  rw [switch_fixed] at moved
  exact ⟨switchAddress ptr,key.out,ref,moved⟩

set_option maxHeartbeats 12000000 in
theorem Storage.direct_setup (safe : Storage lib)
    (nested : Nested lib 5 290 17 origin after)
    (input : HoldsSetup false origin pub) : RelaySetup after pub.2.2 := by
  obtain ⟨mem,before,sent⟩ := nested
  obtain ⟨start,prior,path⟩ := before.segment (srcPC := 286) (pcs := [286])
    (transcript_unique _ rfl) (by decide) rfl
  have kept := safe.direct_prefix prior
  obtain ⟨a,ref,key⟩ := input
  obtain ⟨mid,body,exit⟩ := safe.transfer (keep := [4,428,432]) (by decide)
    path.single (by decide +kernel)
  have setup : mid (.localSlot 432) = .pointer (switchAddress a) none := by
    refine body.extract (lo := 11) (len := 2) ((kept.slot_eq (by decide)).trans ref) rfl ?_
    intro m h
    rw [←overwrite h]
    rfl
  have early := body.kept (keep := [4]) (by decide +kernel)
  have current := ((key.kept kept).kept early).kept exit.kept
  obtain ⟨last,t,ys,ops,hold,out,args⟩ := sent.unpack (keep := []) rfl
  have saved := ops.kept (keep := [428,432]) (by decide +kernel)
  have cfgRef := (saved.slot_eq (d := 432) (by decide)).trans
    ((exit.kept.slot_eq (by decide)).trans setup)
  exact current.relay (i := 17) ⟨t,ys,hold,out⟩
    ((args 2 432 rfl).trans (congrArg (value push) cfgRef))

set_option maxHeartbeats 18000000 in
theorem batch_setup (walk : Walk lib (relayMethod pre) (relayTail pre) mem m₀)
    (sent : Sends (relayMethod pre) (relayPc pre) 18 m₀ after)
    (safe : Foreign lib) (input : HoldsSetup false mem pub) :
    RelaySetup after pub.2.2 := by
  obtain ⟨a,ptr,key⟩ := input
  have held := walk_kept (keep := [4]) walk safe (by cases pre <;> decide +kernel)
  unfold relayTail at walk
  obtain ⟨_,first,part⟩ := walk.split
  obtain ⟨_,view,rest⟩ := part.uncons
  have heldKey := walk_kept (keep := [2]) first safe (by cases pre <;> decide +kernel)
  obtain ⟨mid,body,exit⟩ := Parents.transfer (keep := [relaySlots pre,relaySlots pre + 4]) view safe
    (by cases pre <;> decide +kernel)
  have main : mid (.localSlot (relaySlots pre + 4)) = .pointer (switchAddress a) none := by
    apply body.extract (lo := 14) (len := 2) ((heldKey.slot_eq (by decide)).trans ptr)
      (by cases pre <;> rfl)
    intro m h
    rw [←overwrite h]
    cases pre <;> rfl
  have saved := exit.trans (walk_kept rest safe (by cases pre <;> decide +kernel))
  have result := (saved.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans main
  obtain ⟨_,t,ys,ops,hold,out,args⟩ := sent.unpack (keep := []) (by cases pre <;> rfl)
  have last := ops.kept (keep := [relaySlots pre + 4]) (by cases pre <;> decide +kernel)
  exact (key.kept held).relay (i := 18) ⟨t,ys,hold,out⟩
    ((args 2 (relaySlots pre + 4) (by cases pre <;> rfl)).trans
      (congrArg (value push) ((last.slot_eq List.mem_cons_self).trans result)))

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
