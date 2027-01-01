module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyRelayEntry

@[expose] public section
/-! Recover the direct switching call from its actual parent arguments at blocks 286 and 290. -/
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
open HayateRustUllbc (Place)
open HayateRustUllbcMove (take)
open HayateRustUllbcHeap (operand)
open Loop.Wiring.Prelude (keyConfig switchingConfig)
variable {src dst ty off : Nat} {place : Place}
variable {solo : Bool}
open HayateRustUllbcHeap (Root)
open HayateRustUllbcEffects (Change)
open HayateRustUllbcEffects (base destination follow store_away Path)
open HayateRustUllbcWriteback (Updates)
variable {key : Bool} {cs : List Change} {c : Change} {loans : List Path}
    {loc : Root} {more : List Nat}
open HayateRustUllbc (Invocation End BasicBlock)
open HayateRustUllbcExit (leave drop)
open Loop.Wiring.Scratch (direct allowed writable operation write_kept take_kept unchanged)
open Parents (AtExit Issued Prepared mutableAt)
variable {inv : Invocation} {exit : End} {bb : BasicBlock} {event : Option Receipt}
variable {pc : Option Nat}
open Loop.Wiring.Prelude (Walk)
open Loop (indexAt countWith)
open Parents (segment localPointer)
variable {pcs : List Nat} {back : Incoming} {origin : Heap}
open Parents (readPart)
variable {id tag slot : Nat}
variable {P : Heap → Prop} {exceptions : List Nat}
open Loop.Wiring.Prelude (Other Radix primitive keyPrior keyEntryPCs GateSlice okValue)
variable {radix : Radix} {other : Other}
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring.Prelude (keyPath_ok keyEntry_ok)
variable {m₀ : Heap}
open Parents (Nested Main Configuration switchAddress rotation switching switching_push
  ambient outer_push Counted Foreign Slicing)
variable {api : Surface} {packet : Datum} {ℓ : Nat} {a₀ a₁ : Addr}
set_option maxHeartbeats 12000000 in
theorem Storage.direct_relay (safe : Storage lib)
    (nested : Nested lib 5 290 17 origin after)
    (input : Main packet .direct16 origin) (fixed : value push packet = packet) :
    KeyRelay true .direct16 packet k after := by
  obtain ⟨mem,before,sent⟩ := nested
  obtain ⟨start,prior,path⟩ := before.segment (srcPC := 286) (pcs := [286])
    (transcript_unique _ rfl) (by decide) rfl
  have kept := safe.direct_prefix prior
  obtain ⟨⟨a,ref,cfg⟩,ℓ,cell,data⟩ := input
  obtain ⟨mid,body,exit⟩ := safe.transfer (keep := [4,428,432]) (by decide)
    path.single (by decide +kernel)
  have write := exit.kept
  have setup : mid (.localSlot 432) = .pointer (switchAddress a) none := by
    refine body.extract (lo := 11) (len := 2) ((kept.slot_eq (by decide)).trans ref) rfl ?_
    intro m h
    rw [←overwrite h]
    rfl
  have tx : mid (.localSlot 428) = localPointer 99 :=
    body.set (idx := 3) (len := 2) rfl (fun _ => rfl)
  have early := body.kept (keep := [4]) (by decide +kernel)
  have through := (kept.thin (other := [4]) (by simp)).trans
    (early.trans (write.thin (other := [4]) (by simp)))
  have proof := (through.slot_eq List.mem_cons_self).trans data
  obtain ⟨last,t,ys,ops,hold,out,args⟩ := sent.unpack (keep := []) rfl
  have saved := ops.kept (keep := [428,432]) (by decide +kernel)
  have packetRef : last (.localSlot 440) = .pointer (Parents.switching .direct16 ℓ) none := by
    refine ops.extract (lo := 9) (len := 2) proof rfl ?_
    intro m h
    rw [←overwrite h]
    rfl
  have cfgRef := (saved.slot_eq (d := 432) (by decide)).trans
    ((write.slot_eq (by decide)).trans setup)
  have transcript := (saved.slot_eq (d := 428) (by decide)).trans
    ((write.slot_eq (by decide)).trans tx)
  exact relay_payload (i := 17) (id := 99) ⟨t,ys,hold,out⟩ (cfg.kept through)
    ((through.allocations _).trans cell) fixed
    ((args 2 432 rfl).trans (congrArg (value push) cfgRef))
    ((args 6 440 rfl).trans (congrArg (value push) packetRef))
    ((args 0 428 rfl).trans (congrArg (value push) transcript)) (by intro h;cases h)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
