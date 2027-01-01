module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyCaller

@[expose] public section
/-! Obtain the switching frame and original packet for every reachable key verifier, including direct calls. -/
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
open Parents (walk_kept transfer key_sent batch_length nand_length)
variable {pre : Bool}
open Parents (Host Seed Front PrefixSurface)
structure KeyOrigin (lib : Imports S) (entry : Input α S) (packet : Datum) (k : Nat) : Prop where
  seed : Parents.Seed entry.api entry.gates entry.heap packet k
  host : Parents.Host lib
  storage : Storage lib
  fixed : value push packet = packet
  live : packet ≠ .vacant
  counted : entry.api ≠ .direct16 → Parents.Counted packet entry.api k

theorem KeyOrigin.relay (init : KeyOrigin lib entry packet k)
    (seen : Reach lib pick entry (relayId solo) x mem xs ans y a) :
    KeyRelay solo entry.api packet k (enter (relayId solo) mem xs) := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,single,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases solo <;> decide)
  have front := Parents.front_of_reach init.seed init.host.foreign init.fixed parent
  cases solo with
  | true =>
    change (i == 5 && j == 290) = true at single
    simp only [Bool.and_eq_true,beq_iff_eq] at single
    obtain ⟨rfl,rfl⟩ := single
    obtain ⟨variant,data⟩ := front.direct rfl
    rw [variant] at data ⊢
    exact init.storage.direct_relay call data init.fixed
  | false =>
    change Parents.allowed i j 18 = true at batch
    simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at batch
    rcases batch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · obtain ⟨variant,input,_⟩ := front.fused rfl
      obtain ⟨_,_,start,walk,sent⟩ :=
        call.batchTail init.host.foreign init.host.drops input init.live
      exact batch_relay (pre := false) walk sent init.host.foreign init.host.slices start
        variant init.fixed (init.counted (by rw [variant];decide))
    obtain ⟨variant,input⟩ := front.prefixed rfl
    obtain ⟨_,_,start,walk,sent⟩ :=
      call.nandTail init.host.foreign init.host.drops init.host.boxes input init.live
    have other : entry.api ≠ .direct16 := by
      rcases variant with v | v <;> rw [v] <;> decide
    exact batch_relay (pre := true) walk sent init.host.foreign init.host.slices start
      variant init.fixed (init.counted other)

theorem KeyOrigin.frame (init : KeyOrigin lib entry packet k)
    (seen : Reach lib pick entry (keySite solo).path.method x mem xs ans y a)
    (one : solo = true → k = 1) :
    let start := enter (keySite solo).path.method mem xs
    KeyFrame solo k start ∧ KeyPacket entry.api packet start := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,single,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases solo <;> decide)
  have edge : i = relayId solo ∧ j = 0 := by
    cases solo with
    | false =>
      change (i == 18 && j == 0) = true at batch
      simpa [relayId] using batch
    | true =>
      change (i == 17 && j == 0) = true at single
      simpa [relayId] using single
  obtain ⟨rfl,rfl⟩ := edge
  exact (init.relay parent).finish call init.fixed one

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
