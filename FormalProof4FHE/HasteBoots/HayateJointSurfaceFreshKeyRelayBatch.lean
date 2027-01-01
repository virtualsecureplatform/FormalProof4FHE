module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshKeyRelayDirect

@[expose] public section
/-! Unify the two batch handoffs and identify the transcript slot, configuration and packet projection. -/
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
def relayMethod (pre : Bool) := if pre then 7 else 6
def relayPc (pre : Bool) := if pre then 545 else 396
def relaySlots (pre : Bool) := if pre then 741 else 589
def relayTx (pre : Bool) := if pre then 165 else 145
def relayField (pre : Bool) := if pre then 8 else 9
def relayTag (pre : Bool) := if pre then 46 else 45
def relayStart (pre : Bool) := if pre then 536 else 385
def relayBefore (pre : Bool) := if pre then [519,524,528,532] else [369,373,377,381]
def relayRest (pre : Bool) := if pre then [539,542] else [389,393]
def relayTail (pre : Bool) := relayBefore pre ++ (relayStart pre :: relayRest pre)
def relayShape (pre : Bool) (api : Surface) :=
  if pre then Parents.PrefixSurface api else api = .batch16

set_option maxHeartbeats 20000000 in
theorem batch_relay (walk : Walk lib (relayMethod pre) (relayTail pre) mem m₀)
    (sent : Sends (relayMethod pre) (relayPc pre) 18 m₀ after)
    (safe : Foreign lib) (slices : Slicing lib) (input : Main packet api mem)
    (variant : relayShape pre api) (fixed : value push packet = packet)
    (counted : Parents.Counted packet api k) : KeyRelay false api packet k after := by
  have lengths : GateSlice k m₀ (relaySlots pre + 6) := by
    cases pre with
    | false =>
      have ty : Parents.tagFor api = 45 := by rw [show api = .batch16 from variant];rfl
      exact batch_length walk safe slices (input.counted counted ty)
    | true =>
      have ty : Parents.tagFor api = 46 := by
        change Parents.PrefixSurface api at variant
        rcases variant with rfl | rfl <;> rfl
      exact nand_length walk safe slices (input.counted counted ty)
  obtain ⟨⟨a,ptr,cfg⟩,ℓ,cell,data⟩ := input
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
  have tx : mid (.localSlot (relaySlots pre)) = localPointer (relayTx pre) :=
    body.set (idx := 6) (len := 2) (by cases pre <;> rfl) (fun _ => by cases pre <;> rfl)
  have saved := exit.trans (walk_kept rest safe (by cases pre <;> decide +kernel))
  have result := (saved.slot_eq (List.mem_cons_of_mem _ List.mem_cons_self)).trans main
  have payload := (held.slot_eq List.mem_cons_self).trans data
  have next := key_sent (ty := relayTag pre) (f := relayField pre) (d₃ := if pre then 759 else 607)
    sent result lengths payload (by cases pre <;> rfl) (by cases pre <;> decide +kernel)
    (by cases pre <;> rfl) (by cases pre <;> rfl) (by cases pre <;> rfl)
    (by cases pre <;> rfl) (by intro m h;rw [←overwrite h];cases pre <;> rfl)
  have shape : Parents.embeddedKey (relayTag pre) (relayField pre) (Parents.rotation api ℓ) =
      Parents.switching api ℓ := by
    cases pre with
    | false => rw [show api = .batch16 from variant];rfl
    | true =>
      change Parents.PrefixSurface api at variant
      rcases variant with rfl | rfl <;> rfl
  obtain ⟨_,_,_,ops,_,_,args⟩ := sent.unpack (keep := []) (by cases pre <;> rfl)
  have last := ops.kept (keep := [relaySlots pre]) (by cases pre <;> decide +kernel)
  have receiver := (last.slot_eq List.mem_cons_self).trans ((saved.slot_eq List.mem_cons_self).trans tx)
  exact relay_payload (id := relayTx pre) next.storage (cfg.kept held)
    ((held.allocations _).trans cell) fixed next.setup (by rw [←shape];exact next.payload)
    ((args 0 (relaySlots pre) (by cases pre <;> rfl)).trans (congrArg (value push) receiver))
    (fun _ => next.gates)

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
