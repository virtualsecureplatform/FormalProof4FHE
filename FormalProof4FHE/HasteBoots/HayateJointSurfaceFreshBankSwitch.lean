module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshBankRelay

@[expose] public section
/-! Track the public switching key into each verifier frame. -/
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
variable {bank : Bool → List Digest} {ds : List Digest} {front : Bool}
open Parents (localPointer transfer Slicing)
variable {pre : Bool} {m₀ : Heap}
theorem KeyOrigin.relay_bank (init : KeyOrigin lib entry packet k) (data : BankStart entry bank)
    (seen : Reach lib pick entry (relayId solo) x mem xs ans y a) :
    RelayBank (enter (relayId solo) mem xs) (bank false) := by
  obtain ⟨i,j,_,_,_,_,_,_,parent,batch,single,call⟩ :=
    parent_frame seen (by cases entry.api <;> cases solo <;> decide)
  cases solo with
  | true =>
    change (i == 5 && j == 290) = true at single
    simp only [Bool.and_eq_true,beq_iff_eq] at single
    obtain ⟨rfl,rfl⟩ := single
    exact init.storage.direct_bank call (init.main_bank data parent (by decide) (by decide))
  | false =>
    change Parents.allowed i j 18 = true at batch
    simp only [Parents.allowed,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at batch
    obtain ⟨_,prior,sent⟩ := call
    rcases batch with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have input := init.main_bank data parent (by decide) (by decide)
      obtain ⟨_,earlier,walk⟩ := prior.segment (srcPC := 369) (pcs := Parents.batchTail)
        Parents.batch_closed.2 (by decide) rfl
      exact batch_bank (pre := false) walk sent init.host.foreign
        (input.kept (Parents.batch_preserved init.host.foreign init.host.drops earlier))
    have input := init.main_bank data parent (by decide) (by decide)
    obtain ⟨_,earlier,walk⟩ := prior.segment (srcPC := 519) (pcs := Parents.nandTail)
      Parents.nand_closed.2 (by decide) rfl
    exact batch_bank (pre := true) walk sent init.host.foreign
      (input.kept (Parents.nand_preserved init.host.foreign init.host.drops init.host.boxes earlier))

def SwitchBank (mem : Heap) (ds : List Digest) :=
  ∃ a, mem (.localSlot 3) = .pointer a none ∧ SecureRef true a ∧ Stored mem (bankField false a) ds

theorem RelayBank.forward (relay : RelayBank mem ds)
    (call : Nested lib (relayId solo) 0 (keySite solo).path.method mem after) :
    SwitchBank after ds := by
  obtain ⟨a,out,cfg,load⟩ := relay
  obtain ⟨_,before,sent⟩ := call
  obtain rfl := relay_starts before
  obtain ⟨mid,t,ys,ops,held,entered,args⟩ :=
    sent.unpack (keep := []) (by cases solo <;> rfl)
  have setup : mid (.localSlot 10) = .pointer (migrate push a) none := by
    refine ops.extract (lo := 6) (len := 1) cfg (by cases solo <;> rfl) ?_
    intro m h
    rw [←overwrite h]
    cases solo <;> rfl
  exact ⟨_,(args 2 10 (by cases solo <;> rfl)).trans (congrArg (value push) setup),secure_twice out,
    load.enter (i := (keySite solo).path.method) (outer_push _) ⟨t,ys,held,entered⟩⟩

theorem KeyOrigin.switch_bank (init : KeyOrigin lib entry packet k) (data : BankStart entry bank)
    (seen : Reach lib pick entry (keySite solo).path.method x mem xs ans y a) :
    SwitchBank (enter (keySite solo).path.method mem xs) (bank false) := by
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
  exact (init.relay_bank data parent).forward call

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
