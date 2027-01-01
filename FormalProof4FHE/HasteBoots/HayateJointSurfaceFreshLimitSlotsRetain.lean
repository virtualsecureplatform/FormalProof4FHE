module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitSlotsKeep

@[expose] public section
/-! Preserve the computed count until the final shared request borrow. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustUllbcHeap (Datum Heap Root)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustUllbcStore (replace away root_eq)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000
namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps Sends Nested Before)
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (Walk Transition)
variable {α S : Type} {i j k n d r size tx ℓ : Nat}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {origin mem post after taken middle : Heap} {xs rows slots : List Datum}
    {a₀ : Addr} {cell : Datum}
variable {src dst fn u v h t off : Nat}
open Parents (apart reborrow)
open HayateRustUllbcEffects (follow base)
open Parents (mutableAt)
variable {keep pcs : List Nat} {b : Bool} {back : Incoming} {F : Heap → Prop}
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
open Loop.Wiring.Prelude (Radix Other mainConfig keyConfig okValue decomp readReceiver)
open Loop.Wiring.Prelude renaming Methods → PreludeMethods
open Loop.Wiring (Wired)
variable {packet : Datum} {api : Surface} {radix : Radix} {other : Other} {pay : Datum}
    {a : Call α} {x y : S} {ans : Reply}
variable {mode : PureFn} {addr : Addr} {p : Passage S} {fuel depth : Nat}
open Parents (localPointer readPart)
open Loop (quiet_frame)

def SlotData (b : Bool) (ℓ : Nat) (m : Heap) :=
  atRow (rowSlot (stackFrame b)) ℓ m ∧
  m (.localSlot (slotReg b)) = .bits (basisSlots b)

theorem SlotMethods.stored (service : SlotMethods lib radix)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (storage : RowStorage lib) (live : RowLive (stackFrame b) ℓ tx origin)
    (init : BasisAt b origin)
    (prior : Before lib (stackFrame b) 30 origin mem)
    (tr : Transition lib (stackFrame b) 30 mem after) : SlotData b ℓ after := by
  obtain ⟨_,ops,held⟩ := (service.numVars b).exit service.digits.clean tr
    (by cases b <;> decide +kernel)
  have input := service.digits.factors std plan init prior
  have kept := ops.kept (keep := [rowSlot (stackFrame b)]) (by cases b <;> decide +kernel)
  have prev := (row_kept kept).address List.mem_cons_self (storage.slot_owner live prior)
  exact ⟨(row_kept held).address List.mem_cons_self prev,
    (held.slot_eq (by simp [slotShield])).trans (slot_arithmetic ops input)⟩

theorem SlotMethods.atBorrow (service : SlotMethods lib radix)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (storage : RowStorage lib) (live : RowLive (stackFrame b) ℓ tx origin)
    (init : BasisAt b origin)
    (prior : Before lib (stackFrame b) (stackPC b 110) origin mem) :
    mem (.localSlot (slotReg b)) = .bits (basisSlots b) := by
  suffices SlotData b ℓ mem from this.2
  apply interval_fact prior (slot_interval b).1 (by cases b <;> decide)
    (by cases b <;> decide) (fun _ _ => service.stored std plan storage live init)
  intro j m t zone _ data step
  obtain ⟨code,loans⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (slot_interval b).2.1 j zone)
  have kept := row_transition step List.mem_cons_self data.1 (service.preserve b j zone)
    service.digits.clean (no_row_loans loans) code
  exact ⟨kept.address List.mem_cons_self data.1,
    (kept.slot_eq (by simp)).trans data.2⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
