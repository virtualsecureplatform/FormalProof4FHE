module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitSlotsRetain

@[expose] public section
/-! Send precisely 18 or 25 slots across the wrapper call for every reachable stacked entry. -/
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

theorem SlotMethods.submitted (service : SlotMethods lib radix)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (storage : RowStorage lib) (virtual : VirtualMethods lib)
    (live : RowLive (stackFrame b) ℓ tx origin) (init : BasisAt b origin)
    (call : Nested lib (stackFrame b) (stackPC b 122) 22 origin after) :
    after (.localSlot 4) = .bits (basisSlots b) := by
  obtain ⟨mem,prior,sent⟩ := call
  obtain ⟨_,there,tail⟩ := prior.segment (srcPC := stackPC b 110)
    (pcs := [stackPC b 110,stackPC b 116]) (virtual_back b)
    (by cases b <;> decide) (by cases b <;> decide)
  have stored := service.atBorrow std plan storage live init there
  obtain ⟨_,first,last⟩ := tail.uncons
  obtain ⟨_,ops,keep⟩ := ImportAt.exit (keep := [stackReg b 180]) (virtual.requests b).imports
    virtual.clean first (by cases b <;> decide +kernel)
  have copy := copied_slot (off := 14) (dst := stackReg b 180) ops stored
    (by cases b <;> decide +kernel) (by cases b <;> rfl)
  have held := unchanged_import last.single virtual.clean (keep := [stackReg b 180])
    (virtual.forms b).imports (by cases b <;> decide +kernel)
  obtain ⟨_,_,_,ready,_,_,args⟩ := sent.unpack (keep := []) (by cases b <;> decide +kernel)
  have same := (ready.kept (keep := [stackReg b 180])
    (by cases b <;> decide +kernel)).slot_eq List.mem_cons_self
  have passed := same.trans (((keep.trans held).slot_eq List.mem_cons_self).trans copy)
  exact (args 3 (stackReg b 180) (by cases b <;> decide +kernel)).trans
    (congrArg (value push) passed)

theorem AtEntry.slot_bound (entered : AtEntry lib pick entry 22 mem)
    (service : SlotMethods lib radix)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (storage : RowStorage lib) (virtual : VirtualMethods lib)
    (key : KeyOrigin lib entry packet k) (safe : BasisStorage lib)
    (live : ∀ b m, AtEntry lib pick entry (stackFrame b) m →
      ∃ ℓ tx, RowLive (stackFrame b) ℓ tx m) : SlotCount mem := by
  obtain ⟨b,m,prior,call⟩ := entered.stack
  obtain ⟨_,_,row⟩ := live _ _ prior
  have receiver := prior.basis key std plan safe
  exact ⟨_,service.submitted std plan storage virtual row receiver call,by cases b <;> decide⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
