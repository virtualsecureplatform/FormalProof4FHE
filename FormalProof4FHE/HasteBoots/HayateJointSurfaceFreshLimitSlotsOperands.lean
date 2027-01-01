module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitSlotsInput

@[expose] public section
/-! Derive the digit and one-bit operands at the conditional from the execution prefix. -/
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

def digitBack : Incoming
  | 2 => some 0
  | 5 => some 2
  | 9 => some 5
  | 11 => some 9
  | 13 => some 11
  | 15 => some 13
  | 17 => some 15
  | 18 => some 17
  | 21 => some 18
  | 25 => some 21
  | 27 | 28 => some 25
  | 32 => some 28
  | _ => none

set_option maxHeartbeats 18000000 in
theorem digit_path (b : Bool) :
    Loop.Wiring.Prelude.certified (stackFrame b) digitBack = true ∧
    uniqueFrom (stackFrame b) digitBack = true := by cases b <;> decide +kernel

theorem digit_transfer (branch : Transition lib (stackFrame b) 15 mem after)
    (cell : mem (.localSlot (digitReg b 22)) = okValue 127 (.bits (basisDigits b))) :
    after (.localSlot (digitReg b 21)) = okValue 293 (.bits (basisDigits b)) := by
  apply branch.observed
  intro _ _ _
  rw [←overwrite cell]
  cases b <;> rfl

theorem digit_unwrap (step : Transition lib (stackFrame b) 18 mem after)
    (cell : mem (.localSlot (digitReg b 21)) = okValue 293 (.bits (basisDigits b))) :
    after (.localSlot (digitReg b 20)) = .bits (basisDigits b) := by
  apply step.observed
  intro _ _ _
  rw [←overwrite cell]
  cases b <;> rfl

theorem DigitMethods.operands (service : DigitMethods lib radix)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (init : BasisAt b origin) (prior : Before lib (stackFrame b) 25 origin mem) :
    mem (.localSlot (digitReg b 20)) = .bits (basisDigits b) ∧
    mem (.localSlot (digitReg b 28)) = .bits b.toNat := by
  have walk := prior.walk (pcs := digitPrefix ++ [13,15,17,18,21])
    (digit_path b).1 (by cases b <;> decide) (by decide)
  obtain ⟨_,early,walk⟩ := walk.split
  obtain ⟨_,read,walk⟩ := walk.uncons
  obtain ⟨_,control,test⟩ := walk.split (pre := [15,17,18]) (rest := [21])
  have active := init.kept (stable_walk early service.clean (service.early b)
    (by cases b <;> decide +kernel))
  have live := active.kept (unchanged_import read service.clean (service.digits b).imports
    (by cases b <;> decide +kernel))
  have check := service.flag (live.kept (control.kept std.safe
    (by cases b <;> decide +kernel))) test.single
  obtain ⟨_,branch,control⟩ := control.uncons
  obtain ⟨_,inspect,extract⟩ := control.uncons
  have result := digit_transfer branch (service.read plan active read)
  have row := digit_unwrap extract.single (inspect.retained std.safe result
    (by cases b <;> decide +kernel))
  have saved := unchanged_import test.single service.clean (keep := [digitReg b 20])
    (service.mode b).imports (by cases b <;> decide +kernel)
  exact ⟨(saved.slot_eq List.mem_cons_self).trans row,check⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
