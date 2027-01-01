module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitBasisOrigin

@[expose] public section
/-! Read the same receiver at num_digits and is_goldilocks_radix8. -/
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

def digitReg (b : Bool) (n : Nat) := if b then n else n-1
def slotReg (b : Bool) := if b then 34 else 32

def stackNum (radix : Radix) : PureFn := fun m xs =>
  (readReceiver m xs).bind (radix.apply 80)

def stackMode : PureFn := fun m xs => do
  match ← readReceiver m xs with
  | .data 122 none [.bits 8,.bits 2097152,.bits 1] => some (.bits 1)
  | .data 122 none [.bits 5,.bits 2048,.bits 1] => some (.bits 0)
  | _ => none

def saturatingSub : PureFn := fun _ xs =>
  match xs with
  | [.bits n,.bits k] => some (.bits (n-k))
  | _ => none

def digitPrefix := [0,2,5,9,11]

structure DigitMethods (lib : Imports S) (radix : Radix) : Prop where
  clean : lib.cleanup = Parents.discard
  early : ∀ b j, j ∈ digitPrefix → ImportAt lib (stackFrame b) j false [2]
  digits : ∀ b, ReadOnlyAt lib (stackFrame b) 13 (stackNum radix)
  mode : ∀ b, ReadOnlyAt lib (stackFrame b) 21 stackMode
  subtract : ReadOnlyAt lib 16 28 saturatingSub

theorem BasisAt.kept (init : BasisAt b mem)
    (saved : Loop.Wiring.Kept [2] mem after) : BasisAt b after := by
  obtain ⟨a,ptr,out,load⟩ := init
  exact ⟨a,(saved.slot_eq List.mem_cons_self).trans ptr,out,(saved.load out).trans load⟩

theorem DigitMethods.read (service : DigitMethods lib radix)
    (plan : BasisPlan radix other)
    (init : BasisAt b mem) (tr : Transition lib (stackFrame b) 13 mem after) :
    after (.localSlot (digitReg b 22)) = okValue 127 (.bits (basisDigits b)) := by
  obtain ⟨a,ptr,out,load⟩ := init
  have wire : Wired (stackFrame b) 13 mem [.pointer a none] [] := by
    rw [←overwrite ptr]
    cases b <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := tr
  obtain ⟨ev,call,_⟩ := read_only_call (service.digits b) valid here (d := digitReg b 22)
    (fn := 80) (by cases b <;> decide +kernel)
  obtain ⟨args,held⟩ := wire.live valid here call.event
  have eq := call.value
  rw [args,stackNum,readReceiver,held.load out,load,Option.bind_some,plan.digits] at eq
  exact call.stored.trans (Option.some.inj eq).symm

theorem DigitMethods.flag (service : DigitMethods lib radix)
    (init : BasisAt b mem) (tr : Transition lib (stackFrame b) 21 mem after) :
    after (.localSlot (digitReg b 28)) = .bits b.toNat := by
  obtain ⟨a,ptr,out,load⟩ := init
  have wire : Wired (stackFrame b) 21 mem [.pointer a none] [] := by
    rw [←overwrite ptr]
    cases b <;> exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  obtain ⟨p,_,_,valid,here,rfl,rfl⟩ := tr
  obtain ⟨ev,call,_⟩ := read_only_call (service.mode b) valid here (d := digitReg b 28)
    (fn := 366) (by cases b <;> decide +kernel)
  obtain ⟨args,held⟩ := wire.live valid here call.event
  have eq := call.value
  rw [args,stackMode,readReceiver,held.load out,load] at eq
  refine call.stored.trans (Option.some.inj (eq.symm.trans ?_))
  cases b <;> rfl


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
