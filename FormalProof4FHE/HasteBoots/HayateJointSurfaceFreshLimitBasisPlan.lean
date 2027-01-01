module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitBasisRegions

@[expose] public section
/-! Describe the three typed configuration responses and the stable local slots on their paths. -/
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

def basisValue : Bool → Datum
  | true => decomp 2097152 1
  | false => .data 122 none [.bits 5,.bits 2048,.bits 1]

def basisDigits (b : Bool) : Nat := if b then 8 else 13

def basisSlots (b : Bool) : Nat := if b then 18 else 25

structure BasisPlan (radix : Radix) (other : Other) : Prop where
  rotation : radix.apply 78 mainConfig = some (okValue 124 (basisValue true))
  switching : ∀ mem (a : Addr), a.load mem = some keyConfig →
    other 953 mem [.pointer a none] = some (okValue 590 (basisValue false))
  digits : ∀ b, radix.apply 80 (basisValue b) = some (okValue 127 (.bits (basisDigits b)))

structure BasisStorage (lib : Imports S) : Prop where
  rotation : ∀ j ∈ rotationBasisPath, ImportAt lib 6 j false [60]
  prefixPath : ∀ j ∈ prefixBasisPath, j ∉ Parents.boxSites → ImportAt lib 7 j false [40]
  switching : ∀ j ∈ switchBasisPath, ImportAt lib 20 j true [1,55]

def BasisAt (b : Bool) (mem : Heap) :=
  ∃ a, mem (.localSlot 2) = .pointer a none ∧ Loop.Wiring.Outer a ∧
    a.load mem = some (basisValue b)

theorem basis_sent (sent : Sends i j k mem after)
    (value₀ : mem (.localSlot src) = basisValue b)
    (preserved : keeps [src] i j = true)
    (arg : carries i j 1 d = true)
    (safe : apart i j off 2 2 d = true)
    (load : ∀ m : Heap, Parents.readPart i j off 2 d m =
      some (Parents.localPointer src)) : BasisAt b after := by
  obtain ⟨mid,taken,xs,ops,held,rfl,args⟩ := sent.unpack preserved
  refine ⟨.root (.allocation (2 * src)),(args 1 d arg).trans
    (congrArg (value push) (ops.set safe load)),?_,?_⟩
  · exact Parents.outer_push (.root (.localSlot src))
  have aliased := mirror k taken xs (.localSlot src)
  rw [held.slot_eq List.mem_cons_self,value₀] at aliased
  change enter k taken xs (.allocation (2 * src)) = _ at aliased
  rw [Addr.load,aliased]
  cases b <;> rfl


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
