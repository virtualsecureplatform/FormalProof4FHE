module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitSlotsSend

@[expose] public section
/-! Recover all four loop inputs from the execution and local service semantics. -/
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
    {origin mem post after taken middle : Heap} {xs rows : List Datum}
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
open Erasure (State Base)
open HayateDesign (Setup)
open InputIndexedOracle (World)
open HayateRustCalls (Value)
open WhirProofBytes (Vec Index)
open Logged (Router)
variable {T : Type} {obj : Setup → Bool → Value α} {setup : Setup} {world : World}
    {device : Imports (Base T)} {table : Router α T}
    {point : Decode α (State α T)} {input : Input α (State α T)}
    {data : Bool → Vec (Vec Index)} {machine : Imports (State α T)}
    {parts : RoleTokens} {words : LookupTape}

/-- Local conditions on the foreign methods used for the cost calculation.
All loop limits and counts are conclusions about successful executions. -/
structure CountServices (lib : Imports S) (radix : Radix) : Prop where
  basis : BasisStorage lib
  slots : SlotMethods lib radix
  virtual : VirtualMethods lib
  vectors : StackedVectors lib
  canonical : RegistryStorage lib
  ordinal : OrdinalMethods lib
  used : UsedMethods lib

theorem CountServices.inputs (service : CountServices machine radix)
    (info : RowInputs machine input packet data k radix other)
    (plan : BasisPlan radix other)
    (wrapper : ∀ b m, AtEntry machine point input (stackFrame b) m →
      ∃ ℓ tx, RowLive (stackFrame b) ℓ tx m)
    (algebra : ∀ m, AtEntry machine point input 24 m → ∃ ℓ tx, RowLive 24 ℓ tx m) :
    LoopInputs machine point input := by
  have slotCount : ∀ m, AtEntry machine point input 22 m → SlotCount m :=
    fun _ seen => seen.slot_bound service.slots info.prelude plan info.storage service.virtual
      info.entry service.basis wrapper
  have tableReady : ∀ m, AtEntry machine point input 86 m → RequestsReady m :=
    fun _ seen => service.canonical.ready algebra
      (fun _ vis => vis.registered service.virtual) seen
  intro i _ h xs _ _ _ live
  have entered : AtEntry machine point input i (enter i h xs) :=
    ⟨_,_,_,_,_,_,live,rfl⟩
  constructor
  · intro it eq
    subst i
    cases it with
    | slots =>
      obtain ⟨_,seen,call⟩ := entered.one (i := 22) (j := 22) (by decide)
        (by simp [DigestIter.loop,DigestLoop.method,countCaller])
      exact service.vectors.storage.slots (slotCount _ seen) call
    | used => exact service.used.initial service.vectors algebra slotCount entered
    | contexts => exact service.ordinal.contexts service.vectors.storage tableReady entered
  intro eq
  subst i
  exact (tableReady _ entered).initial


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
