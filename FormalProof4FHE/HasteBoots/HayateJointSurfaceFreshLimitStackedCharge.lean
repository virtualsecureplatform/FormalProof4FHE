module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitStackedInputs

@[expose] public section
/-! Obtain the stacked role budget from the four traced loop inputs and installed local conditions. -/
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

theorem AtEntry.wrapper_live (actions : ActionSource table obj setup world device)
    (start₀ : Started input)
    (info : RowInputs (monitored table obj setup world device) input packet data k radix other)
    (entry₀ : AtEntry (monitored table obj setup world device) (decode table point) input
      (stackFrame b) mem) :
    ∃ ℓ tx, RowLive (stackFrame b) ℓ tx mem := by
  obtain ⟨_,_,_,_,_,_,reached,rfl⟩ := entry₀
  obtain ⟨_,_,_,ℓ,tx,live,_⟩ :=
    (actions.row_flow start₀ info reached).wrapper (by cases b <;> decide)
  exact ⟨ℓ,tx,live⟩

theorem CountServices.bounded
    (service : CountServices (monitored table obj setup world device) radix)
    (actions : ActionSource table obj setup world device)
    (start₀ : Started input)
    (info : RowInputs (monitored table obj setup world device) input packet data k radix other)
    (plan : BasisPlan radix other) :
    StackedCounts (monitored table obj setup world device) (decode table point) input := by
  refine LoopInputs.counts ?_ service.vectors.vectors.iter service.ordinal.requests
  exact service.inputs info plan
    (fun _ _ seen => seen.wrapper_live actions start₀ info)
    (fun _ seen => seen.algebra_live actions start₀ info)

theorem LookupRole.service_charged
    (run : LookupRole (monitored table obj setup world device) (decode table point)
      input b parts words)
    (actions : ActionSource table obj setup world device)
    (start₀ : Started input)
    (info : RowInputs (monitored table obj setup world device) input packet data k radix other)
    (plan : BasisPlan radix other)
    (service : CountServices (monitored table obj setup world device) radix)
    (lifted : b = true → input.api.kind = .general17 →
      PrefixRoute (monitored table obj setup world device) (decode table point) input)
    (stacked : input.api.kind ≠ .direct16) :
    parts.Charged (2^16) :=
  run.stacked_charge actions (service.bounded actions start₀ info plan) lifted stacked


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
