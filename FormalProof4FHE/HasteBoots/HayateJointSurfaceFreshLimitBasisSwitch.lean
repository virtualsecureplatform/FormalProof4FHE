module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitBasisRotation

@[expose] public section
/-! Recover the key-switch decomposition and retain the transcript through the successful return. -/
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
open Loop.Wiring.Prelude (rotationConfig rotPrior prePrior rotPath_ok prePath_ok
  rotEntryPCs preEntryPCs rotEntry_ok preEntry_ok keyPath_ok keyPrior keyEntryPCs)

theorem switch_basis_begin (start : KeyFrame false k origin)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (prior : Before lib 20 57 origin mem) (tr : Transition lib 20 57 mem after) :
    HasTranscript after ∧ after (.localSlot 55) = basisValue false := by
  obtain ⟨_,seen,walk⟩ := prior.segment (srcPC := 47) (pcs := [47,49,53,55]) (back := keyPrior)
    keyPath_ok.1 (by decide) (by decide)
  obtain ⟨mid,set,tail⟩ := walk.uncons
  have live := batch_dimensions start std seen set
  obtain ⟨a,ptr,out,load⟩ := live.setup
  change mid (.localSlot 46) = .pointer a none at ptr
  have wire : Wired 20 49 mid [.pointer a none] [] := by
    rw [←overwrite ptr]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  constructor
  · obtain ⟨id,ref⟩ := live.transcript start
    have held := (tail.kept std.safe (keep := [1]) (by decide +kernel)).trans (tr.kept std.safe rfl)
    exact ⟨id,(held.slot_eq List.mem_cons_self).trans ref⟩
  obtain ⟨m,compute,tail⟩ := tail.uncons
  have reply := compute.foreign (d := 57) (fn := 953) std rfl rfl wire
  have ret : m (.localSlot 57) = okValue 590 (basisValue false) :=
    Option.some.inj (reply.symm.trans (plan.switching _ a ((wire.saved.load out.outer).trans load)))
  obtain ⟨mid₀,pass,inspect⟩ := tail.uncons
  have normal : mid₀ (.localSlot 56) = okValue 589 (basisValue false) := by
    apply pass.observed
    intro _ _ _
    rw [←overwrite ret]
    rfl
  have held := inspect.single.retained std.safe normal rfl
  apply tr.observed
  intro _ _ _
  rw [←overwrite held]
  rfl


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
