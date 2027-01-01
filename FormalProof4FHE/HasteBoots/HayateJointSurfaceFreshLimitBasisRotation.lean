module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitBasisPlan

@[expose] public section
/-! Compute the main decomposition configuration at both possible extraction blocks. -/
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

theorem rotation_basis_begin (start : Parents.Main packet api origin)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (prior : Before lib 6 54 origin mem) (tr : Transition lib 6 54 mem after) :
    after (.localSlot 60) = basisValue true := by
  have walk := prior.walk (pcs := rotEntryPCs ++ [47,50,52,53]) (back := rotPrior)
    rotPath_ok.1 (by decide) (by decide)
  obtain ⟨a,ptr,cfg⟩ := start.setup
  obtain ⟨_,entry₀,rest⟩ := walk.split
  obtain ⟨mid,set,tail⟩ := rest.uncons
  have before := entry₀.kept std.safe rotEntry_ok
  have slot := set.rotConfig std.safe ((before.slot_eq (by decide)).trans ptr)
  have kept := (before.thin (other := []) (by simp)).trans (set.kept std.safe rfl)
  have current : (rotationConfig a).load mid = some mainConfig :=
    (kept.load (a₀ := rotationConfig a) cfg.outside).trans cfg.main
  obtain ⟨_,compute,tail⟩ := tail.uncons
  have wire : Wired 6 50 mid [.pointer (rotationConfig a) none] [] := by
    rw [←overwrite slot]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have result := compute.receiver (d := 62) (fn := 78) std rfl rfl (by decide) wire
    ((wire.saved.load (a₀ := rotationConfig a) cfg.outside).trans current)
  have view := Option.some.inj (result.symm.trans plan.rotation)
  obtain ⟨_,pass,inspect⟩ := tail.uncons
  have branch := inspect.single.retained std.safe (pass.rotControl view) rfl
  exact tr.rotMove branch

theorem prefix_basis_begin (start : Parents.Main packet api origin)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (prior : Before lib 7 38 origin mem) (tr : Transition lib 7 38 mem after) :
    after (.localSlot 40) = basisValue true := by
  have walk := prior.walk (pcs := preEntryPCs ++ [31,34,36,37]) (back := prePrior)
    prePath_ok.1 (by decide) (by decide)
  obtain ⟨a,ptr,cfg⟩ := start.setup
  obtain ⟨_,entry₀,rest⟩ := walk.split
  obtain ⟨mid,set,tail⟩ := rest.uncons
  have before := entry₀.kept std.safe preEntry_ok
  have slot := set.preConfig std.safe ((before.slot_eq (by decide)).trans ptr)
  have kept := (before.thin (other := []) (by simp)).trans (set.kept std.safe rfl)
  have current : (rotationConfig a).load mid = some mainConfig :=
    (kept.load (a₀ := rotationConfig a) cfg.outside).trans cfg.main
  obtain ⟨_,compute,tail⟩ := tail.uncons
  have wire : Wired 7 34 mid [.pointer (rotationConfig a) none] [] := by
    rw [←overwrite slot]
    exact ⟨rfl,fun _ => rfl,fun _ => rfl,rfl⟩
  have result := compute.receiver (d := 42) (fn := 78) std rfl rfl (by decide) wire
    ((wire.saved.load (a₀ := rotationConfig a) cfg.outside).trans current)
  have view := Option.some.inj (result.symm.trans plan.rotation)
  obtain ⟨_,pass,inspect⟩ := tail.uncons
  have branch := inspect.single.retained std.safe (pass.preControl view) rfl
  exact tr.preMove branch


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
