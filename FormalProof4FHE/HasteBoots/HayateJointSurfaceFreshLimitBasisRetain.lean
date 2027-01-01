module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitBasisSwitch

@[expose] public section
/-! Keep each role decomposition intact from its typed profile call to its wrapper. -/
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

theorem held_import (safe : ImportAt lib i j b keep)
    (clean : lib.cleanup = Parents.discard) (tr : Transition lib i j mem after)
    (check : guarded keep pcs i j = true)
    (live : j ∈ pcs → LoansAt i j b keep mem) :
    Shielded b keep mem after := by
  obtain ⟨code,loans⟩ := Bool.and_eq_true_iff.mp check
  refine shield_transition tr safe clean ?_ code
  rcases Bool.or_eq_true_iff.mp loans with member | empty
  · exact live (List.contains_iff_mem.mp member)
  exact no_loans empty

theorem BasisStorage.fused (safe : BasisStorage lib)
    (host : Parents.Host lib) (storage : Storage lib)
    (start : Parents.Main packet api origin)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (prior : Before lib 6 227 origin mem) : mem (.localSlot 60) = basisValue true := by
  apply interval_fact (F := fun m => m (.localSlot 60) = basisValue true) prior
    rotation_basis_region.1 (by decide) (by decide)
    (fun _ _ => rotation_basis_begin start std plan)
  intro j m t zone before config tr
  have kept := held_import (safe.rotation j zone) storage.clean tr
    (List.all_eq_true.mp rotation_basis_region.2 j zone)
    (batch_free_loans (by decide) (by decide) host.foreign before)
  exact (kept.slot List.mem_cons_self).trans config

theorem BasisStorage.prefix (safe : BasisStorage lib)
    (host : Parents.Host lib) (storage : Storage lib)
    (start : Parents.Main packet api origin)
    (std : PreludeMethods lib radix other) (plan : BasisPlan radix other)
    (prior : Before lib 7 251 origin mem) : mem (.localSlot 40) = basisValue true := by
  apply interval_fact (F := fun m => m (.localSlot 40) = basisValue true) prior
    prefix_basis_region.1 (by decide) (by decide)
    (fun _ _ => prefix_basis_begin start std plan)
  intro j m t zone before config tr
  have step := List.all_eq_true.mp prefix_basis_region.2 j zone
  by_cases box : j ∈ Parents.boxSites
  · exact (boxes_keep (slot := 40) (by unfold clearBoxes;decide +kernel)
      host.boxes host.foreign box before tr).trans config
  have ordinary := (Bool.or_eq_true_iff.mp step).resolve_left
    (fun h => box (List.contains_iff_mem.mp h))
  have kept := held_import (safe.prefixPath j zone box) storage.clean tr ordinary
    (prefix_free_loans (by decide) host.foreign before)
  exact (kept.slot List.mem_cons_self).trans config

theorem BasisStorage.key (safe : BasisStorage lib) (storage : Storage lib)
    (start : KeyFrame false k origin) (std : PreludeMethods lib radix other)
    (plan : BasisPlan radix other) (prior : Before lib 20 278 origin mem) :
    mem (.localSlot 55) = basisValue false := by
  suffices HasTranscript mem ∧ mem (.localSlot 55) = basisValue false from this.2
  apply interval_fact (F := fun m => HasTranscript m ∧ m (.localSlot 55) = basisValue false)
    prior switch_basis_region.1 (by decide) (by decide)
    (fun _ _ => switch_basis_begin start std plan)
  intro j m t zone before data tr
  obtain ⟨⟨id,tx⟩,cell⟩ := data
  have kept := held_import (safe.switching j zone) storage.clean tr
    (List.all_eq_true.mp switch_basis_region.2 j zone)
    (batch_loans storage before tx (by decide))
  exact ⟨⟨id,(kept.slot (by decide)).trans tx⟩,(kept.slot (by decide)).trans cell⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
