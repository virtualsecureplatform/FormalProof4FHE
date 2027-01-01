module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitUsedParents

@[expose] public section
/-! Protect the input slice across branch joins and all mutable transcript calls. -/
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

set_option maxHeartbeats 28000000 in
set_option maxRecDepth 96000 in
theorem UsedMethods.loans (service : UsedMethods lib)
    (prior : Before lib 24 j origin mem) (live : RowLive 24 ℓ tx mem)
    (pc : j ∈ usedLoans) : RowLoans 24 j ℓ usedKeep mem := by
  simp only [usedLoans,List.mem_cons,List.not_mem_nil,or_false] at pc
  rcases pc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine live.immediate (d := 80) (off := 5) rfl rfl rfl ?_
    intro m addr
    rw [←overwrite addr]
    rfl
  · exact service.outerLoan prior live
  · exact service.childLoan prior (d := 132) (src := 90) (off := 10) (pcs := [92])
      rfl rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl)
  · exact service.childLoan prior (d := 149) (src := 100) (off := 9) (pcs := [])
      rfl rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl)
  · exact service.childLoan prior (d := 200) (src := 110) (off := 2) (pcs := [])
      rfl rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl)
  · exact service.childLoan prior (d := 188) (src := 139) (off := 5) (pcs := [])
      rfl rfl (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (fun _ => rfl)
  exact used_pair live

theorem UsedMethods.live (service : UsedMethods lib)
    (start : RowLive 24 ℓ tx origin) (init : SliceCount 3 origin)
    (prior : Before lib 24 225 origin mem) : SliceCount 3 mem := by
  suffices RowLive 24 ℓ tx mem ∧ SliceCount 3 mem from this.2
  apply prior.induct used_sites.1 (by decide) (by decide)
    (F := fun m => RowLive 24 ℓ tx m ∧ SliceCount 3 m) ⟨start,init⟩
  intro j m t active history ready step
  have zone := List.contains_iff_mem.mp active
  obtain ⟨code,sites⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp used_sites.2.1 j zone)
  obtain ⟨now,a,n,ptr,le⟩ := ready
  have safe : RowKept usedKeep ℓ m t := by
    refine row_transition step (by decide) now.proof (service.guard _ zone) service.clean ?_ code
    rcases Bool.or_eq_true_iff.mp sites with member | none
    · exact service.loans history.prior now (List.contains_iff_mem.mp member)
    exact no_row_loans none
  exact ⟨⟨safe.address (by decide) now.proof,(safe.slot_eq (by decide)).trans now.transcript,
    now.separate⟩,a,n,(safe.slot_eq (by decide)).trans ptr,le⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
