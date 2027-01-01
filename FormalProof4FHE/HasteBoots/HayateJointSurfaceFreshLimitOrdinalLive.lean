module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVirtualEnter

@[expose] public section
/-! Retain the complete request table across every executed issue-loop back edge. -/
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

def tableZone : List Nat := [0,1,3,4,7,11,13,15,18,19,20,23,26,29,30,34,35,39,42]

theorem table_stable :
    Parents.backwards 86 tableZone.contains = true ∧
    tableZone.all (fun j => j == 0 || j == 39 || issueStable j) = true := by
  decide +kernel

theorem RequestMethods.table (methods₀ : RequestMethods lib)
    (init : RequestTable origin tx ℓ size)
    (prior : Before lib 86 7 origin mem) : RequestTable mem tx ℓ size := by
  apply prior.induct table_stable.1 (by decide) (by decide) (F := fun m =>
    RequestTable m tx ℓ size) init
  intro j m t zone history live tr
  have test := List.all_eq_true.mp table_stable.2 _ (List.contains_iff_mem.mp zone)
  simp only [Bool.or_eq_true,beq_iff_eq] at test
  apply live.held
  rcases test with (rfl | rfl) | stable
  · exact row_kept (quiet_saved tr methods₀.clean (by decide +kernel) (by decide +kernel))
  · obtain ⟨_,ops,held⟩ := ImportAt.exit (methods₀.localSlots 39 rfl)
      methods₀.clean tr (by decide +kernel)
    exact row_kept ((ops.kept (keep := [1,4]) (by decide +kernel)).trans (held.thin (by decide)))
  simp only [issueStable,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at stable
  obtain ⟨⟨active,block⟩,loans⟩ := stable
  have full : RowKept issueSlots ℓ m t := by
    refine row_transition tr (by decide) live.base (ImportAt.row (methods₀.localSlots _ active))
      methods₀.clean ?_ block
    rcases loans with rfl | empty
    · exact methods₀.loan history.prior live.toRequestView
    exact no_row_loans empty
  intro root h
  apply full
  cases root with
  | localSlot d =>
    simp [rowTarget] at h
    rcases h with rfl | rfl <;> rfl
  | _ => exact h


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
