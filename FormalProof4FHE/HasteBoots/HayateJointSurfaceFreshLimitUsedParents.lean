module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitUsedBorrow

@[expose] public section
/-! Resolve the parent and child loans at the fork and finish sites. -/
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

theorem UsedMethods.outerLoan (service : UsedMethods lib)
    (prior : Before lib 24 88 origin mem) (live : RowLive 24 ℓ tx mem) :
    RowLoans 24 88 ℓ usedKeep mem := by
  refine row_loan (d := 123) (by decide +kernel) rfl ?_ live.separate
  intro mid ops
  obtain ⟨_,_,walk⟩ := prior.segment (srcPC := 86) (pcs := [86]) used_sites.2.2
    (by decide) (by decide)
  obtain ⟨_,prepare,keep⟩ := ImportAt.exit (keep := [1,123]) (service.read 86 (by decide)).imports
    service.clean walk.single (by decide +kernel)
  have enter := (prepare.kept (keep := [1]) (by decide +kernel)).slot_eq List.mem_cons_self
  have cell := enter.symm.trans ((keep.slot_eq List.mem_cons_self).symm.trans live.transcript)
  rw [(ops.kept (keep := [123]) (by decide +kernel)).slot_eq List.mem_cons_self,
    keep.slot_eq (by decide)]
  exact prepare.extract (lo := 8) (len := 1) cell (by decide +kernel)
    (fun _ ptr => by rw [←overwrite ptr];rfl)

set_option maxRecDepth 96000 in
theorem used_pair (live : RowLive 24 ℓ tx mem) : RowLoans 24 223 ℓ usedKeep mem := by
  intro loans hit mid taken xs prep p member
  have both : mutableAt 24 223 = some [.arg 0,.arg 1] := rfl
  cases Option.some.inj (both.symm.trans hit)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · have ptr : mid (.localSlot 327) = txCell tx :=
      prep.body.extract (lo := 8) (len := 1) live.transcript (by decide +kernel)
        (fun _ addr => by rw [←overwrite addr];rfl)
    have ref := (prep.argument 0 327 (by decide +kernel)).trans (congrArg some ptr)
    simp [rowLoan,follow,ref,txCell,Datum.present,Datum.target,staysOff,base,rowTarget,
      Ne.symm live.separate]
  have ptr : mid (.localSlot 328) = Parents.localPointer 122 :=
    prep.body.set (idx := 11) (len := 2) (by decide +kernel) (fun _ => rfl)
  have ref := (prep.argument 1 328 (by decide +kernel)).trans (congrArg some ptr)
  simp [rowLoan,follow,ref,Parents.localPointer,Datum.present,Datum.target,staysOff,base,
    rowTarget,usedKeep]


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
