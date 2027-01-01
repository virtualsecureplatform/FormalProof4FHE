module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitUsedLoans

@[expose] public section
/-! Derive the unique_used_sources iteration bound for every algebra caller. -/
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

set_option maxRecDepth 96000 in
theorem UsedMethods.send (service : UsedMethods lib)
    (live : RowLive 24 ℓ tx origin) (init : SliceCount 3 origin)
    (call : Nested lib 24 228 77 origin after) : DigestIter.used.Initial after := by
  obtain ⟨mem,prior,sent⟩ := call
  obtain ⟨_,atSlice,walk⟩ := prior.segment (srcPC := 225) (pcs := [225,227])
    used_sites.2.2 (by decide) (by decide)
  obtain ⟨a,n,ptr,le⟩ := service.live live init atSlice
  obtain ⟨_,borrow,tail⟩ := walk.uncons
  obtain ⟨_,prepare,held⟩ := ImportAt.exit (keep := [333]) (service.read 225 (by decide)).imports
    service.clean borrow (by decide +kernel)
  have slice := prepare.slice (lo := 8) (dst := 333) (a := 54342) (b := 40771)
    (c := 533) (e := 54473) ptr (by decide +kernel) rfl
  have next := unchanged_import tail.single service.clean (keep := [333])
    (service.read 227 (by decide)).imports (by decide +kernel)
  obtain ⟨_,_,_,ops,_,_,args⟩ := sent.unpack (keep := []) (by decide +kernel)
  have saved := (ops.kept (keep := [333]) (by decide +kernel)).slot_eq List.mem_cons_self
  exact ⟨migrate push a,n,(args 0 333 (by decide +kernel)).trans (congrArg (value push)
    (saved.trans (((held.trans next).slot_eq List.mem_cons_self).trans slice))),le⟩

theorem UsedMethods.initial (service : UsedMethods lib) (vectors : StackedVectors lib)
    (roleData : ∀ m, AtEntry lib pick entry 24 m → ∃ ℓ tx, RowLive 24 ℓ tx m)
    (counted : ∀ m, AtEntry lib pick entry 22 m → SlotCount m)
    (entered : AtEntry lib pick entry 77 mem) : DigestIter.used.Initial mem := by
  obtain ⟨m,seen,call⟩ := entered.one (i := 24) (j := 228) (by decide)
    (by simp [countCaller])
  obtain ⟨_,_,live⟩ := roleData _ seen
  obtain ⟨_,here,nested⟩ := seen.one (i := 22) (j := 34) (by decide)
    (by simp [countCaller])
  exact service.send live (vectors.algebra (counted _ here) nested) call


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
