module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitOrdinalMap

@[expose] public section
/-! Trace the per-request source slice into bind and the context digest. -/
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

def sourceBack : Incoming
  | 11 => some 7
  | 13 => some 11
  | 15 => some 13
  | _ => none

structure OrdinalMethods (lib : Imports S) : Prop where
  requests : RequestMethods lib
  fields : ReadOnlyAt lib 86 7 derefVec
  select : SizeMap lib 86 11

theorem OrdinalMethods.binding (service : OrdinalMethods lib)
    (init : RequestsReady origin) (call : Nested lib 86 15 90 origin after) :
    SliceCount 4 after := by
  obtain ⟨_,_,_,table⟩ := init
  obtain ⟨mem,prior,sent⟩ := call
  obtain ⟨_,seen,walk⟩ := prior.segment (back := sourceBack) (srcPC := 7) (pcs := [7,11,13])
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨_,load,tail⟩ := walk.uncons
  obtain ⟨_,select,borrow⟩ := tail.uncons
  have small := request_slots service.fields load (service.requests.table table seen)
  have vec := service.select.short select small (dst := 16) (fn := 2845) (d := 18)
    (u := 53100) (v := 30552) (h := 533) (t := 53099)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  have slice := vec.view borrow.single service.requests.slice (dst := 32) (fn := 1041)
    (d := 33) (off := 19) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (fun _ => rfl)
  exact slice.cross sent (n := 3) (d := 31) (off := 0)
    (u := 64577) (v := 40771) (h := 533) (t := 72087)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl

theorem OrdinalMethods.contexts (service : OrdinalMethods lib)
    (source₀ : SourceStorage lib)
    (init : ∀ m, AtEntry lib pick entry 86 m → RequestsReady m)
    (entered : AtEntry lib pick entry 91 mem) : DigestIter.contexts.Initial mem := by
  obtain ⟨m,seen,call⟩ := entered.one (i := 90) (j := 90) (by decide)
    (by simp [countCaller])
  obtain ⟨_,prior,nested⟩ := seen.one (i := 86) (j := 15) (by decide)
    (by simp [countCaller])
  exact source₀.contexts (service.binding (init _ prior) nested) call


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
