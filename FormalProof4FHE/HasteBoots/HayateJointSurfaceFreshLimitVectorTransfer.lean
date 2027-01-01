module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitVectorRun

@[expose] public section
/-! Propagate the physical commitment count through stacked_oracles into verify_inner_algebra. -/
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
open HayateRustUllbcEffects (effects)
open HayateRustUllbcRelocate (map_eq)
open Loop (outgoing outgoing_step)
variable {fuel depth s : Nat} {x y : S} {ans : Reply}
    {ev : Receipt} {p : Passage S} {ps : List (Passage S)} {pc : Option Nat}
    {rule : Nat → Heap → Nat → Prop}

def stackedBack : Incoming
  | 26 => some 22
  | 29 => some 26
  | 32 => some 29
  | 34 => some 32
  | _ => none

structure StackedVectors (lib : Imports S) : Prop where
  vectors : VectorMethods lib
  storage : SourceStorage lib
  slice : ReadOnlyAt lib 22 26 derefVec
  parameters : SizeMap lib 22 29
  borrow : ReadOnlyAt lib 22 32 derefVec

theorem StackedVectors.commitments (service : StackedVectors lib)
    (boundary : SlotCount origin)
    (prior : Before lib 22 22 origin mem)
    (step : Transition lib 22 22 mem after) : SmallVector 40 after := by
  obtain ⟨ev,m,_,_,_,_,_,prepared,frame,saved⟩ :=
    child_frame (k := 62) (d := 40) step (by decide +kernel)
  obtain ⟨n,cell,le⟩ := boundary
  have held := stable_entry prior service.storage.clean service.storage.count stable_fields.1
  have input : m (.localSlot 43) = .bits n :=
    copied_slot (off := 8) prepared.ops ((held.slot_eq List.mem_cons_self).trans cell)
      (by decide +kernel) rfl
  have init : DigestIter.slots.Initial (enter 62 ev.taken ev.request.values) :=
    ⟨n,(prepared.argument (n := 1) (d := 43) frame.size (by decide +kernel)).trans
      (congrArg (value push) input),le⟩
  obtain ⟨xs,out,cap⟩ := service.vectors.result frame init
  exact ⟨xs,saved.trans out,cap⟩

theorem StackedVectors.algebra (service : StackedVectors lib)
    (boundary : SlotCount origin)
    (call : Nested lib 22 34 24 origin after) : SliceCount 3 after := by
  obtain ⟨mem,prior,sent⟩ := call
  obtain ⟨_,seen,walk⟩ := prior.segment (back := stackedBack) (srcPC := 22) (pcs := [22,26,29,32])
    (by decide +kernel) (by decide) (by decide)
  obtain ⟨_,step,walk⟩ := walk.uncons
  obtain ⟨_,slice,walk⟩ := walk.uncons
  obtain ⟨_,gather,last⟩ := walk.uncons
  have commitments := service.commitments boundary seen step
  have first := commitments.view slice service.slice (dst := 48) (fn := 97) (d := 49) (off := 12)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (fun _ => rfl)
  have gathered := service.parameters.short gather first (dst := 44) (fn := 1040) (d := 47)
    (u := 33242) (v := 7055) (h := 533) (t := 33241)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl
  have second := gathered.view last.single service.borrow (dst := 61) (fn := 1041) (d := 62)
    (off := 18) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (fun _ => rfl)
  exact second.cross sent (n := 2) (d := 60) (off := 0)
    (u := 40774) (v := 40771) (h := 533) (t := 40773)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
