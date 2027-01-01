module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallDispatch

@[expose] public section
/-! The installed guards and pure projections imply the registry and slot method specifications. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Value)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcCall (Reply Request)
open HayateRustUllbcEffects (Change)
open HayateDesign (Setup)
open InputIndexedOracle (World)
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 64000
namespace MachineCode.Blocks.Fresh
open Erasure (Base State)
open Logged (Router)
open Loop.Wiring.Prelude (Radix Other)
open Cells (Output Choice)
variable {α S T : Type} {i j k d : Nat} {keep : List Nat} {b : Bool}
    {lib : Imports S} {mem : Heap} {req : Request} {xs : List Datum}
    {ans : Reply} {ch : Change} {it : DigestIter} {f : PureFn}
    {radix : Radix} {other : Other} {s : LinkServices α T}
    {machine : Imports (State α T)} {x y : Base T}
    {device : Imports (Base T)} {table : Router α T}
    {obj : Setup → Bool → Value α} {setup : Setup} {w : World}

theorem stack_cost_frame (b : Bool) : stackFrame b ∈ costFrames := by cases b <;> decide

theorem CostContract.slots (ok : CostContract lib radix) (clean : lib.cleanup = Parents.discard) :
    SlotMethods lib radix := by
  refine ⟨⟨clean,?_,?_,?_,ok.read (by decide) rfl⟩,?_,?_⟩
  · intro b j active
    refine ok.protect (stack_cost_frame b) ?_
    rw [wrapper_watches,wrapperWatches,List.contains_iff_mem.mpr active]
    exact List.mem_cons_self
  · intro b
    exact ok.read (stack_cost_frame b) (by cases b <;> rfl)
  · intro b
    exact ok.read (stack_cost_frame b) (by cases b <;> rfl)
  · intro b
    refine ok.protect (stack_cost_frame b) ?_
    rw [wrapper_watches,wrapperWatches]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  intro b j active
  refine ok.row (stack_cost_frame b) ?_
  rw [wrapper_watches,wrapperWatches,List.contains_iff_mem.mpr active]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem CostContract.virtual (ok : CostContract lib radix) (clean : lib.cleanup = Parents.discard) :
    VirtualMethods lib := by
  refine ⟨clean,?_,?_,?_⟩
  · intro b x m q ans y call
    have hit := (ok _ (stack_cost_frame b) _ x m q ans y call).2
    cases b <;> exact hit
  · intro b
    exact ok.read (stack_cost_frame b) (by cases b <;> rfl)
  intro b
  exact ok.read (stack_cost_frame b) (by cases b <;> rfl)

theorem CostContract.inputs (ok : CostContract lib radix) (rows : RowStorage lib) :
    RegistryStorage lib := by
  refine ⟨⟨rows.clean,?_⟩,⟨rows.clean,?_,?_⟩,
    ⟨rows,ok.read (by decide) rfl,?_⟩,⟨rows.clean,?_⟩⟩
  · intro j active
    refine ok.protect (by decide) ?_
    rw [costWatches,List.contains_iff_mem.mpr active]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · intro j active
    refine ok.protect (by decide) ?_
    rw [costWatches,List.contains_iff_mem.mpr active]
    exact List.mem_cons_self
  · intro x m q ans y call
    exact (ok 24 (by decide) _ x m q ans y call).2
  · intro j active
    refine ok.row (by decide) ?_
    rw [costWatches,List.contains_iff_mem.mpr active]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  intro j active
  refine ok.row (by decide) ?_
  rw [costWatches,List.contains_iff_mem.mpr active]
  exact List.mem_cons_self


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
