module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshLimitInstallRegistry

@[expose] public section
/-! Recover the iterator, mapping, and request contracts for all four counted loops. -/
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

theorem iter_cost_frame (it : DigestIter) : it.loop.method ∈ costFrames := by cases it <;> decide

theorem CostContract.iter (ok : CostContract lib radix) (clean : lib.cleanup = Parents.discard) :
    IterSetup lib := by
  refine ⟨⟨clean,?_,?_⟩,?_,?_,?_,?_,(ok.read (by decide) rfl).provides,
    (ok.read (by decide) rfl).provides,(ok.read (by decide) rfl).provides,
    (ok.read (by decide) rfl).provides,(ok.read (by decide) rfl).provides⟩
  · intro it x m q ans y call
    have hit := (ok _ (iter_cost_frame it) _ x m q ans y call).2
    cases it <;> exact hit
  · intro it j active
    refine ok.protect (iter_cost_frame it) ?_
    cases it <;> rw [DigestIter.loop,DigestLoop.method,costWatches,active] <;>
      exact List.mem_cons_self
  all_goals
    refine ok.protect (by decide) ?_
    rw [costWatches]
    exact List.mem_cons_of_mem _ List.mem_cons_self

theorem CostContract.vectors (ok : CostContract lib radix) (clean : lib.cleanup = Parents.discard) :
    StackedVectors lib := by
  refine ⟨⟨ok.iter clean,ok.read (by decide) rfl,?_,?_,?_⟩,⟨clean,?_,?_⟩,
    ok.read (by decide) rfl,?_,ok.read (by decide) rfl⟩
  · intro j active
    refine ok.protect (by decide) ?_
    rw [costWatches,active]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · refine ok.protect (by decide) ?_
    rw [costWatches]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro x m q ans y call
    exact (ok 62 (by decide) _ x m q ans y call).2
  · intro j active
    refine ok.protect (by decide) ?_
    rw [costWatches,List.contains_iff_mem.mpr active]
    exact List.mem_cons_self
  · intro j active
    refine ok.protect (by decide) ?_
    rw [costWatches,List.contains_iff_mem.mpr active]
    exact List.mem_cons_self
  intro x m q ans y call
  exact (ok 22 (by decide) _ x m q ans y call).2

theorem CostContract.ordinal (ok : CostContract lib radix) (clean : lib.cleanup = Parents.discard) :
    OrdinalMethods lib := by
  refine ⟨⟨clean,?_,ok.read (by decide) rfl,ok.read (by decide) rfl⟩,
    ok.read (by decide) rfl,?_⟩
  · intro j active
    refine ok.protect (by decide) ?_
    rw [costWatches,active]
    exact List.mem_cons_self
  intro x m q ans y call
  exact (ok 86 (by decide) _ x m q ans y call).2

theorem CostContract.used (ok : CostContract lib radix) (clean : lib.cleanup = Parents.discard) :
    UsedMethods lib := by
  refine ⟨clean,?_,?_⟩
  · intro j active
    refine ok.row (by decide) ?_
    rw [costWatches,List.contains_iff_mem.mpr active]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  intro j active
  simp only [usedReads,List.mem_cons,List.not_mem_nil,or_false] at active
  rcases active with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ok.read (by decide) rfl

theorem CostContract.services {entry : Input α S} {packet : Datum}
    (ok : CostContract lib radix) (rows : RowStorage lib) (init : KeyOrigin lib entry packet k) :
    CountServices lib radix :=
  ⟨.of_origin init,ok.slots rows.clean,ok.virtual rows.clean,ok.vectors rows.clean,
    ok.inputs rows,ok.ordinal rows.clean,ok.used rows.clean⟩


end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
