module
public import FormalProof4FHE.HasteBoots.HayateJointSurfaceFreshScheduleSites

@[expose] public section
/-! Prove that Rust extracts the original root slice and cannot extract it on the schedule error path. -/
namespace FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
open HayateRustCalls (Call)
open HayateRustMir (Tick SiteRef)
open HayateRustUllbcHeap (Datum Heap)
open HayateRustUllbcHeap renaming Address → Addr
open HayateRustUllbcCall (Reply Request prepare)
open HayateRustUllbcRelocate (push value)
open HayateRustUllbcRelocate renaming address → migrate
open HayateRustAccepted (Surface)
open HayateRustEntry (Entry)
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

namespace MachineCode.Blocks.Fresh
open Parents (Locals carries keeps moved_slot Sends Before)
open Loop.Wiring (Kept Outer)
open Loop.Wiring.Scratch (locals_kept prepared_kept)
variable {α S : Type} {i j k n d fuel depth : Nat} {a : Call α}
    {lib : Imports S} {pick : Decode α S} {entry : Input α S}
    {x y : S} {mem post after taken middle : Heap} {xs : List Datum} {ans : Reply}
    {p : Passage S} {ps : List (Passage S)} {ev : Receipt} {lift : Bool}
    {keep : List Nat} {ptr : Addr} {raw : Datum} {cells : PortCells}
open HayateRustUllbcMirror (Mirror)
open HayateRustUllbcRelocate (map_eq)
variable {ys : List Datum} {req : Request}
open Loop (overwrite Incoming uniqueFrom)
open Loop.Wiring.Prelude (observedSlot Transition)
variable {m₁ m₂ m₃ m₄ m₅ m₆ : Heap} {err : Datum}
variable {site : ScheduleSite} {r : ScheduleRefs}
set_option maxHeartbeats 35000000 in
theorem ScheduleSite.Steps.rejected
    (path : site.Steps lib m₁ m₂ m₃ m₄ m₅ m₆)
    (bad : m₂ (.localSlot site.path.slot) = scheduleError) : False := by
  obtain ⟨err,present,mapped⟩ := map_error_step (fromTag := 180) (src := site.path.slot)
    (dst := site.path.slot - 1) (ty := site.mapped) path.adjust
    (by cases site <;> decide +kernel) (by rw [←overwrite bad]; cases site <;> rfl)
  have branch : m₄ (.localSlot (site.path.slot - 2)) = site.stopped err := by
    apply path.branch.observed
    intro x fuel depth
    rw [←overwrite mapped]
    cases err <;> try contradiction
    all_goals cases site <;> rfl
  have hold : m₅ (.localSlot (site.path.slot - 2)) = site.stopped err := by
    apply path.inspect.observed
    intro x fuel depth
    rw [←overwrite branch]
    cases site <;> rfl
  obtain ⟨p,_,_,valid,pc,rfl,_⟩ := path.extract
  have exec : (source site.path.method site.path.extract).bind
      (fun b => localSteps b.body p.mem) = some p.middle := by
    rw [←pc,valid.hit,Option.bind_some,valid.localRun]
  rw [←overwrite hold] at exec
  have no : (source site.path.method site.path.extract).bind
      (fun b => localSteps b.body (HayateRustUllbcStore.replace p.mem
        (.localSlot (site.path.slot - 2)) (site.stopped err))) = none := by
    cases site <;> rfl
  rw [no] at exec
  contradiction

set_option maxHeartbeats 35000000 in
theorem ScheduleSite.Steps.accepted
    (path : site.Steps lib m₁ m₂ m₃ m₄ m₅ m₆)
    (good : m₂ (.localSlot site.path.slot) = r.success) :
    m₆ (.localSlot site.path.roots) = r.roots.arg := by
  have mapped : m₃ (.localSlot (site.path.slot - 1)) =
      .data site.mapped (some 0) [r.tuple] := by
    apply path.adjust.observed
    intro x fuel depth
    rw [←overwrite good]
    cases site <;> rfl
  have branch : m₄ (.localSlot (site.path.slot - 2)) =
      .data site.flow (some 0) [r.tuple] := by
    apply path.branch.observed
    intro x fuel depth
    rw [←overwrite mapped]
    cases site <;> rfl
  have hold : m₅ (.localSlot (site.path.slot - 2)) =
      .data site.flow (some 0) [r.tuple] := by
    apply path.inspect.observed
    intro x fuel depth
    rw [←overwrite branch]
    cases site <;> rfl
  apply path.extract.observed
  intro x fuel depth
  rw [←overwrite hold]
  cases site <;> rfl

end MachineCode.Blocks.Fresh
end
end FormalProof4FHE.HasteBoots.HayateSwitch.Joint.Caller
